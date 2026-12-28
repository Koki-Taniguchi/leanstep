package main

import (
	"bytes"
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

// listed is a package as go list describes it.
type listed struct {
	ImportPath, Dir, Export, ForTest   string
	GoFiles, CgoFiles, CompiledGoFiles []string
	ImportMap                          map[string]string
	Module                             *struct{ Main bool }
}

// replay is what the tests call and run in the module that they check.
type replay struct {
	pkgs map[string]*listed         // by import path
	used map[string]map[string]bool // import path to "Func" or "Type.Method"
	// excused holds what leanstep.NotCompared got: functions with their import
	// path, and the values of a case.
	excused map[string]bool
	ran     map[string][]block // by import path and file name
}

// readTests type-checks the tests that overlay adds to pkg and returns the
// packages of the module that they use.
func (r *replay) readTests(root string, flags []string, overlay map[string]string, pkg string) ([]string, error) {
	args := append([]string{"list", "-export", "-compiled", "-deps", "-test",
		"-json=ImportPath,Dir,Export,ForTest,GoFiles,CgoFiles,CompiledGoFiles,ImportMap,Module"}, flags...)
	c := exec.Command("go", append(args, pkg)...)
	c.Dir, c.Stderr = root, os.Stderr
	out, err := c.Output()
	if err != nil {
		return nil, fmt.Errorf("go list: %w", err)
	}
	all := map[string]*listed{}
	for d := json.NewDecoder(bytes.NewReader(out)); ; {
		p := &listed{}
		if err := d.Decode(p); errors.Is(err, io.EOF) {
			break
		} else if err != nil {
			return nil, err
		}
		all[p.ImportPath] = p
	}
	used := map[string]bool{}
	for _, p := range all {
		if p.ForTest == "" {
			continue
		}
		if err := r.read(p, all, overlay, used); err != nil {
			return nil, err
		}
	}
	for path := range used {
		r.pkgs[path] = all[path]
		if r.pkgs[path] == nil {
			r.pkgs[path] = all[path+" ["+path+".test]"]
		}
	}
	return slices.Sorted(maps.Keys(used)), nil
}

// read adds what the tests of overlay in p call and excuse, and to used the
// packages.
func (r *replay) read(p *listed, all map[string]*listed, overlay map[string]string, used map[string]bool) error {
	paths := make([]string, len(p.CompiledGoFiles))
	for i, name := range p.CompiledGoFiles {
		if paths[i] = name; !filepath.IsAbs(name) {
			paths[i] = filepath.Join(p.Dir, name)
		}
	}
	if !slices.ContainsFunc(paths, func(path string) bool { return overlay[path] != "" }) {
		return nil
	}
	fset := token.NewFileSet()
	var files, tests []*ast.File
	for _, path := range paths {
		f, err := parser.ParseFile(fset, cmp.Or(overlay[path], path), nil, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		files = append(files, f)
		if overlay[path] != "" {
			tests = append(tests, f)
		}
	}
	lookup := func(path string) (io.ReadCloser, error) {
		if to := p.ImportMap[path]; to != "" {
			path = to
		}
		if all[path] == nil {
			return nil, fmt.Errorf("no export data for %s", path)
		}
		return os.Open(all[path].Export)
	}
	info := &types.Info{Uses: map[*ast.Ident]types.Object{}, Types: map[ast.Expr]types.TypeAndValue{}}
	conf := types.Config{Importer: importer.ForCompiler(fset, "gc", lookup), Sizes: types.SizesFor("gc", build.Default.GOARCH)}
	name, _, _ := strings.Cut(p.ImportPath, " ")
	if _, err := conf.Check(name, fset, files, info); err != nil {
		return err
	}
	var recvs []*types.Named
	var interfaces []*types.Interface
	for _, f := range tests {
		ast.Inspect(f, func(n ast.Node) bool {
			if call, ok := n.(*ast.CallExpr); ok {
				if s, ok := call.Fun.(*ast.SelectorExpr); ok && isLibrary(info.Uses[s.Sel]) && s.Sel.Name == "NotCompared" {
					for _, a := range call.Args[1:] {
						if p, ok := info.Types[a].Type.(*types.Pointer); ok && types.IsInterface(p.Elem()) {
							interfaces = append(interfaces, p.Elem().Underlying().(*types.Interface))
						} else {
							r.excuse(info, a)
						}
					}
					return false
				}
			}
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			fn, ok := info.Uses[id].(*types.Func)
			if !ok || fn.Pkg() == nil || isLibrary(fn) || strings.HasSuffix(fset.Position(fn.Pos()).Filename, "_test.go") {
				return true
			}
			path := fn.Pkg().Path()
			if q := all[path]; q != nil && q.Module != nil && q.Module.Main || path == p.ForTest {
				if r.used[path] == nil {
					r.used[path] = map[string]bool{}
				}
				r.used[path][funcName(fn)] = true
				used[path] = true
				if t := receiver(fn); t != nil {
					recvs = append(recvs, t)
				}
			}
			return true
		})
	}
	for _, t := range recvs {
		for _, i := range interfaces {
			if types.Implements(types.NewPointer(t), i) {
				for m := range i.Methods() {
					r.excused[t.Obj().Pkg().Path()+"."+t.Obj().Name()+"."+m.Name()] = true
				}
			}
		}
	}
	return nil
}

func isLibrary(o types.Object) bool {
	return o != nil && o.Pkg() != nil && o.Pkg().Path() == library
}

// excuse reads an argument of leanstep.NotCompared.
func (r *replay) excuse(info *types.Info, a ast.Expr) {
	f := ast.Unparen(a)
	switch x := f.(type) { // a generic function
	case *ast.IndexExpr:
		f = x.X
	case *ast.IndexListExpr:
		f = x.X
	}
	id, _ := f.(*ast.Ident)
	if s, ok := f.(*ast.SelectorExpr); ok {
		id = s.Sel
	}
	switch o := info.Uses[id].(type) {
	case *types.Func:
		if o.Pkg() != nil { // error.Error has none
			r.excused[o.Pkg().Path()+"."+funcName(o)] = true
		}
		return
	case *types.Const:
		r.excused[o.Name()] = true
		return
	}
	if n := named(info.Types[a].Type); n != nil {
		r.excused[n.Obj().Name()] = true
	} else {
		r.excused[lastName(a)] = true
	}
}

// named returns T of T and *T.
func named(t types.Type) *types.Named {
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	n, _ := t.(*types.Named)
	return n
}

// receiver returns the type that has fn as a method.
func receiver(fn *types.Func) *types.Named {
	if recv := fn.Signature().Recv(); recv != nil {
		return named(recv.Type())
	}
	return nil
}

// funcName returns "Func" or "Type.Method".
func funcName(fn *types.Func) string {
	if t := receiver(fn); t != nil {
		return t.Obj().Name() + "." + fn.Name()
	}
	return fn.Name()
}

// block is a part of a source file that a cover profile counts.
type block struct{ from, to [2]int }

// readProfile adds the blocks that ran.
func (r *replay) readProfile(path string) error {
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	for line := range strings.Lines(string(b)) {
		if strings.HasPrefix(line, "mode: ") {
			continue
		}
		i := strings.LastIndex(line, ":")
		var x block
		var statements, count int
		if _, err := fmt.Sscanf(line[i+1:], "%d.%d,%d.%d %d %d", &x.from[0], &x.from[1], &x.to[0], &x.to[1], &statements, &count); err != nil {
			return fmt.Errorf("%s: %q: %w", path, line, err)
		}
		if count > 0 {
			r.ran[line[:i]] = append(r.ran[line[:i]], x)
		}
	}
	return nil
}

// untried returns the operations of Go that no sequence ran: exported methods
// of the types whose methods the tests call, and cases of a switch on a
// parameter of the functions that they call.
func (r *replay) untried() (out []string, err error) {
	for _, path := range slices.Sorted(maps.Keys(r.used)) {
		p, used := r.pkgs[path], r.used[path]
		recvs := map[string]bool{}
		for name := range used {
			if t, _, ok := strings.Cut(name, "."); ok {
				recvs[t] = true
			}
		}
		for _, name := range slices.Concat(p.GoFiles, p.CgoFiles) {
			if strings.HasSuffix(name, "_test.go") || filepath.IsAbs(name) {
				continue
			}
			fset := token.NewFileSet()
			f, err := parser.ParseFile(fset, filepath.Join(p.Dir, name), nil, 0)
			if err != nil {
				return nil, err
			}
			hasRun := func(from, to token.Pos) bool {
				// A profile has the file of a //line directive, but not its line.
				file := filepath.Base(fset.Position(from).Filename)
				a, b := fset.PositionFor(from, false), fset.PositionFor(to, false)
				return slices.ContainsFunc(r.ran[path+"/"+file], func(x block) bool {
					return slices.Compare(x.from[:], []int{a.Line, a.Column}) >= 0 && slices.Compare(x.to[:], []int{b.Line, b.Column}) <= 0
				})
			}
			add := func(pos token.Pos, what string) {
				out = append(out, fmt.Sprintf("%s/%s:%d: %s", path, name, fset.Position(pos).Line, what))
			}
			for _, d := range f.Decls {
				fn, ok := d.(*ast.FuncDecl)
				if !ok || fn.Body == nil {
					continue
				}
				recv, full := "", fn.Name.Name
				if fn.Recv != nil {
					recv = first(fn.Recv.List[0].Type).Name
					full = recv + "." + full
				}
				if r.excused[path+"."+full] {
					continue
				}
				if recvs[recv] && fn.Name.IsExported() && !hasRun(fn.Body.Pos(), fn.Body.End()) {
					add(fn.Pos(), full)
					continue
				}
				if used[full] {
					for _, c := range cases(fn) {
						if !hasRun(c.Colon, c.End()) && !slices.ContainsFunc(c.List, func(e ast.Expr) bool { return r.excused[lastName(e)] }) {
							add(c.Pos(), "case "+lastName(c.List[0])+" of "+full)
						}
					}
				}
			}
		}
	}
	return out, nil
}

// cases returns the cases of each switch on a parameter of fn.
func cases(fn *ast.FuncDecl) (out []*ast.CaseClause) {
	params := map[*ast.Object]bool{}
	for _, l := range fn.Type.Params.List {
		for _, id := range l.Names {
			params[id.Obj] = true
		}
	}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		var on ast.Expr
		var body *ast.BlockStmt
		switch n := n.(type) {
		case *ast.SwitchStmt:
			on, body = n.Tag, n.Body
		case *ast.TypeSwitchStmt:
			body = n.Body
			switch a := n.Assign.(type) {
			case *ast.ExprStmt:
				on = a.X
			case *ast.AssignStmt:
				on = a.Rhs[0]
			}
		}
		// A call such as v.Kind() does not distinguish the parameter itself.
		if on == nil || !params[first(on).Obj] || hasCall(on) {
			return true
		}
		for _, s := range body.List {
			if c := s.(*ast.CaseClause); c.List != nil {
				out = append(out, c)
			}
		}
		return true
	})
	return out
}

func hasCall(e ast.Expr) (has bool) {
	ast.Inspect(e, func(n ast.Node) bool {
		_, call := n.(*ast.CallExpr)
		has = has || call
		return !has
	})
	return has
}

// first returns T of *T[A], and x of x.f and x.(type).
func first(e ast.Expr) *ast.Ident {
	found := &ast.Ident{}
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && found.Name == "" {
			found = id
		}
		return found.Name == ""
	})
	return found
}

// lastName returns K of K, p.K and *p.K, and the source of anything else.
func lastName(e ast.Expr) string {
	switch e := e.(type) {
	case *ast.SelectorExpr:
		return e.Sel.Name
	case *ast.StarExpr:
		return lastName(e.X)
	}
	return types.ExprString(e)
}

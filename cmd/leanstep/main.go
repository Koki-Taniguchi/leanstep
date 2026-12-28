// Command leanstep checks the Go module in the current directory against its
// Lean spec. The module needs no dependency on leanstep: the tests in
// SPEC/_leanstep are laid over it for this run only.
//
//	leanstep [spec directory]
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/Koki-Taniguchi/leanstep"
)

func main() {
	spec := "spec"
	if len(os.Args) > 1 {
		spec = os.Args[1]
	}
	if err := check(spec); err != nil {
		fmt.Fprintln(os.Stderr, "leanstep:", err)
		os.Exit(1)
	}
}

func check(spec string) error {
	root, err := os.Getwd()
	if err != nil {
		return err
	}
	if spec, err = filepath.Abs(spec); err != nil {
		return err
	}
	work := filepath.Join(spec, ".lake", "leanstep")
	modules, err := buildModel(spec, work)
	if err != nil {
		return err
	}
	untried, err := test(root, filepath.Join(spec, "_leanstep"), filepath.Join(work, "go"), filepath.Join(work, ".lake", "build", "bin", "model"))
	if err != nil {
		return err
	}
	var missing []error
	if len(untried) > 0 {
		missing = append(missing, fmt.Errorf("Go has operations that no sequence ran:\n  %s\n"+
			"Add them to the spec, or say in a test why not with leanstep.NotCompared.", strings.Join(untried, "\n  ")))
	}
	compared, err := readSeen(filepath.Join(work, "go", "seen"))
	missing = append(missing, err)
	functions, err := json.Marshal(compared)
	if err != nil {
		return err
	}
	var out bytes.Buffer
	args := append([]string{"env", "lean", "--run", "Inventory.lean", string(functions)}, modules...)
	if err := run(work, &out, "lake", args...); err != nil {
		return err
	}
	if out.Len() > 0 {
		missing = append(missing, fmt.Errorf("the spec has functions that no test compares\n\n%s", &out))
	}
	return errors.Join(missing...)
}

// readSeen puts together what the models say in the end, returns the functions
// of the spec that they ran, and fails if a model was not asked enough.
func readSeen(path string) ([]string, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	type seen struct {
		Functions, Untried []string
		Order              bool
	}
	models := map[string]*seen{}
	functions := []string{}
	for d := json.NewDecoder(bytes.NewReader(b)); d.More(); {
		var x struct {
			Model []string
			Seen  seen
		}
		if err := d.Decode(&x); err != nil {
			return nil, err
		}
		functions = append(functions, x.Seen.Functions...)
		name := fmt.Sprintf("%q", x.Model)
		if m := models[name]; m == nil {
			models[name] = &x.Seen
		} else {
			m.Untried = slices.DeleteFunc(m.Untried, func(o string) bool { return !slices.Contains(x.Seen.Untried, o) })
			m.Order = m.Order || x.Seen.Order
		}
	}
	var missing []error
	for _, name := range slices.Sorted(maps.Keys(models)) {
		if m := models[name]; len(m.Untried) > 0 {
			missing = append(missing, fmt.Errorf("the model %s has operations that no sequence used: %s", name, strings.Join(m.Untried, ", ")))
		} else if !m.Order {
			missing = append(missing, fmt.Errorf("no answer of the model %s depended on the events before it: "+
				"use longer sequences, or a table if it has no state", name))
		}
	}
	return functions, errors.Join(missing...)
}

var (
	packageName = regexp.MustCompile(`(?m)^[ \t]*name\s*=\s*["']([^"']+)`)
	libraryName = regexp.MustCompile(`(?ms)^[ \t]*\[\[\s*lean_lib\s*\]\].*?^[ \t]*name\s*=\s*["']([^"']+)`)
)

// buildModel builds _leanstep/Main.lean in a Lean package of its own that
// requires the spec, so that the spec does not have to know about it. The spec
// may have a module Main, too. It returns the modules of the spec, which it
// builds too.
func buildModel(spec, work string) ([]string, error) {
	config, err := os.ReadFile(filepath.Join(spec, "lakefile.toml"))
	if err != nil {
		return nil, err
	}
	name := packageName.FindSubmatch(config)
	libraries := libraryName.FindAllSubmatch(config, -1)
	if name == nil || libraries == nil {
		return nil, errors.New("leanstep needs a package name and a [[lean_lib]] in lakefile.toml")
	}
	files := map[string][]byte{"lakefile.toml": fmt.Appendf(nil, `name = "leanstep-run"

[[require]]
name = %q
path = "../.."

[[lean_lib]]
name = "LeanStep"

[[lean_exe]]
name = "model"
root = "LeanStepMain"
`, name[1])}
	for _, name := range []string{"LeanStep.lean", "Inventory.lean"} {
		if files[name], err = leanstep.Source.ReadFile(name); err != nil {
			return nil, err
		}
	}
	for to, from := range map[string]string{"lean-toolchain": "lean-toolchain", "LeanStepMain.lean": "_leanstep/Main.lean"} {
		if files[to], err = os.ReadFile(filepath.Join(spec, from)); err != nil {
			return nil, err
		}
	}
	if err := write(work, files); err != nil {
		return nil, err
	}
	build, query := []string{"build", "model"}, []string{"query"}
	for _, library := range libraries {
		target := fmt.Sprintf("@%s/%s", name[1], library[1])
		build, query = append(build, target), append(query, target+":modules")
	}
	var modules bytes.Buffer
	for _, c := range []struct {
		out  io.Writer
		args []string
	}{{os.Stdout, []string{"update"}}, {os.Stdout, build}, {&modules, query}} {
		if err := run(work, c.out, "lake", c.args...); err != nil {
			return nil, err
		}
	}
	return strings.Fields(modules.String()), nil
}

// testNames returns the tests in a file, as go test sees them.
func testNames(path string) (names []string, err error) {
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || f.Recv != nil || len(f.Type.Params.List) != 1 {
			continue
		}
		rest, ok := strings.CutPrefix(f.Name.Name, "Test")
		first, _ := utf8.DecodeRuneInString(rest)
		// TestMain takes a *testing.M.
		if ok && !unicode.IsLower(first) && strings.HasSuffix(types.ExprString(f.Type.Params.List[0].Type), "T") {
			names = append(names, f.Name.Name)
		}
	}
	return names, nil
}

// library is the module that the tests import.
const library = "github.com/Koki-Taniguchi/leanstep"

// test runs the tests below dir as if they were in the module at root. It
// returns the operations of the module that they did not run.
func test(root, dir, work, model string) (untried []string, err error) {
	overlay := map[string]string{}
	tests := map[string][]string{} // by package
	err = filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil || !strings.HasSuffix(path, "_test.go") {
			return err
		}
		rel, err := filepath.Rel(dir, path)
		if err != nil {
			return err
		}
		if _, err := os.Stat(filepath.Join(root, rel)); err == nil {
			return fmt.Errorf("%s would hide a file of the module", path)
		}
		overlay[filepath.Join(root, rel)] = path
		pkg := "./" + filepath.ToSlash(filepath.Dir(rel))
		names, err := testNames(path)
		for _, name := range names {
			// Both package p and p_test may have it, with the same output.
			if slices.Contains(tests[pkg], name) {
				return fmt.Errorf("%s is twice in %s", name, pkg)
			}
			tests[pkg] = append(tests[pkg], name)
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	if len(tests) == 0 {
		return nil, fmt.Errorf("no tests in %s", dir)
	}
	replace, err := json.Marshal(map[string]any{"Replace": overlay})
	if err != nil {
		return nil, err
	}
	mod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return nil, err
	}
	sum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	}
	if err := write(work, map[string][]byte{"overlay.json": replace, "app.mod": mod, "app.sum": sum}); err != nil {
		return nil, err
	}
	lib := filepath.Join(work, "leanstep")
	files := map[string][]byte{}
	for _, name := range []string{"go.mod", "leanstep.go"} {
		if files[name], err = leanstep.Source.ReadFile(name); err != nil {
			return nil, err
		}
	}
	if err := write(lib, files); err != nil {
		return nil, err
	}
	appMod := filepath.Join(work, "app.mod")
	if err := run(root, os.Stdout, "go", "mod", "edit", "-require="+library+"@v0.0.0", "-replace="+library+"="+lib, appMod); err != nil {
		return nil, err
	}
	seen := filepath.Join(work, "seen")
	if err := os.WriteFile(seen, nil, 0o644); err != nil {
		return nil, err
	}
	if err := errors.Join(os.Setenv("LEANSTEP_MODEL", model), os.Setenv("LEANSTEP_SEEN", seen)); err != nil {
		return nil, err
	}
	r := replay{map[string]*listed{}, map[string]map[string]bool{}, map[string]bool{}, map[string][]block{}}
	flags := []string{"-mod=mod", "-modfile=" + appMod, "-overlay=" + filepath.Join(work, "overlay.json")}
	for _, pkg := range slices.Sorted(maps.Keys(tests)) {
		used, err := r.readTests(root, flags, overlay, pkg)
		if err != nil {
			return nil, err
		}
		args := append([]string{"test", "-count=1", "-v", "-run=^(" + strings.Join(tests[pkg], "|") + ")$"}, flags...)
		profile := filepath.Join(work, "cover.out")
		if len(used) > 0 {
			args = append(args, "-coverprofile="+profile, "-coverpkg="+strings.Join(used, ","))
		}
		var out bytes.Buffer
		if err := run(root, io.MultiWriter(os.Stdout, &out), "go", append(args, pkg)...); err != nil {
			return nil, err
		}
		// go test is also content with tests that are skipped, not built or
		// compare nothing.
		if strings.Contains(out.String(), "--- SKIP: ") {
			return nil, fmt.Errorf("a test of %s was skipped", pkg)
		}
		for _, name := range tests[pkg] {
			if !regexp.MustCompile(`: ` + name + `(/.*)?: \d+ sequences agree\n`).Match(out.Bytes()) {
				return nil, fmt.Errorf("%s of %s compared nothing", name, pkg)
			}
		}
		if len(used) > 0 {
			if err := r.readProfile(profile); err != nil {
				return nil, err
			}
		}
	}
	return r.untried()
}

func write(dir string, files map[string][]byte) error {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	for name, data := range files {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0o644); err != nil {
			return err
		}
	}
	return nil
}

func run(dir string, out io.Writer, name string, args ...string) error {
	c := exec.Command(name, args...)
	c.Dir, c.Stdout, c.Stderr = dir, out, os.Stderr
	if err := c.Run(); err != nil {
		return fmt.Errorf("%s %s: %w", name, args[0], err)
	}
	return nil
}

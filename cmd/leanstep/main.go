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
	model, err := buildModel(spec, work)
	if err != nil {
		return err
	}
	return test(root, filepath.Join(spec, "_leanstep"), filepath.Join(work, "go"), model)
}

var packageName = regexp.MustCompile(`(?m)^[ \t]*name\s*=\s*["']([^"']+)`)

// buildModel builds _leanstep/Main.lean in a Lean package of its own that
// requires the spec, so that the spec does not have to know about it.
func buildModel(spec, work string) (string, error) {
	config, err := os.ReadFile(filepath.Join(spec, "lakefile.toml"))
	if err != nil {
		return "", err
	}
	name := packageName.FindSubmatch(config)
	if name == nil {
		return "", errors.New("lakefile.toml has no package name")
	}
	lib, err := leanstep.Source.ReadFile("LeanStep.lean")
	if err != nil {
		return "", err
	}
	files := map[string][]byte{"LeanStep.lean": lib, "lakefile.toml": fmt.Appendf(nil, `name = "leanstep-run"

[[require]]
name = %q
path = "../.."

[[lean_lib]]
name = "LeanStep"

[[lean_exe]]
name = "model"
root = "Main"
`, name[1])}
	for to, from := range map[string]string{"lean-toolchain": "lean-toolchain", "Main.lean": "_leanstep/Main.lean"} {
		if files[to], err = os.ReadFile(filepath.Join(spec, from)); err != nil {
			return "", err
		}
	}
	if err := write(work, files); err != nil {
		return "", err
	}
	for _, args := range [][]string{{"update"}, {"build", "model"}} {
		if err := run(work, os.Stdout, "lake", args...); err != nil {
			return "", err
		}
	}
	return filepath.Join(work, ".lake", "build", "bin", "model"), nil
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

// test runs the tests below dir as if they were in the module at root.
func test(root, dir, work, model string) error {
	overlay := map[string]string{}
	tests := map[string][]string{} // by package
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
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
		return err
	}
	if len(tests) == 0 {
		return fmt.Errorf("no tests in %s", dir)
	}
	replace, err := json.Marshal(map[string]any{"Replace": overlay})
	if err != nil {
		return err
	}
	mod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return err
	}
	sum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	if err := write(work, map[string][]byte{"overlay.json": replace, "app.mod": mod, "app.sum": sum}); err != nil {
		return err
	}
	lib := filepath.Join(work, "leanstep")
	files := map[string][]byte{}
	for _, name := range []string{"go.mod", "leanstep.go"} {
		if files[name], err = leanstep.Source.ReadFile(name); err != nil {
			return err
		}
	}
	if err := write(lib, files); err != nil {
		return err
	}
	const path = "github.com/Koki-Taniguchi/leanstep"
	appMod := filepath.Join(work, "app.mod")
	if err := run(root, os.Stdout, "go", "mod", "edit", "-require="+path+"@v0.0.0", "-replace="+path+"="+lib, appMod); err != nil {
		return err
	}
	if err := os.Setenv("LEANSTEP_MODEL", model); err != nil {
		return err
	}
	for _, pkg := range slices.Sorted(maps.Keys(tests)) {
		var out bytes.Buffer
		if err := run(root, io.MultiWriter(os.Stdout, &out), "go", "test", "-count=1", "-v", "-mod=mod",
			"-modfile="+appMod, "-overlay="+filepath.Join(work, "overlay.json"),
			"-run=^("+strings.Join(tests[pkg], "|")+")$", pkg); err != nil {
			return err
		}
		// go test is also content with tests that are skipped, not built or
		// compare nothing.
		if strings.Contains(out.String(), "--- SKIP: ") {
			return fmt.Errorf("a test of %s was skipped", pkg)
		}
		for _, name := range tests[pkg] {
			if !regexp.MustCompile(`: ` + name + `(/.*)?: \d+ sequences agree\n`).Match(out.Bytes()) {
				return fmt.Errorf("%s of %s compared nothing", name, pkg)
			}
		}
	}
	return nil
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

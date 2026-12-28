package leanstep

import (
	"errors"
	"log"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// command is the built cmd/leanstep.
var command string

// TestMain runs the command on example, which also builds the model that the
// other tests ask.
func TestMain(m *testing.M) {
	dir, err := os.MkdirTemp("", "leanstep")
	if err != nil {
		log.Fatal(err)
	}
	command = filepath.Join(dir, "leanstep")
	if out, err := exec.Command("go", "build", "-o", command, "./cmd/leanstep").CombinedOutput(); err != nil {
		log.Fatalf("%v\n%s", err, out)
	}
	if out, err := check("example"); err != nil {
		log.Fatalf("%v\n%s", err, out)
	}
	model, err := filepath.Abs("example/spec/.lake/leanstep/.lake/build/bin/model")
	if err != nil {
		log.Fatal(err)
	}
	os.Setenv("LEANSTEP_MODEL", model)
	code := m.Run()
	os.RemoveAll(dir)
	os.Exit(code)
}

// check runs the command on the module in dir.
func check(dir string) (string, error) {
	c := exec.Command(command)
	c.Dir = dir
	out, err := c.CombinedOutput()
	return string(out), err
}

// Whatever keeps the comparison from running has to fail the command.
func TestCommandFails(t *testing.T) {
	const steps = "spec/_leanstep/stock_steps_test.go"
	for name, c := range map[string]struct {
		file, old, new string
		want           string
	}{
		"bug":             {"stock.go", "n > s.left", "n >= s.left", "Go and Lean differ after 2 events"},
		"broken model":    {"spec/_leanstep/Main.lean", "serve 0", "serve zero", "lake build: exit status 1"},
		"broken test":     {steps, "s.Clear()", "s.Empty()", "s.Empty undefined"},
		"no tests":        {steps, "func TestStockSteps", "func testStockSteps", "no tests in"},
		"skipped test":    {steps, "\tevents := ", "\tt.Skip()\n\tevents := ", "a test of ./. was skipped"},
		"skipped subtest": {steps, "\tevents := ", "\tt.Run(\"a\", func(t *testing.T) { t.Skip() })\n\tevents := ", "a test of ./. was skipped"},
		"other test":      {steps, "func TestStockSteps", "func Test在庫(t *testing.T) {}\n\nfunc TestStockSteps", "Test在庫 of ./. compared nothing"},
		"same name":       {"spec/_leanstep/other_test.go", "", "package stock_test\n\nimport \"testing\"\n\nfunc TestStockSteps(t *testing.T) {}\n", "TestStockSteps is twice in"},
		"left out test":   {steps, "package stock\n", "//go:build never\n\npackage stock\n", "TestStockSteps of ./. compared nothing"},
		"name in use":     {"stock_steps_test.go", "", "package stock\n", "would hide a file of the module"},
	} {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.CopyFS(dir, os.DirFS("example")); err != nil {
				t.Fatal(err)
			}
			path := filepath.Join(dir, c.file)
			src, err := os.ReadFile(path)
			if c.old != "" && (err != nil || strings.Count(string(src), c.old) != 1) {
				t.Fatalf("%q is not once in %s: %v", c.old, c.file, err)
			}
			if err := os.WriteFile(path, []byte(strings.Replace(string(src), c.old, c.new, 1)), 0o644); err != nil {
				t.Fatal(err)
			}
			if out, err := check(dir); err == nil || !strings.Contains(out, c.want) {
				t.Fatalf("got %v, want %q in\n%s", err, c.want, out)
			}
		})
	}
	t.Run("no lake", func(t *testing.T) {
		t.Setenv("PATH", "")
		if out, err := check("example"); err == nil || !strings.Contains(out, `"lake": executable file not found`) {
			t.Fatalf("got %v\n%s", err, out)
		}
	})
}

// The events and answers of example/spec/Stock.lean, as Lean derives them.
type (
	amount struct {
		N int `json:"n"`
	}
	answer struct {
		OK   bool `json:"ok"`
		Left int  `json:"left"`
	}
)

func add(n int) any  { return map[string]amount{"add": {n}} }
func take(n int) any { return map[string]amount{"take": {n}} }

// stock runs the events; enough decides whether n can be taken.
func stock(enough func(left, n int) bool) Run[any, answer] {
	return func(events []any) (out []answer, err error) {
		left := 0
		for _, e := range events {
			ok := true
			switch e := e.(type) {
			case string:
				left = 0
			case map[string]amount:
				if a, is := e["add"]; is {
					left += a.N
				} else if n := e["take"].N; enough(left, n) {
					left -= n
				} else {
					ok = false
				}
			}
			out = append(out, answer{ok, left})
		}
		return out, nil
	}
}

func right(left, n int) bool { return n <= left }
func wrong(left, n int) bool { return n < left }

func events(r *rand.Rand) (s []any) {
	for range 30 {
		s = append(s, []any{add(r.IntN(9)), take(r.IntN(9)), "clear"}[r.IntN(3)])
	}
	return s
}

func TestAgree(t *testing.T) {
	m := Start(t, "stock")
	All(t, m, 4, []any{add(1), add(2), take(2), "clear"}, stock(right))
	Random(t, m, 1, 200, events, stock(right))
}

func TestAllFindsShortest(t *testing.T) {
	m := Start(t, "stock")
	_, err := all(m, 4, []any{add(1), take(1), "clear"}, stock(wrong))
	want := `Go and Lean differ after 2 events
  1. {"add":{"n":1}}
  2. {"take":{"n":1}}
  Go:   {"left":1,"ok":false}
  Lean: {"left":0,"ok":true}`
	if err == nil || err.Error() != want {
		t.Fatalf("got %v\nwant %s", err, want)
	}
}

func TestRandomShortens(t *testing.T) {
	m := Start(t, "stock")
	// Taking nothing from an empty stock is enough to see the bug.
	err := random(m, 1, 200, events, stock(wrong))
	want := `Go and Lean differ after 1 events
  1. {"take":{"n":0}}`
	if err == nil || !strings.HasPrefix(err.Error(), want) {
		t.Fatalf("got %v\nwant %s", err, want)
	}
}

// Lean's reason has to reach the reader, and the test must not pass.
func TestModelStops(t *testing.T) {
	for name, c := range map[string]struct {
		model string
		event any
		want  string
	}{
		"unknown event": {"stock", "clea", "no inductive constructor matched"},
		"unknown model": {"stocks", "clear", "unknown model [stocks]"},
	} {
		t.Run(name, func(t *testing.T) {
			m := Start(t, c.model)
			if _, err := all(m, 1, []any{c.event}, stock(right)); err == nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("got %v, want %q", err, c.want)
			}
		})
	}
}

func TestAnswerCount(t *testing.T) {
	m := Start(t, "stock")
	none := func([]any) ([]answer, error) { return nil, nil }
	if _, err := all(m, 1, []any{"clear"}, none); err == nil || !strings.Contains(err.Error(), "0 answers from Go and 1 from Lean") {
		t.Fatalf("got %v", err)
	}
}

func TestNothingToCompare(t *testing.T) {
	m := Start(t, "stock")
	none := func(*rand.Rand) []any { return nil }
	_, noEvents := all(m, 3, nil, stock(right))
	_, noDepth := all(m, 0, []any{"clear"}, stock(right))
	for name, err := range map[string]error{
		"no events": noEvents, "no depth": noDepth,
		"no sequences": random(m, 1, 0, events, stock(right)), "empty sequences": random(m, 1, 5, none, stock(right)),
	} {
		if !errors.Is(err, errNothing) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// A changed event would silently change the sequences that come after it.
func TestRunChangesEvent(t *testing.T) {
	m := Start(t, "stock")
	run := func(events []any) ([]answer, error) {
		out, err := stock(wrong)(events)
		events[0].(map[string]amount)["add"] = amount{0}
		return out, err
	}
	if _, err := all(m, 2, []any{add(1), take(1)}, run); err == nil || !strings.Contains(err.Error(), `event 1 was changed to {"add":{"n":0}}`) {
		t.Fatalf("got %v", err)
	}
}

// An implementation that uses up its events must not change what is tried next.
func TestRunKeepsItsEvents(t *testing.T) {
	m := Start(t, "stock")
	run := func(events []any) ([]answer, error) {
		out, err := stock(wrong)(events)
		clear(events)
		return out, err
	}
	if _, err := all(m, 2, []any{add(1), take(1)}, run); err == nil || !strings.Contains(err.Error(), "after 2 events") {
		t.Fatalf("got %v", err)
	}
}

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
	path, err := filepath.Abs("example/spec/.lake/leanstep/.lake/build/bin/model")
	if err != nil {
		log.Fatal(err)
	}
	os.Setenv("LEANSTEP_MODEL", path)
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

const (
	stepsTest = "spec/_leanstep/stock_steps_test.go"
	mainLean  = "spec/_leanstep/Main.lean"
	stockLean = "spec/Stock.lean"
)

// edit replaces old, or adds to the end of the file if old is empty.
type edit struct{ file, old, new string }

// edited returns a copy of example.
func edited(t *testing.T, edits ...edit) string {
	t.Helper()
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("example")); err != nil {
		t.Fatal(err)
	}
	for _, e := range edits {
		path := filepath.Join(dir, e.file)
		src, err := os.ReadFile(path)
		if e.old != "" && (err != nil || strings.Count(string(src), e.old) != 1) {
			t.Fatalf("%q is not once in %s: %v", e.old, e.file, err)
		}
		to := string(src) + e.new
		if e.old != "" {
			to = strings.Replace(string(src), e.old, e.new, 1)
		}
		if err := errors.Join(os.MkdirAll(filepath.Dir(path), 0o755), os.WriteFile(path, []byte(to), 0o644)); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// Specs and Go code that the example does not compare.
const (
	door = `
structure Door where
  width : Nat
  opened : Nat

def Door.widen (d : Door) (by_ : Nat) : Door := { d with width := d.width + by_ }
def Door.open (s : Door) : Nat → Door × Bool | n => ({ s with opened := n }, true)
def Door.close (d : Door) : Door := { d with opened := 0 }
`
	doorStep = `
inductive DoorEvent where
  | widen (by_ : Nat)
  | open (a2 : Nat)
  | close

def Door.step (s : Door) : DoorEvent → Door × Answer
  | .widen by_ => Door.widen s by_
  | .open a2 => Door.open s a2
  | .close => Door.close s
`
	stockStep = `
inductive Move where
  | up
  | down

def move (left : Nat) : Move → Nat × Bool
  | .up => (left + 1, true)
  | .down => (left - 1, left > 0)

def moves (left : Nat) (ms : List Move) : Nat := ms.foldl (fun l m => (move l m).1) left
`
	restock = "\nfunc (s *Stock) Restock() { s.left = 9 }\n"
	apply   = `
func Apply(s *Stock, op string) {
	switch op {
	case "clear":
		s.Clear()
	case "fill":
		s.left = 9
	}
}
`
	cgo  = "package stock\n\n// int nine(void) { return 9; }\nimport \"C\"\n\nfunc (s *Stock) Restock() { s.left = int(C.nine()) }\n"
	more = `package more_test

import (
	"testing"

	stock "github.com/Koki-Taniguchi/leanstep/example"
	"github.com/Koki-Taniguchi/leanstep"
)

func TestClear(t *testing.T) {
	leanstep.All(t, leanstep.Start(t, "stock"), 2, []string{"clear"}, func(events []string) (out []map[string]any, err error) {
		for range events {
			new(stock.Stock).Clear()
			out = append(out, map[string]any{"ok": true, "left": 0})
		}
		return out, nil
	})
}
`
)

// Whatever is not compared has to fail the command.
func TestCommand(t *testing.T) {
	for name, c := range map[string]struct {
		edits []edit
		want  string // empty if it has to pass
	}{
		"bug":             {[]edit{{"stock.go", "n > s.left", "n >= s.left"}}, "Go and Lean differ after 2 events"},
		"broken model":    {[]edit{{mainLean, "serve 0", "serve zero"}}, "lake build: exit status 1"},
		"broken test":     {[]edit{{stepsTest, "s.Clear()", "s.Empty()"}}, "s.Empty undefined"},
		"no tests":        {[]edit{{stepsTest, "func TestStockSteps", "func testStockSteps"}}, "no tests in"},
		"skipped test":    {[]edit{{stepsTest, "\tevents := ", "\tt.Skip()\n\tevents := "}}, "a test of ./. was skipped"},
		"skipped subtest": {[]edit{{stepsTest, "\tevents := ", "\tt.Run(\"a\", func(t *testing.T) { t.Skip() })\n\tevents := "}}, "a test of ./. was skipped"},
		"other test":      {[]edit{{stepsTest, "func TestStockSteps", "func Test在庫(t *testing.T) {}\n\nfunc TestStockSteps"}}, "Test在庫 of ./. compared nothing"},
		"same name":       {[]edit{{"spec/_leanstep/other_test.go", "", "package stock_test\n\nimport \"testing\"\n\nfunc TestStockSteps(t *testing.T) {}\n"}}, "TestStockSteps is twice in"},
		"left out test":   {[]edit{{stepsTest, "package stock\n", "//go:build never\n\npackage stock\n"}}, "TestStockSteps of ./. compared nothing"},
		"name in use":     {[]edit{{"stock_steps_test.go", "", "package stock\n"}}, "would hide a file of the module"},

		"untried operation": {[]edit{{stepsTest, `, "clear"}`, "}"}}, `the model ["stock"] has operations that no sequence used: Event.clear`},
		"two tests":         {[]edit{{stepsTest, `, "clear"}`, "}"}, {"more/more.go", "", "package more\n"}, {"spec/_leanstep/more/more_test.go", "", more}}, ""},
		"no order":          {[]edit{{stepsTest, "5, events", "1, events"}}, `no answer of the model ["stock"] depended on the events before it`},

		"step function":            {[]edit{{stockLean, "", stockStep}}, "Stock: no test compares the step function move\n"},
		"step function not asked":  {[]edit{{stockLean, "", stockStep}, {mainLean, "  | args", "  | [\"move\"] => LeanStep.serve 0 fun s (up : Bool) => move s (if up then .up else .down)\n  | args"}}, "Stock: no test compares the step function move\n"},
		"step function excused":    {[]edit{{stockLean, "", stockStep}, {mainLean, "def main", "def skipped := LeanStep.notCompared \"why\" @move\n\ndef main"}}, ""},
		"changes without a type":   {[]edit{{stockLean, "", door}}, "Stock: Door is changed by Door.widen, Door.open, Door.close, but no type lists these operations"},
		"proposed step function":   {[]edit{{stockLean, "", door}}, doorStep},
		"another Main":             {[]edit{{"spec/lakefile.toml", "", "\n[[lean_lib]]\nname = \"Main\"\n"}, {"spec/Main.lean", "", "def other := 0\n"}, {stockLean, "", stockStep}, {mainLean, "def main", "def skipped := LeanStep.notCompared \"why\" @move\n\ndef main"}}, ""},
		"changes excused":          {[]edit{{stockLean, "", door}, {mainLean, "def main", "def skipped := LeanStep.notCompared \"why\" (@Door.widen, @Door.open, @Door.close)\n\ndef main"}}, ""},
		"change outside of a step": {[]edit{{stockLean, "", door + "\ninductive Wind where\n  | on\n  | off\n\ndef Door.wind (d : Door) : Wind → Door\n  | .on => d.widen 1\n  | .off => d.close\n"}}, "Stock: Door is changed by Door.open, outside of its step function Door.wind. Make them operations of it:\n\n  | open (a2 : Nat)\n\n  | .open a2 => Door.open s a2\n"},

		"changes without arguments": {[]edit{{stockLean, "", "\nstructure Lamp where\n  on : Bool\n\ndef Lamp.light (_ : Lamp) : Lamp := ⟨true⟩\ndef Lamp.darken (_ : Lamp) : Lamp := ⟨false⟩\n"}}, "Stock: Lamp is changed by Lamp.light, Lamp.darken,"},
		"changes in two modules":    {[]edit{{"spec/Stock/Lamp.lean", "", "structure Lamp where\n  on : Bool\n\ndef Lamp.light (_ : Lamp) : Lamp := ⟨true⟩\n"}, {stockLean, "inductive Event where", "import Stock.Lamp\n\ninductive Event where"}, {stockLean, "", "\ndef Lamp.darken (_ : Lamp) : Lamp := ⟨false⟩\n"}}, "Stock.Lamp, Stock: Lamp is changed by Lamp.light, Lamp.darken,"},
		"one without arguments":     {[]edit{{stockLean, "", "\nstructure Lamp where\n  on : Bool\n\ndef Lamp.normal (_ : Lamp) : Lamp := ⟨true⟩\n"}}, ""},

		"Go line directive":    {[]edit{{"stock.go", "func (s *Stock) Clear", "//line other.go:100\nfunc (s *Stock) Clear"}}, ""},
		"Go builtin excused":   {[]edit{{stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", (error.Error))\n"}}, ""},
		"Go method mentioned":  {[]edit{{"stock.go", "", restock}, {stepsTest, "\t\t\ts.Clear()", "\t\t\tif s.left < 0 {\n\t\t\t\ts.Restock()\n\t\t\t}\n\t\t\ts.Clear()"}}, ": Stock.Restock\n"},
		"Go method in cgo":     {[]edit{{"cgo.go", "", cgo}}, "example/cgo.go:6: Stock.Restock\n"},
		"Go cgo excused":       {[]edit{{"cgo.go", "", cgo}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", (*Stock).Restock)\n"}}, ""},
		"Go other interface":   {[]edit{{"stock.go", "", restock}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", (*interface{ Restock(int) })(nil))\n"}}, ": Stock.Restock\n"},
		"Go case ignored":      {[]edit{{"stock.go", "", strings.Replace(apply, "\t\ts.left = 9\n", "", 1)}, {stepsTest, "s.Clear()", "Apply(&s, e)"}}, `case "fill" of Apply`},
		"Go generic excused":   {[]edit{{"stock.go", "", strings.Replace(apply, "Apply(s *Stock, op string)", "Apply[T ~string](s *Stock, op T)", 1)}, {stepsTest, "s.Clear()", "Apply(&s, e)"}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", Apply[string])\n"}}, ""},
		"Go switch on another": {[]edit{{"stock.go", "", strings.Replace(apply, "\tswitch", "\tif op := \"clear\"; op != \"\" {\n\tswitch", 1) + "}\n"}, {stepsTest, "s.Clear()", "Apply(&s, e)"}}, ""},
		"Go method":            {[]edit{{"more.go", "", "package stock\n" + restock}}, "leanstep/example/more.go:3: Stock.Restock\n"},
		"Go method excused":    {[]edit{{"stock.go", "", restock}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", (*Stock).Restock)\n"}}, ""},
		"Go interface excused": {[]edit{{"stock.go", "", restock}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", (*interface{ Restock() })(nil))\n"}}, ""},
		"Go case":              {[]edit{{"stock.go", "", apply}, {stepsTest, "s.Clear()", "Apply(&s, e)"}}, `case "fill" of Apply`},
		"Go case excused":      {[]edit{{"stock.go", "", apply}, {stepsTest, "s.Clear()", "Apply(&s, e)"}, {stepsTest, "", "\nvar _ = leanstep.NotCompared(\"why\", \"fill\")\n"}}, ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			out, err := check(edited(t, c.edits...))
			if c.want == "" && err != nil || c.want != "" && (err == nil || !strings.Contains(out, c.want)) {
				t.Fatalf("got %v, want %q in\n%s", err, c.want, out)
			}
		})
	}
}

// The proposal has to work as it is.
func TestProposal(t *testing.T) {
	t.Parallel()
	spec := strings.Replace(door, "def Door.open", "-- def Door.open", 1)
	out, _ := check(edited(t, edit{stockLean, "", spec}))
	_, proposal, found := strings.Cut(out, "Make them one step function:\n\n")
	proposal, _, end := strings.Cut(proposal, "\nCompare a step function")
	if !found || !end {
		t.Fatalf("no proposal in\n%s", out)
	}
	out, err := check(edited(t, edit{stockLean, "", spec + proposal}))
	if want := "compares\n\nStock: no test compares the step function Door.step\n\nCompare"; err == nil || !strings.Contains(out, want) {
		t.Fatalf("got %v, want %q in\n%s", err, want, out)
	}
}

func TestCommandWithoutLake(t *testing.T) {
	t.Setenv("PATH", "")
	if out, err := check("example"); err == nil || !strings.Contains(out, `"lake": executable file not found`) {
		t.Fatalf("got %v\n%s", err, out)
	}
}

// Operations have to be found where the event of the model wraps them.
func TestWrappedOperations(t *testing.T) {
	t.Parallel()
	dir := edited(t, edit{mainLean, "def main : List String → IO UInt32\n", `inductive Mode where
  | slow
  | fast
  deriving Lean.FromJson

structure Config where
  mode : Mode
  deriving Lean.FromJson

structure Wrapped where
  config : Config
  event : Event
  deriving Lean.FromJson

inductive Either where
  | one (w : Wrapped)
  | maybe (e : Option (Nat × Nat × Event))
  | all (es : List Event)
  deriving Lean.FromJson

inductive Other.Event where
  | clear
  | none
  deriving Lean.FromJson

def Other.step (n : Nat) : Other.Event → Nat × Bool
  | .clear => (0, true)
  | .none => (n, true)

def main : List String → IO UInt32
  | ["wrapped"] => LeanStep.serve 0 fun s (w : Wrapped) => step s w.event
  | ["either"] => LeanStep.serve 0 fun s (e : Either) => match e with
    | .one ⟨_, w⟩ | .maybe (some (_, _, w)) => step s w
    | .maybe none => (s, ⟨true, s⟩)
    | .all es => es.foldl (fun (s, _) e => step s e) (s, ⟨true, s⟩)
  | ["both"] => LeanStep.serve (0, 0) fun (a, b) (e : Event × Other.Event) =>
    ((((step a e.1).1, (Other.step b e.2).1)), true)
`})
	if out, err := check(dir); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	const wrapped = `{"config":{"mode":"slow"},"event":{"add":{"n":1}}}`
	for name, c := range map[string]struct{ events, functions, untried string }{
		"wrapped": {wrapped, `["step"]`, `["Event.take","Event.clear"]`},
		"either":  {`{"one":{"w":` + wrapped + `}},{"maybe":{"e":[1,[2,"clear"]]}},{"maybe":{"e":null}}`, `["step"]`, `["Event.take","Either.all"]`},
		"both":    {`["clear","none"]`, `["Other.step","step"]`, `["Event.add","Event.take","Other.Event.clear"]`},
	} {
		model := exec.Command(filepath.Join(dir, "spec/.lake/leanstep/.lake/build/bin/model"), name)
		model.Stdin = strings.NewReader("[" + c.events + "]\n")
		out, err := model.CombinedOutput()
		if err != nil || !strings.Contains(string(out), `"functions":`+c.functions) || !strings.Contains(string(out), `"untried":`+c.untried) {
			t.Errorf("%s: got %v, want %s and %s in\n%s", name, err, c.functions, c.untried, out)
		}
	}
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

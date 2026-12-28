# leanstep

Checks a Go implementation against its Lean spec in CI, one sequence of events
at a time. The Lean side is the step function your theorems are about,
compiled and run. The Go side is your real code.

```
Go and Lean differ after 2 events
  1. {"add":{"n":1}}
  2. {"take":{"n":1}}
  Go:   {"left":1,"ok":false}
  Lean: {"left":0,"ok":true}
```

leanstep is a command, not a dependency: `go.mod`, `lakefile.toml` and the spec
stay as they are. It is written in Go and Lean with nothing but their standard
libraries.

## Use

Two kinds of files go into `spec/_leanstep`. Go ignores directories that start
with `_`, so your usual builds and tests do not see them.

```
go.mod
stock.go
spec/
  lakefile.toml
  lean-toolchain
  Stock.lean
  _leanstep/
    Main.lean              which step functions to run
    stock_steps_test.go    how to run the events on the Go code
```

`Main.lean` gives a start state and a step from a state and an event to the
next state and an answer:

```lean
import LeanStep
import Stock

deriving instance Lean.FromJson for Event
deriving instance Lean.ToJson for Answer

def main : List String → IO UInt32
  | ["stock"] => LeanStep.serve 0 step
  | args => do IO.eprintln s!"unknown model {args}"; return 1
```

It can hold several models. The arguments of `Start` pick one.

A test belongs to the package at the same path in the module, so
`spec/_leanstep/internal/stock/steps_test.go` is a test of `internal/stock` and
can use what that package does not export:

```go
func TestStockSteps(t *testing.T) {
	leanstep.All(t, leanstep.Start(t, "stock"), 5, events, replay)
}
```

- `All` tries every sequence up to a length, shortest first. It suits a few
  events without arguments.
- `Random` tries sequences from a generator and shortens the first failure.
- `replay` runs a sequence on the real implementation, each time from its start
  state, and returns one answer per event. It must not change the events.

Then run this next to `go.mod`, with Go and Lean installed:

```sh
go run github.com/Koki-Taniguchi/leanstep/cmd/leanstep@v0.2.0
```

If the spec is not in `spec`, pass its directory as the argument. [example](example)
is a complete project.

## In GitHub Actions

```yaml
steps:
  - uses: actions/checkout@v7
  - uses: actions/setup-go@v7
    with:
      go-version-file: go.mod
  - uses: leanprover/lean-action@v1
    with:
      lake-package-directory: spec
  - run: go run github.com/Koki-Taniguchi/leanstep/cmd/leanstep@v0.2.0
```

The command also fails if Lean is missing, the model does not build, there are no
tests, or a test is skipped or compares nothing.

## What has to be compared

A comparison is worth little if it leaves out what was added last. So the command
fails, too, if

- the spec has a step function that no model of a test uses.
- the spec changes a structure with functions of their own, so that no type lists
  the operations. leanstep cannot tell whether all of them were tried, and
  proposes a step function:

  ```
  Stock: Door is changed by Door.widen, Door.close, but no type lists these operations, so
  nothing can tell whether a test tried them all. Make them one step function:

  inductive DoorEvent where
    | widen (n : Nat)
    | close

  def Door.step (s : Door) : DoorEvent → Door
    | .widen n => Door.widen s n
    | .close => Door.close s
  ```

- no sequence used one of the operations of the spec. An event of the model can wrap
  them, for example together with a configuration.
- no answer depended on the events before it, so the order was not tried.
- the Go code has an operation that no sequence ran: an exported method of a type
  whose methods the tests call, or a case of a `switch` on a parameter of a function
  that they call.

If something does not have to be compared, say why, in `Main.lean` or in a test:

```lean
def skipped := LeanStep.notCompared "a table covers it" @Door.step
```

```go
var _ = leanstep.NotCompared("only reads", (*Stock).Left)
```

`(*Reader)(nil)` stands for the methods of the interface `Reader`, on the types that
the tests of the same package use. An excuse for a function that no longer exists
does not build.

## Writing a spec

A spec does not have to know about leanstep. What it says about something that
keeps state can be compared as it is, if it is a function of this shape that
Lean can run:

```lean
def step (s : State) : Event → State × Answer
```

- Give `Event` every operation that changes the state. A queue that can only be
  taken from stays empty, so there is no sequence worth trying.
- Make `Event` and `Answer` plain data, because they go through JSON. `State`
  stays in Lean and can be anything, functions included.
- Leave a decision that depends only on its arguments as it is. It has no order
  to get wrong, and a table of inputs and answers is enough to check it.

## Events and answers

They go through `encoding/json` and have to look like what Lean derives: a
constructor without arguments is `"clear"`, one with arguments is
`{"add":{"n":1}}`, and `none` is `null`. An empty Go list has to be `[]`, not
nil.

## Modules

Dependencies come from the module cache, also where the module has a `vendor`
directory. In a workspace, set `GOWORK=off`.

## What it does not tell

- The comparison covers the sequences it ran. What holds for all of them is up
  to your theorems.
- Events run one after another. Interleavings of concurrent calls are not tried.
- Shortening drops events and leaves their arguments as they are.
- Not everything that is left out is noticed. In Go, that is a new function that is
  not a method, an unexported method, or a branch with `if`. In the spec, it is a
  relation, a private function, or a function without a type for its operations
  whose state is not a structure or is a part of a larger one.
- `go build` and `go vet` do not see `_leanstep`. If a change breaks a test
  there, only leanstep tells.

## License

[BSD 3-Clause](LICENSE)

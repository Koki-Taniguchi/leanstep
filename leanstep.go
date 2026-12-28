// Package leanstep replays sequences of events on a Go implementation and
// compares every answer with a Lean model.
package leanstep

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/rand/v2"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"
)

// Model is a running Lean program that calls LeanStep.serve.
type Model struct {
	cmd    *exec.Cmd
	in     io.WriteCloser
	out    *bufio.Reader
	stderr bytes.Buffer
}

// Start runs the model that cmd/leanstep built until the test ends.
func Start(t testing.TB, args ...string) *Model {
	t.Helper()
	model := os.Getenv("LEANSTEP_MODEL")
	if model == "" {
		t.Fatal("LEANSTEP_MODEL is not set: run this test with the leanstep command")
	}
	m := &Model{cmd: exec.Command(model, args...)}
	m.cmd.Stderr = &m.stderr
	in, err := m.cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	out, err := m.cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	m.in, m.out = in, bufio.NewReader(out)
	if err := m.cmd.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		m.in.Close()
		last, _ := m.out.ReadBytes('\n')
		m.cmd.Wait()
		if path := os.Getenv("LEANSTEP_SEEN"); path != "" && !t.Failed() {
			if err := report(path, args, last); err != nil {
				t.Error(err)
			}
		}
	})
	return m
}

// report keeps what the model says in the end about all it was asked.
// cmd/leanstep puts together what the tests of one model tried.
func report(path string, args []string, last []byte) error {
	line, err := json.Marshal(map[string]any{"model": args, "seen": json.RawMessage(last)})
	if err != nil {
		return fmt.Errorf("the Lean model did not end well: %w", err)
	}
	f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	_, err = f.Write(append(line, '\n'))
	return errors.Join(err, f.Close())
}

// answers asks the model for its answers to one line of events.
func (m *Model) answers(events []byte) ([]json.RawMessage, error) {
	_, err := m.in.Write(append(events, '\n'))
	var line []byte
	if err == nil {
		line, err = m.out.ReadBytes('\n')
	}
	if err != nil {
		m.in.Close()
		return nil, fmt.Errorf("the Lean model stopped: %w\n%s", errors.Join(err, m.cmd.Wait()), &m.stderr)
	}
	var out []json.RawMessage
	err = json.Unmarshal(line, &out)
	return out, err
}

// Run replays events on the Go implementation, each time from its start
// state, and returns one answer per event. It must not change what the events
// point to. Events and answers are encoded with encoding/json and have to match
// what Lean derives.
type Run[E, A any] func(events []E) ([]A, error)

// All tries every sequence of up to depth events, shortest first, so that
// the first failure is a shortest one.
func All[E, A any](t testing.TB, m *Model, depth int, events []E, run Run[E, A]) {
	t.Helper()
	n, err := all(m, depth, events, run)
	if err != nil {
		t.Fatal(err)
	}
	agree(t, n)
}

// agree is what cmd/leanstep looks for: a test that compared nothing does not
// say it.
func agree(t testing.TB, n int) {
	t.Helper()
	t.Logf("%s: %d sequences agree", t.Name(), n)
}

var errNothing = errors.New("there are no events to compare")

func all[E, A any](m *Model, depth int, events []E, run Run[E, A]) (n int, err error) {
	level := [][]E{nil}
	for range depth {
		var longer [][]E
		for _, prefix := range level {
			for _, e := range events {
				s := append(prefix[:len(prefix):len(prefix)], e)
				if err := compare(m, s, run); err != nil {
					return n, err
				}
				n++
				longer = append(longer, s)
			}
		}
		level = longer
	}
	if n == 0 {
		return 0, errNothing
	}
	return n, nil
}

// Random tries n sequences from gen and shortens the first failure. The same
// seed gives the same sequences.
func Random[E, A any](t testing.TB, m *Model, seed uint64, n int, gen func(*rand.Rand) []E, run Run[E, A]) {
	t.Helper()
	if err := random(m, seed, n, gen, run); err != nil {
		t.Fatalf("seed %d: %v", seed, err)
	}
	agree(t, n)
}

func random[E, A any](m *Model, seed uint64, n int, gen func(*rand.Rand) []E, run Run[E, A]) error {
	compared := 0
	for i := range n {
		events := gen(rand.New(rand.NewPCG(seed, uint64(i))))
		if err := compare(m, events, run); err != nil {
			return shrink(m, err, run)
		}
		compared += len(events)
	}
	if compared == 0 {
		return errNothing
	}
	return nil
}

// mismatch is a sequence whose last answer differs.
type mismatch[E any] struct {
	events []E
	steps  string
	got    string
	want   string
}

func (d *mismatch[E]) Error() string {
	return fmt.Sprintf("Go and Lean differ after %d events\n%s  Go:   %s\n  Lean: %s", len(d.events), d.steps, d.got, d.want)
}

// compare returns a *mismatch at the first answer that differs.
func compare[E, A any](m *Model, events []E, run Run[E, A]) error {
	encoded := make([]string, len(events))
	for i, e := range events {
		b, err := json.Marshal(e)
		if err != nil {
			return err
		}
		encoded[i] = string(b)
	}
	want, err := m.answers([]byte("[" + strings.Join(encoded, ",") + "]"))
	if err != nil {
		return err
	}
	got, err := run(slices.Clone(events))
	if err != nil {
		return fmt.Errorf("%w\n%s", err, steps(encoded))
	}
	for i, e := range events {
		// Later sequences reuse what an event points to.
		if b, err := json.Marshal(e); err != nil || string(b) != encoded[i] {
			return fmt.Errorf("event %d was changed to %s by its run\n%s", i+1, b, steps(encoded))
		}
	}
	if len(got) != len(events) || len(want) != len(events) {
		return fmt.Errorf("%d answers from Go and %d from Lean\n%s", len(got), len(want), steps(encoded))
	}
	for i := range events {
		b, err := json.Marshal(got[i])
		if err != nil {
			return err
		}
		g, err := normal(b)
		if err != nil {
			return err
		}
		w, err := normal(want[i])
		if err != nil {
			return err
		}
		if g != w {
			return &mismatch[E]{events[:i+1], steps(encoded[:i+1]), g, w}
		}
	}
	return nil
}

func steps(encoded []string) string {
	var b strings.Builder
	for i, e := range encoded {
		fmt.Fprintf(&b, "  %d. %s\n", i+1, e)
	}
	return b.String()
}

// normal drops differences in key order and spaces.
func normal(raw []byte) (string, error) {
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var v any
	if err := d.Decode(&v); err != nil {
		return "", err
	}
	b, err := json.Marshal(v)
	return string(b), err
}

// shrink drops events from a mismatch, larger pieces first, while Go and
// Lean still differ.
func shrink[E, A any](m *Model, err error, run Run[E, A]) error {
	var d *mismatch[E]
	if !errors.As(err, &d) {
		return err
	}
	for again := true; again; {
		again = false
		for size := len(d.events) / 2; size > 0; size /= 2 {
			for i := 0; i+size <= len(d.events); {
				shorter := append(d.events[:i:i], d.events[i+size:]...)
				var next *mismatch[E]
				if errors.As(compare(m, shorter, run), &next) {
					d, again = next, true
				} else {
					i++
				}
			}
		}
	}
	return d
}

// NotCompared says why operations of the Go implementation are not compared.
// They are method expressions such as (*Stock).Left, (*Reader)(nil) for all
// methods of an interface, functions, or a value for a case of a switch.
func NotCompared(reason string, operations ...any) struct{} { return struct{}{} }

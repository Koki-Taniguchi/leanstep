package stock

import (
	"testing"

	"github.com/Koki-Taniguchi/leanstep"
)

// event is Event of spec/Stock.lean, answer is Answer.
type (
	event  map[string]amount
	amount struct {
		N int `json:"n"`
	}
	answer struct {
		OK   bool `json:"ok"`
		Left int  `json:"left"`
	}
)

func TestStockSteps(t *testing.T) {
	events := []any{event{"add": {1}}, event{"add": {2}}, event{"take": {2}}, "clear"}
	leanstep.All(t, leanstep.Start(t, "stock"), 5, events, replay)
}

// replay runs the events on a new Stock.
func replay(events []any) (out []answer, err error) {
	var s Stock
	for _, e := range events {
		ok := true
		switch e := e.(type) {
		case string:
			s.Clear()
		case event:
			if a, is := e["add"]; is {
				s.Add(a.N)
			} else {
				ok = s.Take(e["take"].N)
			}
		}
		out = append(out, answer{ok, s.left})
	}
	return out, nil
}

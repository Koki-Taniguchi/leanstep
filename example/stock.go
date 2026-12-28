// Package stock counts what is left of something.
package stock

type Stock struct{ left int }

func (s *Stock) Add(n int) { s.left += n }

// Take reports whether there was enough to take n.
func (s *Stock) Take(n int) bool {
	if n > s.left {
		return false
	}
	s.left -= n
	return true
}

func (s *Stock) Clear() { s.left = 0 }

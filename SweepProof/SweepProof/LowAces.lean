import Mathlib
import SweepProof.Sweep

/-!
# Capping the low Aces

The solver doesn't try every split of the Aces. A low Ace is only useful at the
start of A-2-3, so at most min(Aces, 2s, 3s) go low in each suit (`low_limits` in
`solve_sweep.py`).

Idea: a low Ace that isn't starting a run is in a set, and that whole set can
move to the high column.
-/

namespace CardGame

/-- The most low Aces worth trying in suit `s`. -/
def lowLimit (t : Table) (s : Suit) : ℕ :=
  min (t s 12) (min (t s 0) (t s 1))

/-- **The cap is safe**: trying only splits up to `lowLimit` loses nothing. -/
theorem low_cap (t : Table) :
    (∃ low : Suit → ℕ, (∀ s, low s ≤ t s 12) ∧ Sweeps (columns t low) 14) ↔
      ∃ low : Suit → ℕ, (∀ s, low s ≤ lowLimit t s) ∧ Sweeps (columns t low) 14 := by
  sorry

end CardGame

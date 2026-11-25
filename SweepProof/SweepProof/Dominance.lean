import Mathlib
import SweepProof.Sweep

/-!
# Dominance and forced extensions

Two optimizations in `solve_sweep.py`, stated against the plain sweep. They work
one column at a time, so they hold for any columns (Aces need no special care).
-/

namespace CardGame

/-- `p` beats `q` (one suit): no more length-1 runs, no more short runs, and at
least as many runs in total. Same as `beats` in `solve_sweep.py`. -/
def Trip.Beats (p q : Trip) : Prop :=
  p.a ≤ q.a ∧ p.a + p.b ≤ q.a + q.b ∧ q.a + q.b + q.c ≤ p.a + p.b + p.c

/-- `CanFinish cols n k st`: starting in state `st` before column `k`, columns
`k … n - 1` can be handled and the sweep finishes cleanly. -/
inductive CanFinish (cols : Columns) (n : ℕ) : ℕ → State → Prop
  | done {st : State} : Finished st → CanFinish cols n n st
  | step {k : ℕ} {st st' : State} :
      k < n → ColStep (cols k) st st' → CanFinish cols n (k + 1) st' →
        CanFinish cols n k st

/-- **Dominance is safe**: if `st'` beats `st` in every suit and `st` can finish,
so can `st'`. This is why the solver may throw beaten states away. -/
theorem canFinish_of_beats {cols : Columns} {n k : ℕ} {st st' : State}
    (hb : ∀ i, (st' i).Beats (st i)) (hf : CanFinish cols n k st) :
    CanFinish cols n k st' := by
  sorry

/-- The solver's version of a suit step: `e` is not free, it extends as many
3+ runs as the leftover cards allow. -/
def SuitStepForced (p : Trip) (m x : ℕ) (q : Trip) : Prop :=
  p.a + p.b + x ≤ m ∧ SuitStep p m x (min p.c (m - (p.a + p.b + x))) q

/-- One column with forced extensions. -/
def ColStepForced (m : Suit → ℕ) (st st' : State) : Prop :=
  ∃ x : Suit → ℕ, (∀ i, SuitStepForced (st i) (m i) (x i) (st' i)) ∧ SetsOK x

/-- Reachability with forced extensions. -/
inductive ReachForced (cols : Columns) : ℕ → State → Prop
  | start : ReachForced cols 0 State.empty
  | step {k : ℕ} {st st' : State} :
      ReachForced cols k st → ColStepForced (cols k) st st' →
        ReachForced cols (k + 1) st'

/-- **Forcing `e` loses nothing**: the forced sweep finishes exactly when the
free one does. -/
theorem forced_iff_free (cols : Columns) (n : ℕ) :
    (∃ st, ReachForced cols n st ∧ Finished st) ↔ Sweeps cols n := by
  sorry

end CardGame

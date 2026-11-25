import Mathlib
import SweepProof.Spec
import SweepProof.Sets

/-!
# The sweep, as a relation

This is the algorithm with every optimization stripped out:
* no pruning,
* `e` (how many 3+ runs keep going) is a free choice, not forced,
* any number of Aces may go low,
* states are described by what is *reachable*, not computed with sets of states.

You don't have to trust this file: the main theorem ties it to `Solvable`.
-/

namespace CardGame

/-- Open runs in one suit, counted by length. -/
structure Trip where
  /-- runs of length 1 -/
  a : ℕ
  /-- runs of length 2 -/
  b : ℕ
  /-- runs of length 3 or more -/
  c : ℕ
deriving DecidableEq, Repr

/-- One `Trip` per suit. -/
abbrev State := Suit → Trip

/-- Nothing open in any suit. -/
def State.empty : State := fun _ => ⟨0, 0, 0⟩

/-- What the sweep reads: `cols k s` is how many cards of suit `s` are in column
`k`. The sweep below works for any number of columns; the game uses 14. -/
abbrev Columns := ℕ → Suit → ℕ

/-- One suit at one column, going from `p` to `q`, with `m` copies available:
* all `p.a + p.b` short runs extend (they must),
* `e` of the `p.c` long runs extend (the rest end here),
* `x` cards go to sets,
* every remaining card starts a new run. -/
def SuitStep (p : Trip) (m x e : ℕ) (q : Trip) : Prop :=
  e ≤ p.c ∧ p.a + p.b + e + x ≤ m ∧
    q = ⟨m - (p.a + p.b + e + x), p.a, p.b + e⟩

/-- One column for all four suits. The cards sent to sets must form real sets. -/
def ColStep (m : Suit → ℕ) (st st' : State) : Prop :=
  ∃ x e : Suit → ℕ, (∀ i, SuitStep (st i) (m i) (x i) (e i) (st' i)) ∧ SetsOK x

/-- `Reach cols k st`: after handling the first `k` columns, the sweep can be in
state `st`. -/
inductive Reach (cols : Columns) : ℕ → State → Prop
  | start : Reach cols 0 State.empty
  | step {k : ℕ} {st st' : State} :
      Reach cols k st → ColStep (cols k) st st' → Reach cols (k + 1) st'

/-- No run is stuck at length 1 or 2. (This replaces the extra empty column in
`solve_sweep.py`.) -/
def Finished (st : State) : Prop :=
  ∀ i, (st i).a = 0 ∧ (st i).b = 0

/-- The sweep can get through the first `n` columns and finish with no short runs. -/
def Sweeps (cols : Columns) (n : ℕ) : Prop :=
  ∃ st, Reach cols n st ∧ Finished st

/-- The 14 columns for table `t` when `low s` Aces of suit `s` are played low.
Column 0 = low Aces, columns 1 … 12 = two … K, column 13 = the remaining Aces. -/
def columns (t : Table) (low : Suit → ℕ) : Columns
  | 0, s => low s
  | k + 1, s =>
      if h : k < 13 then (if k = 12 then t s 12 - low s else t s ⟨k, h⟩) else 0

/-- **The main theorem**: the table is solvable exactly when, for some way of
splitting the Aces between low and high, the sweep gets through all 14 columns. -/
theorem solvable_iff_sweeps (t : Table) :
    Solvable t ↔ ∃ low : Suit → ℕ, (∀ s, low s ≤ t s 12) ∧ Sweeps (columns t low) 14 := by
  sorry

end CardGame

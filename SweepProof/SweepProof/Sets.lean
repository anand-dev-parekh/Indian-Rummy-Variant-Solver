import Mathlib
import SweepProof.Spec

/-!
# The set lemma

At one rank, suppose suit `i` sends `x i` cards to sets. They can be split into
valid sets (3 or 4 cards, no repeated suit) exactly when no suit has more than
a third of the total.

* `→` (counting): a suit with `x i` cards needs `x i` different sets, and each
  set has at least 3 cards, so the total is at least `3 * x i`.
* `←` (construction): line the cards up grouped by suit and deal them
  round-robin into `g` piles. This is `deal_sets` in `solve_sweep.py`.
-/

namespace CardGame

/-- The cards `x` can be grouped into sets: a list of suit groups, each of size
3 or 4, where suit `i` appears in exactly `x i` of them. -/
def SplitsIntoSets (x : Suit → ℕ) : Prop :=
  ∃ sets : List (Finset Suit),
    (∀ g ∈ sets, g.card = 3 ∨ g.card = 4) ∧
    ∀ i, sets.countP (fun g => decide (i ∈ g)) = x i

/-- The rule the solver uses (`sets_ok` in `solve_sweep.py`). When the total is 0,
every `x i` is 0, so this holds automatically. -/
def SetsOK (x : Suit → ℕ) : Prop :=
  ∀ i, 3 * x i ≤ ∑ j, x j

/-- Sanity check: one card of three different suits is one set. -/
example : SplitsIntoSets ![1, 1, 1, 0] :=
  ⟨[{0, 1, 2}], by decide, by decide⟩

/-- The set lemma. -/
theorem splitsIntoSets_iff (x : Suit → ℕ) : SplitsIntoSets x ↔ SetsOK x := by
  sorry

end CardGame

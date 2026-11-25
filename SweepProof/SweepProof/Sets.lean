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
  constructor
  · rintro ⟨L, h1, h2⟩
    have key : ∀ L : List (Finset Suit), (∀ g ∈ L, g.card = 3 ∨ g.card = 4) →
        ∀ i, 3 * L.countP (fun g => decide (i ∈ g)) ≤
          ∑ j, L.countP (fun g => decide (j ∈ g)) := by
      intro L
      induction L with
      | nil => intro _ i; simp
      | cons g L ih =>
        intro hg i
        have h := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) i
        have hc := hg g (by simp)
        have hs : ∑ j, (if j ∈ g then 1 else 0) = g.card := by simp
        simp only [List.countP_cons, Finset.sum_add_distrib, decide_eq_true_eq]
        rw [hs]; split_ifs <;> omega
    intro i; have := key L h1 i; simpa [h2] using this
  · intro h
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ x ⟨0, by simp⟩
    have hle : ∀ j, x j ≤ x i0 := fun j => hmax j (by simp)
    have h3 := h i0
    rw [Fin.sum_univ_four] at h3
    generalize x i0 = M at hle h3
    have l0 := hle 0; have l1 := hle 1; have l2 := hle 2; have l3 := hle 3
    refine ⟨List.replicate (M - x 0) {1, 2, 3} ++ List.replicate (M - x 1) {0, 2, 3} ++
      List.replicate (M - x 2) {0, 1, 3} ++ List.replicate (M - x 3) {0, 1, 2} ++
      List.replicate (M - ((M - x 0) + (M - x 1) + (M - x 2) + (M - x 3))) {0, 1, 2, 3}, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_replicate] at hg
      rcases hg with (((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩ <;> decide
    · intro i
      simp only [List.countP_append, List.countP_replicate]
      fin_cases i <;> simp <;> omega

end CardGame

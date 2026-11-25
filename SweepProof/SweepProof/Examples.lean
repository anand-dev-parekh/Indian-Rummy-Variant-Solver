import SweepProof.Spec

/-!
# Sanity checks for the spec

If the spec gave a wrong answer on any of these easy tables, the definitions
would be wrong, so these come before any real proof.

Card notation: `(suit, rank index)`, with hearts = 0 and rank index = rank - 2.
So 4♥ is `(0, 2)`, 7♠ is `(2, 5)` and A♥ is `(0, 12)`.

Run notation: `.run suit start len`, where `start` is a *position*, which is
rank index + 1. So a run from 4 starts at 3, and a run from a low Ace starts at 0.
-/

namespace CardGame

/-- 4♥ 5♥ 6♥ is a valid run. -/
example : Solvable (tab [(0, 2), (0, 3), (0, 4)]) :=
  ⟨[.run 0 3 3 (by norm_num) (by norm_num) (by norm_num)], by decide⟩

/-- 7♥ 7♦ 7♠ is a valid set. -/
example : Solvable (tab [(0, 5), (1, 5), (2, 5)]) :=
  ⟨[.set 5 {0, 1, 2} (by decide)], by decide⟩

/-- Two decks: 4♥ 5♥ 6♥ 6♥ 7♥ 8♥ splits into 4-5-6♥ and 6-7-8♥. -/
example : Solvable (tab [(0, 2), (0, 3), (0, 4), (0, 4), (0, 5), (0, 6)]) :=
  ⟨[.run 0 3 3 (by norm_num) (by norm_num) (by norm_num),
    .run 0 5 3 (by norm_num) (by norm_num) (by norm_num)], by decide⟩

/-- Low Ace: A♥ 2♥ 3♥ is a valid run. -/
example : Solvable (tab [(0, 12), (0, 0), (0, 1)]) :=
  ⟨[.run 0 0 3 (by norm_num) (by norm_num) (by norm_num)], by decide⟩

/-- High Ace: Q♥ K♥ A♥ is a valid run. -/
example : Solvable (tab [(0, 10), (0, 11), (0, 12)]) :=
  ⟨[.run 0 11 3 (by norm_num) (by norm_num) (by norm_num)], by decide⟩

/-- Two decks: A♥ 2♥ 3♥ and Q♥ K♥ A♥ use one Ace low and one high. -/
example : Solvable (tab [(0, 12), (0, 0), (0, 1), (0, 10), (0, 11), (0, 12)]) :=
  ⟨[.run 0 0 3 (by norm_num) (by norm_num) (by norm_num),
    .run 0 11 3 (by norm_num) (by norm_num) (by norm_num)], by decide⟩

/-- 4♥ 5♥ alone is NOT solvable: every meld needs at least 3 cards.

Exercise. Idea: every meld uses at least 3 cards in total, but this table has
only 2, so the only possible list is the empty one, which uses no cards. -/
example : ¬ Solvable (tab [(0, 2), (0, 3)]) := by
  sorry

/-- 7♥ 7♥ 7♠ is NOT solvable: a set can't repeat a suit, and there is no run.

Exercise, harder: same counting idea, plus the fact that a set uses each
suit at most once. -/
example : ¬ Solvable (tab [(0, 5), (0, 5), (2, 5)]) := by
  sorry

/-- K♥ A♥ 2♥ is NOT solvable: runs don't wrap around.

Exercise, harder. -/
example : ¬ Solvable (tab [(0, 11), (0, 12), (0, 0)]) := by
  sorry

end CardGame

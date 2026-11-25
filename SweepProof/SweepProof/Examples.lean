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

/-- On a solvable table, some meld fits inside the cards on the table. -/
theorem Solvable.exists_meld {t : Table} (h : Solvable t) {s : Suit} {r : Rank}
    (hpos : 0 < t s r) : ∃ m : Meld, ∀ s' r', m.uses s' r' ≤ t s' r' := by
  obtain ⟨ms, hms⟩ := h
  cases ms with
  | nil => have := hms s r; simp at this; omega
  | cons m ms =>
    refine ⟨m, fun s' r' => ?_⟩
    have := hms s' r'
    simp only [List.map_cons, List.sum_cons] at this
    omega

/-- The rank at position `p`. -/
def posRank (p : ℕ) : Rank := ⟨(p + 12) % 13, Nat.mod_lt _ (by norm_num)⟩

/-- A table with a card on it is not solvable if no rank has 3 suits and no suit has
3 consecutive positions. -/
theorem not_solvable {t : Table} (s : Suit) (r : Rank) (hpos : 0 < t s r)
    (hset : ∀ r, (Finset.univ.filter fun s => 0 < t s r).card < 3)
    (hrun : ∀ s, ∀ p : Fin 12, ¬ (0 < t s (posRank p) ∧ 0 < t s (posRank (p + 1)) ∧
      0 < t s (posRank (p + 2)))) : ¬ Solvable t := by
  intro h
  obtain ⟨m, hm⟩ := h.exists_meld hpos
  cases m with
  | set r0 ss hc =>
    have hsub : ss ⊆ Finset.univ.filter fun s => 0 < t s r0 := by
      intro s' hs'
      have := hm s' r0
      simp only [Meld.uses, hs', and_self, ite_true] at this
      simp; omega
    have := Finset.card_le_card hsub
    have := hset r0
    omega
  | run s0 st len h3 h13 hfit =>
    have hp : ∀ p, st ≤ p → p < st + 3 → 0 < t s0 (posRank p) := by
      intro p h1 h2
      have hu := (Meld.uses_run_iff s0 s0 st len h3 h13 hfit (posRank p)).2
        ⟨rfl, p, h1, by omega, by unfold Rank.AtPos posRank; simp only; omega⟩
      have := hm s0 (posRank p)
      omega
    exact hrun s0 ⟨st, by omega⟩ ⟨hp _ (by simp) (by simp), hp _ (by simp) (by simp),
      hp _ (by simp) (by simp)⟩

/-- 4♥ 5♥ alone is NOT solvable: every meld needs at least 3 cards.

Exercise. Idea: every meld uses at least 3 cards in total, but this table has
only 2, so the only possible list is the empty one, which uses no cards. -/
example : ¬ Solvable (tab [(0, 2), (0, 3)]) :=
  not_solvable 0 2 (by decide) (by decide) (by decide)

/-- 7♥ 7♥ 7♠ is NOT solvable: a set can't repeat a suit, and there is no run.

Exercise, harder: same counting idea, plus the fact that a set uses each
suit at most once. -/
example : ¬ Solvable (tab [(0, 5), (0, 5), (2, 5)]) :=
  not_solvable 0 5 (by decide) (by decide) (by decide)

/-- K♥ A♥ 2♥ is NOT solvable: runs don't wrap around.

Exercise, harder. -/
example : ¬ Solvable (tab [(0, 11), (0, 12), (0, 0)]) :=
  not_solvable 0 11 (by decide) (by decide) (by decide)

end CardGame

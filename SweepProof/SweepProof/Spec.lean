import Mathlib

/-!
# The specification: what "solvable" means

This is the only file you have to trust. Everything else is checked against it.
Read it like the rulebook:

* A **set** is 3 or 4 cards of one rank, all different suits.
* A **run** is 3 or more consecutive ranks in one suit. Aces can be low (A-2-3)
  or high (Q-K-A), but runs never wrap around (no K-A-2).
* A table is **solvable** if some list of valid melds uses every card on the
  table exactly once.

A table is just a count of each card, so any number of decks is allowed.
-/

namespace CardGame

/-- Hearts, diamonds, spades, clubs = 0, 1, 2, 3. -/
abbrev Suit := Fin 4

/-- Rank index: 0 = two, 1 = three, …, 8 = ten, 9 = J, 10 = Q, 11 = K, 12 = A. -/
abbrev Rank := Fin 13

/-- How many copies of each card are on the table. -/
abbrev Table := Suit → Rank → ℕ

/-- Runs live on 14 **positions**: 0 = low Ace, 1 = two, 2 = three, …, 12 = K,
13 = high Ace. `r.AtPos p` says position `p` holds rank `r`: every rank `r` sits
at position `r + 1`, and the Ace also sits at position 0. -/
def Rank.AtPos (r : Rank) (p : ℕ) : Prop :=
  p = r.val + 1 ∨ (r.val = 12 ∧ p = 0)

/-- A meld, together with the proof that it is valid. -/
inductive Meld where
  /-- A set: one rank `r`, a group of 3 or 4 different suits. -/
  | set (r : Rank) (suits : Finset Suit) (h : suits.card = 3 ∨ suits.card = 4)
  /-- A run in suit `s`: positions `start, …, start + len - 1`, with `len ≥ 3`.
  `h13` stops one run from using both Aces (A-2-…-K-A). Nothing is lost, because
  that can be cut into two runs. -/
  | run (s : Suit) (start len : ℕ) (h3 : 3 ≤ len) (h13 : len ≤ 13)
      (hfit : start + len ≤ 14)

namespace Meld

/-- How many copies of card `(s, r)` this meld uses: always 0 or 1.
For a run: `r` is at position `r + 1`, or it is the Ace and the run starts at
position 0. (`uses_run_iff` checks this against `AtPos`.) -/
def uses : Meld → Suit → Rank → ℕ
  | set r ss _, s, r' => if r' = r ∧ s ∈ ss then 1 else 0
  | run s0 st len _ _ _, s, r' =>
      if s = s0 ∧ ((st ≤ r'.val + 1 ∧ r'.val + 1 < st + len) ∨ (r'.val = 12 ∧ st = 0))
      then 1 else 0

/-- A run uses card `(s, r)` exactly when it has the right suit and covers a
position holding `r`. -/
theorem uses_run_iff (s0 s : Suit) (st len : ℕ) (h3 : 3 ≤ len) (h13 : len ≤ 13)
    (hfit : st + len ≤ 14) (r : Rank) :
    (run s0 st len h3 h13 hfit).uses s r = 1 ↔
      s = s0 ∧ ∃ p, st ≤ p ∧ p < st + len ∧ r.AtPos p := by
  simp only [uses, Rank.AtPos, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨r.val + 1, h1, h2, Or.inl rfl⟩
    · exact ⟨0, by omega, by omega, Or.inr ⟨h1, rfl⟩⟩
  · rintro ⟨p, h1, h2, rfl | ⟨h3, rfl⟩⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h3, by omega⟩

end Meld

/-- The spec: some list of valid melds uses every card on the table exactly once. -/
def Solvable (t : Table) : Prop :=
  ∃ ms : List Meld, ∀ s r, (ms.map (fun m => m.uses s r)).sum = t s r

/-- Helper for examples: build a table from a list of cards `(suit, rank index)`.
Repeating a card means several copies of it. -/
def tab (cards : List (Suit × Rank)) : Table :=
  fun s r => cards.count (s, r)

end CardGame

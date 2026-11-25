import Mathlib

/-!
# Warm-up: runs never need to be longer than 5

Every whole number from 3 up is a sum of 3s, 4s and 5s. So any run of 6 or more
cards can be cut into runs of length 3, 4 and 5.

This one is yours to prove by hand: it is a good first real proof.

Hint: you can't do plain induction from n to n + 1. Instead, check n = 3, 4, 5
directly, and for n ≥ 6 use the answer for n - 3 and add one more 3.
Look up `Nat.strong_induction_on` (strong induction), or try `omega` on the
small cases.
-/

theorem runs_three_four_five (n : ℕ) (h : 3 ≤ n) :
    ∃ a b c : ℕ, n = 3 * a + 4 * b + 5 * c := by
  sorry

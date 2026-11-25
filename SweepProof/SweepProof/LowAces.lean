import Mathlib
import SweepProof.Dominance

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

theorem CanFinish.le {cols : Columns} {n k : ℕ} {st : State}
    (h : CanFinish cols n k st) : k ≤ n := by
  cases h <;> omega

theorem CanFinish.of_reach {cols : Columns} {n k : ℕ} {st : State}
    (hr : Reach cols k st) (h : CanFinish cols n k st) :
    CanFinish cols n 0 State.empty := by
  induction hr with
  | start => exact h
  | step _ hc ih => exact ih (.step (by have := h.le; omega) hc h)

theorem CanFinish.sweeps {cols : Columns} {n k : ℕ} {st : State}
    (h : CanFinish cols n k st) (hr : Reach cols k st) : Sweeps cols n := by
  induction h with
  | done hf => exact ⟨_, hr, hf⟩
  | step _ hc _ ih => exact ih (.step hr hc)

theorem sweeps_iff_canFinish {cols : Columns} {n : ℕ} :
    Sweeps cols n ↔ CanFinish cols n 0 State.empty :=
  ⟨fun ⟨_, hr, hf⟩ => .of_reach hr (.done hf), fun h => h.sweeps .start⟩

theorem SetsOK.add {x y : Suit → ℕ} (hx : SetsOK x) (hy : SetsOK y) :
    SetsOK fun i => x i + y i := by
  intro i
  have := hx i; have := hy i
  rw [Finset.sum_add_distrib]; dsimp only; omega

/-- Moving the Aces `y` (which form sets) from the low column to the high one. -/
theorem CanFinish.move {t : Table} {low y : Suit → ℕ} (hy : SetsOK y)
    (hle : ∀ s, low s ≤ t s 12) (hyl : ∀ s, y s ≤ low s) {k : ℕ} {st : State}
    (h : CanFinish (columns t low) 14 k st) (hk : 1 ≤ k) :
    CanFinish (columns t fun s => low s - y s) 14 k st := by
  induction h with
  | done hf => exact .done hf
  | @step k st st' hk' hc _ ih =>
    refine .step hk' ?_ (ih (by omega))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases hj : j = 12
    · subst hj
      obtain ⟨x, e, hs, hx⟩ := hc
      refine ⟨fun i => x i + y i, e, fun i => ?_, hx.add hy⟩
      obtain ⟨h1, h2, h3⟩ := hs i
      have := hle i; have := hyl i
      simp [columns] at h2 h3 ⊢
      refine ⟨h1, by omega, ?_⟩
      rw [h3, Trip.mk.injEq]
      exact ⟨by omega, rfl, rfl⟩
    · have : columns t (fun s => low s - y s) (j + 1) = columns t low (j + 1) := by
        funext s; simp [columns, hj]
      rw [this]; exact hc

/-- **The cap is safe**: trying only splits up to `lowLimit` loses nothing. -/
theorem low_cap (t : Table) :
    (∃ low : Suit → ℕ, (∀ s, low s ≤ t s 12) ∧ Sweeps (columns t low) 14) ↔
      ∃ low : Suit → ℕ, (∀ s, low s ≤ lowLimit t s) ∧ Sweeps (columns t low) 14 := by
  constructor
  · rintro ⟨low, hle, hsw⟩
    rw [sweeps_iff_canFinish] at hsw
    cases hsw with
    | @step _ _ st1 _ hc0 hf1 =>
    obtain ⟨y, e, hs, hy⟩ := hc0
    have hyl : ∀ s, y s ≤ low s := fun s => by
      have := (hs s).2.1; simp [State.empty, columns] at this; omega
    have hst1 : ∀ s, st1 s = ⟨low s - y s, 0, 0⟩ := fun s => by
      obtain ⟨h1, h2, h3⟩ := hs s
      simp [State.empty] at h1
      rw [h3, Trip.mk.injEq]; simp [State.empty, columns, h1]
    have hf := hf1.move hy hle hyl (by omega)
    refine ⟨fun s => low s - y s, fun s => ?_, sweeps_iff_canFinish.2 ?_⟩
    · cases hf1 with
      | @step _ _ st2 _ hc1 hf2 =>
      obtain ⟨x1, e1, hs1, -⟩ := hc1
      cases hf2 with
      | @step _ _ st3 _ hc2 _ =>
      obtain ⟨x2, e2, hs2, -⟩ := hc2
      obtain ⟨-, h1, h1'⟩ := hs1 s
      obtain ⟨-, h2, -⟩ := hs2 s
      rw [h1'] at h2
      rw [hst1] at h1 h2
      simp [columns] at h1 h2
      have := hle s
      unfold lowLimit
      simp only [le_min_iff]
      exact ⟨by omega, by omega, by omega⟩
    · refine .step (by omega) ⟨fun _ => 0, fun _ => 0, fun i => ?_, fun i => by simp⟩ hf
      rw [hst1]
      simp [SuitStep, State.empty, columns]
  · rintro ⟨low, hle, hsw⟩
    exact ⟨low, fun s => (hle s).trans (min_le_left _ _), hsw⟩

end CardGame

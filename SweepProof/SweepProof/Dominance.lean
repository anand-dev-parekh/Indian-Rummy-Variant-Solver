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

/-- `p` beats `q` in every suit. -/
def State.Beats (p q : State) : Prop :=
  ∀ i, (p i).Beats (q i)

/-- "Beats" is reflexive (one suit). -/
theorem Trip.Beats.refl (p : Trip) : p.Beats p := by
  unfold Trip.Beats; omega

/-- "Beats" is transitive (one suit). -/
theorem Trip.Beats.trans {p q r : Trip} (h1 : p.Beats q) (h2 : q.Beats r) :
    p.Beats r := by
  unfold Trip.Beats at *; omega

/-- The solver's version of a suit step: `e` is not free, it extends as many
3+ runs as the leftover cards allow. -/
def SuitStepForced (p : Trip) (m x : ℕ) (q : Trip) : Prop :=
  p.a + p.b + x ≤ m ∧ SuitStep p m x (min p.c (m - (p.a + p.b + x))) q

/-- One column with forced extensions. -/
def ColStepForced (m : Suit → ℕ) (st st' : State) : Prop :=
  ∃ x : Suit → ℕ, (∀ i, SuitStepForced (st i) (m i) (x i) (st' i)) ∧ SetsOK x

/-- **The key step** (one suit): if `p` beats `q` and `q` can step to `q'`, then `p`
has a *forced* step, sending the same `x` cards to sets, to some `p'` that beats
`q'`. This also does most of the work for `canFinish_of_beats` and
`forced_iff_free`. -/
theorem suitStepForced_of_beats {p q q' : Trip} {m x e : ℕ}
    (hb : p.Beats q) (hs : SuitStep q m x e q') :
    ∃ p', SuitStepForced p m x p' ∧ p'.Beats q' := by
  obtain ⟨h1, h2, rfl⟩ := hs
  unfold Trip.Beats at hb
  refine ⟨_, ⟨by omega, by omega, by omega, rfl⟩, ?_⟩
  unfold Trip.Beats
  dsimp only
  omega

/-- The key step for all four suits. -/
theorem colStepForced_of_beats {m : Suit → ℕ} {p q q' : State} (hb : p.Beats q) (hs : ColStep m q q') :
    ∃ p', ColStepForced m p p' ∧ p'.Beats q' := by
  obtain ⟨x, e, hstep, hx⟩ := hs
  choose p' h1 h2 using fun i => suitStepForced_of_beats (hb i) (hstep i)
  exact ⟨p', ⟨x, h1, hx⟩, h2⟩

/-- A forced step is a step. -/
theorem ColStepForced.toFree {m : Suit → ℕ} {p q : State} (h : ColStepForced m p q) : ColStep m p q := by
  obtain ⟨x, hs, hx⟩ := h
  exact ⟨x, _, fun i => (hs i).2, hx⟩

/-- A state that beats a finished state is finished. -/
theorem Finished.of_beats {p q : State} (hb : p.Beats q) (hq : Finished q) :
    Finished p := by
  intro i
  have h1 := hb i; have h2 := hq i
  unfold Trip.Beats at h1; omega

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
  induction hf generalizing st' with
  | done h => exact .done (Finished.of_beats hb h)
  | step hk hc _ ih =>
    obtain ⟨p', h1, h2⟩ := colStepForced_of_beats hb hc
    exact .step hk (ColStepForced.toFree h1) (ih h2)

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
  constructor
  · rintro ⟨st, hr, hf⟩
    refine ⟨st, ?_, hf⟩
    clear hf
    induction hr with
    | start => exact .start
    | step _ hc ih => exact .step ih (ColStepForced.toFree hc)
  · rintro ⟨st, hr, hf⟩
    have : ∃ st', ReachForced cols n st' ∧ st'.Beats st := by
      clear hf
      induction hr with
      | start => exact ⟨_, .start, fun i => Trip.Beats.refl _⟩
      | step _ hc ih =>
        obtain ⟨p, hp, hb⟩ := ih
        obtain ⟨p', h1, h2⟩ := colStepForced_of_beats hb hc
        exact ⟨p', .step hp h1, h2⟩
    obtain ⟨st', hr', hb⟩ := this
    exact ⟨st', hr', Finished.of_beats hb hf⟩

end CardGame

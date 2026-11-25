import Mathlib
import SweepProof.LowAces
import SweepProof.Dominance

/-!
# The solver, with every shortcut at once

A runnable version of `solve_sweep.py` (the yes/no answer only, not the piles),
and the theorem that it is correct:

    solve t = true  ↔  Solvable t

The other files say each shortcut is safe on its own. This one says they are safe
together. The plan, after every column `k`:

* every state the solver keeps is one the plain sweep can reach (`layer_sound`),
* every state the plain sweep can reach is beaten by one the solver kept
  (`layer_complete`).
-/

namespace CardGame

/-! ## The program -/

instance (x : Suit → ℕ) : Decidable (SetsOK x) := by
  unfold SetsOK; infer_instance

instance (p q : Trip) : Decidable (p.Beats q) := by
  unfold Trip.Beats; infer_instance

instance (st : State) : Decidable (Finished st) := by
  unfold Finished; infer_instance

instance (p q : State) : Decidable (p.Beats q) := by
  unfold State.Beats; infer_instance

/-- Every choice for one suit at one column: `(x, next)`, where `x` cards go to
sets. Empty if a short run can't be extended. Same as `suit_step`, for all `x`. -/
def suitOptions (p : Trip) (m : ℕ) : List (ℕ × Trip) :=
  if p.a + p.b ≤ m then
    (List.range (m - (p.a + p.b) + 1)).map fun x =>
      let r := m - (p.a + p.b + x)
      let e := min p.c r
      (x, ⟨r - e, p.a, p.b + e⟩)
  else []

/-- Every state reachable from `st` in one column. -/
def colOptions (m : Suit → ℕ) (st : State) : List State :=
  (suitOptions (st 0) (m 0)).flatMap fun o0 =>
  (suitOptions (st 1) (m 1)).flatMap fun o1 =>
  (suitOptions (st 2) (m 2)).flatMap fun o2 =>
  (suitOptions (st 3) (m 3)).flatMap fun o3 =>
    if SetsOK ![o0.1, o1.1, o2.1, o3.1] then [![o0.2, o1.2, o2.2, o3.2]] else []

/-- The order `frontier` looks at states in: fewest short runs first (length-1
runs count double), then most runs in total. -/
def sortsBefore (p q : State) : Bool :=
  let short (st : State) := ∑ i, (2 * (st i).a + (st i).b)
  let total (st : State) := ∑ i, ((st i).a + (st i).b + (st i).c)
  decide (short p < short q ∨ (short p = short q ∧ total q ≤ total p))

/-- One step of the pruning loop: keep `st` unless a kept state beats it. -/
def keep (kept : List State) (st : State) : List State :=
  if ∃ k ∈ kept, k.Beats st then kept else kept ++ [st]

/-- The pruning loop. Same as `frontier` in `solve_sweep.py`. -/
def frontier (states : List State) : List State :=
  (states.mergeSort sortsBefore).foldl keep []

/-- The states the solver keeps after the first `k` columns. -/
def layer (cols : Columns) : ℕ → List State
  | 0 => [State.empty]
  | k + 1 => frontier ((layer cols k).flatMap (colOptions (cols k)))

/-- The optimized sweep for one split of the Aces. -/
def solveCols (cols : Columns) (n : ℕ) : Bool :=
  decide (∃ st ∈ layer cols n, Finished st)

/-- Every split of the Aces worth trying. -/
def lowSplits (t : Table) : List (Suit → ℕ) :=
  (List.range (lowLimit t 0 + 1)).flatMap fun l0 =>
  (List.range (lowLimit t 1 + 1)).flatMap fun l1 =>
  (List.range (lowLimit t 2 + 1)).flatMap fun l2 =>
  (List.range (lowLimit t 3 + 1)).map fun l3 => ![l0, l1, l2, l3]

/-- The solver. (Python's shortcut for fewer than 3 cards is left out: it only
saves time.) -/
def solve (t : Table) : Bool :=
  (lowSplits t).any fun low => solveCols (columns t low) 14

/-! ## Quick runs

`#guard` runs the program and fails the build if the answer is wrong. -/

set_option linter.hashCommand false

-- 4♥ 5♥ 6♥
#guard solve (tab [(0, 2), (0, 3), (0, 4)])
-- A♥ 2♥ 3♥
#guard solve (tab [(0, 12), (0, 0), (0, 1)])
-- Q♥ K♥ A♥
#guard solve (tab [(0, 10), (0, 11), (0, 12)])
-- K♥ A♥ 2♥ wraps around
#guard !solve (tab [(0, 11), (0, 12), (0, 0)])
-- 7♥ 7♥ 7♠ repeats a suit
#guard !solve (tab [(0, 5), (0, 5), (2, 5)])

/-! ## The facts about the program

The facts about "beats" (`Trip.Beats.trans`, `suitStepForced_of_beats`,
`Finished.of_beats`) are in `Dominance`. -/

theorem mem_suitOptions {p q : Trip} {m x : ℕ} :
    (x, q) ∈ suitOptions p m ↔ SuitStepForced p m x q := by
  unfold suitOptions SuitStepForced SuitStep
  obtain ⟨a, b, c⟩ := q
  split_ifs with h
  · simp only [List.mem_map, List.mem_range, Prod.mk.injEq, Trip.mk.injEq]
    constructor
    · rintro ⟨y, hy, rfl, h1, h2, h3⟩
      omega
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨x, by omega, rfl, by omega, by omega, by omega⟩
  · simp only [List.not_mem_nil, false_iff]
    omega

/-- The program's options for one column are exactly the forced steps. -/
theorem mem_colOptions {m : Suit → ℕ} {st st' : State} :
    st' ∈ colOptions m st ↔ ColStepForced m st st' := by
  unfold colOptions ColStepForced
  simp only [List.mem_flatMap, Prod.exists, mem_suitOptions]
  constructor
  · rintro ⟨x0, q0, h0, x1, q1, h1, x2, q2, h2, x3, q3, h3, h⟩
    split_ifs at h with hx
    · rw [List.mem_singleton] at h
      subst h
      refine ⟨![x0, x1, x2, x3], fun i => ?_, hx⟩
      fin_cases i <;> assumption
    · simp at h
  · rintro ⟨x, hs, hx⟩
    refine ⟨x 0, st' 0, hs 0, x 1, st' 1, hs 1, x 2, st' 2, hs 2, x 3, st' 3, hs 3, ?_⟩
    have e1 : ![x 0, x 1, x 2, x 3] = x := by ext i; fin_cases i <;> rfl
    have e2 : ![st' 0, st' 1, st' 2, st' 3] = st' := by funext i; fin_cases i <;> rfl
    rw [e1, ite_eq_left hx, e2]
    simp

theorem foldl_keep_subset (l kept : List State) {st : State}
    (h : st ∈ l.foldl keep kept) : st ∈ kept ∨ st ∈ l := by
  induction l generalizing kept with
  | nil => exact Or.inl h
  | cons s l ih =>
    rcases ih _ h with h | h
    · unfold keep at h
      split_ifs at h
      · exact Or.inl h
      · simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inl h
        · exact Or.inr (by simp)
    · exact Or.inr (by simp [h])

theorem mem_keep {kept : List State} {k : State} (s : State) (h : k ∈ kept) :
    k ∈ keep kept s := by
  unfold keep; split_ifs <;> simp [h]

theorem foldl_keep_mono (l kept : List State) {k : State} (h : k ∈ kept) :
    k ∈ l.foldl keep kept := by
  induction l generalizing kept with
  | nil => exact h
  | cons s l ih => exact ih _ (mem_keep s h)

theorem foldl_keep_covers (l kept : List State) {st : State} (h : st ∈ l) :
    ∃ k ∈ l.foldl keep kept, k.Beats st := by
  induction l generalizing kept with
  | nil => simp at h
  | cons s l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · have : ∃ k ∈ keep kept st, k.Beats st := by
        unfold keep
        split_ifs with hk
        · exact hk
        · exact ⟨st, by simp, fun i => Trip.Beats.refl _⟩
      obtain ⟨k, hk, hb⟩ := this
      exact ⟨k, foldl_keep_mono l _ hk, hb⟩
    · exact ih _ h

/-- Pruning never invents states. -/
theorem frontier_subset {states : List State} {st : State}
    (h : st ∈ frontier states) : st ∈ states := by
  rcases foldl_keep_subset _ _ h with h | h
  · simp at h
  · exact List.mem_mergeSort.1 h

/-- Pruning only drops a state if it keeps one that beats it. -/
theorem frontier_covers {states : List State} {st : State} (h : st ∈ states) :
    ∃ k ∈ frontier states, k.Beats st :=
  foldl_keep_covers _ _ (List.mem_mergeSort.2 h)

/-- **Sound**: every state the solver keeps is reachable by the plain sweep. -/
theorem layer_sound {cols : Columns} {k : ℕ} {st : State}
    (h : st ∈ layer cols k) : Reach cols k st := by
  induction k generalizing st with
  | zero => rw [layer, List.mem_singleton] at h; subst h; exact .start
  | succ k ih =>
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 (frontier_subset h)
    exact .step (ih hp) (ColStepForced.toFree (mem_colOptions.1 hc))

/-- **Complete**: every state the plain sweep can reach is beaten by one the
solver kept. -/
theorem layer_complete {cols : Columns} {k : ℕ} {st : State}
    (h : Reach cols k st) : ∃ st' ∈ layer cols k, st'.Beats st := by
  induction h with
  | start => exact ⟨_, by simp [layer], fun i => Trip.Beats.refl _⟩
  | step _ hc ih =>
    obtain ⟨p, hp, hb⟩ := ih
    obtain ⟨p', h1, h2⟩ := colStepForced_of_beats hb hc
    obtain ⟨k, hk, hkb⟩ := frontier_covers
      (List.mem_flatMap.2 ⟨p, hp, mem_colOptions.2 h1⟩)
    exact ⟨k, hk, fun i => Trip.Beats.trans (hkb i) (h2 i)⟩

/-- `lowSplits` lists exactly the splits within the cap. -/
theorem mem_lowSplits {t : Table} {low : Suit → ℕ} :
    low ∈ lowSplits t ↔ ∀ s, low s ≤ lowLimit t s := by
  unfold lowSplits
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨l0, h0, l1, h1, l2, h2, l3, h3, rfl⟩ s
    fin_cases s <;> assumption
  · intro h
    exact ⟨low 0, h 0, low 1, h 1, low 2, h 2, low 3, h 3, by
      funext i; fin_cases i <;> rfl⟩

/-! ## The combined theorems -/

/-- **Forcing and pruning together lose nothing**: the optimized sweep agrees with
the plain one, for any columns. -/
theorem solveCols_correct (cols : Columns) (n : ℕ) :
    solveCols cols n = true ↔ Sweeps cols n := by
  simp only [solveCols, decide_eq_true_eq]
  constructor
  · rintro ⟨st, hmem, hfin⟩
    exact ⟨st, layer_sound hmem, hfin⟩
  · rintro ⟨st, hreach, hfin⟩
    obtain ⟨st', hmem, hb⟩ := layer_complete hreach
    exact ⟨st', hmem, hfin.of_beats hb⟩

/-- **The solver is correct**: it says yes exactly when the table is solvable. -/
theorem solve_correct (t : Table) : solve t = true ↔ Solvable t := by
  rw [solvable_iff_sweeps, low_cap]
  simp only [solve, List.any_eq_true, mem_lowSplits, solveCols_correct]

end CardGame

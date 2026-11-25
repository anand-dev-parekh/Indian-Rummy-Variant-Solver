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

/-- `p` beats `q` in every suit. -/
def State.Beats (p q : State) : Prop :=
  ∀ i, (p i).Beats (q i)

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

/-! ## The facts to prove -/

/-- "Beats" is transitive (one suit). -/
theorem Trip.Beats.trans {p q r : Trip} (h1 : p.Beats q) (h2 : q.Beats r) :
    p.Beats r := by
  sorry

/-- **The key step** (one suit): if `p` beats `q` and `q` can step to `q'`, then `p`
has a *forced* step, sending the same `x` cards to sets, to some `p'` that beats
`q'`. This also does most of the work for `canFinish_of_beats` and
`forced_iff_free`. -/
theorem suitStepForced_of_beats {p q q' : Trip} {m x e : ℕ}
    (hb : p.Beats q) (hs : SuitStep q m x e q') :
    ∃ p', SuitStepForced p m x p' ∧ p'.Beats q' := by
  sorry

/-- The program's options for one column are exactly the forced steps. -/
theorem mem_colOptions {m : Suit → ℕ} {st st' : State} :
    st' ∈ colOptions m st ↔ ColStepForced m st st' := by
  sorry

/-- Pruning never invents states. -/
theorem frontier_subset {states : List State} {st : State}
    (h : st ∈ frontier states) : st ∈ states := by
  sorry

/-- Pruning only drops a state if it keeps one that beats it. -/
theorem frontier_covers {states : List State} {st : State} (h : st ∈ states) :
    ∃ k ∈ frontier states, k.Beats st := by
  sorry

/-- **Sound**: every state the solver keeps is reachable by the plain sweep. -/
theorem layer_sound {cols : Columns} {k : ℕ} {st : State}
    (h : st ∈ layer cols k) : Reach cols k st := by
  sorry

/-- **Complete**: every state the plain sweep can reach is beaten by one the
solver kept. -/
theorem layer_complete {cols : Columns} {k : ℕ} {st : State}
    (h : Reach cols k st) : ∃ st' ∈ layer cols k, st'.Beats st := by
  sorry

/-- A state that beats a finished state is finished. -/
theorem Finished.of_beats {p q : State} (hb : p.Beats q) (hq : Finished q) :
    Finished p := by
  sorry

/-- `lowSplits` lists exactly the splits within the cap. -/
theorem mem_lowSplits {t : Table} {low : Suit → ℕ} :
    low ∈ lowSplits t ↔ ∀ s, low s ≤ lowLimit t s := by
  sorry

/-! ## The combined theorems

These are already proved *from* the facts above, so they count as proved only once
every `sorry` they rely on is gone. -/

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

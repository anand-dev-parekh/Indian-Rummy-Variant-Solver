import Mathlib
import SweepProof.Spec
import SweepProof.Sets

/-!
# The sweep, as a relation

This is the algorithm with every optimization stripped out:
* no pruning,
* `e` (how many 3+ runs keep going) is a free choice, not forced,
* any number of Aces may go low,
* states are described by what is *reachable*, not computed with sets of states.

You don't have to trust this file: the main theorem ties it to `Solvable`.
-/

namespace CardGame

/-- Open runs in one suit, counted by length. -/
structure Trip where
  /-- runs of length 1 -/
  a : ℕ
  /-- runs of length 2 -/
  b : ℕ
  /-- runs of length 3 or more -/
  c : ℕ
deriving DecidableEq, Repr

/-- One `Trip` per suit. -/
abbrev State := Suit → Trip

/-- Nothing open in any suit. -/
def State.empty : State := fun _ => ⟨0, 0, 0⟩

/-- What the sweep reads: `cols k s` is how many cards of suit `s` are in column
`k`. The sweep below works for any number of columns; the game uses 14. -/
abbrev Columns := ℕ → Suit → ℕ

/-- One suit at one column, going from `p` to `q`, with `m` copies available:
* all `p.a + p.b` short runs extend (they must),
* `e` of the `p.c` long runs extend (the rest end here),
* `x` cards go to sets,
* every remaining card starts a new run. -/
def SuitStep (p : Trip) (m x e : ℕ) (q : Trip) : Prop :=
  e ≤ p.c ∧ p.a + p.b + e + x ≤ m ∧
    q = ⟨m - (p.a + p.b + e + x), p.a, p.b + e⟩

/-- One column for all four suits. The cards sent to sets must form real sets. -/
def ColStep (m : Suit → ℕ) (st st' : State) : Prop :=
  ∃ x e : Suit → ℕ, (∀ i, SuitStep (st i) (m i) (x i) (e i) (st' i)) ∧ SetsOK x

/-- `Reach cols k st`: after handling the first `k` columns, the sweep can be in
state `st`. -/
inductive Reach (cols : Columns) : ℕ → State → Prop
  | start : Reach cols 0 State.empty
  | step {k : ℕ} {st st' : State} :
      Reach cols k st → ColStep (cols k) st st' → Reach cols (k + 1) st'

/-- No run is stuck at length 1 or 2. (This replaces the extra empty column in
`solve_sweep.py`.) -/
def Finished (st : State) : Prop :=
  ∀ i, (st i).a = 0 ∧ (st i).b = 0

/-- The sweep can get through the first `n` columns and finish with no short runs. -/
def Sweeps (cols : Columns) (n : ℕ) : Prop :=
  ∃ st, Reach cols n st ∧ Finished st

/-- The 14 columns for table `t` when `low s` Aces of suit `s` are played low.
Column 0 = low Aces, columns 1 … 12 = two … K, column 13 = the remaining Aces. -/
def columns (t : Table) (low : Suit → ℕ) : Columns
  | 0, s => low s
  | k + 1, s =>
      if h : k < 13 then (if k = 12 then t s 12 - low s else t s ⟨k, h⟩) else 0

/-! ### From melds to a sweep -/
namespace Meld
/-- 1 if this is a run in suit `s` whose start is `d` before column `k`. -/
def startsAt : Meld → Suit → ℕ → ℕ → ℕ
  | set _ _ _, _, _, _ => 0
  | run s0 st _ _ _ _, s, d, k => if s = s0 ∧ st + d = k then 1 else 0
/-- 1 if this is a run in suit `s` that has 3+ cards before column `k` and reaches
at least column `k - 1`. -/
def longAt : Meld → Suit → ℕ → ℕ
  | set _ _ _, _, _ => 0
  | run s0 st len _ _ _, s, k => if s = s0 ∧ st + 3 ≤ k ∧ k ≤ st + len then 1 else 0
/-- 1 if this is a run in suit `s` that has 3+ cards before column `k` and covers `k`. -/
def extAt : Meld → Suit → ℕ → ℕ
  | set _ _ _, _, _ => 0
  | run s0 st len _ _ _, s, k => if s = s0 ∧ st + 3 ≤ k ∧ k < st + len then 1 else 0
/-- 1 if this is a run in suit `s` covering column `k`. -/
def covers : Meld → Suit → ℕ → ℕ
  | set _ _ _, _, _ => 0
  | run s0 st len _ _ _, s, k => if s = s0 ∧ st ≤ k ∧ k < st + len then 1 else 0
/-- 1 if this is a set of rank `r` containing suit `s`. -/
def inSet : Meld → Rank → Suit → ℕ
  | set r ss _, r', s => if r' = r ∧ s ∈ ss then 1 else 0
  | run _ _ _ _ _ _, _, _ => 0

theorem covers_eq (m : Meld) (s : Suit) (k : ℕ) :
    m.covers s k = m.startsAt s 0 k + m.startsAt s 1 k + m.startsAt s 2 k + m.extAt s k := by
  cases m with
  | set => rfl
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [covers, startsAt, extAt, true_and]; split_ifs <;> omega
    · simp [covers, startsAt, extAt, hs]
theorem extAt_le (m : Meld) (s : Suit) (k : ℕ) : m.extAt s k ≤ m.longAt s k := by
  cases m with
  | set => exact le_rfl
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [extAt, longAt, true_and]; split_ifs <;> omega
    · simp [extAt, longAt, hs]
theorem startsAt_succ (m : Meld) (s : Suit) (d k : ℕ) :
    m.startsAt s (d + 1) (k + 1) = m.startsAt s d k := by
  cases m with
  | set => rfl
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [startsAt, true_and]; split_ifs <;> omega
    · simp [startsAt, hs]
theorem longAt_succ (m : Meld) (s : Suit) (k : ℕ) :
    m.longAt s (k + 1) = m.startsAt s 2 k + m.extAt s k := by
  cases m with
  | set => rfl
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [startsAt, longAt, extAt, true_and]; split_ifs <;> omega
    · simp [startsAt, longAt, extAt, hs]
theorem uses_eq (m : Meld) (s : Suit) (r : Rank) :
    m.uses s r = m.inSet r s + m.covers s (r.val + 1) +
      if r.val = 12 then m.covers s 0 else 0 := by
  cases m with
  | set => simp [uses, inSet, covers]
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [uses, inSet, covers, true_and]; split_ifs <;> omega
    · simp [uses, inSet, covers, hs]
theorem zero_eq (m : Meld) (s : Suit) :
    m.startsAt s 1 0 = 0 ∧ m.startsAt s 2 0 = 0 ∧ m.longAt s 0 = 0 ∧ m.extAt s 0 = 0 ∧
      m.startsAt s 1 14 = 0 ∧ m.startsAt s 2 14 = 0 := by
  cases m with
  | set => simp [startsAt, longAt, extAt]
  | run s0 st len h3 h13 hfit =>
    rcases eq_or_ne s s0 with rfl | hs
    · simp only [startsAt, longAt, extAt, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · simp [startsAt, longAt, extAt, hs]
theorem inSet_ok (m : Meld) (r : Rank) (i : Suit) : 3 * m.inSet r i ≤ ∑ j, m.inSet r j := by
  cases m with
  | run => simp [inSet]
  | set r0 ss h =>
    by_cases hr : r = r0
    · have : ∑ j, (if j ∈ ss then 1 else 0) = ss.card := by simp
      simp only [inSet, hr, true_and]
      rw [this]; split_ifs <;> omega
    · simp [inSet, hr]
end Meld

/-- Add up `f` over a list of melds. -/
def total (ms : List Meld) (f : Meld → ℕ) : ℕ := (ms.map f).sum

theorem total_add (ms : List Meld) (f g : Meld → ℕ) :
    total ms (fun m => f m + g m) = total ms f + total ms g := List.sum_map_add
theorem total_le (ms : List Meld) {f g : Meld → ℕ} (h : ∀ m, f m ≤ g m) :
    total ms f ≤ total ms g := List.sum_le_sum fun m _ => h m
theorem total_zero (ms : List Meld) {f : Meld → ℕ} (h : ∀ m, f m = 0) : total ms f = 0 := by
  have : f = fun _ => 0 := funext h
  simp [total, this]
theorem total_sets_ok (ms : List Meld) (r : Rank) : SetsOK fun i => total ms fun m => m.inSet r i := by
  intro i
  induction ms with
  | nil => simp [total]
  | cons m ms ih =>
    have h := m.inSet_ok r i
    simp only [total, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    omega

/-- The state the sweep is in before column `k`, if it plays the melds `ms`. -/
def stateOf (ms : List Meld) (k : ℕ) : State := fun s =>
  ⟨total ms fun m => m.startsAt s 1 k, total ms fun m => m.startsAt s 2 k,
    total ms fun m => m.longAt s k⟩

theorem reach_stateOf {t : Table} {ms : List Meld}
    (hms : ∀ s r, total ms (fun m => m.uses s r) = t s r) {k : ℕ} (hk : k ≤ 14) :
    Reach (columns t fun s => total ms fun m => m.startsAt s 0 0) k (stateOf ms k) := by
  induction k with
  | zero =>
    have : stateOf ms 0 = State.empty := by
      funext s
      simp only [stateOf, State.empty, Trip.mk.injEq]
      exact ⟨total_zero _ fun m => (m.zero_eq s).1, total_zero _ fun m => (m.zero_eq s).2.1,
        total_zero _ fun m => (m.zero_eq s).2.2.1⟩
    rw [this]; exact .start
  | succ k ih =>
    refine .step (ih (by omega)) ?_
    have hcov : ∀ s, total ms (fun m => m.covers s k) =
        total ms (fun m => m.startsAt s 0 k) + total ms (fun m => m.startsAt s 1 k) +
        total ms (fun m => m.startsAt s 2 k) + total ms (fun m => m.extAt s k) := by
      intro s
      simp only [← total_add, Meld.covers_eq]
    have hext : ∀ s, total ms (fun m => m.extAt s k) ≤ total ms (fun m => m.longAt s k) :=
      fun s => total_le _ fun m => m.extAt_le s k
    have hnext : ∀ s, stateOf ms (k + 1) s = ⟨total ms fun m => m.startsAt s 0 k,
        total ms fun m => m.startsAt s 1 k,
        total ms (fun m => m.startsAt s 2 k) + total ms fun m => m.extAt s k⟩ := by
      intro s
      simp only [stateOf, Meld.startsAt_succ, Meld.longAt_succ, total_add]
    -- the cards at column `k` are the ones in sets plus the ones in runs
    obtain ⟨x, hx, hcol⟩ : ∃ x : Suit → ℕ, SetsOK x ∧
        ∀ s, columns t (fun s => total ms fun m => m.startsAt s 0 0) k s =
          x s + total ms fun m => m.covers s k := by
      cases k with
      | zero =>
        refine ⟨fun _ => 0, fun i => by simp, fun s => ?_⟩
        have h1 := hcov s
        have h2 := total_zero ms fun m => (m.zero_eq s).1
        have h3 := total_zero ms fun m => (m.zero_eq s).2.1
        have h4 := total_zero ms fun m => (m.zero_eq s).2.2.2.1
        simp only [columns]; omega
      | succ j =>
        have hj : j < 13 := by omega
        refine ⟨_, total_sets_ok ms ⟨j, hj⟩, fun s => ?_⟩
        have hu := hms s ⟨j, hj⟩
        simp only [Meld.uses_eq, total_add] at hu
        by_cases h12 : j = 12
        · subst h12
          have hc0 : total ms (fun m => m.covers s 0) =
              total ms fun m => m.startsAt s 0 0 := by
            congr 1; funext m
            have := m.covers_eq s 0; have := m.zero_eq s; omega
          simp only [ite_true] at hu
          have : t s 12 = t s ⟨12, hj⟩ := rfl
          simp only [columns, hj, dite_eq_left, ite_true]
          omega
        · simp only [h12, ite_false] at hu
          rw [total_zero ms fun _ => rfl] at hu
          simp only [columns, hj, dite_eq_left, h12, ite_false]
          omega
    refine ⟨x, fun s => total ms fun m => m.extAt s k, fun s => ?_, hx⟩
    have h1 := hcov s; have h2 := hext s; have h3 := hcol s
    rw [hnext]
    refine ⟨h2, ?_, ?_⟩
    · simp only [stateOf]; omega
    · simp only [stateOf, Trip.mk.injEq, and_true]; omega

theorem sweeps_of_solvable {t : Table} (h : Solvable t) :
    ∃ low : Suit → ℕ, (∀ s, low s ≤ t s 12) ∧ Sweeps (columns t low) 14 := by
  obtain ⟨ms, hms⟩ := h
  refine ⟨_, fun s => ?_, _, reach_stateOf hms le_rfl, fun s => ?_⟩
  · rw [← hms s 12]
    refine total_le ms fun m => ?_
    have h1 := m.uses_eq s 12; have h2 := m.covers_eq s 0
    simp only [show ((12 : Rank).val = 12) from rfl, ite_true] at h1
    omega
  · exact ⟨total_zero _ fun m => (m.zero_eq s).2.2.2.2.1,
      total_zero _ fun m => (m.zero_eq s).2.2.2.2.2⟩

/-! ### From a sweep to melds -/

/-- How many of the runs `(start, len)` in `rs` cover column `p`. -/
def cover (rs : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  rs.countP fun r => decide (r.1 ≤ p ∧ p < r.1 + r.2)

/-- Bookkeeping for one suit before column `k` in state `q`: closed runs `cl`, and
the starts `op` of the open 3+ runs. `y p` is how many cards at column `p` go to runs. -/
structure Book (k : ℕ) (q : Trip) (cl : List (ℕ × ℕ)) (op : List ℕ) (y : ℕ → ℕ) : Prop where
  closed : ∀ r ∈ cl, 3 ≤ r.2 ∧ r.1 + r.2 ≤ k
  len : op.length = q.c
  opened : ∀ s ∈ op, s + 3 ≤ k
  early : (k = 0 → q.a = 0) ∧ (k ≤ 1 → q.b = 0)
  count : ∀ p < k, y p = cover cl p + op.countP (fun s => decide (s ≤ p)) +
    (if p + 1 = k then q.a + q.b else 0) + (if p + 2 = k then q.b else 0)

theorem cover_close {k p : ℕ} {l : List ℕ} (hl : ∀ s ∈ l, s + 3 ≤ k) :
    cover (l.map fun s => (s, k - s)) p =
      if p < k then l.countP (fun s => decide (s ≤ p)) else 0 := by
  unfold cover
  rw [List.countP_map]
  split_ifs with hp
  · refine List.countP_congr fun s hs => ?_
    have := hl s hs
    simp; omega
  · rw [List.countP_eq_zero]
    intro s hs
    have := hl s hs
    simp; omega

theorem Book.step {k m x e : ℕ} {q q' : Trip} {cl : List (ℕ × ℕ)} {op : List ℕ} {y : ℕ → ℕ}
    (h : Book k q cl op y) (hs : SuitStep q m x e q') (hy : y k = m - x) :
    ∃ cl' op', Book (k + 1) q' cl' op' y := by
  obtain ⟨he, hm, rfl⟩ := hs
  have hmem : ∀ s ∈ op.drop e, s + 3 ≤ k := fun s hs => h.opened s (List.mem_of_mem_drop hs)
  have hmemt : ∀ s ∈ op.take e, s + 3 ≤ k := fun s hs => h.opened s (List.mem_of_mem_take hs)
  have hb := h.early
  refine ⟨cl ++ (op.drop e).map (fun s => (s, k - s)),
    op.take e ++ List.replicate q.b (k - 2), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := h.closed r hr; omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have := hmem s hs
      dsimp only; omega
  · have := h.len
    simp [List.length_take]; omega
  · intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · have := hmemt s hs; omega
    · obtain ⟨h0, rfl⟩ := List.mem_replicate.1 hs
      have : ¬ k ≤ 1 := fun hk => h0 (hb.2 hk)
      omega
  · exact ⟨by omega, fun hk => hb.1 (by omega)⟩
  · intro p hp
    have hsplit : op.countP (fun s => decide (s ≤ p)) =
        (op.take e).countP (fun s => decide (s ≤ p)) +
        (op.drop e).countP (fun s => decide (s ≤ p)) := by
      rw [← List.countP_append, List.take_append_drop]
    have hcl : cover (cl ++ (op.drop e).map (fun s => (s, k - s))) p =
        cover cl p + if p < k then (op.drop e).countP (fun s => decide (s ≤ p)) else 0 := by
      rw [← cover_close hmem]; exact List.countP_append
    rw [hcl, List.countP_append, List.countP_replicate]
    by_cases hpk : p < k
    · have := h.count p hpk
      simp only [hpk, ite_true, decide_eq_true_eq]
      have := hb.1; have := hb.2
      split_ifs at * <;> omega
    · obtain rfl : p = k := by omega
      have h0 : cover cl p = 0 := by
        unfold cover
        rw [List.countP_eq_zero]
        intro r hr; have := h.closed r hr; simp; omega
      have ht : (op.take e).countP (fun s => decide (s ≤ p)) = e := by
        rw [List.countP_eq_length.2]
        · have := h.len; simp; omega
        · intro s hs; have := hmemt s hs; simp; omega
      rw [h0, ht, hy]
      simp; omega

/-- Follow a sweep, keeping the books for every suit. -/
theorem Reach.book {cols : Columns} {k : ℕ} {st : State} (h : Reach cols k st) :
    ∃ x : ℕ → Suit → ℕ, (∀ p, SetsOK (x p)) ∧ (∀ p < k, ∀ s, x p s ≤ cols p s) ∧
      ∀ s, ∃ cl op, Book k (st s) cl op fun p => cols p s - x p s := by
  induction h with
  | start =>
    refine ⟨fun _ _ => 0, fun _ i => by simp, by simp, fun s => ⟨[], [], ?_⟩⟩
    constructor <;> simp [State.empty]
  | @step k st st' _ hc ih =>
    obtain ⟨x, hx, hle, hbook⟩ := ih
    obtain ⟨xk, e, hs, hxk⟩ := hc
    refine ⟨fun p => if p = k then xk else x p, fun p => ?_, fun p hp s => ?_, fun s => ?_⟩
    · dsimp only; split_ifs
      · exact hxk
      · exact hx p
    · dsimp only; split_ifs with hpk
      · subst hpk; have := (hs s).2.1; omega
      · exact hle p (by omega) s
    · obtain ⟨cl, op, hb⟩ := hbook s
      have hb' : Book k (st s) cl op
          fun p => cols p s - (if p = k then xk else x p) s := by
        refine ⟨hb.closed, hb.len, hb.opened, hb.early, fun p hp => ?_⟩
        rw [← hb.count p hp]
        simp [show p ≠ k by omega]
      exact hb'.step (hs s) (by simp)

theorem Solvable.zero : Solvable fun _ _ => 0 := ⟨[], fun _ _ => rfl⟩
theorem Solvable.add {t u : Table} (ht : Solvable t) (hu : Solvable u) :
    Solvable fun s r => t s r + u s r := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hu
  exact ⟨a ++ b, fun s r => by simp [ha, hb]⟩
theorem Solvable.sum {ι : Type} (S : Finset ι) {t : ι → Table} (h : ∀ i, Solvable (t i)) :
    Solvable fun s r => ∑ i ∈ S, t i s r := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Solvable.zero
  | insert i S hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
theorem Solvable.meld (m : Meld) : Solvable fun s r => m.uses s r := ⟨[m], fun s r => by simp⟩

/-- Cards in suit `s0` covered by the runs `rs`. Column 0 is the low Ace. -/
def runTable (s0 : Suit) (rs : List (ℕ × ℕ)) : Table := fun s r =>
  if s = s0 then cover rs (r.val + 1) + (if r.val = 12 then cover rs 0 else 0) else 0

theorem solvable_run (s0 : Suit) {st len : ℕ} (h3 : 3 ≤ len) (hfit : st + len ≤ 14)
    (h13 : len ≤ 13) : Solvable (runTable s0 [(st, len)]) := by
  convert Solvable.meld (.run s0 st len h3 h13 hfit) using 3 with s r
  rcases eq_or_ne s s0 with rfl | hs
  · simp only [runTable, cover, Meld.uses, List.countP_cons, List.countP_nil,
      decide_eq_true_eq, true_and]
    split_ifs <;> omega
  · simp [runTable, Meld.uses, hs]

theorem solvable_runs (s0 : Suit) {rs : List (ℕ × ℕ)}
    (h : ∀ r ∈ rs, 3 ≤ r.2 ∧ r.1 + r.2 ≤ 14) : Solvable (runTable s0 rs) := by
  induction rs with
  | nil => convert Solvable.zero using 3; simp [runTable, cover]
  | cons r rs ih =>
    have ih := ih fun r' hr' => h r' (by simp [hr'])
    obtain ⟨st, len⟩ := r
    obtain ⟨h3, hfit⟩ := h (st, len) (by simp)
    have key : Solvable (runTable s0 [(st, len)]) := by
      by_cases h13 : len ≤ 13
      · exact solvable_run s0 h3 hfit h13
      · convert (solvable_run s0 (st := 0) (len := 3) (by omega) (by omega) (by omega)).add
          (solvable_run s0 (st := 3) (len := 11) (by omega) (by omega) (by omega)) using 3 with s r
        simp only [runTable, cover, List.countP_cons, List.countP_nil, decide_eq_true_eq]
        split_ifs <;> omega
    convert key.add ih using 3 with s r
    simp only [runTable, cover, List.countP_cons, List.countP_nil]
    split_ifs <;> omega

/-- Cards in sets at rank `r0`. -/
def setTable (r0 : Rank) (x : Suit → ℕ) : Table := fun s r => if r = r0 then x s else 0

theorem solvable_sets (r0 : Rank) {x : Suit → ℕ} (hx : SetsOK x) :
    Solvable (setTable r0 x) := by
  obtain ⟨L, hL, hc⟩ := (splitsIntoSets_iff x).2 hx
  obtain rfl : (fun i => L.countP fun g => decide (i ∈ g)) = x := funext hc
  clear hx hc
  induction L with
  | nil => convert Solvable.zero using 3; simp [setTable]
  | cons g L ih =>
    have ih := ih fun g' hg' => hL g' (by simp [hg'])
    convert (Solvable.meld (.set r0 g (hL g (by simp)))).add ih using 3 with s r
    simp only [setTable, Meld.uses, List.countP_cons, decide_eq_true_eq]
    split_ifs <;> simp_all; omega

theorem solvable_of_sweeps {t : Table} {low : Suit → ℕ} (hlow : ∀ s, low s ≤ t s 12)
    (h : Sweeps (columns t low) 14) : Solvable t := by
  obtain ⟨st, hr, hf⟩ := h
  obtain ⟨x, hx, hle, hbook⟩ := hr.book
  choose cl op hb using hbook
  -- close the runs that are still open at the end
  let rs : Suit → List (ℕ × ℕ) := fun s => cl s ++ (op s).map fun i => (i, 14 - i)
  have hrs : ∀ s, ∀ r ∈ rs s, 3 ≤ r.2 ∧ r.1 + r.2 ≤ 14 := by
    intro s r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact (hb s).closed r hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have := (hb s).opened i hi
      dsimp only; omega
  have hcov : ∀ s, ∀ p < 14, cover (rs s) p + x p s = columns t low p s := by
    intro s p hp
    have h1 := (hb s).count p hp
    have h2 := hf s
    have h3 : cover (rs s) p = cover (cl s) p + (op s).countP (fun i => decide (i ≤ p)) := by
      have := cover_close (p := p) (hb s).opened
      rw [ite_eq_left hp] at this
      rw [← this]; exact List.countP_append
    have h4 := hle p hp s
    simp only [h2.1, h2.2] at h1
    simp at h1
    omega
  have hsol := ((Solvable.sum Finset.univ fun s => solvable_runs s (hrs s)).add
    (Solvable.sum Finset.univ fun r : Rank => solvable_sets r (hx (r.val + 1)))).add
    (solvable_sets 12 (hx 0))
  convert hsol using 3 with s r
  simp only [runTable, setTable, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 := hcov s (r.val + 1) (by omega)
  have h0 := hcov s 0 (by omega)
  simp only [columns, r.isLt, dite_eq_left] at h1 h0
  have hl := hlow s
  by_cases h12 : r.val = 12
  · obtain rfl : r = 12 := Fin.ext h12
    simp at h1 ⊢
    omega
  · have : r ≠ 12 := fun h => h12 (by rw [h]; rfl)
    simp [h12, this] at h1 ⊢
    omega

/-! ### The main theorem -/

/-- **The main theorem**: the table is solvable exactly when, for some way of
splitting the Aces between low and high, the sweep gets through all 14 columns. -/
theorem solvable_iff_sweeps (t : Table) :
    Solvable t ↔ ∃ low : Suit → ℕ, (∀ s, low s ≤ t s 12) ∧ Sweeps (columns t low) 14 :=
  ⟨sweeps_of_solvable, fun ⟨_, hl, hs⟩ => solvable_of_sweeps hl hs⟩

end CardGame

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Previous and last consumer search on a `Dag`

This module completes the `Dag` previous-consumer interpreter started in
`CircuitDagPrevConsumer.lean`. It defines:

* `PrevResult` (`hit j | miss | unknown`) with unconditional soundness `PrevResult.Sound`: every
  `hit j` certifies `listPrevIdx ... = some j`, and every `miss` certifies `listPrevIdx ... = none`.
* `PredStep` and `Dag.evalPred`: first-order representation of wire-trace predicates pushed through
  `parallel`, `replicate`, and `comp` nodes without higher-order closures.
* `Dag.argPrevPredDesc`: finds the largest argument slot `< k` reading an input wire satisfying a
  first-order predicate `(steps, target)`, pruned by a sound support interval `[lo, hi)` and a
  fallback budget `budget`. With fixed `budget = 2`, worst-case calls are `O(|nodes| ^ 3)` on any
  `Dag`.
* `dagBalArgPrev`, `Dag.argPrevDesc`: step-budgeted search for the largest argument slot `< k`
  reading wire `w`, using `outPreimagesDesc` for bounded-fanout wires and switching to
  `argPrevPredDesc` when `outPreimagesDesc` returns `none` on a shared `.subst` constant gate.
* `Dag.prevConsumer`, `Dag.lastConsumer`: largest consumer `< k` (resp. over all consumers) of node
  `i` reading wire `w`, sound against `listPrevIdx (argWires (D.code i) ++ (D.code i).2)`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-! ### Sound three-valued previous-index result -/

/-- Result of a budgeted previous-consumer search: exact match `hit j`, certified absence `miss`,
or `unknown` when a budget was exhausted. -/
inductive PrevResult where
  | hit (j : ℕ)
  | miss
  | unknown
  deriving DecidableEq, Inhabited

namespace PrevResult

/-- Shift a hit index right by `off`. -/
def shift (off : ℕ) : PrevResult → PrevResult
  | hit j => hit (off + j)
  | miss => miss
  | unknown => unknown

/-- Convert an exact `Option ℕ` to a `PrevResult`. -/
def ofOption : Option ℕ → PrevResult
  | some j => hit j
  | none => miss

/-- Maximum of two results; `unknown` propagates. -/
def max : PrevResult → PrevResult → PrevResult
  | hit a, hit b => hit (Nat.max a b)
  | hit a, miss => hit a
  | miss, hit b => hit b
  | miss, miss => miss
  | _, _ => unknown

/-- A `PrevResult` is sound for `target : Option ℕ` if `hit j` means `target = some j` and `miss`
means `target = none`. -/
def Sound (r : PrevResult) (target : Option ℕ) : Prop :=
  match r with
  | hit j => target = some j
  | miss => target = none
  | unknown => True

@[simp] theorem sound_unknown (target : Option ℕ) : Sound unknown target := trivial

theorem sound_ofOption (x : Option ℕ) : Sound (ofOption x) x := by
  cases x <;> rfl

theorem sound_shift {r : PrevResult} {x : Option ℕ} (off : ℕ) (h : r.Sound x) :
    (r.shift off).Sound (x.map (off + ·)) := by
  cases r <;> simp_all [Sound, shift]

theorem sound_max {r₁ r₂ : PrevResult} {x₁ x₂ : Option ℕ}
    (h₁ : r₁.Sound x₁) (h₂ : r₂.Sound x₂) : (r₁.max r₂).Sound (maxOpt x₁ x₂) := by
  cases r₁ <;> cases r₂ <;> simp_all [Sound, max, maxOpt]

/-- Searching the right part first either produces a translated hit, exhausts the
budget, or passes the remaining budget to the left part. -/
private theorem sound_fallback {off : ℕ} {r : PrevResult × ℕ} {x y : Option ℕ}
    {fallback : ℕ → PrevResult × ℕ} (hr : r.1.Sound y)
    (hf : ∀ b, (fallback b).1.Sound x) :
    (match r with
     | (.hit j, b) => (hit (off + j), b)
     | (.unknown, b) => (unknown, b)
     | (.miss, b) => fallback b).1.Sound
      (match (generalizing := false) y with | some j => some (off + j) | none => x) := by
  obtain ⟨r, b⟩ := r
  cases r <;> simp only [Sound] at hr
  · rw [hr]
    rfl
  · rw [hr]
    exact hf b
  · trivial

/-- Search a concatenation with a cutoff. Either the right part is pruned
(the cutoff lies in the left part, or the predicate misses on the right),
or a right miss gives the left part one less unit of fallback budget. -/
private theorem sound_pred_append {off budget k : ℕ} {l r : List ℕ} {P : ℕ → Bool}
    {left right : PrevResult} {skipRight skipLeft : Prop}
    [Decidable skipRight] [Decidable skipLeft] {fallback : ℕ → PrevResult}
    (hlen : l.length = off) (hshort : k ≤ off → skipRight)
    (hprune : skipRight → off < k → listPrevIdx r P (k - off) = none)
    (hl : skipRight → left.Sound (listPrevIdx l P k))
    (hr : right.Sound (listPrevIdx r P (k - off)))
    (hs : skipLeft → listPrevIdx l P off = none)
    (hf : ∀ b, (fallback b).Sound (listPrevIdx l P off)) :
    (if skipRight then left else
      match (generalizing := false) right with
      | hit j => hit (off + j)
      | unknown => unknown
      | miss => if skipLeft then miss else match budget with
        | 0 => unknown
        | b + 1 => fallback b).Sound (listPrevIdx (l ++ r) P k) := by
  rw [listPrevIdx_append, hlen]
  by_cases hk : k ≤ off
  · rw [ite_eq_left hk, ite_eq_left (hshort hk)]
    exact hl (hshort hk)
  rw [ite_eq_right hk]
  by_cases h : skipRight
  · rw [ite_eq_left h, hprune h (lt_of_not_ge hk)]
    simpa only [listPrevIdx_of_le (l := l) (k := k) (by omega), hlen] using hl h
  rw [ite_eq_right h]
  cases right <;> simp only [Sound] at hr
  · rw [hr]
    rfl
  · rw [hr]
    dsimp only
    split
    · exact hs ‹_›
    · cases budget with
      | zero => trivial
      | succ b => exact hf b
  · trivial

end PrevResult

/-! ### Helper lemmas for `argWires`, `maxOptList`, and `listPrevIdx` -/

theorem listPrevIdx_eq_of_mem_iff {l : List ℕ} {w k : ℕ} {os : List ℕ}
    (hos : ∀ o, o ∈ os ↔ o < l.length ∧ l[o]? = some w) :
    listPrevIdx l (· == w) k =
      maxOptList ((os.filter fun o => decide (o < min k l.length)).map some) := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx_iff, exists_mem_maxOptList_map_iff]
  simp only [List.mem_filter, decide_eq_true_eq, hos, Option.mem_def, Option.some.injEq,
    exists_eq_left', beq_iff_eq, exists_eq_right]
  exact exists_congr fun i => by simp [and_assoc, and_left_comm, and_comm]

@[simp] private theorem maxOpt_none_right (x : Option ℕ) : maxOpt x none = x := by
  cases x <;> rfl

/-- A block contributes precisely its local hits, with cutoffs and lower bounds
translated by the lengths of the preceding blocks. -/
private theorem exists_mem_flatMap_range_iff {B : ℕ → List ℕ} {P : ℕ → Bool} {k a b : ℕ} :
    (∃ i ∈ listPrevIdx ((List.range k).flatMap B) P b, a ≤ i) ↔
      ∃ t < k,
        let off := ((List.range t).flatMap B).length
        ∃ i ∈ listPrevIdx (B t) P (b - off), a - off ≤ i := by
  induction k with
  | zero => simp [listPrevIdx]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      exists_mem_listPrevIdx_append_iff, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]

/-- Truncate a family of equal-length blocks at a support cutoff, or earlier
when the slot bound already ends the search. -/
private theorem listPrevIdx_clip_blocks {B : ℕ → List ℕ} {L m hi k : ℕ} {P : ℕ → Bool}
    (hlen : ∀ q, (B q).length = L) (hL : 0 < L) (hhi : hi ≤ m)
    (hout : ∀ q, hi ≤ q → ∀ x ∈ B q, P x = false) :
    listPrevIdx ((List.range m).flatMap B) P k =
      listPrevIdx ((List.range (min hi ((k - 1) / L + 1))).flatMap B) P k := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_flatMap_range_iff, exists_mem_flatMap_range_iff]
  refine exists_congr fun q => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  obtain ⟨_, i, hi', _⟩ := h
  have hk : q * L < k := by
    by_contra hle
    simp [List.length_flatMap, hlen, Nat.sub_eq_zero_of_le (not_lt.mp hle),
      listPrevIdx_zero] at hi'
  refine lt_min (lt_of_not_ge fun hq => ?_) (Nat.lt_succ_of_le ?_)
  · rw [listPrevIdx_eq_none_of_all_false (hout q hq)] at hi'
    cases hi'
  · exact (Nat.le_div_iff_mul_le hL).2 (by omega)

/-- Searching the selected blocks suffices if all omitted blocks fail the predicate. -/
theorem listPrevIdx_flatMap_range_var (B : ℕ → List ℕ) (k : ℕ) (P : ℕ → Bool) (bound : ℕ)
    (ts : List ℕ)
    (hcover : ∀ s < k, s ∉ ts → ∀ x ∈ B s, P x = false) :
    listPrevIdx ((List.range k).flatMap B) P bound =
      maxOptList ((ts.filter (· < k)).map fun t =>
        let off := ((List.range t).flatMap B).length
        if bound ≤ off then none
        else (listPrevIdx (B t) P (min (B t).length (bound - off))).map (off + ·)) := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_flatMap_range_iff, exists_mem_maxOptList_map_iff]
  apply exists_congr
  intro t
  rw [List.mem_filter, decide_eq_true_eq]
  by_cases ht : t < k
  · let off := ((List.range t).flatMap B).length
    have block : (if bound ≤ off then none else
        (listPrevIdx (B t) P (min (B t).length (bound - off))).map (off + ·)) =
        (listPrevIdx (B t) P (bound - off)).map (off + ·) := by
      split
      · next h => simp [Nat.sub_eq_zero_of_le h, listPrevIdx_zero]
      · rw [listPrevIdx_min]
    have shift (r : Option ℕ) :
        (∃ i ∈ r.map (off + ·), a ≤ i) ↔ ∃ i ∈ r, a - off ≤ i := by
      cases r <;> simp [add_comm]
    dsimp only
    rw [block, shift]
    by_cases hm : t ∈ ts
    · simp only [ht, hm, true_and, off]
    · simp [hm, listPrevIdx_eq_none_of_all_false (hcover t ht hm)]
  · simp [ht]

/-- If every block fails the predicate, no cutoff can return a hit. -/
private theorem listPrevIdx_empty_blocks {B : ℕ → List ℕ} {P : ℕ → Bool} {m k : ℕ}
    (empty : ∀ t < m, ∀ x ∈ B t, P x = false) :
    listPrevIdx ((List.range m).flatMap B) P k = none := by
  rw [listPrevIdx_flatMap_range_var B m P k [] (fun t ht _ => empty t ht)]
  rfl

theorem listPrevIdx_flatMap_range {B : ℕ → List ℕ} {L : ℕ} (hL : ∀ t, (B t).length = L)
    (k : ℕ) (P : ℕ → Bool) (bound : ℕ) :
    ∀ t < k, (∀ s < k, s ≠ t → ∀ x ∈ B s, P x = false) →
      listPrevIdx ((List.range k).flatMap B) P bound =
        if bound ≤ t * L then none
        else (listPrevIdx (B t) P (min L (bound - t * L))).map (t * L + ·) := by
  intro t ht hother
  rw [listPrevIdx_flatMap_range_var B k P bound [t] (by simpa using hother)]
  simp [ht, List.length_flatMap, hL, maxOptList]

/-- A wire with a unique preimage in the list can be searched before renaming. -/
private theorem listPrevIdx_rename {f : ℕ → ℕ} {l : List ℕ} {w u k : ℕ}
    (h : ∀ x ∈ l, f x = w ↔ x = u) :
    listPrevIdx (l.map f) (· == w) k = listPrevIdx l (· == u) k := by
  rw [listPrevIdx_map]
  apply listPrevIdx_congr
  intro x hx
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, h x hx]

/-- No right-hand occurrence can change the result of a left-hand search. -/
private theorem listPrevIdx_append_left {l r : List ℕ} {w k : ℕ} (h : w ∉ r) :
    listPrevIdx (l ++ r) (· == w) k = listPrevIdx l (· == w) (min k l.length) := by
  rw [listPrevIdx_append]
  split
  · next hk => rw [Nat.min_eq_left hk]
  · next hk =>
    rw [listPrevIdx_eq_none_of_all_false (l := r) (P := (· == w)) (fun x hx =>
      beq_eq_false_iff_ne.mpr (fun e => h (e ▸ hx))), Nat.min_eq_right (by omega)]

/-- If only the right part can read the wire, translate its local index by the
length of the left part. This also handles a cutoff inside the left part. -/
private theorem sound_right {l r : List ℕ} {f : ℕ → ℕ} {w u off k b : ℕ}
    {res : PrevResult × ℕ} (hlen : l.length = off) (hl : w ∉ l)
    (hr : ∀ x ∈ r, f x = w ↔ x = u)
    (hs : res.1.Sound (listPrevIdx r (· == u) (k - off))) :
    (if k ≤ off then (PrevResult.miss, b) else (res.1.shift off, res.2)).1.Sound
      (listPrevIdx (l ++ r.map f) (· == w) k) := by
  have empty (t : ℕ) : listPrevIdx l (· == w) t = none :=
    listPrevIdx_eq_none_of_all_false fun x hx => beq_eq_false_iff_ne.mpr (fun e => hl (e ▸ hx))
  rw [listPrevIdx_append, hlen, listPrevIdx_rename hr, empty, empty]
  split
  · rfl
  · have h := PrevResult.sound_shift off hs
    cases e : listPrevIdx r (· == u) (k - off) <;> rw [e] at h <;> exact h

/-- In a repeated circuit, each wire has at most one possible copy and local number.
A copy outside the repetition range contributes no hit. -/
private theorem listPrevIdx_copies (l : List ℕ) (f : ℕ → ℕ → ℕ) (m q w u k : ℕ)
    (h : ∀ t < m, ∀ x ∈ l, f t x = w ↔ t = q ∧ x = u) :
    listPrevIdx ((List.range m).flatMap fun t => l.map (f t)) (· == w) k =
      if m ≤ q ∨ k ≤ q * l.length then none
      else (listPrevIdx l (· == u) (min l.length (k - q * l.length))).map (q * l.length + ·) := by
  have exclude (t : ℕ) (ht : t < m) (hne : t ≠ q) (x : ℕ) (hx : x ∈ l.map (f t)) :
      (x == w) = false := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact beq_eq_false_iff_ne.mpr fun e => hne ((h t ht y hy).mp e).1
  by_cases hq : q < m
  · rw [listPrevIdx_flatMap_range (B := fun t => l.map (f t))
      (fun t => List.length_map _) m _ _ q hq exclude]
    have eq : ∀ x ∈ l, f q x = w ↔ x = u := fun x hx => by simpa using h q hq x hx
    rw [listPrevIdx_rename eq]
    simp only [not_le.mpr hq, false_or]
  · rw [ite_eq_left (Or.inl (le_of_not_gt hq))]
    exact listPrevIdx_empty_blocks fun t ht => exclude t ht (ht.trans_le (le_of_not_gt hq)).ne

/-- The only possible argument slot reading wire `w` in a propagation layer, if
it occurs before the cutoff. Each of the `count` blocks has four slots. -/
def dagPropagatePrev (count w k : ℕ) : Option ℕ :=
  let cand :=
    if w < count then some (4 * w + 2)
    else if w < 2 * count then some (4 * (w - count))
    else if w < 4 * count then
      let d := w - 2 * count
      if d % 2 = 0 then some (4 * (d / 2) + 1)
      else some (4 * (d / 2) + 3)
    else none
  match cand with
  | some i => if i < min k (4 * count) then some i else none
  | none => none

theorem listPrevIdx_dagPropagateCode (count w k : ℕ) :
    listPrevIdx (argWires (dagPropagateCode count)) (· == w) k = dagPropagatePrev count w k := by
  unfold dagPropagatePrev
  extract_lets d cand
  let wires := argWires (dagPropagateCode count)
  have len : wires.length = 4 * count := by
    unfold wires
    rw [argWires_dagPropagateCode, List.length_flatMap]
    simp [Nat.mul_comm]
  have unique (j : ℕ) (hj : j < wires.length) : wires[j]? = some w ↔ cand = some j := by
    rw [len] at hj
    unfold wires
    rw [argWires_dagPropagateCode]
    have hpos : j / 4 < (List.range count).length := by rw [List.length_range]; omega
    have block := List.getElem?_flatMap_mul_add (List.range count)
      (fun i => [count + i, 2 * count + 2 * i, i, 2 * count + 2 * i + 1])
      4 (fun _ _ => rfl) hpos (Nat.mod_lt j (by decide : 0 < 4))
    rw [Nat.div_add_mod', List.getElem_range] at block
    rw [block]
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hm with h | h | h | h <;>
      simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, cand] <;>
      split_ifs <;> simp [*] <;> omega
  have absent (h : ∀ j < min k wires.length, cand ≠ some j) :
      listPrevIdx wires (· == w) k = none := by
    refine listPrevIdx_eq_none_iff.mpr fun j hj x hx => beq_eq_false_iff_ne.mpr ?_
    rintro rfl
    exact h j hj ((unique j (lt_min_iff.mp hj).2).mp hx)
  cases e : cand with
  | none => exact absent fun j _ => by simp [e]
  | some i =>
    simp only [← len]
    split
    · next hi =>
      refine listPrevIdx_eq_some_iff.mpr ⟨hi, ⟨w, (unique _ (lt_min_iff.mp hi).2).mpr e,
        by simp⟩, fun j hij hj x hx => beq_eq_false_iff_ne.mpr ?_⟩
      rintro rfl
      exact hij.ne (Option.some.inj (e.symm.trans ((unique j (lt_min_iff.mp hj).2).mp hx)))
    · next hi => exact absent fun j hj he => hi (Option.some.inj (he.symm.trans e) ▸ hj)

/-! ### First-order wire-trace predicates -/

/-- One step in a first-order wire-trace predicate pushed across `parallel`, `replicate`, and `comp`
nodes without higher-order closures. -/
inductive PredStep where
  /-- Shift wire index by `off`: `u ↦ off + u`. -/
  | shift (off : ℕ)
  /-- Trace through output `u` of node `c`, optionally requiring the output wire `< limit`. -/
  | out (c : ℕ) (limit : Option ℕ)
  deriving DecidableEq, Inhabited

/-! ### Budgeted predicate search over input-reading argument slots -/

namespace Dag

variable {F : Type} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-- Evaluate one `PredStep` using `outDesc`. -/
def evalPredStep (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    PredStep → ℕ → Option ℕ
  | .shift off, u => some (off + u)
  | .out c lim, u =>
    (D.outDesc K outFuel c u).bind fun w =>
      match lim with
      | none => some w
      | some n => if w < n then some w else none

/-- Evaluate a first-order wire-trace predicate `(steps, target)` on wire `u`. -/
def evalPred (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ) :
    List PredStep → ℕ → ℕ → Bool
  | [], target, u => u == target
  | s :: rest, target, u =>
    match D.evalPredStep K outFuel s u with
    | some v => D.evalPred K outFuel rest target v
    | none => false

omit [DagCodeFamilyPrev F] in
@[simp] theorem evalPred_shift (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (off : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.shift off :: steps) target u =
      D.evalPred K outFuel steps target (off + u) := rfl

omit [DagCodeFamilyPrev F] in
theorem evalPred_out_some (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c n : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c (some n) :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => decide (w < n) && D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u with
  | none => rfl
  | some w => by_cases h : w < n <;> simp [h]

omit [DagCodeFamilyPrev F] in
theorem evalPred_out_none (D : Dag WireExpr SubstExpr F) (K : DagCache) (outFuel : ℕ)
    (c : ℕ) (steps : List PredStep) (target u : ℕ) :
    D.evalPred K outFuel (.out c none :: steps) target u =
      match D.outDesc K outFuel c u with
      | some w => D.evalPred K outFuel steps target w
      | none => false := by
  simp only [evalPred, evalPredStep]
  cases D.outDesc K outFuel c u <;> rfl

/-- Conservative image of an input interval `[lo, hi)` through a single wiring or substitution
node, used when `argPrevPredDesc` pushes a predicate across a prefix `c` in `comp d c`. -/
def childSupportImage (D : Dag WireExpr SubstExpr F) (K : DagCache) (c lo hi : ℕ) : ℕ × ℕ :=
  match D.nodes[c]? with
  | some (.wire _ m f) => f.inputImage m lo hi
  | some (.subst _ m ρ) => ρ.inputImage m lo hi
  | _ => (0, K.outputCount c)

omit [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
theorem childSupportImage_spec {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {c lo hi o u : ℕ}
    (ho : o < (D.code c).2.length) (hco : (D.code c).2[o]? = some u)
    (hun : u < D.inputs c) (hlo : lo ≤ u) (hhi : u < hi) :
    (D.childSupportImage K c lo hi).1 ≤ o ∧ o < (D.childSupportImage K c lo hi).2 := by
  unfold childSupportImage
  rcases hxc : D.nodes[c]? with _ | x
  · rw [(hK c).2.1]; exact ⟨Nat.zero_le _, ho⟩
  · cases x with
    | wire n m f =>
      rw [hD.code_eq hxc] at ho hco
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, WireExpr.wire_eq_eval,
        Option.some.injEq] at hco
      exact f.inputImage_spec ho (hco ▸ hlo) (hco ▸ hhi)
    | subst n m ρ =>
      rw [hD.code_eq hxc] at ho hco
      rw [D.inputs_of_getElem? hxc] at hun
      simp only [DagNode.eval, List.length_map, List.length_range] at ho
      simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, SubstExpr.subst_eq_eval,
        Option.some.injEq] at hco
      rcases hr : ρ.eval o with p | b
      · simp only [dagSubstWire, hr, Sum.elim_inl, id_eq] at hco
        exact ρ.inputImage_spec ho hr (hco ▸ hlo) (hco ▸ hhi)
      · simp only [dagSubstWire, hr, Sum.elim_inr] at hco
        simp only [DagNode.inputs] at hun
        omega
    | _ => rw [(hK c).2.1]; exact ⟨Nat.zero_le _, ho⟩

/-- Budgeted downward loop across copies `q, q - 1, …, qLo` of a `replicate` node. -/
def replicatePrevLoop (n Ac lo hi qLo : ℕ)
    (search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult) : ℕ → ℕ → ℕ → PrevResult
  | budget, q, lim =>
    let lo' := if q = qLo then lo - q * n else 0
    let hi' := min n (hi - q * n)
    match search budget q lo' hi' lim with
    | .hit j => .hit (q * Ac + j)
    | .unknown => .unknown
    | .miss =>
      if q ≤ qLo then .miss
      else match budget with
        | 0 => .unknown
        | b' + 1 => replicatePrevLoop n Ac lo hi qLo search b' (q - 1) Ac

theorem replicatePrevLoop_sound {n Ac lo hi qLo qBound : ℕ} {B : ℕ → List ℕ} {Q : ℕ → Bool}
    (hLen : ∀ q, (B q).length = Ac)
    (hlow : ∀ q < qLo, ∀ x ∈ B q, Q x = false)
    {search : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult}
    (hsearch : ∀ b q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (search b q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim).Sound
        (listPrevIdx (B q) Q lim)) :
    ∀ budget q lim, qLo ≤ q → q ≤ qBound → 0 < lim → lim ≤ Ac →
      (replicatePrevLoop n Ac lo hi qLo search budget q lim).Sound
        (listPrevIdx ((List.range (q + 1)).flatMap B) Q (q * Ac + lim))
  | budget, q, lim, hqLo, hqHi, hlim0, hlimLe => by
    unfold replicatePrevLoop; dsimp only
    have hprefLen : ((List.range q).flatMap B).length = q * Ac := by
      simp [List.length_flatMap, hLen]
    have hstep := hsearch budget q lim hqLo hqHi hlim0 hlimLe
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, listPrevIdx_append,
      hprefLen, ite_eq_right (not_le_of_gt (Nat.lt_add_of_pos_right hlim0)),
      Nat.add_sub_cancel_left]
    cases hr : search budget q (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) lim with
    | unknown => trivial
    | hit j =>
      rw [hr] at hstep
      change _ = some j at hstep
      rw [hstep]
      rfl
    | miss =>
      rw [hr] at hstep
      simp only [PrevResult.Sound] at hstep
      rw [hstep]
      by_cases hle : q ≤ qLo
      · rw [ite_eq_left hle]
        exact listPrevIdx_empty_blocks fun s hs => hlow s (hs.trans_le hle)
      rw [ite_eq_right hle]
      cases budget with
      | zero => trivial
      | succ b =>
        cases q with
        | zero => omega
        | succ q =>
          rw [Nat.succ_mul]
          exact replicatePrevLoop_sound hLen hlow hsearch b q Ac (by omega) (by omega)
            (hlim0.trans_le hlimLe) le_rfl

/-- Budgeted search for the largest argument slot `< k` of node `i` whose wire is an input wire
`u < D.inputs i` satisfying `D.evalPred K outFuel steps target u = true`, pruned using a
conservative support interval `[lo, hi)` and `budget` for `append`/`parallel`/`comp`/`replicate`
fallbacks. -/
def argPrevPredDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool) (outFuel : ℕ) :
    ℕ → ℕ → ℕ → List PredStep → ℕ → ℕ → ℕ → ℕ → PrevResult
  | 0, _, _, _, _, _, _, _ => .unknown
  | fuel + 1, budget, i, steps, target, lo, hi, k =>
    if k = 0 ∨ hi ≤ lo then .miss
    else match D.nodes[i]? with
    | none => .miss
    | some (.leaf n cd) =>
      PrevResult.ofOption (listPrevIdx (argWires cd)
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.gen n fam t) =>
      PrevResult.ofOption (listPrevIdx (argWires (DagCodeFamily.member fam t))
        (fun u => decide (u < n) && D.evalPred K outFuel steps target u) k)
    | some (.wire ..) | some (.subst ..) => .miss
    | some (.append _ c d) =>
      let Ac := K.arity c
      if k ≤ Ac then D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi k
      else
        match D.argPrevPredDesc K AG outFuel fuel budget d steps target lo hi (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.parallel n _ a b) =>
      let Aa := K.arity a
      if k ≤ Aa ∨ hi ≤ n then
        D.argPrevPredDesc K AG outFuel fuel budget a steps target lo (min hi n) (min k Aa)
      else
        match D.argPrevPredDesc K AG outFuel fuel budget b (.shift n :: steps) target
            (lo - n) (hi - n) (k - Aa) with
        | .hit j => .hit (Aa + j)
        | .unknown => .unknown
        | .miss =>
          if n ≤ lo then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' a steps target lo (min hi n) Aa
    | some (.comp n d c) =>
      let Ac := K.arity c
      if k ≤ Ac ∨ AG.getD c false then
        D.argPrevPredDesc K AG outFuel fuel budget c steps target lo hi (min k Ac)
      else
        let sup := D.childSupportImage K c lo hi
        match D.argPrevPredDesc K AG outFuel fuel budget d (.out c (some n) :: steps) target
            sup.1 sup.2 (k - Ac) with
        | .hit j => .hit (Ac + j)
        | .unknown => .unknown
        | .miss =>
          if Ac = 0 then .miss
          else match budget with
            | 0 => .unknown
            | b' + 1 => D.argPrevPredDesc K AG outFuel fuel b' c steps target lo hi Ac
    | some (.replicate n m c) =>
      let Ac := K.arity c
      if Ac = 0 ∨ m = 0 ∨ n = 0 then .miss
      else
        let qLo := lo / n
        let qHi := min m ((hi + n - 1) / n)
        if qHi ≤ qLo then .miss
        else
          let qMax := min (qHi - 1) ((k - 1) / Ac)
          if qMax < qLo then .miss
          else
            let lim := min Ac (k - qMax * Ac)
            replicatePrevLoop n Ac lo hi qLo
              (fun b q lo' hi' lim' =>
                D.argPrevPredDesc K AG outFuel fuel b c (.shift (q * n) :: steps) target
                  lo' hi' lim')
              budget qMax lim
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unknown

omit [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem arity_eq_argWires_length {D : Dag WireExpr SubstExpr F} {K : DagCache}
    (hK : K.Valid D) (i : ℕ) : K.arity i = (argWires (D.code i)).length := by
  rw [(hK i).2.2, length_argSlots, length_argWires, dagArity]

/-- Soundness of `Dag.argPrevPredDesc`: every `hit` and `miss` matches `listPrevIdx` over
`argWires (D.code i)` for input wires satisfying `evalPred`. -/
theorem argPrevPredDesc_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (outFuel : ℕ) :
    ∀ fuel budget i, i < fuel → fuel ≤ outFuel →
      ∀ (steps : List PredStep) (target lo hi k : ℕ),
      (∀ u < D.inputs i, D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < hi) →
      (D.argPrevPredDesc K D.allGates outFuel fuel budget i steps target lo hi k).Sound
        (listPrevIdx (argWires (D.code i))
          (fun u => decide (u < D.inputs i) && D.evalPred K outFuel steps target u) k)
  | 0, _, i, hi, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, budget, i, hi, hfo, steps, target, lo, hiB, k, hsup => by
    have ih : ∀ budget' j, j < i → ∀ (steps' : List PredStep) (target' lo' hi' k' : ℕ),
        (∀ u < D.inputs j, D.evalPred K outFuel steps' target' u = true → lo' ≤ u ∧ u < hi') →
        (D.argPrevPredDesc K D.allGates outFuel fuel budget' j steps' target' lo' hi' k').Sound
          (listPrevIdx (argWires (D.code j))
            (fun u => decide (u < D.inputs j) && D.evalPred K outFuel steps' target' u) k') :=
      fun b' j hj => argPrevPredDesc_sound hD hB hK outFuel fuel b' j (by omega) (by omega)
    have noHit {j l h : ℕ} {path : List PredStep}
        (support : ∀ u < D.inputs j, D.evalPred K outFuel path target u = true → l ≤ u ∧ u < h)
        (empty : h ≤ l) (m : ℕ) :
        listPrevIdx (argWires (D.code j))
          (fun u => decide (u < D.inputs j) && D.evalPred K outFuel path target u) m = none := by
      refine listPrevIdx_eq_none_of_all_false fun u _ => Bool.eq_false_iff.mpr fun hit => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
      have := support u hit.1 hit.2
      omega
    unfold argPrevPredDesc
    by_cases htriv : k = 0 ∨ hiB ≤ lo
    · rw [ite_eq_left htriv]
      rcases htriv with rfl | hle
      · exact listPrevIdx_zero _ _
      · exact noHit hsup hle k
    · rw [ite_eq_right htriv]
      rcases hx : D.nodes[i]? with _ | x
      · rw [D.code_of_getElem?_eq_none hx]
        exact listPrevIdx_eq_none_of_all_false fun _ h => by simp at h
      · have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
        rw [hD.code_eq hx]
        rw [D.inputs_of_getElem? hx] at hsup ⊢
        -- The left child of an append or composition uses the parent's entire input range.
        have sameInputs {j : ℕ} (hj : j < i) (size : D.inputs j = x.inputs) (b k : ℕ) :
            (D.argPrevPredDesc K D.allGates outFuel fuel b j steps target lo hiB k).Sound
              (listPrevIdx (argWires (D.code j))
                (fun u => decide (u < x.inputs) && D.evalPred K outFuel steps target u) k) := by
          rw [← size]
          exact ih b j hj steps target lo hiB k (fun u hu => hsup u (size ▸ hu))
        -- Transport the search through a wire map by checking the predicate pointwise.
        have mapInputs (j n : ℕ) (wire : ℕ → ℕ) (steps' : List PredStep)
            (agree : ∀ u, (decide (wire u < n) && D.evalPred K outFuel steps target (wire u)) =
              (decide (u < D.inputs j) && D.evalPred K outFuel steps' target u)) (lim : ℕ) :
            listPrevIdx ((argWires (D.code j)).map wire)
              (fun u => decide (u < n) && D.evalPred K outFuel steps target u) lim =
            listPrevIdx (argWires (D.code j))
              (fun u => decide (u < D.inputs j) && D.evalPred K outFuel steps' target u) lim := by
          rw [listPrevIdx_map]
          exact listPrevIdx_congr fun u _ => agree u
        cases x with
        | leaf n cd =>
          exact PrevResult.sound_ofOption _
        | gen n fam t =>
          exact PrevResult.sound_ofOption _
        | wire n m f => simp [DagNode.eval, PrevResult.Sound, listPrevIdx]
        | subst n m ρ => simp [DagNode.eval, argWires, PrevResult.Sound, listPrevIdx]
        | append n c d =>
          have hc := hlt c (by simp [DagNode.children])
          have hd := hlt d (by simp [DagNode.children])
          obtain ⟨hcn, hdn⟩ := hB.2.2.1 i n c d hx
          have hAc := arity_eq_argWires_length hK c
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_appendCode]
          have hDmap := mapInputs d n (shiftCodeWire n (D.code c).1.length) steps fun u => by
            unfold shiftCodeWire; split_ifs with hun
            · simp [hdn, hun]
            · simp [hdn, hun, show ¬ u + (D.code c).1.length < n by omega]
          refine PrevResult.sound_pred_append hAc.symm id (fun h h' => (h'.not_ge h).elim)
            (fun _ => sameInputs hc hcn budget k) ?_ ?_ (fun b => sameInputs hc hcn b _)
          · rw [hDmap, hdn]
            exact sameInputs hd hdn budget _
          · intro h
            rw [h, listPrevIdx_zero]
        | parallel n p a b =>
          have ha := hlt a (by simp [DagNode.children])
          have hb := hlt b (by simp [DagNode.children])
          obtain ⟨han, hbp⟩ := hB.2.2.2.2.1 i n p a b hx
          have hAa := arity_eq_argWires_length hK a
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_dagParallelCode]
          have hAmap := mapInputs a (n + p) (dagParLeft n p) steps fun u => by
            unfold dagParLeft; split_ifs with hun
            · simp [han, hun, show u < n + p by omega]
            · simp [han, hun]
          have hBmap := mapInputs b (n + p)
              (shiftCodeWire (n + p) (D.code a).1.length ∘ dagParRight n p)
              (.shift n :: steps) fun u => by
            simp only [Function.comp_apply]
            rw [evalPred_shift]; unfold dagParRight shiftCodeWire; split_ifs with hup hsh
            · simp [hbp, hup]
            · omega
            · omega
            · simp [hbp, hup,
                show ¬ n + p + (u - p) + (D.code a).1.length < n + p by omega]
          have hsupA : ∀ u < D.inputs a,
              D.evalPred K outFuel steps target u = true → lo ≤ u ∧ u < min hiB n := by
            intro u hu hP
            rw [han] at hu
            have := hsup u (by omega) hP
            omega
          have hsupB : ∀ u < D.inputs b,
              D.evalPred K outFuel (.shift n :: steps) target u = true →
              lo - n ≤ u ∧ u < hiB - n := by
            intro u hu hP
            rw [hbp] at hu; rw [evalPred_shift] at hP
            have := hsup (n + u) (by omega) hP
            omega
          refine PrevResult.sound_pred_append ((List.length_map _).trans hAa.symm)
            Or.inl ?_ ?_ ?_ ?_ ?_
          · intro h hk
            have := h.resolve_left hk.not_ge
            rw [hBmap]
            exact noHit hsupB (by omega) _
          · intro _
            rw [hAmap, ← listPrevIdx_min, ← hAa, min_comm (K.arity a)]
            exact ih budget a ha steps target lo (min hiB n) _ hsupA
          · rw [hBmap]
            exact ih budget b hb (.shift n :: steps) target (lo - n) (hiB - n) _ hsupB
          · intro _
            rw [hAmap]
            exact noHit hsupA (by omega) _
          · intro b'
            rw [hAmap]
            exact ih b' a ha steps target lo (min hiB n) _ hsupA
        | comp n d c =>
          have hd := hlt d (by simp [DagNode.children])
          have hc := hlt c (by simp [DagNode.children])
          obtain ⟨hcn, hdn⟩ := hB.2.1 i n d c hx
          have hAc := arity_eq_argWires_length hK c
          have hcOut : ∀ o, D.outDesc K outFuel c o = (D.code c).2[o]? :=
            fun o => outDesc_eq hD hK outFuel c (by omega) o
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_compCode]
          have hDmap := mapInputs d n (compCodeWire n (D.code c))
              (.out c (some n) :: steps) fun u => by
            rw [hdn, evalPred_out_some, hcOut]
            unfold compCodeWire
            by_cases hu : u < (D.code c).2.length
            · rw [ite_eq_left hu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
                Option.getD_some]
              simp [hu]
            · rw [ite_eq_right hu]
              simp [hu, show ¬ n + (D.code c).1.length + (u - (D.code c).2.length) < n by omega]
          refine PrevResult.sound_pred_append hAc.symm Or.inl ?_ ?_ ?_ ?_ ?_
          · intro h hk
            have hag := h.resolve_left hk.not_ge
            rw [hDmap]
            refine listPrevIdx_eq_none_of_all_false fun u _ => ?_
            rw [evalPred_out_some, hcOut]
            cases hcu : (D.code c).2[u]? with
            | none => simp
            | some w =>
              have hge := allGates_spec hD hB c hag w (List.mem_of_getElem? hcu)
              simp [← hcn, not_lt_of_ge hge]
          · intro _
            rw [← listPrevIdx_min, ← hAc, min_comm]
            exact sameInputs hc hcn budget _
          · rw [hDmap]
            refine ih budget d hd (.out c (some n) :: steps) target _ _ _ ?_
            intro o ho hP
            rw [evalPred_out_some, hcOut] at hP
            cases hco : (D.code c).2[o]? with
            | none => simp [hco] at hP
            | some w =>
              rw [hco] at hP
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
              have hwb := hsup w hP.1 hP.2
              exact childSupportImage_spec hD hK (hdn ▸ ho) hco (hcn.symm ▸ hP.1) hwb.1 hwb.2
          · intro h
            rw [h, listPrevIdx_zero]
          · exact fun b => sameInputs hc hcn b _
        | replicate n m c =>
          have hc := hlt c (by simp [DagNode.children])
          have hcn : D.inputs c = n := hB.2.2.2.1 i n m c hx
          have hAc := arity_eq_argWires_length hK c
          dsimp +instances only [DagNode.inputs] at hsup ⊢
          simp only [DagNode.eval, argWires_replicateCode]
          set Q : ℕ → Bool := fun u => decide (u < m * n) && D.evalPred K outFuel steps target u
          change (if K.arity c = 0 ∨ m = 0 ∨ n = 0 then PrevResult.miss else _).Sound
            (listPrevIdx ((List.range m).flatMap fun q =>
              (argWires (D.code c)).map (replicateWire n (D.code c).1.length m q)) Q k)
          set B : ℕ → List ℕ := fun q =>
            (argWires (D.code c)).map (replicateWire n (D.code c).1.length m q)
          have hBlen : ∀ q, (B q).length = K.arity c := fun q => by
            simp [B, hAc]
          have input_lt {q u : ℕ} (hq : q < m) (hu : u < n) : q * n + u < m * n :=
            (Nat.add_lt_add_left hu _).trans_le (by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right n hq)
          have hBmap (q : ℕ) (hqm : q < m) :=
            mapInputs c (m * n) (replicateWire n (D.code c).1.length m q)
              (.shift (q * n) :: steps) fun u => by
              rw [evalPred_shift]
              simp only [replicateWire]
              split_ifs with hun
              · simp [hcn, hun, input_lt hqm hun]
              · simp [hcn, hun, show ¬ m * n + q * (D.code c).1.length + (u - n) < m * n by omega]
          by_cases hdeg : K.arity c = 0 ∨ m = 0 ∨ n = 0
          · rw [ite_eq_left hdeg]
            rcases hdeg with hAc0 | rfl | rfl
            · have hnil : (List.range m).flatMap B = [] := by
                rw [List.eq_nil_iff_length_eq_zero, List.length_flatMap]
                simp [hBlen, hAc0]
              simp [hnil, PrevResult.Sound, listPrevIdx]
            · simp [PrevResult.Sound, listPrevIdx]
            · exact listPrevIdx_eq_none_of_all_false fun x _ => by simp [Q]
          · rw [ite_eq_right hdeg]
            have hAcPos : 0 < K.arity c := by omega
            have hnPos : 0 < n := by omega
            set qLo := lo / n
            set qHi := min m ((hiB + n - 1) / n)
            -- A hit must come from a copy meeting the support interval.
            have outside : ∀ q, q < qLo ∨ qHi ≤ q → ∀ x ∈ B q, Q x = false := by
              intro q hq x hx
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
              refine Bool.eq_false_iff.mpr fun hit => ?_
              simp only [Q, Bool.and_eq_true, decide_eq_true_eq, replicateWire] at hit
              split_ifs at hit with hu
              · have hw := hsup _ hit.1 hit.2
                have hqm := Nat.lt_of_mul_lt_mul_right (show q * n < m * n by omega)
                have hL : lo / n < q + 1 := (Nat.div_lt_iff_lt_mul hnPos).2 (by
                  rw [Nat.add_mul, Nat.one_mul]; omega)
                have hR : q + 1 ≤ (hiB + n - 1) / n := (Nat.le_div_iff_mul_le hnPos).2 (by
                  rw [Nat.add_mul, Nat.one_mul]; omega)
                omega
              · omega
            have hlo_empty : ∀ q < qLo, ∀ x ∈ B q, Q x = false :=
              fun q hq => outside q (.inl hq)
            rw [listPrevIdx_clip_blocks hBlen hAcPos (show qHi ≤ m from Nat.min_le_left ..)
              (fun q h => outside q (.inr h))]
            let stop := min qHi ((k - 1) / K.arity c + 1)
            have empty (h : stop ≤ qLo) :
                listPrevIdx ((List.range stop).flatMap B) Q k = none :=
              listPrevIdx_empty_blocks fun q hq => hlo_empty q (hq.trans_le h)
            by_cases hqEmpty : qHi ≤ qLo
            · rw [ite_eq_left hqEmpty]
              exact empty (by omega)
            rw [ite_eq_right hqEmpty]
            set qMax := min (qHi - 1) ((k - 1) / K.arity c)
            by_cases hqSmall : qMax < qLo
            · rw [ite_eq_left hqSmall]
              exact empty (by omega)
            rw [ite_eq_right hqSmall]
            set lim := min (K.arity c) (k - qMax * K.arity c)
            have hqMaxMul : qMax * K.arity c < k := by
              have := (Nat.le_div_iff_mul_le hAcPos).1
                (show qMax ≤ (k - 1) / K.arity c from Nat.min_le_right _ _)
              omega
            have hstop : min qHi ((k - 1) / K.arity c + 1) = qMax + 1 := by
              have hpos : 0 < qHi := (Nat.zero_le qLo).trans_lt (lt_of_not_ge hqEmpty)
              rw [← Nat.add_min_add_right, Nat.sub_add_cancel hpos]
            rw [hstop, ← listPrevIdx_min]
            have hlim : min ((List.range (qMax + 1)).flatMap B).length k =
                qMax * K.arity c + lim := by
              simp [List.length_flatMap, hBlen, Nat.succ_mul]
              omega
            rw [hlim]
            refine replicatePrevLoop_sound (qBound := qMax) hBlen hlo_empty
              (fun b q lim' _ hqLe _ _ => ?_) budget qMax lim (by omega)
              le_rfl (by omega) (Nat.min_le_left _ _)
            have hqm : q < m := by omega
            rw [hBmap q hqm]
            refine ih b c hc (.shift (q * n) :: steps) target
              (if q = qLo then lo - q * n else 0) (min n (hiB - q * n)) lim' ?_
            intro u hu hP
            rw [hcn] at hu
            rw [evalPred_shift] at hP
            have hw := hsup _ (input_lt hqm hu) hP
            split <;> omega
        | pi _ _ _ => exact trivial
        | balanced _ _ _ _ _ => exact trivial
        | propagate _ => exact trivial

/-! ### Step-budgeted search for a specific wire across all argument slots -/

/-- Run a step-budgeted search `f` on every wire in `os` and take the `PrevResult.max`. -/
def argPrevList (f : ℕ → ℕ → PrevResult × ℕ) : ℕ → List ℕ → PrevResult × ℕ
  | rem, [] => (.miss, rem)
  | rem, o :: os =>
    let r₁ := f rem o
    let r₂ := argPrevList f r₁.2 os
    (r₁.1.max r₂.1, r₂.2)

theorem argPrevList_sound {f : ℕ → ℕ → PrevResult × ℕ} {g : ℕ → Option ℕ}
    (hf : ∀ rem o, (f rem o).1.Sound (g o)) :
    ∀ rem os, (argPrevList f rem os).1.Sound (maxOptList (os.map g))
  | _, [] => rfl
  | rem, o :: os =>
    PrevResult.sound_max (hf rem o) (argPrevList_sound hf (f rem o).2 os)

/-- Composition replaces each input by the corresponding output wire. Below
the first new gate, a search is exactly a search over the output preimage. -/
private theorem listPrevIdx_comp {n w k : ℕ} {c : List (Op × List ℕ) × List ℕ}
    {os : List ℕ} (l : List ℕ) (hw : w < n + c.1.length)
    (hos : ∀ u, u ∈ os ↔ u < c.2.length ∧ c.2[u]? = some w) :
    listPrevIdx (l.map (compCodeWire n c)) (· == w) k =
      maxOptList (os.map fun u => listPrevIdx l (· == u) k) := by
  rw [listPrevIdx_map, ← listPrevIdx_any_mem]
  refine listPrevIdx_congr fun u _ => ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hos, compCodeWire_eq_iff_of_lt hw]

/-- Search a composed operator first, falling back to its input circuit if it
misses. A cutoff before the operator skips that search and keeps the budget. -/
private theorem sound_op_fallback {n w k off rem : ℕ} {c : List (Op × List ℕ) × List ℕ}
    {l os : List ℕ} {fallback : ℕ → PrevResult × ℕ}
    {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} (hlen : (argWires c).length = off)
    (hw : w < n + c.1.length)
    (hop : ∀ b u j, (opPrev b u j).1.Sound (listPrevIdx l (· == u) j))
    (hos : ∀ u, u ∈ os ↔ u < c.2.length ∧ c.2[u]? = some w)
    (hf : ∀ b, (fallback b).1.Sound (listPrevIdx (argWires c) (· == w) k)) :
    (match (if k ≤ off then (PrevResult.miss, rem)
            else argPrevList (fun b u => opPrev b u (k - off)) rem os) with
     | (.hit j, b) => (PrevResult.hit (off + j), b)
     | (.unknown, b) => (PrevResult.unknown, b)
     | (.miss, b) => fallback b).1.Sound
      (listPrevIdx (argWires c ++ l.map (compCodeWire n c)) (· == w) k) := by
  rw [listPrevIdx_append, hlen]
  by_cases hk : k ≤ off
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact hf rem
  · rw [ite_eq_right hk, ite_eq_right hk, listPrevIdx_comp l hw hos]
    have hleft (b) := hf b
    simp only [listPrevIdx_of_le (show (argWires c).length ≤ k by omega), hlen] at hleft
    exact PrevResult.sound_fallback (argPrevList_sound (fun b u => hop b u (k - off)) rem os)
      hleft

private theorem codeBounded_appendCode {n : ℕ} {c d : List (Op × List ℕ) × List ℕ}
    (hc : CodeBounded n c) (hd : CodeBounded n d) : CodeBounded n (Circuit.appendCode n c d) := by
  constructor
  · intro w hw
    rw [argWires_appendCode, List.mem_append, List.mem_map] at hw
    rw [length_appendCode]
    rcases hw with hw | ⟨u, hu, rfl⟩
    · have := hc.1 w hw; omega
    · have := hd.1 u hu; unfold shiftCodeWire; split_ifs <;> omega
  · intro w hw
    rw [Circuit.appendCode, List.mem_append, List.mem_map] at hw
    rw [length_appendCode]
    rcases hw with hw | ⟨u, hu, rfl⟩
    · have := hc.2 w hw; omega
    · have := hd.2 u hu; unfold shiftCodeWire; split_ifs <;> omega

private theorem codeBounded_compCode {n : ℕ} {d c : List (Op × List ℕ) × List ℕ}
    (hc : CodeBounded n c) (hd : CodeBounded c.2.length d) :
    CodeBounded n (Circuit.compCode n d c) := by
  constructor
  · intro w hw
    rw [argWires_compCode, List.mem_append, List.mem_map] at hw
    rw [length_compCode]
    rcases hw with hw | ⟨u, hu, rfl⟩
    · have := hc.1 w hw; omega
    · have := hd.1 u hu
      unfold compCodeWire
      split_ifs with huc
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huc, Option.getD_some]
        have := hc.2 _ (List.getElem_mem huc); omega
      · omega
  · intro w hw
    simp only [Circuit.compCode, List.mem_map] at hw
    rw [length_compCode]
    obtain ⟨u, hu, rfl⟩ := hw
    have := hd.2 u hu
    unfold compCodeWire
    split_ifs with huc
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huc, Option.getD_some]
      have := hc.2 _ (List.getElem_mem huc); omega
    · omega

private theorem codeBounded_dagBalancedRange {n : ℕ} {opc unit : List (Op × List ℕ) × List ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} (hOp : CodeBounded (opc.2.length + opc.2.length) opc) :
    ∀ len, 0 < len → ∀ lo,
      (∀ t, lo ≤ t → t < lo + len → CodeBounded n (B t) ∧ (B t).2.length = opc.2.length) →
      CodeBounded n (dagBalancedRange n opc unit B lo len) ∧
        (dagBalancedRange n opc unit B lo len).2.length = opc.2.length := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro hlen lo hB
    by_cases h1 : len = 1
    · subst h1
      rw [dagBalancedRange_one]
      exact hB lo le_rfl (by omega)
    · have hge2 : 2 ≤ len := by omega
      have hL := ih (len / 2) (by omega) (by omega) lo
        (fun t h1 h2 => hB t h1 (by omega))
      have hR := ih (len - len / 2) (by omega) (by omega) (lo + len / 2)
        (fun t h1 h2 => hB t (by omega) (by omega))
      rw [dagBalancedRange_split n opc unit B hge2]
      have hApp : CodeBounded n (Circuit.appendCode n (dagBalancedRange n opc unit B lo (len / 2))
          (dagBalancedRange n opc unit B (lo + len / 2) (len - len / 2))) :=
        codeBounded_appendCode hL.1 hR.1
      have hAppLen : (Circuit.appendCode n (dagBalancedRange n opc unit B lo (len / 2))
          (dagBalancedRange n opc unit B (lo + len / 2) (len - len / 2))).2.length =
          opc.2.length + opc.2.length := by
        rw [length_appendCode_outputs, hL.2, hR.2]
      refine ⟨codeBounded_compCode hApp (hAppLen.symm ▸ hOp), ?_⟩
      simp [Circuit.compCode]

private theorem dagBalancedRange_not_mem {n w : ℕ} {opc unit : List (Op × List ℕ) × List ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} (hwn : w < n) :
    ∀ len, 0 < len → ∀ lo,
      (∀ t, lo ≤ t → t < lo + len → w ∉ (B t).2 ∧ w ∉ argWires (B t)) →
      w ∉ argWires (dagBalancedRange n opc unit B lo len) ∧
        w ∉ (dagBalancedRange n opc unit B lo len).2 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro hlen lo hB
    by_cases h1 : len = 1
    · subst h1
      rw [dagBalancedRange_one]
      exact ⟨(hB lo le_rfl (by omega)).2, (hB lo le_rfl (by omega)).1⟩
    · have hge2 : 2 ≤ len := by omega
      have hL := ih (len / 2) (by omega) (by omega) lo (fun t h1 h2 => hB t h1 (by omega))
      have hR := ih (len - len / 2) (by omega) (by omega) (lo + len / 2)
        (fun t h1 h2 => hB t (by omega) (by omega))
      set L := dagBalancedRange n opc unit B lo (len / 2)
      set R := dagBalancedRange n opc unit B (lo + len / 2) (len - len / 2)
      have hAppOut : w ∉ (Circuit.appendCode n L R).2 := by
        rw [Circuit.appendCode, List.mem_append, List.mem_map]
        rintro (h | ⟨u, hu, heq⟩)
        · exact hL.2 h
        · rw [shiftCodeWire_eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, _, _⟩
          · exact hR.2 hu
          · omega
      have hCompW : ∀ u, compCodeWire n (Circuit.appendCode n L R) u ≠ w := by
        intro u heq
        unfold compCodeWire at heq
        split_ifs at heq with hu
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at heq
          exact hAppOut (heq ▸ List.getElem_mem hu)
        · omega
      rw [dagBalancedRange_split n opc unit B hge2]
      constructor
      · rw [argWires_compCode, argWires_appendCode, List.mem_append, List.mem_append,
          List.mem_map, List.mem_map]
        rintro ((h | ⟨u, hu, heq⟩) | ⟨u, _, heq⟩)
        · exact hL.1 h
        · rw [shiftCodeWire_eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, _, _⟩
          · exact hR.1 hu
          · omega
        · exact hCompW u heq
      · simp only [Circuit.compCode, List.mem_map]
        rintro ⟨u, _, heq⟩
        exact hCompW u heq

/-- Step-budgeted previous argument slot search over an interval `[lo, lo + len)` of a
`balanced` node. -/
def dagBalArgPrev (n : ℕ) (fam : F) (sop oop aop : ℕ)
    (opOut : ℕ → Option ℕ) (opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ) (ts : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult × ℕ
  | 0, rem, _, _, _, _ => (.unknown, rem)
  | _, 0, _, _, _, _ => (.unknown, 0)
  | balFuel + 1, rem + 1, lo, len, w, k =>
    if k = 0 then (.miss, rem)
    else if len ≤ 1 then
      (PrevResult.ofOption (listPrevIdx (argWires (DagCodeFamily.member fam lo)) (· == w) k), rem)
    else
      let mid := len / 2
      let lenR := len - mid
      let sL := dagBalSize sop fam lo mid
      let sR := dagBalSize sop fam (lo + mid) lenR
      let oL := dagBalOutputs oop fam lo mid
      let oR := dagBalOutputs oop fam (lo + mid) lenR
      let aL := dagBalArity aop fam lo mid
      let aR := dagBalArity aop fam (lo + mid) lenR
      if n + sL + sR ≤ w then
        if k ≤ aL + aR then (.miss, rem)
        else
          let res := opPrev rem (oL + oR + (w - (n + sL + sR))) (k - (aL + aR))
          (res.1.shift (aL + aR), res.2)
      else if n + sL ≤ w then
        let opRes : PrevResult × ℕ :=
          if k ≤ aL + aR then (.miss, rem)
          else
            let os := ((List.range oR).filter fun o =>
              dagBalOut n fam sop oop opOut balFuel (lo + mid) lenR o == some (w - sL)).map
              (oL + ·)
            argPrevList (fun r u => opPrev r u (k - (aL + aR))) rem os
        match opRes with
        | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
        | (.unknown, rem1) => (.unknown, rem1)
        | (.miss, rem1) =>
          if k ≤ aL then (.miss, rem1)
          else
            let rR := dagBalArgPrev n fam sop oop aop opOut opPrev ts
              balFuel rem1 (lo + mid) lenR (w - sL) (min aR (k - aL))
            (rR.1.shift aL, rR.2)
      else if n ≤ w then
        let opRes : PrevResult × ℕ :=
          if k ≤ aL + aR then (.miss, rem)
          else
            let os := (List.range oL).filter fun o =>
              dagBalOut n fam sop oop opOut balFuel lo mid o == some w
            argPrevList (fun r u => opPrev r u (k - (aL + aR))) rem os
        match opRes with
        | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
        | (.unknown, rem1) => (.unknown, rem1)
        | (.miss, rem1) =>
          dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem1 lo mid w (min k aL)
      else
        if !(ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) then (.miss, rem)
        else
          let opRes : PrevResult × ℕ :=
            if k ≤ aL + aR then (.miss, rem)
            else
              let osL := (List.range oL).filter fun o =>
                dagBalOut n fam sop oop opOut balFuel lo mid o == some w
              let osR := ((List.range oR).filter fun o =>
                dagBalOut n fam sop oop opOut balFuel (lo + mid) lenR o == some w).map (oL + ·)
              argPrevList (fun r u => opPrev r u (k - (aL + aR))) rem (osL ++ osR)
          match opRes with
          | (.hit j, rem1) => (.hit (aL + aR + j), rem1)
          | (.unknown, rem1) => (.unknown, rem1)
          | (.miss, rem1) =>
            if k ≤ aL then
              dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem1 lo mid w k
            else
              match dagBalArgPrev n fam sop oop aop opOut opPrev ts
                  balFuel rem1 (lo + mid) lenR w (min aR (k - aL)) with
              | (.hit j, rem2) => (.hit (aL + j), rem2)
              | (.unknown, rem2) => (.unknown, rem2)
              | (.miss, rem2) =>
                dagBalArgPrev n fam sop oop aop opOut opPrev ts balFuel rem2 lo mid w aL

omit [DagCodeFamilyPrev F] in
/-- Soundness of `dagBalArgPrev` on any interval `[lo, lo + len)` inside `[0, m)`. -/
theorem dagBalArgPrev_sound (n : ℕ) (fam : F) (opc unit : List (Op × List ℕ) × List ℕ)
    {opOut : ℕ → Option ℕ} {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} {ts : List ℕ} {m : ℕ}
    (hopOut : ∀ o, opOut o = opc.2[o]?)
    (hopPrev : ∀ rem u lim, (opPrev rem u lim).1.Sound (listPrevIdx (argWires opc) (· == u) lim))
    (hOpB : CodeBounded (opc.2.length + opc.2.length) opc)
    (hfamB : ∀ t < m, CodeBounded n (DagCodeFamily.member fam t) ∧
      (DagCodeFamily.member fam t).2.length = opc.2.length) :
    ∀ balFuel rem lo len w k, 0 < len → lo + len ≤ m → 2 * len ≤ 2 ^ balFuel →
      (w < n → ∀ t < m,
        (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
        t ∈ ts) →
      (dagBalArgPrev n fam opc.1.length opc.2.length (dagArity opc.1) opOut opPrev ts
        balFuel rem lo len w k).1.Sound
        (listPrevIdx (argWires (dagBalancedRange n opc unit (DagCodeFamily.member fam) lo len))
          (· == w) k)
  | 0, _, _, _, _, _, _, _, hpow, _ => absurd hpow (by rw [pow_zero]; omega)
  | _ + 1, 0, _, _, _, _, _, _, _, _ => trivial
  | balFuel + 1, rem + 1, lo, len, w, k, hlen, hloLe, hpow, hts => by
    unfold dagBalArgPrev
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0, listPrevIdx_zero]; rfl
    · rw [ite_eq_right hk0]
      by_cases hle1 : len ≤ 1
      · rw [ite_eq_left hle1]
        obtain rfl : len = 1 := by omega
        rw [dagBalancedRange_one]
        exact PrevResult.sound_ofOption _
      · rw [ite_eq_right hle1]
        have hge2 : 2 ≤ len := by omega
        have hlPos : 0 < len / 2 := by omega
        have hrPos : 0 < len - len / 2 := by omega
        have hhalves := dag_halves_le hge2 hpow
        set L := dagBalancedRange n opc unit (DagCodeFamily.member fam) lo (len / 2)
        set R := dagBalancedRange n opc unit (DagCodeFamily.member fam)
          (lo + len / 2) (len - len / 2)
        have hsL : dagBalSize opc.1.length fam lo (len / 2) = L.1.length :=
          dagBalSize_eq n fam opc unit hlPos
        have hsR : dagBalSize opc.1.length fam (lo + len / 2) (len - len / 2) = R.1.length :=
          dagBalSize_eq n fam opc unit hrPos
        have hoL : dagBalOutputs opc.2.length fam lo (len / 2) = L.2.length :=
          dagBalOutputs_eq n fam opc unit hlPos
        have hoR : dagBalOutputs opc.2.length fam (lo + len / 2) (len - len / 2) = R.2.length :=
          dagBalOutputs_eq n fam opc unit hrPos
        have haL : dagBalArity (dagArity opc.1) fam lo (len / 2) = (argWires L).length := by
          rw [dagBalArity_eq n fam opc unit hlPos, length_argWires]
        have haR : dagBalArity (dagArity opc.1) fam (lo + len / 2) (len - len / 2) =
            (argWires R).length := by
          rw [dagBalArity_eq n fam opc unit hrPos, length_argWires]
        have hLB : CodeBounded n L ∧ L.2.length = opc.2.length :=
          codeBounded_dagBalancedRange hOpB (len / 2) hlPos lo
            (fun t h1 h2 => hfamB t (by omega))
        have hRB : CodeBounded n R ∧ R.2.length = opc.2.length :=
          codeBounded_dagBalancedRange hOpB (len - len / 2) hrPos (lo + len / 2)
            (fun t h1 h2 => hfamB t (by omega))
        have hLout : ∀ o, dagBalOut n fam opc.1.length opc.2.length opOut balFuel lo (len / 2) o =
            L.2[o]? := dagBalOut_eq n fam opc unit hopOut balFuel lo (len / 2) hlPos hhalves.1
        have hRout : ∀ o, dagBalOut n fam opc.1.length opc.2.length opOut balFuel
            (lo + len / 2) (len - len / 2) o = R.2[o]? :=
          dagBalOut_eq n fam opc unit hopOut balFuel (lo + len / 2) (len - len / 2) hrPos hhalves.2
        have ihL : ∀ rem' w' k',
            (w' < n → ∀ t < m,
              (w' ∈ (DagCodeFamily.member fam t).2 ∨ w' ∈ argWires (DagCodeFamily.member fam t)) →
              t ∈ ts) →
            (dagBalArgPrev n fam opc.1.length opc.2.length (dagArity opc.1) opOut opPrev ts
              balFuel rem' lo (len / 2) w' k').1.Sound (listPrevIdx (argWires L) (· == w') k') :=
          fun rem' w' k' hts' => dagBalArgPrev_sound n fam opc unit hopOut hopPrev hOpB hfamB
            balFuel rem' lo (len / 2) w' k' hlPos (by omega) hhalves.1 hts'
        have ihR : ∀ rem' w' k',
            (w' < n → ∀ t < m,
              (w' ∈ (DagCodeFamily.member fam t).2 ∨ w' ∈ argWires (DagCodeFamily.member fam t)) →
              t ∈ ts) →
            (dagBalArgPrev n fam opc.1.length opc.2.length (dagArity opc.1) opOut opPrev ts
              balFuel rem' (lo + len / 2) (len - len / 2) w' k').1.Sound
              (listPrevIdx (argWires R) (· == w') k') :=
          fun rem' w' k' hts' => dagBalArgPrev_sound n fam opc unit hopOut hopPrev hOpB hfamB
            balFuel rem' (lo + len / 2) (len - len / 2) w' k' hrPos (by omega) hhalves.2 hts'
        have hAppB : CodeBounded n (Circuit.appendCode n L R) := codeBounded_appendCode hLB.1 hRB.1
        have hAppLen : (argWires (Circuit.appendCode n L R)).length =
            (argWires L).length + (argWires R).length := by
          rw [argWires_appendCode, List.length_append, List.length_map]
        have hAppOutLen : (Circuit.appendCode n L R).2.length = L.2.length + R.2.length :=
          length_appendCode_outputs n L R
        have hAppSize : (Circuit.appendCode n L R).1.length = L.1.length + R.1.length :=
          length_appendCode n L R
        rw [dagBalancedRange_split n opc unit (DagCodeFamily.member fam) hge2, argWires_compCode]
        dsimp only
        rw [hsL, hsR, hoL, hoR, haL, haR]
        -- The operator creates its own gates above the two composed subcircuits.
        by_cases h1 : n + L.1.length + R.1.length ≤ w
        · rw [ite_eq_left h1]
          have hw : n + (Circuit.appendCode n L R).1.length ≤ w := by omega
          refine sound_right hAppLen (fun h => hw.not_gt (hAppB.1 w h)) ?_
            (hopPrev rem (L.2.length + R.2.length + (w - (n + L.1.length + R.1.length))) _)
          intro u _
          rw [compCodeWire_eq_iff_of_le hAppB hw, hAppSize, hAppOutLen, ← Nat.add_assoc]
        rw [ite_eq_right h1]
        have hw : w < n + (Circuit.appendCode n L R).1.length := by omega
        -- A gate of the right half can only occur on that side.
        by_cases h2 : n + L.1.length ≤ w
        · rw [ite_eq_left h2]
          refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev ?_ ?_
          · intro u
            have hleft : L.2[u]? ≠ some w :=
              fun he => h2.not_gt (hLB.1.2 w (List.mem_of_getElem? he))
            rw [appendCode_output_iff]
            simp only [map_shiftCodeWire_eq_some]
            simp [hRout, hleft, h2,
              show ¬ w < n by omega]
          · intro b
            rw [argWires_appendCode]
            refine sound_right (u := w - L.1.length) rfl (fun h => h2.not_gt (hLB.1.1 w h)) ?_ ?_
            · intro u _
              rw [shiftCodeWire_eq_iff]
              omega
            · rw [← listPrevIdx_min]
              exact ihR b _ _ (fun h => by omega)
        rw [ite_eq_right h2]
        -- A gate of the left half cannot occur in the shifted right half.
        by_cases h3 : n ≤ w
        · rw [ite_eq_left h3]
          refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev ?_ ?_
          · intro u
            rw [appendCode_output_iff]
            simp only [map_shiftCodeWire_eq_some]
            simp [hLout, h2, not_lt.mpr h3]
          · intro b
            rw [argWires_appendCode, listPrevIdx_append_left]
            · exact ihL b w _ (fun h => by omega)
            · rintro h
              obtain ⟨u, _, he⟩ := List.mem_map.mp h
              rw [shiftCodeWire_eq_iff] at he
              omega
        rw [ite_eq_right h3]
        -- Shared inputs can occur on both sides. Check the support before recursing.
        have hwn : w < n := lt_of_not_ge h3
        by_cases hany : ts.any (fun t => decide (lo ≤ t ∧ t < lo + len)) = true
        · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine sound_op_fallback (c := Circuit.appendCode n L R) hAppLen hw hopPrev ?_ ?_
          · intro u
            rw [appendCode_output_iff]
            simp only [map_shiftCodeWire_eq_some]
            simp [hLout, hRout, hwn, h2]
          · intro b
            rw [argWires_appendCode, listPrevIdx_append]
            by_cases hk : k ≤ (argWires L).length
            · rw [ite_eq_left hk, ite_eq_left hk]
              exact ihL b w k hts
            · rw [ite_eq_right hk, ite_eq_right hk, listPrevIdx_rename (u := w)]
              · have hR := ihR b w (min (argWires R).length (k - (argWires L).length)) hts
                rw [listPrevIdx_min] at hR
                exact PrevResult.sound_fallback hR (fun b' => ihL b' w (argWires L).length hts)
              · intro u _
                rw [shiftCodeWire_eq_iff]
                omega
        · simp only [Bool.eq_false_iff.mpr hany, Bool.not_false, ↓reduceIte]
          have hnoMem (t) (ht : lo ≤ t) (hl : t < lo + len) :
              w ∉ (DagCodeFamily.member fam t).2 ∧ w ∉ argWires (DagCodeFamily.member fam t) := by
            rw [← not_or]
            exact fun h => hany (List.any_eq_true.mpr
              ⟨t, hts hwn t (by omega) h, decide_eq_true ⟨ht, hl⟩⟩)
          have hnot := (dagBalancedRange_not_mem (opc := opc) (unit := unit) hwn len hlen lo
            hnoMem).1
          rw [dagBalancedRange_split n opc unit (DagCodeFamily.member fam) hge2,
            argWires_compCode] at hnot
          exact listPrevIdx_eq_none_of_all_false fun x hx =>
            beq_eq_false_iff_ne.mpr fun e => hnot (e ▸ hx)

/-- Step-budgeted search for the largest argument slot `< k` of node `i` reading wire `w`. -/
def argPrevDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (outFuel budget : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → PrevResult × ℕ
  | 0, rem, _, _, _ => (.unknown, rem)
  | _, 0, _, _, _ => (.unknown, 0)
  | fuel + 1, rem + 1, i, w, k =>
    if k = 0 then (.miss, rem)
    else match D.nodes[i]? with
    | none => (.miss, rem)
    | some (.leaf _ cd) =>
      (PrevResult.ofOption (listPrevIdx (argWires cd) (· == w) k), rem)
    | some (.gen _ fam t) =>
      (PrevResult.ofOption (listPrevIdx (argWires (DagCodeFamily.member fam t)) (· == w) k), rem)
    | some (.wire ..) | some (.subst ..) => (.miss, rem)
    | some (.propagate count) => (PrevResult.ofOption (dagPropagatePrev count w k), rem)
    | some (.append n c d) =>
      let Ac := K.arity c
      let sc := K.size c
      if n ≤ w ∧ w < n + sc then
        D.argPrevDesc K AG outFuel budget fuel rem c w (min k Ac)
      else if n + sc ≤ w then
        if k ≤ Ac then (.miss, rem)
        else
          let res := D.argPrevDesc K AG outFuel budget fuel rem d (w - sc) (k - Ac)
          (res.1.shift Ac, res.2)
      else
        if k ≤ Ac then D.argPrevDesc K AG outFuel budget fuel rem c w k
        else
          match D.argPrevDesc K AG outFuel budget fuel rem d w (k - Ac) with
          | (.hit j, rem1) => (.hit (Ac + j), rem1)
          | (.unknown, rem1) => (.unknown, rem1)
          | (.miss, rem1) => D.argPrevDesc K AG outFuel budget fuel rem1 c w Ac
    | some (.parallel n p a b) =>
      let Aa := K.arity a
      let sa := K.size a
      if w < n then D.argPrevDesc K AG outFuel budget fuel rem a w (min k Aa)
      else if w < n + p then
        if k ≤ Aa then (.miss, rem)
        else
          let res := D.argPrevDesc K AG outFuel budget fuel rem b (w - n) (k - Aa)
          (res.1.shift Aa, res.2)
      else if w < n + p + sa then
        D.argPrevDesc K AG outFuel budget fuel rem a (w - p) (min k Aa)
      else
        if k ≤ Aa then (.miss, rem)
        else
          let res := D.argPrevDesc K AG outFuel budget fuel rem b (w - n - sa) (k - Aa)
          (res.1.shift Aa, res.2)
    | some (.replicate n m c) =>
      let Ac := K.arity c
      let sc := K.size c
      if Ac = 0 ∨ m = 0 then (.miss, rem)
      else if w < m * n then
        if n = 0 then (.miss, rem)
        else
          let q := w / n
          let u := w % n
          if k ≤ q * Ac then (.miss, rem)
          else
            let res := D.argPrevDesc K AG outFuel budget fuel rem c u (min Ac (k - q * Ac))
            (res.1.shift (q * Ac), res.2)
      else
        if sc = 0 then (.miss, rem)
        else
          let q := (w - m * n) / sc
          let u := n + (w - m * n) % sc
          if m ≤ q ∨ k ≤ q * Ac then (.miss, rem)
          else
            let res := D.argPrevDesc K AG outFuel budget fuel rem c u (min Ac (k - q * Ac))
            (res.1.shift (q * Ac), res.2)
    | some (.pi n m fam) =>
      if n ≤ w then
        let g := w - n
        if g < memberSizeSum fam m then
          let t := dagLocate (memberSizeSum fam) m g
          let aOff := memberAritySum fam t
          let sOff := memberSizeSum fam t
          if k ≤ aOff then (.miss, rem)
          else
            let mem := DagCodeFamily.member fam t
            let lim := min (dagArity mem.1) (k - aOff)
            (PrevResult.ofOption ((listPrevIdx (argWires mem) (· == w - sOff) lim).map (aOff + ·)),
              rem)
        else (.miss, rem)
      else
        let ts := (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)
        let res := maxOptList (ts.map fun t =>
          let aOff := memberAritySum fam t
          if k ≤ aOff then none
          else
            let mem := DagCodeFamily.member fam t
            (listPrevIdx (argWires mem) (· == w) (min (dagArity mem.1) (k - aOff))).map
              (aOff + ·))
        (PrevResult.ofOption res, rem)
    | some (.comp n d c) =>
      let Ac := K.arity c
      let sc := K.size c
      let oc := K.outputCount c
      if n + sc ≤ w then
        if k ≤ Ac then (.miss, rem)
        else
          let res := D.argPrevDesc K AG outFuel budget fuel rem d (oc + (w - (n + sc))) (k - Ac)
          (res.1.shift Ac, res.2)
      else if k ≤ Ac then
        D.argPrevDesc K AG outFuel budget fuel rem c w k
      else
        match D.outPreimagesDesc K AG fuel c w with
        | some [] => D.argPrevDesc K AG outFuel budget fuel rem c w Ac
        | some os =>
          match argPrevList (fun r o => D.argPrevDesc K AG outFuel budget fuel r d o (k - Ac))
              rem os with
          | (.hit j, rem1) => (.hit (Ac + j), rem1)
          | (.unknown, rem1) => (.unknown, rem1)
          | (.miss, rem1) => D.argPrevDesc K AG outFuel budget fuel rem1 c w Ac
        | none =>
          let sup := D.outSupportDesc K fuel c w
          match D.argPrevPredDesc K AG outFuel fuel budget d [.out c none] w sup.1 sup.2 (k - Ac)
          with
          | .hit j => (.hit (Ac + j), rem)
          | .unknown => (.unknown, rem)
          | .miss => D.argPrevDesc K AG outFuel budget fuel rem c w Ac
    | some (.balanced n op unit m fam) =>
      if m = 0 then D.argPrevDesc K AG outFuel budget fuel rem unit w k
      else
        let ts := if w < n then (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m) else []
        dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
          (D.outDesc K outFuel op)
          (fun r u lim => D.argPrevDesc K AG outFuel budget fuel r op u lim)
          ts (dagBalFuel m) rem 0 m w k

/-- Soundness of `Dag.argPrevDesc`: every `hit` and `miss` matches `listPrevIdx` over
`argWires (D.code i)`. -/
theorem argPrevDesc_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (outFuel budget : ℕ) :
    ∀ fuel rem i, i < fuel → fuel ≤ outFuel → ∀ w k,
      (D.argPrevDesc K D.allGates outFuel budget fuel rem i w k).1.Sound
        (listPrevIdx (argWires (D.code i)) (· == w) k)
  | 0, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ + 1, 0, _, _, _, _, _ => trivial
  | fuel + 1, rem + 1, i, hi, hfo, w, k => by
    have ih : ∀ rem' j, j < i → ∀ w' k',
        (D.argPrevDesc K D.allGates outFuel budget fuel rem' j w' k').1.Sound
          (listPrevIdx (argWires (D.code j)) (· == w') k') :=
      fun rem' j hj => argPrevDesc_sound hD hB hK outFuel budget fuel rem' j (by omega) (by omega)
    unfold argPrevDesc
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0, listPrevIdx_zero]; rfl
    · rw [ite_eq_right hk0]
      rcases hx : D.nodes[i]? with _ | x
      · rw [D.code_of_getElem?_eq_none hx]
        exact listPrevIdx_eq_none_of_all_false fun _ h => by simp at h
      · have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
        rw [hD.code_eq hx]
        cases x with
        | leaf _ _ => exact PrevResult.sound_ofOption _
        | gen _ _ _ => exact PrevResult.sound_ofOption _
        | wire _ _ _ => simp [DagNode.eval, PrevResult.Sound, listPrevIdx]
        | subst _ _ _ => simp [DagNode.eval, argWires, PrevResult.Sound, listPrevIdx]
        | propagate count =>
          simp only [DagNode.eval, listPrevIdx_dagPropagateCode]
          exact PrevResult.sound_ofOption _
        | append n c d =>
          have hc := hlt c (by simp [DagNode.children])
          have hd := hlt d (by simp [DagNode.children])
          obtain ⟨hcn, _⟩ := hB.2.2.1 i n c d hx
          have hBc : CodeBounded n (D.code c) := hcn ▸ hB.1 c
          have hAc := arity_eq_argWires_length hK c
          have hsc : K.size c = (D.code c).1.length := (hK c).1
          simp only [DagNode.eval, argWires_appendCode, hAc, hsc]
          by_cases h1 : n ≤ w ∧ w < n + (D.code c).1.length
          · rw [ite_eq_left h1, listPrevIdx_append_left]
            · exact ih rem c hc w _
            · rintro hw
              obtain ⟨u, _, hu⟩ := List.mem_map.mp hw
              rw [shiftCodeWire_eq_iff] at hu
              omega
          rw [ite_eq_right h1]
          by_cases h2 : n + (D.code c).1.length ≤ w
          · rw [ite_eq_left h2]
            refine sound_right rfl (fun hw => ?_) ?_ (ih rem d hd _ _)
            · exact (Nat.not_lt.mpr h2) (hBc.1 w hw)
            · intro u _
              rw [shiftCodeWire_eq_iff]
              omega
          rw [ite_eq_right h2, listPrevIdx_append]
          split
          · exact ih rem c hc w k
          · refine PrevResult.sound_fallback ?_ (fun r => ih r c hc w _)
            rw [listPrevIdx_rename (u := w)]
            · exact ih rem d hd w _
            · intro u _
              rw [shiftCodeWire_eq_iff]
              omega
        | parallel n p a b =>
          have ha := hlt a (by simp [DagNode.children])
          have hb := hlt b (by simp [DagNode.children])
          obtain ⟨han, _⟩ := hB.2.2.2.2.1 i n p a b hx
          have hBa : CodeBounded n (D.code a) := han ▸ hB.1 a
          have hAa := arity_eq_argWires_length hK a
          simp only [DagNode.eval, argWires_dagParallelCode, hAa, (hK a).1]
          -- Inputs and gates on the same side use the same child search.
          rw [dagParLeft_eq_shiftCodeWire]
          let right := shiftCodeWire (n + p) (D.code a).1.length ∘ dagParRight n p
          have leftSearch (u : ℕ) (hw : (w < n ∧ u = w) ∨
              (n + p ≤ w ∧ w < n + p + (D.code a).1.length ∧ u = w - p)) :
              (D.argPrevDesc K D.allGates outFuel budget fuel rem a u
                (min k (argWires (D.code a)).length)).1.Sound
              (listPrevIdx ((argWires (D.code a)).map (shiftCodeWire n p) ++
                (argWires (D.code b)).map right) (· == w) k) := by
            rw [listPrevIdx_append_left, List.length_map, listPrevIdx_rename (u := u)]
            · exact ih rem a ha u _
            · intro x _
              rw [shiftCodeWire_eq_iff]
              omega
            · intro hm
              obtain ⟨x, _, he⟩ := List.mem_map.mp hm
              simp only [right, Function.comp_apply, shift_dagParRight_eq_iff] at he
              omega
          have rightSearch (v : ℕ) (hw : (n ≤ w ∧ w < n + p ∧ v = w - n) ∨
              (n + p + (D.code a).1.length ≤ w ∧ v = w - n - (D.code a).1.length)) :=
            sound_right (w := w) (f := right) (k := k) (b := rem)
              (List.length_map (as := argWires (D.code a)) (shiftCodeWire n p))
              (fun hm => by
                obtain ⟨x, hmem, he⟩ := List.mem_map.mp hm
                have := hBa.1 x hmem
                rw [shiftCodeWire_eq_iff] at he
                omega)
              (fun x _ => by
                simp only [right, Function.comp_apply, shift_dagParRight_eq_iff]
                omega)
              (ih rem b hb v _)
          by_cases hw : w < n
          · rw [ite_eq_left hw]
            exact leftSearch w (.inl ⟨hw, rfl⟩)
          rw [ite_eq_right hw]
          by_cases hp : w < n + p
          · rw [ite_eq_left hp]
            exact rightSearch (w - n) (.inl ⟨le_of_not_gt hw, hp, rfl⟩)
          rw [ite_eq_right hp]
          split
          · exact leftSearch (w - p) (.inr ⟨le_of_not_gt hp, by assumption, rfl⟩)
          · exact rightSearch (w - n - (D.code a).1.length)
              (.inr ⟨le_of_not_gt (by assumption), rfl⟩)
        | replicate n m c =>
          have hc := hlt c (by simp [DagNode.children])
          have hcn : D.inputs c = n := hB.2.2.2.1 i n m c hx
          have hBc : CodeBounded n (D.code c) := hcn ▸ hB.1 c
          have hAc := arity_eq_argWires_length hK c
          have hsc : K.size c = (D.code c).1.length := (hK c).1
          simp only [DagNode.eval, argWires_replicateCode, hAc, hsc]
          set l := argWires (D.code c)
          set sc := (D.code c).1.length
          by_cases hdeg : l.length = 0 ∨ m = 0
          · rw [ite_eq_left hdeg]
            rcases hdeg with h | rfl
            · have hc : l = [] := List.length_eq_zero_iff.mp h
              simp [hc, PrevResult.Sound, listPrevIdx]
            · simp [PrevResult.Sound, listPrevIdx]
          rw [ite_eq_right hdeg]
          by_cases hw : w < m * n
          · have hn : n ≠ 0 := by rintro rfl; simp at hw
            have hq := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mpr hw
            rw [ite_eq_left hw, ite_eq_right hn,
              listPrevIdx_copies l (replicateWire n sc m) m (w / n) w (w % n) k]
            · simp only [not_le.mpr hq, false_or, l]
              split
              · rfl
              · exact PrevResult.sound_shift _ (ih rem c hc _ _)
            · intro t ht x hx
              rw [replicateWire_eq_iff (sc := sc) ht (hBc.1 x hx)]
              simp [hw, not_le.mpr hw, Nat.pos_of_ne_zero hn]
          rw [ite_eq_right hw]
          by_cases hs : sc = 0
          · rw [ite_eq_left hs]
            refine listPrevIdx_empty_blocks fun t ht x hx => ?_
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            rw [beq_eq_false_iff_ne, ne_eq, replicateWire_eq_iff (sc := sc) ht (hBc.1 u hu)]
            simp [hw, hs]
          rw [ite_eq_right hs, listPrevIdx_copies l (replicateWire n sc m) m
            ((w - m * n) / sc) w (n + (w - m * n) % sc) k]
          · split
            · rfl
            · exact PrevResult.sound_shift _ (ih rem c hc _ _)
          · intro t ht x hx
            rw [replicateWire_eq_iff (sc := sc) ht (hBc.1 x hx)]
            simp [hw, le_of_not_gt hw, Nat.pos_of_ne_zero hs]
        | pi n m fam =>
          have hfam := hB.2.2.2.2.2.2.1 i n m fam hx
          simp only [DagNode.eval, argWires_appendCodes,
            funext (DagCodeFamilySums.memberSizeSum_eq fam),
            funext (DagCodeFamilySums.memberAritySum_eq fam)]
          set B : ℕ → List ℕ := fun t =>
            (argWires (DagCodeFamily.member fam t)).map
              (shiftCodeWire n (dagPrefix (·.1.length) (DagCodeFamily.member fam) t))
          have hprefLen : ∀ t, ((List.range t).flatMap B).length =
              dagPrefix (fun c => dagArity c.1) (DagCodeFamily.member fam) t := fun t => by
            rw [List.length_flatMap]
            simp only [B, dagPrefix, List.length_map, length_argWires]
          have hBlen : ∀ t, (B t).length = dagArity (DagCodeFamily.member fam t).1 := fun t => by
            simp [B, length_argWires]
          by_cases hwn : n ≤ w
          · rw [ite_eq_left hwn]
            have locate (s : ℕ) (hs : s < m) (x : ℕ) (hx : x ∈ B s) (hit : x = w) :
                w - n < dagPrefix (·.1.length) (DagCodeFamily.member fam) m ∧
                dagLocate (dagPrefix (·.1.length) (DagCodeFamily.member fam)) m (w - n) = s := by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              exact dagLocate_of_shiftCodeWire hs hwn ((hfam s hs).1 u hu) hit
            by_cases hg : w - n < dagPrefix (·.1.length) (DagCodeFamily.member fam) m
            · rw [ite_eq_left hg]
              obtain ⟨ht, hlo, hhi⟩ := dagLocate_prefix hg
              set t := dagLocate (dagPrefix (·.1.length) (DagCodeFamily.member fam)) m (w - n)
              have hcover : ∀ s < m, s ∉ [t] → ∀ x ∈ B s, (x == w) = false :=
                fun s hs hne x hx => beq_eq_false_iff_ne.mpr fun hit =>
                  hne (List.mem_singleton.mpr (locate s hs x hx hit).2.symm)
              have hvar := listPrevIdx_flatMap_range_var B m (· == w) k [t] hcover
              rw [hvar]
              simp only [List.filter_cons, decide_eq_true ht, ↓reduceIte, List.filter_nil,
                List.map_singleton, maxOptList, maxOpt_none_right, hprefLen, hBlen]
              split
              · rfl
              · rw [listPrevIdx_rename
                    (u := w - dagPrefix (·.1.length) (DagCodeFamily.member fam) t)]
                · exact PrevResult.sound_ofOption _
                · intro u _
                  rw [shiftCodeWire_eq_iff]
                  omega
            · rw [ite_eq_right hg]
              exact listPrevIdx_empty_blocks fun s hs x hx =>
                beq_eq_false_iff_ne.mpr fun hit => hg (locate s hs x hx hit).1
          · rw [ite_eq_right hwn]
            have hcover : ∀ s < m, s ∉ DagCodeFamilyPrev.inputMembers fam n m w →
                ∀ x ∈ B s, (x == w) = false := by
              intro s hs hnot x hx
              rw [List.mem_map] at hx; obtain ⟨u, hu, rfl⟩ := hx
              rw [beq_eq_false_iff_ne]
              intro hsh
              rw [shiftCodeWire_eq_iff] at hsh
              rcases hsh with ⟨hun, rfl⟩ | ⟨_, _, _⟩
              · exact hnot (DagCodeFamilyPrev.mem_inputMembers fam n m u s hun hs (Or.inr hu))
              · omega
            have localHit (t lim) : listPrevIdx (B t) (· == w) lim =
                listPrevIdx (argWires (DagCodeFamily.member fam t)) (· == w) lim := by
              apply listPrevIdx_rename
              intro u _
              rw [shiftCodeWire_eq_iff]
              omega
            rw [listPrevIdx_flatMap_range_var B m (· == w) k _ hcover]
            simp only [hprefLen, hBlen, localHit]
            exact PrevResult.sound_ofOption _
        | comp n d c =>
          have hd := hlt d (by simp [DagNode.children])
          have hc := hlt c (by simp [DagNode.children])
          obtain ⟨hcn, hdn⟩ := hB.2.1 i n d c hx
          have hBc : CodeBounded n (D.code c) := hcn ▸ hB.1 c
          have hAc := arity_eq_argWires_length hK c
          have hsc : K.size c = (D.code c).1.length := (hK c).1
          have hoc : K.outputCount c = (D.code c).2.length := (hK c).2.1
          simp only [DagNode.eval, argWires_compCode, hAc, hsc, hoc]
          by_cases hge : n + (D.code c).1.length ≤ w
          · rw [ite_eq_left hge]
            refine sound_right rfl (fun hw => ?_) ?_ (ih rem d hd
              ((D.code c).2.length + (w - (n + (D.code c).1.length))) _)
            · exact (Nat.not_lt.mpr hge) (hBc.1 w hw)
            · exact fun _ _ => compCodeWire_eq_iff_of_le hBc hge
          · rw [ite_eq_right hge]
            rw [listPrevIdx_append]
            by_cases hk : k ≤ (argWires (D.code c)).length
            · rw [ite_eq_left hk, ite_eq_left hk]; exact ih rem c hc w k
            · rw [ite_eq_right hk, ite_eq_right hk]
              cases hpre : D.outPreimagesDesc K D.allGates fuel c w with
              | some os =>
                have hspec := outPreimagesDesc_spec hD hB hK fuel c (by omega) w os hpre
                have hDmap := listPrevIdx_comp (k := k - (argWires (D.code c)).length)
                  (argWires (D.code d)) (n := n) (lt_of_not_ge hge) hspec
                cases os with
                | nil =>
                  dsimp only
                  rw [hDmap, List.map_nil, maxOptList]
                  exact ih rem c hc w (argWires (D.code c)).length
                | cons o os' =>
                  dsimp only
                  have hLS := argPrevList_sound
                    (fun r o' => ih r d hd o' (k - (argWires (D.code c)).length)) rem (o :: os')
                  rw [← hDmap] at hLS
                  exact PrevResult.sound_fallback hLS (fun r => ih r c hc w _)
              | none =>
                dsimp only
                have test (o : ℕ) : D.evalPred K outFuel [.out c none] w o = true ↔
                    (D.code c).2[o]? = some w := by
                  rw [evalPred_out_none, outDesc_eq hD hK outFuel c (by omega)]
                  cases (D.code c).2[o]? <;> simp [evalPred]
                have hPS := argPrevPredDesc_sound hD hB hK outFuel fuel budget d (by omega)
                  (by omega) [.out c none] w (D.outSupportDesc K fuel c w).1
                  (D.outSupportDesc K fuel c w).2 (k - (argWires (D.code c)).length)
                  (fun o ho hit => outSupportDesc_spec hD hB hK fuel c w o
                    (hdn ▸ ho) ((test o).mp hit))
                rw [listPrevIdx_map]
                have agree (u : ℕ) : (compCodeWire n (D.code c) u == w) =
                    (decide (u < D.inputs d) && D.evalPred K outFuel [.out c none] w u) := by
                  rw [Bool.eq_iff_iff, beq_iff_eq, compCodeWire_eq_iff_of_lt (lt_of_not_ge hge),
                    Bool.and_eq_true, decide_eq_true_eq, test, hdn]
                rw [listPrevIdx_congr (fun u _ => agree u)]
                generalize D.argPrevPredDesc K _ _ _ _ d _ _ _ _ _ = r at hPS ⊢
                cases r with
                | unknown => trivial
                | hit j =>
                  simp only [PrevResult.Sound] at hPS
                  rw [hPS]
                  rfl
                | miss =>
                  simp only [PrevResult.Sound] at hPS
                  rw [hPS]
                  exact ih rem c hc w _
        | balanced n op unit m fam =>
          have hop := hlt op (by simp [DagNode.children])
          have hunit := hlt unit (by simp [DagNode.children])
          obtain ⟨hunitIn, hopIn, hfamB⟩ := hB.2.2.2.2.2.1 i n op unit m fam hx
          simp only [DagNode.eval]
          by_cases hm0 : m = 0
          · rw [ite_eq_left hm0]; subst hm0
            simpa [balancedCode_eq_balancedFold] using ih rem unit hunit w k
          · rw [ite_eq_right hm0, List.range_eq_range', ← dagBalancedRange, (hK op).1,
              (hK op).2.1, (hK op).2.2, length_argSlots]
            refine dagBalArgPrev_sound n fam (D.code op) (D.code unit)
              (fun o => outDesc_eq hD hK outFuel op (by omega) o)
              (fun r u lim => ih r op hop u lim)
              (hopIn ▸ hB.1 op)
              hfamB
              (dagBalFuel m) rem 0 m w k (by omega) (by omega) (two_mul_le_two_pow_dagBalFuel m)
              (fun hwn t ht hmem => by
                simp only [ite_eq_left hwn, List.mem_filter, decide_eq_true_eq]
                exact ⟨DagCodeFamilyPrev.mem_inputMembers fam n m w t hwn ht hmem, ht⟩)

/-! ### Top-level previous-consumer and last-consumer queries -/

/-- Largest consumer `< k` of node `i` reading wire `w`, using precomputed `K` and `AG`. -/
def prevConsumerWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i w k : ℕ) : PrevResult × ℕ :=
  let fuel := D.nodes.length
  let Ai := K.arity i
  let Oi := K.outputCount i
  if k ≤ Ai then D.argPrevDesc K AG fuel budget fuel rem i w k
  else
    let limOut := min (k - Ai) Oi
    if limOut = 0 then D.argPrevDesc K AG fuel budget fuel rem i w Ai
    else match D.outPreimagesDesc K AG fuel i w with
      | none => (.unknown, rem)
      | some os =>
        match maxOptList ((os.filter fun o => decide (o < limOut)).map some) with
        | some o => (.hit (Ai + o), rem)
        | none => D.argPrevDesc K AG fuel budget fuel rem i w Ai

/-- Largest consumer `< k` of node `i` reading wire `w`. -/
def prevConsumer (D : Dag WireExpr SubstExpr F) (budget rem i w k : ℕ) : PrevResult × ℕ :=
  D.prevConsumerWith D.cache D.allGates budget rem i w k

/-- Largest consumer of node `i` reading wire `w` across all arguments and outputs. -/
def lastConsumerWith (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (budget rem i w : ℕ) : PrevResult × ℕ :=
  D.prevConsumerWith K AG budget rem i w (K.arity i + K.outputCount i)

/-- Largest consumer of node `i` reading wire `w` across all arguments and outputs. -/
def lastConsumer (D : Dag WireExpr SubstExpr F) (budget rem i w : ℕ) : PrevResult × ℕ :=
  D.prevConsumer budget rem i w (D.consumerCount i)

theorem prevConsumerWith_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (budget rem i w k : ℕ) :
    (D.prevConsumerWith K D.allGates budget rem i w k).1.Sound
      (listPrevIdx (argWires (D.code i) ++ (D.code i).2) (· == w) k) := by
  unfold prevConsumerWith
  have hAi := arity_eq_argWires_length hK i
  have hOi : K.outputCount i = (D.code i).2.length := (hK i).2.1
  dsimp only; rw [hAi, hOi]
  by_cases hi : i < D.nodes.length
  · rw [listPrevIdx_append]
    by_cases hk : k ≤ (argWires (D.code i)).length
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact argPrevDesc_sound hD hB hK D.nodes.length budget D.nodes.length rem i hi le_rfl w k
    · rw [ite_eq_right hk, ite_eq_right hk]
      by_cases hlim0 : min (k - (argWires (D.code i)).length) (D.code i).2.length = 0
      · rw [ite_eq_left hlim0]
        have hOnone : listPrevIdx (D.code i).2 (· == w) (k - (argWires (D.code i)).length) = none :=
          by simp only [listPrevIdx, hlim0, List.range_zero, List.filter_nil, List.getLast?_nil]
        rw [hOnone]
        exact argPrevDesc_sound hD hB hK D.nodes.length budget D.nodes.length rem i hi le_rfl w
          (argWires (D.code i)).length
      · rw [ite_eq_right hlim0]
        cases hpre : D.outPreimagesDesc K D.allGates D.nodes.length i w with
        | none => exact trivial
        | some os =>
          have hspec := outPreimagesDesc_spec hD hB hK D.nodes.length i hi w os hpre
          rw [listPrevIdx_eq_of_mem_iff hspec]
          cases hmax : maxOptList
              ((os.filter fun o =>
                decide (o < min (k - (argWires (D.code i)).length) (D.code i).2.length)).map some)
          with
          | some o => simp only [hmax]; rfl
          | none =>
            simp only [hmax]
            exact argPrevDesc_sound hD hB hK D.nodes.length budget D.nodes.length rem i hi le_rfl w
              (argWires (D.code i)).length
  · have hnone : D.nodes[i]? = none := List.getElem?_eq_none (by omega)
    have hcode : D.code i = ([], []) := D.code_of_getElem?_eq_none hnone
    have hAi0 : (argWires (D.code i)).length = 0 := by simp [hcode]
    have hOi0 : (D.code i).2.length = 0 := by simp [hcode]
    have hargMiss : ∀ k', (D.argPrevDesc K D.allGates D.nodes.length budget D.nodes.length
        rem i w k').1.Sound none := fun k' => by
      cases hlen : D.nodes.length with
      | zero => exact trivial
      | succ f =>
        cases rem with
        | zero => exact trivial
        | succ r =>
          unfold argPrevDesc
          split_ifs
          · rfl
          · rw [hnone]; rfl
    have htarget : listPrevIdx (argWires (D.code i) ++ (D.code i).2) (· == w) k = none := by
      simp [hcode, listPrevIdx]
    rw [htarget, hAi0, hOi0]
    split_ifs
    · exact hargMiss k
    · exact hargMiss 0
    · omega

theorem prevConsumer_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (budget rem i w k : ℕ) :
    (D.prevConsumer budget rem i w k).1.Sound
      (listPrevIdx (argWires (D.code i) ++ (D.code i).2) (· == w) k) :=
  prevConsumerWith_sound hD hB D.cache_valid budget rem i w k

theorem lastConsumerWith_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) (budget rem i w : ℕ) :
    (D.lastConsumerWith K D.allGates budget rem i w).1.Sound
      (listPrevIdx (argWires (D.code i) ++ (D.code i).2) (· == w)
        (argWires (D.code i) ++ (D.code i).2).length) := by
  have hlen : K.arity i + K.outputCount i = (argWires (D.code i) ++ (D.code i).2).length := by
    rw [List.length_append, arity_eq_argWires_length hK, (hK i).2.1]
  rw [lastConsumerWith, hlen]
  exact prevConsumerWith_sound hD hB hK budget rem i w _

theorem lastConsumer_sound {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (budget rem i w : ℕ) :
    (D.lastConsumer budget rem i w).1.Sound
      (listPrevIdx (argWires (D.code i) ++ (D.code i).2) (· == w)
        (argWires (D.code i) ++ (D.code i).2).length) :=
  lastConsumerWith_sound hD hB D.cache_valid budget rem i w

end Dag

end Cslib.Circuits.Boolean

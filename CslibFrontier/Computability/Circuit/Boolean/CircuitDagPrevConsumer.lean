/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagWireSort
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup
import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap

/-!
# Previous and last consumer queries on a `Dag`

To reconstruct the fanout chain links (`PairSweep.upstream`) and terminal port locations of a
circuit realized by a `Dag` without building its code, we need, for a wire `w` and consumer bound
`k`, the largest consumer `k' < k` reading `w`.

Argument wires of a raw code `cd` form the flat list `argWires cd := cd.1.flatMap Prod.snd`, and
consumer `k` reads `(argWires cd ++ cd.2)[k]?`. We compute the largest index `< k` matching `w`
in three cooperating descents:

* `Dag.allGates`: a cached Boolean table marking nodes whose every output is a gate wire (`≥ n`).
  When the later child `d` of `comp n d c` has `allGates d = true`, no output of `comp` can carry
  a wire of `c`; when the earlier child `c` has `allGates c = true`, `d` reads no input wire of
  `comp` at all.
* `Dag.outPreimagesDesc`: exact output preimage enumeration for bounded-fanout wires, returning
  `none` when hitting a shared constant gate of a `.subst` node.
* `Dag.argPrevPredDesc` and `Dag.argPrevDesc`: return a `PrevResult` (`hit j`, `miss`, or
  `unknown`), using a sound support interval `[lo, hi)` and a fallback budget on `parallel` nodes
  to answer constant-wire queries in `O(|nodes| ^ (budget + 1))` calls while guaranteeing that
  every `hit` and `miss` is unconditionally exact.

## Main definitions

* `argWires`, `listPrevIdx`: semantic flat wire list and previous-index specification.
* `CodeBounded`, `Dag.WiresBounded`: wire-range invariant satisfied by every typed `Circuit.code`.
* `DagCodeFamilyPrev`: preimage/all-gates interface for code families (`pi` and `balanced`).
* `PrevResult`, `Dag.allGates`, `Dag.outSupportDesc`, `Dag.outPreimagesDesc`,
  `Dag.argPrevPredDesc`, `Dag.argPrevDesc`, `Dag.prevConsumer`, `Dag.lastConsumer`.

## Main results

* `Dag.consumerWire_eq_allWires`: `consumerWire` reads `argWires (D.code i) ++ (D.code i).2`.
* `Dag.allGates_spec`, `Dag.outSupportDesc_spec`, `Dag.outPreimagesDesc_spec`.
* `Dag.argPrevPredDesc_sound`, `Dag.argPrevDesc_sound`, `Dag.prevConsumer_sound`,
  `Dag.lastConsumer_sound`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit Cslib.Algorithms.Lean

@[simp] theorem WireExpr.wire_eq_eval (f : WireExpr) (j : ℕ) :
    DagWireMap.wire f j = f.eval j := rfl

/-- The number of inputs of a DAG node, with zero for missing nodes. -/
def Dag.inputs {W S F : Type*} (D : Dag W S F) (i : ℕ) : ℕ :=
  (D.nodes[i]?.map DagNode.inputs).getD 0

theorem Dag.inputs_of_getElem? {W S F : Type*} (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) : D.inputs i = x.inputs := by
  rw [inputs, h]
  rfl

/-- Locate the block containing position `x` among `k` blocks with prefix sums `S`. -/
def dagLocate (S : ℕ → ℕ) (k x : ℕ) : ℕ :=
  lowerBound (fun j => decide (S (j + 1) ≤ x)) 0 (k - 1)

/-- The prefix interval containing an in-range entry. -/
theorem Dag.dagLocate_prefix {q : List (Op × List ℕ) × List ℕ → ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} {k x : ℕ} (hx : x < dagPrefix q B k) :
    dagLocate (dagPrefix q B) k x < k ∧ dagPrefix q B (dagLocate (dagPrefix q B) k x) ≤ x ∧
      x < dagPrefix q B (dagLocate (dagPrefix q B) k x + 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h, dagPrefix] at hx
  obtain ⟨_, hj, hl, hr⟩ := lowerBound_bracket (fun t => dagPrefix q B t ≤ x)
    (Nat.zero_le (k - 1)) (by simp [dagPrefix]) (by simpa [Nat.sub_add_cancel hk] using hx)
  exact ⟨Nat.lt_of_le_pred hk hj, hl, lt_of_not_ge hr⟩

private theorem familyOutput (n : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) {k i j : ℕ}
    (hj : j < k) (hlo : dagPrefix (·.2.length) B j ≤ i)
    (hhi : i < dagPrefix (·.2.length) B (j + 1)) :
    (Circuit.appendCodes n ((List.range k).map B)).2[i]? =
      ((B j).2[i - dagPrefix (·.2.length) B j]?).map
        (shiftCodeWire n (dagPrefix (·.1.length) B j)) := by
  have hmem : ((List.range k).map B)[j]'(by simpa using hj) = B j := by simp
  simpa only [hmem, dagPrefix] using!
    (getElem?_appendCodes_snd n (isCodePrefix_range B k Prod.fst)
      (isCodePrefix_range B k Prod.snd) i).1 j (by simpa using hj) hlo hhi

/-! ### Flat argument wires and previous-index specification -/

/-- All gate argument wires of a raw code, in gate-by-gate operand order. -/
def argWires (cd : List (Op × List ℕ) × List ℕ) : List ℕ :=
  cd.1.flatMap Prod.snd

@[simp] theorem length_argWires (cd : List (Op × List ℕ) × List ℕ) :
    (argWires cd).length = dagArity cd.1 := by
  simp [argWires, dagArity, List.length_flatMap]

@[simp] theorem argWires_nil_fst (outs : List ℕ) : argWires ([], outs) = [] := rfl

@[simp] theorem argWires_cons_fst (x : Op × List ℕ) (xs : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (x :: xs, outs) = x.2 ++ argWires (xs, outs) := rfl

theorem argWires_append_fst (l₁ l₂ : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l₁ ++ l₂, outs) = argWires (l₁, []) ++ argWires (l₂, []) := by
  simp [argWires, List.flatMap_append]

theorem argWires_map_dagRelabel (f : ℕ → ℕ) (l : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l.map (dagRelabel f), outs) = (argWires (l, [])).map f := by
  simp [argWires, dagRelabel, List.flatMap_map, List.map_flatMap]

theorem argWires_compCode (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.compCode n d c) = argWires c ++ (argWires d).map (compCodeWire n c) := by
  simp only [Circuit.compCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

theorem argWires_appendCode (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCode n c d) =
      argWires c ++ (argWires d).map (shiftCodeWire n c.1.length) := by
  simp only [Circuit.appendCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

theorem argWires_dagParallelCode (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    argWires (parallelCode n p a b) =
      (argWires a).map (dagParLeft n p) ++
        (argWires b).map (shiftCodeWire (n + p) a.1.length ∘ dagParRight n p) := by
  rw [dagParallelCode_eq, argWires_appendCode, argWires_map_dagRelabel, argWires_map_dagRelabel,
    List.length_map, List.map_map]
  rfl

theorem argWires_replicateCode (n k : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.replicateCode n k c) =
      (List.range k).flatMap fun q => (argWires c).map (replicateWire n c.1.length k q) := by
  simp only [Circuit.replicateCode, argWires, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap]

theorem argWires_dagPropagateGates (count processed : ℕ) :
    argWires (dagPropagateGates count processed, []) =
      (List.range processed).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] := by
  induction processed with
  | zero => rfl
  | succ m ih =>
    rw [dagPropagateGates, argWires_append_fst, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    rfl

theorem argWires_dagPropagateCode (count : ℕ) :
    argWires (dagPropagateCode count) =
      (List.range count).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] :=
  argWires_dagPropagateGates count count

theorem argWires_appendCodes (n : ℕ) (k : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCodes n ((List.range k).map B)) =
      (List.range k).flatMap fun t =>
        (argWires (B t)).map (shiftCodeWire n (dagPrefix (·.1.length) B t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton,
      Circuit.appendCodes_append_singleton,
      argWires_appendCode, ih, List.flatMap_append, List.flatMap_singleton]
    simp [List.length_flatMap, dagPrefix, Function.comp_def]

/-- The wire read by consumer `k` of node `i` is entry `k` of
`argWires (D.code i) ++ (D.code i).2`. -/
theorem Dag.consumerWire_eq_allWires {W S F : Type} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] [DagCodeFamilySums F] {D : Dag W S F} (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.consumerWire i k = (argWires (D.code i) ++ (D.code i).2)[k]? := by
  rw [Dag.consumerWire_eq_slots hD, Dag.consumerAt_eq_slots hD, List.getElem?_append,
    List.getElem?_append, List.length_map, length_argSlots, ← dagArity, length_argWires]
  split_ifs with hk
  · change _ = (argWires ((D.code i).1, []))[k]?
    rw [argWires, getElem?_flatMap_args, List.getElem?_map]
    cases (argSlots (D.code i).1)[k]? <;> rfl
  · by_cases ho : k - dagArity (D.code i).1 < (D.code i).2.length
    · rw [List.getElem?_map, List.getElem?_range ho]
      rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
        Option.bind_none, List.getElem?_eq_none (by omega)]

/-! ### Semantic previous index in a list -/

/-- The largest index `j < min k l.length` where `P (l[j]) = true`. -/
def listPrevIdx (l : List ℕ) (P : ℕ → Bool) (k : ℕ) : Option ℕ :=
  ((List.range (min k l.length)).filter fun j => (l[j]?).any P).getLast?

/-- An optional maximum is determined by which lower bounds it reaches. -/
theorem eq_of_exists_mem_ge_iff {x y : Option ℕ}
    (h : ∀ a, (∃ i ∈ x, a ≤ i) ↔ ∃ i ∈ y, a ≤ i) : x = y := by
  cases x <;> cases y
  · rfl
  · simpa using h 0
  · simpa using h 0
  · rename_i i j
    apply congrArg some
    exact le_antisymm (by simpa using (h i).mp ⟨i, rfl, le_rfl⟩)
      (by simpa using (h j).mpr ⟨j, rfl, le_rfl⟩)

/-- A lower bound on the last hit is witnessed by any matching slot above that
bound. This avoids choosing a last hit separately in every block of a circuit. -/
theorem exists_mem_listPrevIdx_iff {l : List ℕ} {P : ℕ → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx l P k, a ≤ i) ↔
      ∃ j, a ≤ j ∧ j < min k l.length ∧ ∃ w, l[j]? = some w ∧ P w = true := by
  unfold listPrevIdx
  let xs := (List.range (min k l.length)).filter fun m => (l[m]?).any P
  have mem (j : ℕ) : j ∈ xs ↔ j < min k l.length ∧ ∃ w, l[j]? = some w ∧ P w = true := by
    simp [xs, Option.any_eq_true]
  constructor
  · rintro ⟨i, hi, hai⟩
    exact ⟨i, hai, (mem i).mp (List.mem_of_getLast? hi)⟩
  · rintro ⟨j, haj, hj⟩
    have hm := (mem j).mpr hj
    have hs : xs.Pairwise (· ≤ ·) := (List.pairwise_lt_range.filter _).imp Nat.le_of_lt
    exact ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hm),
      haj.trans (hs.rel_getLast hm)⟩

theorem listPrevIdx_eq_none_iff {l : List ℕ} {P : ℕ → Bool} {k : ℕ} :
    listPrevIdx l P k = none ↔
      ∀ j < min k l.length, ∀ w, l[j]? = some w → P w = false := by
  have h := not_congr (exists_mem_listPrevIdx_iff (l := l) (P := P) (k := k) (a := 0))
  cases he : listPrevIdx l P k <;> simpa [he] using h

theorem listPrevIdx_eq_some_iff {l : List ℕ} {P : ℕ → Bool} {k j : ℕ} :
    listPrevIdx l P k = some j ↔
      j < min k l.length ∧ (∃ w, l[j]? = some w ∧ P w = true) ∧
        ∀ j', j < j' → j' < min k l.length → ∀ w, l[j']? = some w → P w = false := by
  constructor
  · intro heq
    have bound (i) (hi : i < min k l.length) (w) (hw : l[i]? = some w)
        (hP : P w = true) : i ≤ j := by
      have h := (exists_mem_listPrevIdx_iff (P := P)).mpr ⟨i, le_rfl, hi, w, hw, hP⟩
      simpa [heq] using h
    obtain ⟨i, hji, hi, w, hw, hP⟩ := exists_mem_listPrevIdx_iff.mp ⟨j, heq, le_rfl⟩
    obtain rfl := le_antisymm hji (bound i hi w hw hP)
    exact ⟨hi, ⟨w, hw, hP⟩, fun i hij hi w hw =>
      Bool.eq_false_iff.mpr fun hP => hij.not_ge (bound i hi w hw hP)⟩
  · rintro ⟨hj, hw, hmax⟩
    apply eq_of_exists_mem_ge_iff
    intro a
    rw [exists_mem_listPrevIdx_iff]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨i, hai, hi, w, hwi, hP⟩
      exact hai.trans (le_of_not_gt fun h => by simpa [hP] using hmax i h hi w hwi)
    · exact fun h => ⟨j, h, hj, hw⟩

theorem listPrevIdx_congr {l : List ℕ} {P Q : ℕ → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = Q x) : listPrevIdx l P k = listPrevIdx l Q k := by
  unfold listPrevIdx
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hjlt : j < l.length := lt_of_lt_of_le (List.mem_range.1 hj) (Nat.min_le_right _ _)
  simp [List.getElem?_eq_getElem hjlt, h l[j] (List.getElem_mem hjlt)]

theorem listPrevIdx_map (f : ℕ → ℕ) (l : List ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx (l.map f) P k = listPrevIdx l (fun x => P (f x)) k := by
  unfold listPrevIdx
  rw [List.length_map]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hjlt : j < l.length := lt_of_lt_of_le (List.mem_range.1 hj) (Nat.min_le_right _ _)
  simp [List.getElem?_eq_getElem hjlt]

theorem listPrevIdx_eq_none_of_all_false {l : List ℕ} {P : ℕ → Bool} {k : ℕ}
    (h : ∀ x ∈ l, P x = false) : listPrevIdx l P k = none :=
  listPrevIdx_eq_none_iff.2 fun _ _ w hw => h w (List.mem_of_getElem? hw)

theorem listPrevIdx_min (l : List ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx l P (min l.length k) = listPrevIdx l P k := by
  simp [listPrevIdx, min_comm]

theorem listPrevIdx_of_le {l : List ℕ} {P : ℕ → Bool} {k : ℕ} (h : l.length ≤ k) :
    listPrevIdx l P k = listPrevIdx l P l.length := by
  simp [listPrevIdx, Nat.min_eq_right h]

/-- A hit in an append comes from either side. Right-hand indices are local,
so both the lower bound and the cutoff move by the length of the left list. -/
theorem exists_mem_listPrevIdx_append_iff {l r : List ℕ} {P : ℕ → Bool} {k a : ℕ} :
    (∃ i ∈ listPrevIdx (l ++ r) P k, a ≤ i) ↔
      (∃ i ∈ listPrevIdx l P k, a ≤ i) ∨
      ∃ i ∈ listPrevIdx r P (k - l.length), a - l.length ≤ i := by
  simp only [exists_mem_listPrevIdx_iff, List.length_append]
  constructor
  · rintro ⟨i, hai, hi, w, hw, hP⟩
    by_cases h : i < l.length
    · rw [List.getElem?_append_left h] at hw
      exact Or.inl ⟨i, hai, by omega, w, hw, hP⟩
    · rw [List.getElem?_append_right (by omega)] at hw
      exact Or.inr ⟨i - l.length, by omega, by omega, w, hw, hP⟩
  · rintro (⟨i, hai, hi, w, hw, hP⟩ | ⟨i, hai, hi, w, hw, hP⟩)
    · exact ⟨i, hai, by omega, w, (List.getElem?_append_left (by omega)).trans hw, hP⟩
    · refine ⟨l.length + i, by omega, by omega, w, ?_, hP⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hw]

theorem listPrevIdx_append (l₁ l₂ : List ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx (l₁ ++ l₂) P k =
      if k ≤ l₁.length then listPrevIdx l₁ P k
      else match listPrevIdx l₂ P (k - l₁.length) with
        | some j => some (l₁.length + j)
        | none => listPrevIdx l₁ P l₁.length := by
  apply eq_of_exists_mem_ge_iff
  intro a
  rw [exists_mem_listPrevIdx_append_iff]
  by_cases hk : k ≤ l₁.length
  · simp [hk, Nat.sub_eq_zero_of_le hk, listPrevIdx]
  · rw [ite_eq_right hk, listPrevIdx_of_le (le_of_not_ge hk)]
    cases he : listPrevIdx l₂ P (k - l₁.length) with
    | none => simp
    | some j =>
      have h : (∃ i ∈ listPrevIdx l₁ P l₁.length, a ≤ i) → a ≤ l₁.length + j := by
        rw [exists_mem_listPrevIdx_iff]
        rintro ⟨i, hai, hi, _⟩
        omega
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Nat.sub_le_iff_le_add']
      exact or_iff_right_of_imp h

theorem listPrevIdx_zero (l : List ℕ) (P : ℕ → Bool) : listPrevIdx l P 0 = none := by
  simp [listPrevIdx]

theorem listPrevIdx_singleton (x : ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx [x] P k = if 0 < k ∧ P x = true then some 0 else none := by
  cases k with
  | zero => simp [listPrevIdx]
  | succ k => cases hP : P x <;> simp [listPrevIdx, hP]

/-- Maximum of two optional indices. -/
def maxOpt : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

theorem exists_mem_maxOpt_iff {x y : Option ℕ} {a : ℕ} :
    (∃ i ∈ maxOpt x y, a ≤ i) ↔ (∃ i ∈ x, a ≤ i) ∨ ∃ i ∈ y, a ≤ i := by
  cases x <;> cases y <;> simp [maxOpt, le_max_iff]

theorem listPrevIdx_or (l : List ℕ) (P Q : ℕ → Bool) (k : ℕ) :
    listPrevIdx l (fun x => P x || Q x) k = maxOpt (listPrevIdx l P k) (listPrevIdx l Q k) := by
  apply eq_of_exists_mem_ge_iff
  intro a
  simp only [exists_mem_maxOpt_iff, exists_mem_listPrevIdx_iff, Bool.or_eq_true,
    and_or_left, exists_or]

/-- Maximum over a list of optional indices. -/
def maxOptList : List (Option ℕ) → Option ℕ
  | [] => none
  | x :: xs => maxOpt x (maxOptList xs)

theorem exists_mem_maxOptList_map_iff {xs : List ℕ} {f : ℕ → Option ℕ} {a : ℕ} :
    (∃ i ∈ maxOptList (xs.map f), a ≤ i) ↔ ∃ t ∈ xs, ∃ i ∈ f t, a ≤ i := by
  induction xs with
  | nil => simp [maxOptList]
  | cons x xs ih =>
    rw [List.map_cons, maxOptList, exists_mem_maxOpt_iff, ih]
    simp

theorem listPrevIdx_any_mem (l : List ℕ) (os : List ℕ) (k : ℕ) :
    listPrevIdx l (fun x => decide (x ∈ os)) k =
      maxOptList (os.map fun o => listPrevIdx l (· == o) k) := by
  induction os with
  | nil =>
    simpa [maxOptList] using listPrevIdx_eq_none_of_all_false (l := l) (k := k) fun _ _ => rfl
  | cons o os ih =>
    simp only [List.map_cons, maxOptList, ← ih]
    rw [← listPrevIdx_or]
    refine listPrevIdx_congr fun x _ => ?_
    by_cases h1 : x = o <;> by_cases h2 : x ∈ os <;> simp [h1, h2]

/-! ### Wire-range invariant for raw codes -/

/-- Every argument wire and every output wire of `cd` lies below `n + cd.1.length`. -/
def CodeBounded (n : ℕ) (cd : List (Op × List ℕ) × List ℕ) : Prop :=
  (∀ w ∈ argWires cd, w < n + cd.1.length) ∧ (∀ w ∈ cd.2, w < n + cd.1.length)

/-- Every typed `Circuit.code` has bounded wires. -/
theorem codeBounded_circuit {n m : ℕ} (C : Circuit signature n m) : CodeBounded n C.code := by
  constructor
  · intro w hw
    simp only [argWires, Circuit.code, Program.code_eq_ofFn_lines, List.mem_flatMap,
      List.mem_ofFn] at hw
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hw
    simp only [Line.code, List.mem_ofFn] at hg
    obtain ⟨a, rfl⟩ := hg
    have hlt := ((C.program.lines g).wires a).toNat_lt
    simp only [Circuit.code, Program.code_eq_ofFn_lines, List.length_ofFn]
    omega
  · intro w hw
    simp only [Circuit.code, List.mem_ofFn] at hw
    obtain ⟨o, rfl⟩ := hw
    simpa [Circuit.code, Program.code_eq_ofFn_lines] using (C.outputs o).toNat_lt

/-- Well-formedness of wire ranges and child input/output arities across a `Dag`. -/
def Dag.WiresBounded {W S F : Type} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    (D : Dag W S F) : Prop :=
  (∀ i : ℕ, CodeBounded (D.inputs i) (D.code i)) ∧
  (∀ (i : ℕ) n d c, D.nodes[i]? = some (DagNode.comp n d c) →
    D.inputs c = n ∧ D.inputs d = (D.code c).2.length) ∧
  (∀ (i : ℕ) n c d, D.nodes[i]? = some (DagNode.append n c d) →
    D.inputs c = n ∧ D.inputs d = n) ∧
  (∀ (i : ℕ) n k c, D.nodes[i]? = some (DagNode.replicate n k c) → D.inputs c = n) ∧
  (∀ (i : ℕ) n p a b, D.nodes[i]? = some (DagNode.parallel n p a b) →
    D.inputs a = n ∧ D.inputs b = p) ∧
  (∀ (i : ℕ) n op unit k fam, D.nodes[i]? = some (DagNode.balanced n op unit k fam) →
    D.inputs unit = n ∧ D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      (∀ t < k, CodeBounded n (DagCodeFamily.member fam t) ∧
        (DagCodeFamily.member fam t).2.length = (D.code op).2.length)) ∧
  (∀ (i : ℕ) n k fam, D.nodes[i]? = some (DagNode.pi n k fam) →
    ∀ t < k, CodeBounded n (DagCodeFamily.member fam t)) ∧
  (∀ (i : ℕ) n m ρ, D.nodes[i]? = some (DagNode.subst n m ρ) →
    ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n)

/-! ### Family preimage interface -/

/-- Preimage and output-kind queries on a `DagCodeFamily`, used by `pi` and `balanced` nodes. -/
class DagCodeFamilyPrev (F : Type) [DagCodeFamily F] where
  /-- Members `t < k` whose code can reference input wire `w < n` (in gates or outputs). -/
  inputMembers : F → ℕ → ℕ → ℕ → List ℕ
  /-- Every member `t < k` referencing input wire `w < n` in its outputs or gate arguments is
  listed. -/
  mem_inputMembers : ∀ (fam : F) (n k w t : ℕ), w < n → t < k →
    (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
    t ∈ inputMembers fam n k w
  /-- Whether every output wire of every member `t < k` is a gate wire (`≥ n`). -/
  outputsAllGates : F → ℕ → ℕ → Bool
  /-- Soundness of `outputsAllGates`. -/
  outputsAllGates_spec : ∀ (fam : F) (n k : ℕ), outputsAllGates fam n k = true →
    ∀ t < k, ∀ w ∈ (DagCodeFamily.member fam t).2, n ≤ w

/-- List families can scan all `k` members directly. -/
instance : DagCodeFamilyPrev (List (List (Op × List ℕ) × List ℕ)) where
  inputMembers _ _ k _ := List.range k
  mem_inputMembers _ _ _ _ _ _ ht _ := List.mem_range.2 ht
  outputsAllGates l n k :=
    (List.range k).all fun t => (l.getD t ([], [])).2.all fun w => decide (n ≤ w)
  outputsAllGates_spec l n k h t ht w hw := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h t ht w hw

/-! ### Cached all-gates table -/

namespace DagNode

variable {W S F : Type} [DagCodeFamily F] [DagCodeFamilyPrev F]

/-- Conservative test: whether every output wire of this node is a gate wire (`≥ inputs`). -/
def allGatesStep (x : DagNode W S F) (get : ℕ → Bool) : Bool :=
  match x with
  | .leaf n cd => cd.2.all fun w => decide (n ≤ w)
  | .gen n fam t => (DagCodeFamily.member fam t).2.all fun w => decide (n ≤ w)
  | .comp _ d c => get d || get c
  | .append _ c d => get c && get d
  | .replicate _ _ c => get c
  | .parallel _ _ a b => get a && get b
  | .wire _ m _ => m == 0
  | .subst _ m _ => m == 0
  | .pi n k fam => DagCodeFamilyPrev.outputsAllGates fam n k
  | .balanced n op unit k fam =>
    if k = 0 then get unit
    else if k = 1 then (DagCodeFamily.member fam 0).2.all fun w => decide (n ≤ w)
    else get op
  | .propagate _ => true

theorem allGatesStep_congr (x : DagNode W S F) {g g' : ℕ → Bool}
    (h : ∀ j ∈ x.children, g j = g' j) : x.allGatesStep g = x.allGatesStep g' := by
  cases x <;> simp_all [allGatesStep, children]

end DagNode

namespace Dag

variable {W S F : Type} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyPrev F]

/-- Per-node Boolean table: `true` guarantees every output wire of node `i` is `≥ D.inputs i`. -/
def allGates (D : Dag W S F) : List Bool :=
  D.table DagNode.allGatesStep false

omit [DagWireMap W] [DagSubstMap S] in
theorem allGates_getD_eq_fold (D : Dag W S F) (i : ℕ) :
    D.allGates.getD i false = D.fold DagNode.allGatesStep false i :=
  D.getD_table DagNode.allGatesStep false i

/-- Soundness of `Dag.allGates`: if entry `i` is `true`, every output of node `i` is a gate wire. -/
theorem allGates_spec {D : Dag W S F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (i : ℕ)
    (h : D.allGates.getD i false = true) :
    ∀ w ∈ (D.code i).2, D.inputs i ≤ w := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [allGates_getD_eq_fold] at h
    rcases hx : D.nodes[i]? with _ | x
    · rw [D.fold_of_getElem?_eq_none _ _ hx] at h; cases h
    · rw [D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ => x.allGatesStep_congr] at h
      rw [hD.code_eq hx, D.inputs_of_getElem? hx]
      have ih' : ∀ j ∈ x.children, D.fold DagNode.allGatesStep false j = true →
          ∀ w ∈ (D.code j).2, D.inputs j ≤ w := fun j hj hfj =>
        ih j (hD.lt hx hj) (by rwa [allGates_getD_eq_fold])
      cases x with
      | leaf n cd =>
        simpa [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] using h
      | gen n fam t =>
        simpa [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] using h
      | comp n d c =>
        intro w hw
        simp only [DagNode.eval, Circuit.compCode, List.mem_map] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        simp only [DagNode.allGatesStep, Bool.or_eq_true] at h
        obtain ⟨hcn, hdIn⟩ := hB.2.1 i n d c hx
        rcases h with hd | hc
        · have hge := ih' d (by simp [DagNode.children]) hd u hu
          rw [hdIn] at hge
          simp only [compCodeWire, show ¬ u < (D.code c).2.length by omega, ↓reduceIte,
            DagNode.inputs]
          omega
        · have hge := ih' c (by simp [DagNode.children]) hc
          simp only [compCodeWire, DagNode.inputs]
          split_ifs with hlt
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact hcn ▸ hge _ (List.getElem_mem hlt)
          · omega
      | append n c d =>
        intro w hw
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨hcn, hdn⟩ := hB.2.2.1 i n c d hx
        simp only [DagNode.eval, Circuit.appendCode, List.mem_append, List.mem_map,
          DagNode.inputs] at hw ⊢
        rcases hw with hw | ⟨u, hu, rfl⟩
        · exact hcn ▸ ih' c (by simp [DagNode.children]) h.1 w hw
        · have := hdn ▸ ih' d (by simp [DagNode.children]) h.2 u hu
          simp [shiftCodeWire, show ¬ u < n by omega]; omega
      | replicate n k c =>
        intro w hw
        have hcn := hB.2.2.2.1 i n k c hx
        simp only [DagNode.eval, Circuit.replicateCode, List.mem_flatMap, List.mem_range,
          List.mem_map, DagNode.inputs] at hw ⊢
        obtain ⟨q, hq, u, hu, rfl⟩ := hw
        have := hcn ▸ ih' c (by simp [DagNode.children]) h u hu
        simp [replicateWire, show ¬ u < n by omega]; omega
      | parallel n p a b =>
        intro w hw
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨han, hbp⟩ := hB.2.2.2.2.1 i n p a b hx
        simp only [DagNode.eval, dagParallelCode_eq, Circuit.appendCode, List.mem_append,
          List.mem_map, DagNode.inputs] at hw ⊢
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        · have := han ▸ ih' a (by simp [DagNode.children]) h.1 u hu
          simp [dagParLeft, show ¬ u < n by omega]
        · have := hbp ▸ ih' b (by simp [DagNode.children]) h.2 v hv
          simp [dagParRight, shiftCodeWire, show ¬ v < p by omega]; omega
      | wire | subst =>
        simp only [DagNode.allGatesStep, beq_iff_eq] at h
        subst h
        simp [DagNode.eval]
      | pi n k fam =>
        intro w hw
        simp only [DagNode.eval, DagNode.inputs] at hw ⊢
        rw [List.mem_iff_getElem?] at hw
        obtain ⟨o, ho⟩ := hw
        by_cases hlt : o < dagPrefix (·.2.length) (DagCodeFamily.member fam) k
        · obtain ⟨ht, hlo, hhi⟩ := dagLocate_prefix hlt
          rw [familyOutput n _ ht hlo hhi] at ho
          simp only [Option.map_eq_some_iff] at ho
          obtain ⟨u, hu, rfl⟩ := ho
          have hge := DagCodeFamilyPrev.outputsAllGates_spec fam n k h _ ht u
            (List.mem_of_getElem? hu)
          simp [shiftCodeWire, show ¬ u < n by omega]; omega
        · rw [List.getElem?_eq_none (by
            simpa [List.length_flatMap, dagPrefix, Function.comp_def] using (not_lt.1 hlt))] at ho
          cases ho
      | balanced n op unit k fam =>
        simp only [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] at h ⊢
        obtain ⟨hunitIn, hopIn, hfam⟩ := hB.2.2.2.2.2.1 i n op unit k fam hx
        split_ifs at h with hk0 hk1
        · subst hk0
          simpa [balancedCode_eq_balancedFold, hunitIn] using
            ih' unit (by simp [DagNode.children]) h
        · subst hk1
          intro w hw
          simp only [balancedCode_eq_balancedFold, List.range_one, List.map_singleton,
            List.balancedFold_singleton, id_eq] at hw
          simp only [List.all_eq_true, decide_eq_true_eq] at h
          exact h w hw
        · intro w hw
          rw [List.range_eq_range', ← dagBalancedRange,
            dagBalancedRange_split _ _ _ _ (by omega)] at hw
          simp only [Circuit.compCode, List.mem_map] at hw
          obtain ⟨u, hu, rfl⟩ := hw
          have hge := ih' op (by simp [DagNode.children]) h u hu
          have hlen : (Circuit.appendCode n
              (dagBalancedRange n (D.code op) (D.code unit) (DagCodeFamily.member fam) 0 (k / 2))
              (dagBalancedRange n (D.code op) (D.code unit) (DagCodeFamily.member fam) (k / 2)
                (k - k / 2))).2.length = D.inputs op := by
            rw [length_appendCode_outputs, hopIn]
            congr 1
            · by_cases h1 : k / 2 = 1
              · rw [h1, dagBalancedRange_one]; exact (hfam 0 (by omega)).2
              · rw [dagBalancedRange, length_balancedCode_outputs _ _ _ (by simp; omega)]
            · by_cases h1 : k - k / 2 = 1
              · rw [h1, dagBalancedRange_one]; exact (hfam (k / 2) (by omega)).2
              · rw [dagBalancedRange, length_balancedCode_outputs _ _ _ (by simp; omega)]
          rw [compCodeWire, ite_eq_right (by rw [Nat.zero_add, hlen]; omega)]
          omega
      | propagate count =>
        intro w hw
        simp only [DagNode.eval, dagPropagateCode, List.mem_map, List.mem_range,
          DagNode.inputs] at hw ⊢
        obtain ⟨j, _, rfl⟩ := hw
        omega

end Dag

/-! ### Conservative support intervals for substitution expressions -/

/-- Conservative union of two half-open intervals `[a.1, a.2)` and `[b.1, b.2)`. -/
def intervalUnion (a b : ℕ × ℕ) : ℕ × ℕ :=
  if a.2 ≤ a.1 then b
  else if b.2 ≤ b.1 then a
  else (min a.1 b.1, max a.2 b.2)

/-- Shift a half-open interval right by `c`, keeping empty intervals empty. -/
def shiftInterval (c : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  if r.2 ≤ r.1 then (0, 0) else (c + r.1, c + r.2)

theorem mem_intervalUnion_left {a b : ℕ × ℕ} {x : ℕ} (h1 : a.1 ≤ x) (h2 : x < a.2) :
    (intervalUnion a b).1 ≤ x ∧ x < (intervalUnion a b).2 := by
  unfold intervalUnion
  split_ifs <;> omega

theorem mem_intervalUnion_right {a b : ℕ × ℕ} {x : ℕ} (h1 : b.1 ≤ x) (h2 : x < b.2) :
    (intervalUnion a b).1 ≤ x ∧ x < (intervalUnion a b).2 := by
  unfold intervalUnion
  split_ifs <;> omega

theorem mem_shiftInterval {c : ℕ} {r : ℕ × ℕ} {x : ℕ} (h1 : r.1 ≤ x) (h2 : x < r.2) :
    (shiftInterval c r).1 ≤ c + x ∧ c + x < (shiftInterval c r).2 := by
  unfold shiftInterval
  split_ifs <;> omega

namespace WireExpr

/-- Conservative interval `[lo', hi')` containing every `j < m` with `f.eval j ∈ [lo, hi)`. -/
def inputImage : WireExpr → ℕ → ℕ → ℕ → ℕ × ℕ
  | affine a b, m, lo, hi =>
    if hi ≤ lo then (0, 0)
    else if a = 0 then (if lo ≤ b ∧ b < hi then (0, m) else (0, 0))
    else if hi ≤ b then (0, 0)
    else ((lo - b) / a, min m ((hi - b + a - 1) / a))
  | digits R (affine a b) loE, m, lo, hi =>
    if hi ≤ lo then (0, 0)
    else if R = 0 ∨ a = 0 then (0, m)
    else if hi ≤ b then (0, 0)
    else
      let qLo := (lo - (b + loE.rangeBound R)) / a
      let qHi := (hi - b + a - 1) / a
      (qLo * R, min m (qHi * R))
  | cond 0 c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage (min c m) lo hi) (shiftInterval c (hiE.inputImage (m - c) lo hi))
  | _, m, lo, hi => if hi ≤ lo then (0, 0) else (0, m)

theorem inputImage_spec : ∀ (f : WireExpr) {m lo hi j : ℕ},
    j < m → lo ≤ f.eval j → f.eval j < hi →
    (f.inputImage m lo hi).1 ≤ j ∧ j < (f.inputImage m lo hi).2
  | affine a b, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [eval_affine] at hlo hhi
    simp only [inputImage]
    have hne : ¬ hi ≤ lo := by omega
    rw [ite_eq_right hne]
    split_ifs with ha hba hhb
    · exact ⟨Nat.zero_le _, hjm⟩
    · subst ha; simp at hlo hhi; omega
    · omega
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha
      refine ⟨(Nat.div_le_iff_le_mul_add_pred ha').2 (by omega), lt_min hjm ?_⟩
      have hle : j + 1 ≤ (hi - b + a - 1) / a :=
        (Nat.le_div_iff_mul_le ha').2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      omega
  | digits R (affine a b) loE, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [eval_digits, eval_affine] at hlo hhi
    simp only [inputImage]
    have hne : ¬ hi ≤ lo := by omega
    rw [ite_eq_right hne]
    split_ifs with hRa hhb
    · exact ⟨Nat.zero_le _, hjm⟩
    · omega
    · have hR : 0 < R := by omega
      have ha : 0 < a := by omega
      have hlow : loE.eval (j % R) < loE.rangeBound R := loE.eval_lt_rangeBound (Nat.mod_lt j hR)
      have hqLo : (lo - (b + loE.rangeBound R)) / a ≤ j / R := by
        apply (Nat.div_le_iff_le_mul_add_pred ha).2
        have : lo - (b + loE.rangeBound R) ≤ a * (j / R) := by omega
        omega
      have hqHi : j / R < (hi - b + a - 1) / a := by
        have hle : j / R + 1 ≤ (hi - b + a - 1) / a :=
          (Nat.le_div_iff_mul_le ha).2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
        omega
      refine ⟨?_, lt_min hjm ?_⟩
      · calc (lo - (b + loE.rangeBound R)) / a * R ≤ (j / R) * R :=
              Nat.mul_le_mul_right R hqLo
          _ ≤ j := Nat.div_mul_le_self j R
      · have hstep : j / R + 1 ≤ (hi - b + a - 1) / a := hqHi
        have hdm := Nat.div_add_mod' j R
        have hmod := Nat.mod_lt j hR
        calc j = j / R * R + j % R := by omega
          _ < (j / R + 1) * R := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ ≤ (hi - b + a - 1) / a * R := Nat.mul_le_mul_right R hstep
  | cond 0 c loE hiE, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [inputImage]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at hlo hhi
      have h := inputImage_spec loE (lt_min hc hjm) hlo hhi
      exact mem_intervalUnion_left h.1 h.2
    · have hsub : j = c + (j - c) := by omega
      rw [hsub, eval_cond_zero_add] at hlo hhi
      have h := inputImage_spec hiE (show j - c < m - c by omega) hlo hhi
      have hs := mem_shiftInterval (c := c) h.1 h.2
      rw [← hsub] at hs
      exact mem_intervalUnion_right hs.1 hs.2
  | digits R (digits ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (cond ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (comp ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | digits R (table ..) loE, m, lo, hi, j, hjm, hlo, hhi
  | cond (_ + 1) c loE hiE, m, lo, hi, j, hjm, hlo, hhi
  | comp _ _, m, lo, hi, j, hjm, hlo, hhi
  | table _, m, lo, hi, j, hjm, hlo, hhi => by
    simp only [inputImage, ite_eq_right (show ¬ hi ≤ lo by omega)]
    exact ⟨Nat.zero_le _, hjm⟩

end WireExpr

namespace SubstExpr

/-- Conservative interval `[lo, hi)` containing every `j < m` with `s.eval j = .inr b`. -/
def constSupport : SubstExpr → ℕ → Bool → ℕ × ℕ
  | inp _, _, _ => (0, 0)
  | const b', m, b => if b' = b then (0, m) else (0, 0)
  | bit .., m, _ | adv .., m, _ | bitLsb .., m, _ | advLsb .., m, _ => (0, m)
  | cond 0 c lo hi, m, b =>
    intervalUnion (lo.constSupport (min c m) b) (shiftInterval c (hi.constSupport (m - c) b))
  | cond (_ + 1) _ _ _, m, _ => (0, m)
  | bind _ _, m, _ => (0, m)

theorem constSupport_spec : ∀ (s : SubstExpr) {m j : ℕ} {b : Bool},
    j < m → s.eval j = .inr b →
    (s.constSupport m b).1 ≤ j ∧ j < (s.constSupport m b).2
  | inp _, _, _, _, _, h => by cases h
  | const b', m, j, b, hjm, h => by
    simp only [eval_const, Sum.inr.injEq] at h
    subst h
    simp [constSupport, hjm]
  | bit .., _, _, _, hjm, _ | adv .., _, _, _, hjm, _
  | bitLsb .., _, _, _, hjm, _ | advLsb .., _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩
  | cond 0 c lo hi, m, j, b, hjm, h => by
    simp only [constSupport]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at h
      have h1 := constSupport_spec lo (lt_min hc hjm) h
      exact mem_intervalUnion_left h1.1 h1.2
    · have hsub : j = c + (j - c) := by omega
      rw [hsub, eval_cond_zero_add] at h
      have h2 := constSupport_spec hi (show j - c < m - c by omega) h
      have hs := mem_shiftInterval (c := c) h2.1 h2.2
      rw [← hsub] at hs
      exact mem_intervalUnion_right hs.1 hs.2
  | cond (_ + 1) _ _ _, _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩
  | bind _ _, _, _, _, hjm, _ => ⟨Nat.zero_le _, hjm⟩

/-- Conservative interval `[lo', hi')` containing every `j < m` with `s.eval j = .inl p`
for some `p ∈ [lo, hi)`. -/
def inputImage : SubstExpr → ℕ → ℕ → ℕ → ℕ × ℕ
  | inp f, m, lo, hi => f.inputImage m lo hi
  | const _, _, _, _ | bit .., _, _, _ | adv .., _, _, _
  | bitLsb .., _, _, _ | advLsb .., _, _, _ => (0, 0)
  | cond 0 c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage (min c m) lo hi) (shiftInterval c (hiE.inputImage (m - c) lo hi))
  | cond (_ + 1) c loE hiE, m, lo, hi =>
    intervalUnion (loE.inputImage m lo hi) (shiftInterval c (hiE.inputImage m lo hi))
  | bind s t, m, lo, hi =>
    let r := t.inputImage (s.rangeBound m) lo hi
    s.inputImage m r.1 r.2

theorem inputImage_spec : ∀ (s : SubstExpr) {m lo hi j p : ℕ},
    j < m → s.eval j = .inl p → lo ≤ p → p < hi →
    (s.inputImage m lo hi).1 ≤ j ∧ j < (s.inputImage m lo hi).2
  | inp f, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [eval_inp, Sum.inl.injEq] at h
    subst h
    exact f.inputImage_spec hjm hlo hhi
  | const _, _, _, _, _, _, _, h, _, _ | bit .., _, _, _, _, _, _, h, _, _
  | adv .., _, _, _, _, _, _, h, _, _ | bitLsb .., _, _, _, _, _, _, h, _, _
  | advLsb .., _, _, _, _, _, _, h, _, _ => by cases h
  | cond 0 c loE hiE, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    by_cases hc : j < c
    · rw [eval_cond_zero_of_lt hc] at h
      have h1 := inputImage_spec loE (lt_min hc hjm) h hlo hhi
      exact mem_intervalUnion_left h1.1 h1.2
    · have hsub : j = c + (j - c) := by omega
      rw [hsub, eval_cond_zero_add] at h
      have h2 := inputImage_spec hiE (show j - c < m - c by omega) h hlo hhi
      have hs := mem_shiftInterval (c := c) h2.1 h2.2
      rw [← hsub] at hs
      exact mem_intervalUnion_right hs.1 hs.2
  | cond (R + 1) c loE hiE, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    rw [eval_cond] at h
    split_ifs at h with hc
    · have h1 := inputImage_spec loE hjm h hlo hhi
      exact mem_intervalUnion_left h1.1 h1.2
    · have hj : c ≤ j := le_trans (by omega) (Nat.mod_le j (R + 1))
      have hsub : j = c + (j - c) := by omega
      have h2 := inputImage_spec hiE (show j - c < m by omega) h hlo hhi
      have hs := mem_shiftInterval (c := c) h2.1 h2.2
      rw [← hsub] at hs
      exact mem_intervalUnion_right hs.1 hs.2
  | bind s t, m, lo, hi, j, p, hjm, h, hlo, hhi => by
    simp only [inputImage]
    rw [eval_bind] at h
    rcases hs : s.eval j with q | b <;> rw [hs] at h
    · have hq := s.lt_rangeBound hjm hs
      have h2 := inputImage_spec t hq h hlo hhi
      exact inputImage_spec s hjm hs h2.1 h2.2
    · cases h

end SubstExpr

/-! ### Output support intervals and bounded-fanout output preimages -/

namespace Dag

variable {F : Type} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-- Conservative interval `[lo, hi)` containing every output `o` of node `i` carrying wire `w`. -/
def outSupportDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, i, _ => (0, K.outputCount i)
  | fuel + 1, i, w =>
    match D.nodes[i]? with
    | some (.subst n m ρ) =>
      if w = n then ρ.constSupport m false
      else if w = n + 1 then ρ.constSupport m true
      else (0, m)
    | some (.comp n d c) =>
      match D.nodes[d]? with
      | some (.subst _ m' ρ') =>
        if w < n + K.size c then
          let r := D.outSupportDesc K fuel c w
          ρ'.inputImage m' r.1 r.2
        else (0, K.outputCount i)
      | _ => (0, K.outputCount i)
    | _ => (0, K.outputCount i)

omit [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
theorem outSupportDesc_spec {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) :
    ∀ fuel i w o, o < (D.code i).2.length → (D.code i).2[o]? = some w →
      (D.outSupportDesc K fuel i w).1 ≤ o ∧ o < (D.outSupportDesc K fuel i w).2
  | 0, i, _, o, ho, _ => ⟨Nat.zero_le _, by simp only [outSupportDesc, (hK i).2.1]; exact ho⟩
  | fuel + 1, i, w, o, ho, hwo => by
    rcases hx : D.nodes[i]? with _ | x
    · simp only [outSupportDesc, hx, (hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩
    · cases x with
      | subst n m ρ =>
        simp only [outSupportDesc, hx]
        rw [hD.code_eq hx] at ho hwo
        simp only [DagNode.eval, List.length_map, List.length_range] at ho
        simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, Option.some.injEq] at hwo
        have hinl := hB.2.2.2.2.2.2.2 i n m ρ hx o ho
        split_ifs with hwn hwn1
        · rcases hr : ρ.eval o with p | b
          · have := hinl p hr
            simp [dagSubstWire, hr] at hwo; omega
          · cases b
            · exact ρ.constSupport_spec ho hr
            · simp [dagSubstWire, hr] at hwo; omega
        · rcases hr : ρ.eval o with p | b
          · have := hinl p hr
            simp [dagSubstWire, hr] at hwo; omega
          · cases b
            · simp [dagSubstWire, hr] at hwo; omega
            · exact ρ.constSupport_spec ho hr
        · exact ⟨Nat.zero_le _, ho⟩
      | comp n d c =>
        simp only [outSupportDesc, hx]
        rcases hxd : D.nodes[d]? with _ | xd
        · simp only [(hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩
        · cases xd with
          | subst n' m' ρ' =>
            split_ifs with hlt
            · rw [hD.code_eq hx] at ho hwo
              simp only [DagNode.eval, length_compCode_outputs, getElem?_compCode_snd] at ho hwo
              rw [hD.code_eq hxd] at ho hwo
              simp only [DagNode.eval, List.length_map, List.length_range] at ho
              simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, Option.map_some,
                Option.some.injEq] at hwo
              have hdIn : n' = (D.code c).2.length := by
                have := (hB.2.1 i n d c hx).2
                rwa [D.inputs_of_getElem? hxd, DagNode.inputs] at this
              have hinl := hB.2.2.2.2.2.2.2 d n' m' ρ' hxd o ho
              rcases hr : ρ'.eval o with p | b
              · have hpn : p < (D.code c).2.length := hdIn ▸ hinl p hr
                simp only [SubstExpr.subst_eq_eval, dagSubstWire, hr, Sum.elim_inl, id_eq,
                  compCodeWire, hpn, ↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hpn, Option.getD_some] at hwo
                have hrec := outSupportDesc_spec hD hB hK fuel c w p hpn
                  (by rw [List.getElem?_eq_getElem hpn, hwo])
                exact ρ'.inputImage_spec ho hr hrec.1 hrec.2
              · simp only [SubstExpr.subst_eq_eval, dagSubstWire, hr, Sum.elim_inr,
                  compCodeWire] at hwo
                have hge : ¬ n' + (if b then 1 else 0) < (D.code c).2.length := by omega
                rw [ite_eq_right hge, ← (hK c).1] at hwo
                omega
            · simp only [(hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩
          | _ =>
            simp only [(hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩
      | _ =>
        simp only [outSupportDesc, hx, (hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩

/-! ### Bounded-fanout output preimages -/

/-- Collect optional output-preimage lists across a list of intermediate outputs. -/
def outPreimagesCollect (f : ℕ → Option (List ℕ)) : List ℕ → Option (List ℕ)
  | [] => some []
  | o :: rest =>
    match f o, outPreimagesCollect f rest with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

/-- Exact list of outputs `o < (D.code i).2.length` carrying wire `w`, or `none` if `w` hits a
shared constant gate of a `.subst` node. Uses `AG` (`D.allGates`) to skip `comp` nodes whose later
child outputs only gates. -/
def outPreimagesDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, i, w =>
    match D.nodes[i]? with
    | none => some []
    | some (.leaf _ cd) =>
      some ((List.range cd.2.length).filter fun o => cd.2[o]? == some w)
    | some (.gen _ fam t) =>
      let outs := (DagCodeFamily.member fam t).2
      some ((List.range outs.length).filter fun o => outs[o]? == some w)
    | some (.wire _ m f) => some (f.preimages w m)
    | some (.subst n m ρ) =>
      if w < n then some (ρ.preimages w m) else none
    | some (.propagate count) =>
      if 2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧ (w - 2 * count) / 2 - 1 < count then
        some [(w - 2 * count) / 2 - 1]
      else some []
    | some (.append n c d) =>
      let sc := K.size c
      let oc := K.outputCount c
      let L := D.outPreimagesDesc K AG fuel c w
      let R :=
        if w < n then D.outPreimagesDesc K AG fuel d w
        else if w < n + sc then some []
        else D.outPreimagesDesc K AG fuel d (w - sc)
      match L, R with
      | some osL, some osR => some (osL ++ osR.map (oc + ·))
      | _, _ => none
    | some (.parallel n p a b) =>
      let sa := K.size a
      let oa := K.outputCount a
      if w < n then D.outPreimagesDesc K AG fuel a w
      else if w < n + p then (D.outPreimagesDesc K AG fuel b (w - n)).map (·.map (oa + ·))
      else if w < n + p + sa then D.outPreimagesDesc K AG fuel a (w - p)
      else (D.outPreimagesDesc K AG fuel b (w - (n + sa))).map (·.map (oa + ·))
    | some (.replicate n k c) =>
      let sc := K.size c
      let oc := K.outputCount c
      if w < k * n then
        if n = 0 then some []
        else (D.outPreimagesDesc K AG fuel c (w % n)).map (·.map (w / n * oc + ·))
      else if 0 < sc ∧ (w - k * n) / sc < k then
        let q := (w - k * n) / sc
        let u := n + (w - k * n) % sc
        (D.outPreimagesDesc K AG fuel c u).map (·.map (q * oc + ·))
      else some []
    | some (.comp n d c) =>
      let sc := K.size c
      let mc := K.outputCount c
      if n + sc ≤ w then
        D.outPreimagesDesc K AG fuel d (mc + (w - (n + sc)))
      else if AG.getD d false then
        some []
      else
        match D.outPreimagesDesc K AG fuel c w with
        | none => none
        | some os => (outPreimagesCollect (D.outPreimagesDesc K AG fuel d) os).map List.dedup
    | some (.pi n k fam) =>
      if n ≤ w then
        let g := w - n
        if g < memberSizeSum fam k then
          let t := dagLocate (memberSizeSum fam) k g
          let off := memberSizeSum fam t
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          some (((List.range outs.length).filter fun r =>
              outs[r]?.map (shiftCodeWire n off) == some w).map (outOff + ·))
        else some []
      else
        let ts := (DagCodeFamilyPrev.inputMembers fam n k w).filter (· < k)
        some ((ts.flatMap fun t =>
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          ((List.range outs.length).filter fun r => outs[r]? == some w).map (outOff + ·)).dedup)
    | some (.balanced _ op unit k _) =>
      if k = 0 then D.outPreimagesDesc K AG fuel unit w
      else
        let outs := if k = 1 then K.outputCount i else K.outputCount op
        some ((List.range outs).filter fun o => D.outDesc K (fuel + 1) i o == some w)

theorem shiftCodeWire_eq_iff {n off u w : ℕ} :
    shiftCodeWire n off u = w ↔
      (w < n ∧ u = w) ∨ (n + off ≤ w ∧ n ≤ u ∧ u = w - off) := by
  unfold shiftCodeWire
  split_ifs with hu <;> omega

/-- A shifted output is either an unchanged input or a translated gate wire. -/
theorem map_shiftCodeWire_eq_some {n off w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire n off) = some w ↔
      (w < n ∧ o = some w) ∨ (n + off ≤ w ∧ o = some (w - off)) := by
  cases o with
  | none => simp
  | some v => simp only [Option.map_some, Option.some.injEq, shiftCodeWire_eq_iff]; omega

/-- Split the preimage of an output wire of an append into the two local preimages. -/
theorem appendCode_output_iff {n i w : ℕ} {l r : List (Op × List ℕ) × List ℕ} :
    (i < (Circuit.appendCode n l r).2.length ∧ (Circuit.appendCode n l r).2[i]? = some w) ↔
      (i < l.2.length ∧ l.2[i]? = some w) ∨
        ∃ j, (j < r.2.length ∧ (r.2[j]?).map (shiftCodeWire n l.1.length) = some w) ∧
          l.2.length + j = i := by
  rw [length_appendCode_outputs, getElem?_appendCode_snd]
  split
  · next hi =>
    constructor
    · exact fun h => Or.inl ⟨hi, h.2⟩
    · rintro (⟨_, h⟩ | ⟨_, _, he⟩)
      · exact ⟨by omega, h⟩
      · omega
  · next hi =>
    constructor
    · exact fun h => Or.inr ⟨i - l.2.length, ⟨by omega, h.2⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨j, ⟨hj, he⟩, rfl⟩)
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact ⟨by omega, he⟩

theorem compCodeWire_eq_iff_of_lt {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hw : w < n + c.1.length) :
    compCodeWire n c i = w ↔ i < c.2.length ∧ c.2[i]? = some w := by
  unfold compCodeWire
  split
  · next hi => simp [hi, List.getD_eq_getElem?_getD]
  · omega

theorem compCodeWire_eq_iff_of_le {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hb : CodeBounded n c) (hw : n + c.1.length ≤ w) :
    compCodeWire n c i = w ↔ i = c.2.length + (w - (n + c.1.length)) := by
  unfold compCodeWire
  split
  · next hi =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hb.2 _ (List.getElem_mem hi)
    omega
  · omega

theorem dagParLeft_eq_shiftCodeWire (n p : ℕ) :
    dagParLeft n p = shiftCodeWire n p := by
  funext i
  unfold dagParLeft shiftCodeWire
  split <;> omega

theorem shift_dagParRight_eq_iff {n p sa u w : ℕ} :
    shiftCodeWire (n + p) sa (dagParRight n p u) = w ↔
      (n ≤ w ∧ w < n + p ∧ u = w - n) ∨ (n + p + sa ≤ w ∧ p ≤ u ∧ u = w - (n + sa)) := by
  unfold shiftCodeWire dagParRight
  split_ifs <;> omega

private theorem map_dagParRight_eq_some {n p sa w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire (n + p) sa ∘ dagParRight n p) = some w ↔
      (n ≤ w ∧ w < n + p ∧ o = some (w - n)) ∨
      (n + p + sa ≤ w ∧ o = some (w - (n + sa))) := by
  cases o with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply, shift_dagParRight_eq_iff]
    omega

theorem replicateWire_eq_iff {n sc k q u w : ℕ} (hq : q < k) (hu : u < n + sc) :
    replicateWire n sc k q u = w ↔
      (w < k * n ∧ 0 < n ∧ q = w / n ∧ u = w % n) ∨
      (k * n ≤ w ∧ 0 < sc ∧ q = (w - k * n) / sc ∧ u = n + (w - k * n) % sc) := by
  unfold replicateWire
  split_ifs with hun
  · have hwn : q * n + u < k * n := by
      have : (q + 1) * n ≤ k * n := Nat.mul_le_mul_right n hq
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    constructor
    · intro heq; subst heq
      left
      have hn : 0 < n := by omega
      refine ⟨hwn, hn, ?_, ?_⟩
      · rw [Nat.mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt hun, Nat.add_zero]
      · rw [Nat.mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt hun]
    · rintro (⟨_, hn, rfl, rfl⟩ | ⟨hge, _⟩)
      · exact (Nat.div_add_mod' w n).trans (by ring)
      · omega
  · have hus : u - n < sc := by omega
    have hsc : 0 < sc := by omega
    constructor
    · intro heq; subst heq
      right
      refine ⟨by omega, hsc, ?_, ?_⟩
      · rw [show k * n + q * sc + (u - n) - k * n = sc * q + (u - n) by
            rw [Nat.mul_comm q sc]; omega,
          Nat.mul_add_div hsc, Nat.div_eq_of_lt hus, Nat.add_zero]
      · rw [show k * n + q * sc + (u - n) - k * n = sc * q + (u - n) by
            rw [Nat.mul_comm q sc]; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hus]; omega
    · rintro (⟨_, hn, _, hu'⟩ | ⟨hge, _, rfl, rfl⟩)
      · have := Nat.mod_lt w hn; omega
      · have hdm := Nat.div_add_mod' (w - k * n) sc
        have : n + (w - k * n) % sc - n = (w - k * n) % sc := by omega
        omega

private theorem outPreimagesCollect_spec {P : ℕ → ℕ → Prop}
    {f : ℕ → Option (List ℕ)} (hf : ∀ o os, f o = some os → ∀ x, x ∈ os ↔ P o x) :
    ∀ (l : List ℕ) (res : List ℕ),
      outPreimagesCollect f l = some res →
      ∀ x, x ∈ res ↔ ∃ o ∈ l, P o x
  | [], res, h, x => by
    simp only [outPreimagesCollect, Option.some.injEq] at h
    subst h; simp
  | o :: rest, res, h, x => by
    simp only [outPreimagesCollect] at h
    cases h1 : f o with
    | none => simp [h1] at h
    | some xs =>
      cases h2 : outPreimagesCollect f rest with
      | none => simp [h1, h2] at h
      | some ys =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        rw [List.mem_append, hf o xs h1, outPreimagesCollect_spec hf rest ys h2]
        simp

theorem dagPrefix_succ (q : List (Op × List ℕ) × List ℕ → ℕ)
    (B : ℕ → List (Op × List ℕ) × List ℕ) (t : ℕ) :
    dagPrefix q B (t + 1) = dagPrefix q B t + q (B t) := by
  simp [dagPrefix, List.range_succ]

theorem dagPrefix_mono {q : List (Op × List ℕ) × List ℕ → ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} {a b : ℕ} (h : a ≤ b) :
    dagPrefix q B a ≤ dagPrefix q B b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [dagPrefix_succ]; exact ih.trans (Nat.le_add_right _ _)

/-- A gate wire of an appended family belongs to the block found by prefix search.
Inputs may be shared, which is why the lower bound `n ≤ w` matters here. -/
theorem dagLocate_of_shiftCodeWire {B : ℕ → List (Op × List ℕ) × List ℕ}
    {n k t w u : ℕ} (ht : t < k) (hw : n ≤ w) (hu : u < n + (B t).1.length)
    (he : shiftCodeWire n (dagPrefix (·.1.length) B t) u = w) :
    w - n < dagPrefix (·.1.length) B k ∧
      dagLocate (dagPrefix (·.1.length) B) k (w - n) = t := by
  let S := dagPrefix (fun c => c.1.length) B
  have mono : Monotone S := fun _ _ h => dagPrefix_mono h
  rw [shiftCodeWire_eq_iff] at he
  have hlo : S t ≤ w - n := by unfold S; omega
  have hhi : w - n < S (t + 1) := by unfold S; rw [dagPrefix_succ]; omega
  have htot := hhi.trans_le (mono ht)
  refine ⟨htot, ?_⟩
  obtain ⟨_, hl, hr⟩ := dagLocate_prefix htot
  apply le_antisymm
  · exact le_of_not_gt fun h => hhi.not_ge ((mono h).trans hl)
  · exact le_of_not_gt fun h => hr.not_ge ((mono h).trans hlo)

private theorem length_appendCodes_snd (n k : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) :
    (Circuit.appendCodes n ((List.range k).map B)).2.length = dagPrefix (·.2.length) B k := by
  simp [List.length_flatMap, dagPrefix, Function.comp_def]

private theorem appendCodes_output_iff {n k w o : ℕ} {B : ℕ → List (Op × List ℕ) × List ℕ} :
    (o < (Circuit.appendCodes n ((List.range k).map B)).2.length ∧
      (Circuit.appendCodes n ((List.range k).map B)).2[o]? = some w) ↔
      ∃ t < k, ∃ r, (r < (B t).2.length ∧
        (B t).2[r]?.map (shiftCodeWire n (dagPrefix (·.1.length) B t)) = some w) ∧
        dagPrefix (·.2.length) B t + r = o := by
  rw [length_appendCodes_snd]
  constructor
  · rintro ⟨ho, he⟩
    obtain ⟨ht, hlo, hhi⟩ := dagLocate_prefix ho
    rw [familyOutput n _ ht hlo hhi] at he
    rw [dagPrefix_succ] at hhi
    exact ⟨_, ht, _, ⟨by omega, he⟩, by omega⟩
  · rintro ⟨t, ht, r, ⟨hr, he⟩, rfl⟩
    have hhi : dagPrefix (·.2.length) B t + r < dagPrefix (·.2.length) B (t + 1) := by
      rw [dagPrefix_succ]
      omega
    refine ⟨hhi.trans_le (dagPrefix_mono ht), ?_⟩
    rw [familyOutput n _ ht (by omega) hhi, Nat.add_sub_cancel_left, he]

/-- Soundness of `Dag.outPreimagesDesc`: whenever it returns `some os`, `os` contains precisely
the output indices of node `i` carrying wire `w`. -/
theorem outPreimagesDesc_spec {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) :
    ∀ fuel i, i < fuel → ∀ w os,
      D.outPreimagesDesc K D.allGates fuel i w = some os →
      ∀ o, o ∈ os ↔ o < (D.code i).2.length ∧ (D.code i).2[o]? = some w
  | 0, i, h, _, _, _, _ => absurd h (Nat.not_lt_zero i)
  | fuel + 1, i, hi, w, os, hres, o => by
    have ih : ∀ j < i, ∀ w os, D.outPreimagesDesc K D.allGates fuel j w = some os →
        ∀ o, o ∈ os ↔ o < (D.code j).2.length ∧ (D.code j).2[o]? = some w :=
      fun j hj => outPreimagesDesc_spec hD hB hK fuel j (by omega)
    rcases hx : D.nodes[i]? with _ | x
    · simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
      subst hres
      rw [D.code_of_getElem?_eq_none hx]
      simp
    · have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
      rw [hD.code_eq hx]
      cases x with
      | leaf | gen =>
        simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
        subst hres
        simp [DagNode.eval]
      | wire n m f =>
        simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
        subst hres
        simp only [DagNode.eval, WireExpr.mem_preimages, List.length_map, List.length_range,
          getElem?_map_range, WireExpr.wire_eq_eval]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h1, h2]⟩
        · rintro ⟨h1, h2⟩
          simp only [h1, ↓reduceIte, Option.some.injEq] at h2
          exact ⟨h1, h2⟩
      | subst n m ρ =>
        simp only [outPreimagesDesc, hx] at hres
        split_ifs at hres with hwn
        · simp only [Option.some.injEq] at hres
          subst hres
          simp only [DagNode.eval, SubstExpr.mem_preimages, List.length_map, List.length_range,
            getElem?_map_range, SubstExpr.subst_eq_eval]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by simp [h1, h2, dagSubstWire]⟩
          · rintro ⟨h1, h2⟩
            simp only [h1, ↓reduceIte, Option.some.injEq] at h2
            rcases hr : ρ.eval o with p | b
            · simp only [dagSubstWire, hr, Sum.elim_inl, id_eq] at h2
              subst h2; exact ⟨h1, rfl⟩
            · simp only [dagSubstWire, hr, Sum.elim_inr] at h2
              omega
      | propagate count =>
        simp only [outPreimagesDesc, hx] at hres
        simp only [DagNode.eval, dagPropagateCode, List.length_map, List.length_range,
          getElem?_map_range]
        split_ifs at hres with hc
        · simp only [Option.some.injEq] at hres
          subst hres
          simp only [List.mem_singleton]
          constructor
          · rintro rfl
            refine ⟨hc.2.2, ?_⟩
            simp only [hc.2.2, ↓reduceIte, Option.some.injEq]; omega
          · rintro ⟨h1, h2⟩; simp only [h1, ↓reduceIte, Option.some.injEq] at h2; omega
        · simp only [Option.some.injEq] at hres
          subst hres
          simp only [List.not_mem_nil, false_iff, not_and]
          intro h1 h2
          simp only [h1, ↓reduceIte, Option.some.injEq] at h2
          exact hc ⟨by omega, by omega, by omega⟩
      | append n c d =>
        have hc := hlt c (by simp [DagNode.children])
        have hd := hlt d (by simp [DagNode.children])
        simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
        cases hL : D.outPreimagesDesc K D.allGates fuel c w with
        | none => simp [hL] at hres
        | some osL =>
          rw [hL] at hres
          simp only [DagNode.eval, appendCode_output_iff, map_shiftCodeWire_eq_some]
          have hLspec := ih c hc w osL hL
          split_ifs at hres with hw1 hw2
          · cases hR : D.outPreimagesDesc K D.allGates fuel d w with
            | none => simp [hR] at hres
            | some osR =>
              simp only [hR, Option.some.injEq] at hres
              subst os
              simp [hLspec, ih d hd w osR hR, hw1, show ¬ n + (D.code c).1.length ≤ w by omega]
          · simp only [Option.some.injEq] at hres
            subst os
            simp [hLspec, hw1, not_le.mpr hw2]
          · cases hR : D.outPreimagesDesc K D.allGates fuel d (w - (D.code c).1.length) with
            | none => simp [hR] at hres
            | some osR =>
              simp only [hR, Option.some.injEq] at hres
              subst os
              simp [hLspec, ih d hd _ osR hR, hw1, le_of_not_gt hw2]
      | parallel n p a b =>
        have ha := hlt a (by simp [DagNode.children])
        have hb := hlt b (by simp [DagNode.children])
        simp only [outPreimagesDesc, hx, (hK a).1, (hK a).2.1] at hres
        simp only [DagNode.eval, dagParallelCode_eq, appendCode_output_iff, List.length_map,
          List.getElem?_map, Option.map_map, dagParLeft_eq_shiftCodeWire]
        simp only [map_dagParRight_eq_some, map_shiftCodeWire_eq_some]
        split_ifs at hres with h1 h2 h3
        · have h2 : ¬ n + p ≤ w := by omega
          have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
          simp [ih a ha _ os hres, h1, not_le.mpr h1, h2, h3]
        · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
          have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
          simp [ih b hb _ osB hBres, h1, le_of_not_gt h1, h2, not_le.mpr h2, h3]
        · simp [ih a ha _ os hres, h1, h2, le_of_not_gt h2, not_le.mpr h3]
        · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
          have hBa : CodeBounded n (D.code a) := (hB.2.2.2.2.1 i n p a b hx).1 ▸ hB.1 a
          have hleft : (D.code a).2[o]? ≠ some (w - p) := fun he =>
            (show n + (D.code a).1.length ≤ w - p by omega).not_gt
              (hBa.2 _ (List.mem_of_getElem? he))
          simp [ih b hb _ osB hBres, hleft, h1, h2, le_of_not_gt h3]
      | replicate n k c =>
        have hc := hlt c (by simp [DagNode.children])
        have hBc : CodeBounded n (D.code c) := hB.2.2.2.1 i n k c hx ▸ hB.1 c
        simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
        -- Input and gate wires use different copy indices but the same output offsets.
        have copy (q u : ℕ) (hq : q < k)
            (unique : ∀ t < k, ∀ v < n + (D.code c).1.length,
              replicateWire n (D.code c).1.length k t v = w ↔ t = q ∧ v = u)
            (res : List ℕ) (run : (D.outPreimagesDesc K D.allGates fuel c u).map
              (·.map (q * (D.code c).2.length + ·)) = some res) :
            o ∈ res ↔ o < (replicateCode n k (D.code c)).2.length ∧
              (replicateCode n k (D.code c)).2[o]? = some w := by
          obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.mp run
          simp only [List.mem_map, ih c hc u xs hxs, length_replicateCode_outputs,
            getElem?_replicateCode_snd]
          constructor
          · rintro ⟨r, ⟨hr, he⟩, rfl⟩
            have hpos : 0 < (D.code c).2.length := by omega
            have hdiv : (q * (D.code c).2.length + r) / (D.code c).2.length = q := by
              rw [Nat.mul_comm q, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
            have hmod : (q * (D.code c).2.length + r) % (D.code c).2.length = r := by
              rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            refine ⟨(Nat.div_lt_iff_lt_mul hpos).1 (by rw [hdiv]; exact hq), ?_⟩
            rw [hdiv, ite_eq_left ⟨hpos, hq⟩, hmod, he, Option.map_some]
            exact congrArg some ((unique q hq u (hBc.2 _ (List.mem_of_getElem? he))).2 ⟨rfl, rfl⟩)
          · rintro ⟨-, he⟩
            split_ifs at he with hdiv
            obtain ⟨v, hv, hw⟩ := Option.map_eq_some_iff.mp he
            obtain ⟨rfl, rfl⟩ := (unique _ hdiv.2 v (hBc.2 _ (List.mem_of_getElem? hv))).1 hw
            exact ⟨_, ⟨Nat.mod_lt _ hdiv.1, hv⟩, Nat.div_add_mod' _ _⟩
        simp only [DagNode.eval]
        split_ifs at hres with h1 h2 h3
        · subst h2; simp at h1
        · have hn := Nat.pos_of_ne_zero h2
          refine copy (w / n) (w % n) ((Nat.div_lt_iff_lt_mul hn).2 h1) ?_ os hres
          intro t ht v hv
          simp [replicateWire_eq_iff ht hv, h1, hn, not_le.mpr h1]
        · refine copy _ _ h3.2 ?_ os hres
          intro t ht v hv
          simp [replicateWire_eq_iff ht hv, h1, le_of_not_gt h1, h3.1]
        · simp only [Option.some.injEq] at hres; subst hres
          simp only [List.not_mem_nil, false_iff, not_and, getElem?_replicateCode_snd]
          intro _ heq
          split_ifs at heq with hdiv
          · rw [Option.map_eq_some_iff] at heq
            obtain ⟨u, hu, hrep⟩ := heq
            have hub := hBc.2 u (List.mem_of_getElem? hu)
            rw [replicateWire_eq_iff hdiv.2 hub] at hrep
            rcases hrep with ⟨hlt2, _⟩ | ⟨_, hsc, hqeq, _⟩
            · exact h1 hlt2
            · exact h3 ⟨hsc, hqeq ▸ hdiv.2⟩
      | comp n d c =>
        have hd := hlt d (by simp [DagNode.children])
        have hc := hlt c (by simp [DagNode.children])
        have hBc : CodeBounded n (D.code c) := (hB.2.1 i n d c hx).1 ▸ hB.1 c
        simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
        simp only [DagNode.eval, length_compCode_outputs, getElem?_compCode_snd]
        split_ifs at hres with hge hag
        · simp only [ih d hd _ os hres, Option.map_eq_some_iff,
            compCodeWire_eq_iff_of_le hBc hge, exists_eq_right]
        · simp only [Option.some.injEq] at hres
          subst os
          simp only [List.not_mem_nil, false_iff, not_and, Option.map_eq_some_iff]
          rintro _ ⟨u, hu, hcw⟩
          have hgeu := allGates_spec hD hB d hag u (List.mem_of_getElem? hu)
          rw [(hB.2.1 i n d c hx).2] at hgeu
          exact hgeu.not_gt ((compCodeWire_eq_iff_of_lt (lt_of_not_ge hge)).mp hcw).1
        · cases hC : D.outPreimagesDesc K D.allGates fuel c w with
          | none => simp [hC] at hres
          | some osC =>
            rw [hC] at hres
            rw [Option.map_eq_some_iff] at hres
            obtain ⟨raw, hraw, rfl⟩ := hres
            have hCspec := ih c hc w osC hC
            have hcol := outPreimagesCollect_spec
              (f := D.outPreimagesDesc K D.allGates fuel d)
              (P := fun p x => x < (D.code d).2.length ∧ (D.code d).2[x]? = some p)
              (fun p xs hxs => ih d hd p xs hxs) osC raw hraw o
            rw [List.mem_dedup, hcol]
            simp only [hCspec, Option.map_eq_some_iff,
              compCodeWire_eq_iff_of_lt (lt_of_not_ge hge)]
            constructor
            · rintro ⟨p, hp, ho, he⟩
              exact ⟨ho, p, he, hp⟩
            · rintro ⟨ho, p, he, hp⟩
              exact ⟨p, hp, ho, he⟩
      | pi n k fam =>
        have hfam := hB.2.2.2.2.2.2.1 i n k fam hx
        simp only [outPreimagesDesc, hx] at hres
        simp only [funext (DagCodeFamilySums.memberSizeSum_eq fam),
          funext (DagCodeFamilySums.memberOutputSum_eq fam)] at hres
        simp only [DagNode.eval, appendCodes_output_iff]
        split_ifs at hres with hwn hg
        · obtain ⟨ht, _, _⟩ := dagLocate_prefix hg
          obtain rfl := Option.some.inj hres
          simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
          constructor
          · exact fun h => ⟨_, ht, h⟩
          · rintro ⟨s, hs, r, ⟨hr, he⟩, ho⟩
            obtain ⟨u, hu, hw⟩ := Option.map_eq_some_iff.mp he
            have eq := (dagLocate_of_shiftCodeWire hs hwn
              ((hfam s hs).2 u (List.mem_of_getElem? hu)) hw).2
            rw [eq]
            exact ⟨r, ⟨hr, he⟩, ho⟩
        · obtain rfl := Option.some.inj hres
          simp only [List.not_mem_nil, false_iff]
          rintro ⟨s, hs, r, ⟨_, he⟩, _⟩
          obtain ⟨u, hu, hw⟩ := Option.map_eq_some_iff.mp he
          exact hg (dagLocate_of_shiftCodeWire hs hwn
            ((hfam s hs).2 u (List.mem_of_getElem? hu)) hw).1
        · obtain rfl := Option.some.inj hres
          have hlt : w < n := lt_of_not_ge hwn
          simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter, List.mem_map,
            List.mem_range, beq_iff_eq, decide_eq_true_eq, map_shiftCodeWire_eq_some,
            hlt, true_and, show ∀ a, ¬ n + a ≤ w from fun a => by omega, false_and, or_false]
          constructor
          · exact fun ⟨t, ⟨_, ht⟩, h⟩ => ⟨t, ht, h⟩
          · rintro ⟨t, ht, r, ⟨hr, he⟩, ho⟩
            exact ⟨t, ⟨DagCodeFamilyPrev.mem_inputMembers fam n k w t hlt ht
              (Or.inl (List.mem_of_getElem? he)), ht⟩, r, ⟨hr, he⟩, ho⟩
      | balanced n op unit k fam =>
        simp only [outPreimagesDesc, hx] at hres
        by_cases hk0 : k = 0
        · rw [ite_eq_left hk0] at hres
          subst hk0
          have hunit := hlt unit (by simp [DagNode.children])
          simpa [DagNode.eval, balancedCode_eq_balancedFold] using ih unit hunit w os hres o
        · rw [ite_eq_right hk0] at hres
          simp only [Option.some.injEq] at hres
          subst hres
          have houtLen : (if k = 1 then K.outputCount i else K.outputCount op) =
              (DagNode.eval D.code (DagNode.balanced n op unit k fam :
                DagNode WireExpr SubstExpr F)).2.length := by
            rw [← hD.code_eq hx]
            split_ifs with hk1
            · exact (hK i).2.1
            · rw [(hK op).2.1, hD.code_eq hx, DagNode.eval,
                length_balancedCode_outputs _ _ _ (by simp; omega)]
          have houtEq : ∀ r, D.outDesc K (fuel + 1) i r =
              (DagNode.eval D.code (DagNode.balanced n op unit k fam :
                DagNode WireExpr SubstExpr F)).2[r]? := fun r => by
            rw [← hD.code_eq hx]
            exact outDesc_eq hD hK (fuel + 1) i hi r
          simp only [houtLen, List.mem_filter, List.mem_range, beq_iff_eq, houtEq]

end Dag

end Cslib.Circuits.Boolean

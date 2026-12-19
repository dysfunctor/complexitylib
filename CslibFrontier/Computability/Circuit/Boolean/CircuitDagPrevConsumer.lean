/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateOutputs
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagWireSort
public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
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

* `argWires` lists the argument wires in consumer order.
* `CodeBounded`, `Dag.WiresBounded`: wire-range invariant satisfied by every typed `Circuit.code`.
* `DagCodeFamilyPrev`: preimage/all-gates interface for code families (`pi` and `balanced`).
* `PrevResult`, `Dag.allGates`, `Dag.outSupportDesc`, `Dag.outPreimagesDesc`,
  `Dag.argPrevPredDesc`, `Dag.argPrevDesc`.

## Main results

* `Dag.consumerWire_eq_allWires`: `consumerWire` reads `argWires (D.code i) ++ (D.code i).2`.
* `Dag.allGates_spec`, `Dag.outSupportDesc_spec`, `Dag.outPreimagesDesc_spec`.
* `Dag.argPrevPredDesc_sound`, `Dag.argPrevDesc_sound`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit Cslib.Algorithms.Lean

@[simp] theorem WireExpr.wire_eq_eval (f : WireExpr) (j : ℕ) :
    DagWireMap.wire f j = f.eval j := rfl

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
      (argWires a).map (shiftCodeWire n p) ++
        (argWires b).map (shiftCodeWire (n + p) a.1.length ∘ shiftCodeWire 0 n) := by
  rw [parallelCode_eq_shift, argWires_appendCode]
  simp only [shiftCode, argWires, List.length_map, List.flatMap_map, List.map_flatMap, List.map_map]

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
class DagCodeFamilyPrev (F : Type) [DagCodeFamily F] extends DagCodeFamilyGates F where
  /-- Members `t < k` whose code can reference input wire `w < n` (in gates or outputs). -/
  inputMembers : F → ℕ → ℕ → ℕ → List ℕ
  /-- Every member `t < k` referencing input wire `w < n` in its outputs or gate arguments is
  listed. -/
  mem_inputMembers : ∀ (fam : F) (n k w t : ℕ), w < n → t < k →
    (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
    t ∈ inputMembers fam n k w

/-- The wire bounds include the arity agreements needed by the gate-output cache. -/
theorem Dag.WiresBounded.gateOutputArities {W S F : Type} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] {D : Dag W S F} (h : D.WiresBounded) : D.GateOutputArities := by
  obtain ⟨_, comp, app, rep, par, bal, _⟩ := h
  refine ⟨comp, app, rep, par, ?_, ?_⟩
  · exact fun i n op unit fam hx => (bal i n op unit 0 fam hx).1
  · intro i n op unit k fam hx _
    obtain ⟨_, hop, rows⟩ := bal i n op unit k fam hx
    exact ⟨hop, fun t ht => (rows t ht).2⟩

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
    have ⟨_, hComp, _, _, _, _, _, hSub⟩ := hB
    rcases hx : D.nodes[i]? with _ | x
    · simp only [outSupportDesc, hx, (hK i).2.1]; exact ⟨Nat.zero_le _, ho⟩
    · cases x with
      | subst n m ρ =>
        simp only [outSupportDesc, hx]
        rw [hD.code_eq hx] at ho hwo
        simp only [DagNode.eval, List.length_map, List.length_range] at ho
        simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, Option.some.injEq] at hwo
        have hinl := hSub i n m ρ hx o ho
        rw [← hwo, SubstExpr.subst_eq_eval]
        rcases hr : ρ.eval o with p | b
        · have hp := hinl p hr
          simp [dagSubstWire, hp.ne, (hp.trans (Nat.lt_succ_self _)).ne, ho]
        · cases b <;> simpa [dagSubstWire] using ρ.constSupport_spec ho hr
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
                have := (hComp i n d c hx).2
                rwa [D.inputs_of_getElem? hxd, DagNode.inputs] at this
              have hinl := hSub d n' m' ρ' hxd o ho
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
    split at h
    · rename_i xs ys hx hy
      obtain rfl := Option.some.inj h
      rw [List.mem_append, hf o xs hx, outPreimagesCollect_spec hf rest ys hy]
      simp
    · contradiction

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
    have ih (j) (hj : j < i) := outPreimagesDesc_spec hD hB hK fuel j (by omega)
    rcases hx : D.nodes[i]? with _ | x
    · simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
      subst hres
      rw [D.code_of_getElem?_eq_none hx]
      simp
    · have hlt : ∀ j ∈ x.children, j < i := fun j hj => hD.lt hx hj
      rw [hD.code_eq hx]
      have ⟨hBound, hComp, _, hRep, hPar, _, hPi, _⟩ := hB
      cases x with
      | leaf | gen =>
        simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
        subst hres
        simp [DagNode.eval]
      | wire n m f =>
        simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
        subst os
        simp only [DagNode.eval, WireExpr.mem_preimages, List.length_map, List.length_range,
          getElem?_map_range, WireExpr.wire_eq_eval]
        exact and_congr_right fun ho => by simp [ho]
      | subst n m ρ =>
        simp only [outPreimagesDesc, hx] at hres
        split at hres
        · rename_i hw
          obtain rfl := Option.some.inj hres
          simp only [DagNode.eval, SubstExpr.mem_preimages, List.length_map, List.length_range,
            getElem?_map_range, SubstExpr.subst_eq_eval]
          refine and_congr_right fun ho => ?_
          have far (j : ℕ) : n + j ≠ w := (hw.trans_le (Nat.le_add_right _ j)).ne'
          cases ρ.eval o <;> simp [ho, dagSubstWire, far]
        · contradiction
      | propagate count =>
        simp only [outPreimagesDesc, hx] at hres
        simp only [DagNode.eval, dagPropagateCode, List.length_map, List.length_range,
          getElem?_map_range]
        split at hres <;> obtain rfl := Option.some.inj hres <;>
          by_cases ho : o < count <;> simp [ho] <;> omega
      | append n c d =>
        have hc := hlt c (by simp [DagNode.children])
        have hd := hlt d (by simp [DagNode.children])
        simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
        split at hres
        · rename_i osL osR hL hR
          obtain rfl := Option.some.inj hres
          simp only [DagNode.eval, appendCode_output_iff, map_shiftCodeWire_eq_some,
            List.mem_append, ih c hc _ _ hL, List.mem_map]
          split_ifs at hR with hw1 hw2
          · simp [ih d hd _ _ hR, hw1, show ¬ n + (D.code c).1.length ≤ w by omega]
          · obtain rfl := Option.some.inj hR
            simp [hw1, not_le.mpr hw2]
          · simp [ih d hd _ _ hR, hw1, le_of_not_gt hw2]
        · contradiction
      | parallel n p a b =>
        have ha := hlt a (by simp [DagNode.children])
        have hb := hlt b (by simp [DagNode.children])
        simp only [outPreimagesDesc, hx, (hK a).1, (hK a).2.1] at hres
        simp only [DagNode.eval, parallelCode_eq_shift, shiftCode, appendCode_output_iff,
          List.length_map, List.getElem?_map, Option.map_map]
        simp only [map_shiftCodeWire_parallelRight_eq_some, map_shiftCodeWire_eq_some]
        split_ifs at hres with h1 h2 h3
        · have h2 : ¬ n + p ≤ w := by omega
          have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
          simp [ih a ha _ os hres, h1, not_le.mpr h1, h2, h3]
        · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
          have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
          simp [ih b hb _ osB hBres, h1, le_of_not_gt h1, h2, not_le.mpr h2, h3]
        · simp [ih a ha _ os hres, h1, h2, le_of_not_gt h2, not_le.mpr h3]
        · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
          have hBa : CodeBounded n (D.code a) := (hPar i n p a b hx).1 ▸ hBound a
          have hleft : (D.code a).2[o]? ≠ some (w - p) := fun he =>
            (show n + (D.code a).1.length ≤ w - p by omega).not_gt
              (hBa.2 _ (List.mem_of_getElem? he))
          simp [ih b hb _ osB hBres, hleft, h1, h2, le_of_not_gt h3]
      | replicate n k c =>
        have hc := hlt c (by simp [DagNode.children])
        have hBc : CodeBounded n (D.code c) := hRep i n k c hx ▸ hBound c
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
            have hpos := Nat.zero_lt_of_lt hr
            obtain ⟨hdiv, hmod⟩ := (Nat.div_mod_unique (a := q * (D.code c).2.length + r)
              (d := q) hpos).mpr ⟨by ac_rfl, hr⟩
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
        have hBc : CodeBounded n (D.code c) := (hComp i n d c hx).1 ▸ hBound c
        simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
        simp only [DagNode.eval, length_compCode_outputs, getElem?_compCode_snd]
        split_ifs at hres with hge hag
        · simp only [ih d hd _ os hres, Option.map_eq_some_iff,
            compCodeWire_eq_iff_of_le hBc.2 hge, exists_eq_right]
        · simp only [Option.some.injEq] at hres
          subst os
          simp only [List.not_mem_nil, false_iff, not_and, Option.map_eq_some_iff]
          rintro _ ⟨u, hu, hcw⟩
          have hgeu := allGates_spec hD hB.gateOutputArities d hag u (List.mem_of_getElem? hu)
          rw [(hComp i n d c hx).2] at hgeu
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
        have hfam := hPi i n k fam hx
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

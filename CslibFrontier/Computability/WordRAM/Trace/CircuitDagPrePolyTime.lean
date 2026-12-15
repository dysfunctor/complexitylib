/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagQueryPolyTime
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedDensity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Polynomial-Time `outPreimagesDesc` and Augmented-DAG Budget Bounds

This file proves polynomial-time computability and exactness of the bounded-step output-preimage
descent `outPreimagesBounded`, together with explicit unary step/cap bounds for every node of
`DagState.buildAugmentedGraphRaw`.

## Main definitions and results

* `dagNoSubst`, `dagNoSubst_polyTime`, `outPreimagesDesc_eq_nil_of_ge`: boolean fold certifying
  sub-DAGs without `.subst` nodes, enabling O(1) short-circuiting on out-of-range wires so
  `buildUnhalves` avoids exponential recursion.
* `PreCont`, `PreState`, `preRunStep`, `preRun`, `outPreimagesBounded`: continuation stack machine
  for `Dag.outPreimagesDesc`, unconditionally `ComputableInPolyTime` in unary `outSteps`, `cap`,
  `steps`, `fuel`, `i` and binary `w`.
* `PreExecBound` and compositional rules (`preExecBound_leaf` through
  `preExecBound_unhalves_append`), plus `outPreimagesBounded_eq`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-! ### Section 1: `dagNoSubst` short-circuit table -/

section NoSubst

/-- Single-node step of `dagNoSubst`: `true` iff node `x` contains no `.subst` node in its
sub-DAG. -/
def dagNodeNoSubst (x : AugNode) (get : ℕ → Bool) : Bool :=
  match x with
  | .subst .. => false
  | .leaf .. | .gen .. | .wire .. | .propagate .. | .pi .. => true
  | .replicate _ _ c => get c
  | .append _ a b | .parallel _ _ a b | .comp _ a b | .balanced _ a b _ _ =>
    get a && get b

/-- Per-node boolean table certifying that a node's sub-DAG contains no `.subst` nodes. -/
def dagNoSubst (D : AugDag) : List Bool :=
  D.table dagNodeNoSubst false

theorem length_dagNoSubst (D : AugDag) : (dagNoSubst D).length = D.nodes.length := by
  rw [dagNoSubst, Dag.table_eq_map, List.length_map, List.length_range]

private theorem dagNodeNoSubst_congr (x : AugNode) {f g : ℕ → Bool}
    (h : ∀ j ∈ x.children, f j = g j) : dagNodeNoSubst x f = dagNodeNoSubst x g := by
  cases x <;> simp_all [dagNodeNoSubst, DagNode.children]

theorem dagNoSubst_getD_of_getElem? {D : AugDag} (hD : D.ChildrenEarlier) {i : ℕ} {x : AugNode}
    (hx : D.nodes[i]? = some x) :
    (dagNoSubst D).getD i false = dagNodeNoSubst x (fun j => (dagNoSubst D).getD j false) := by
  rw [dagNoSubst, Dag.getD_table, D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx)
    (fun _ _ => dagNodeNoSubst_congr x)]
  exact dagNodeNoSubst_congr x fun j _ => (D.getD_table _ _ j).symm

theorem outPreimagesDesc_isSome_of_noSubst {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} {AG : List Bool} :
    ∀ fuel i, i < fuel → i < D.nodes.length → (dagNoSubst D).getD i false = true →
      ∀ w, (D.outPreimagesDesc K AG fuel i w).isSome
  | 0, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, hiN, hns, w => by
    have hx : D.nodes[i]? = some D.nodes[i] := List.getElem?_eq_getElem hiN
    have hns' := (dagNoSubst_getD_of_getElem? hD hx).symm.trans hns
    have ih : ∀ j ∈ D.nodes[i].children, (dagNoSubst D).getD j false = true →
        ∀ w', (D.outPreimagesDesc K AG fuel j w').isSome := fun j hj hnsj =>
      outPreimagesDesc_isSome_of_noSubst hD fuel j (by have := hD.lt hx hj; omega)
        (by have := hD.lt hx hj; omega) hnsj
    rw [Dag.outPreimagesDesc, hx]
    generalize D.nodes[i] = node at hns' ih ⊢
    cases node with
    | subst => simp [dagNodeNoSubst] at hns'
    | leaf | gen | wire => rfl
    | propagate | pi => dsimp only; split_ifs <;> rfl
    | balanced _ op unit k fam =>
      simp only [dagNodeNoSubst, Bool.and_eq_true] at hns'
      dsimp only
      split_ifs
      · exact ih unit (by simp [DagNode.children]) hns'.2 w
      · rfl
      · rfl
    | replicate n k c =>
      have hc := ih c (by simp [DagNode.children]) hns'
      dsimp only
      split_ifs <;> simp only [Option.isSome_some, Option.isSome_map, hc]
    | parallel n p a b =>
      simp only [dagNodeNoSubst, Bool.and_eq_true] at hns'
      have ha := ih a (by simp [DagNode.children]) hns'.1
      have hb := ih b (by simp [DagNode.children]) hns'.2
      dsimp only
      split_ifs <;> simp only [Option.isSome_map, ha, hb]
    | append n c d =>
      simp only [dagNodeNoSubst, Bool.and_eq_true] at hns'
      obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp (ih c (by simp [DagNode.children]) hns'.1 w)
      have hd := ih d (by simp [DagNode.children]) hns'.2
      dsimp only
      rw [hc]
      split_ifs
      · obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp (hd w)
        rw [he]; rfl
      · rfl
      · obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp (hd (w - K.size c))
        rw [he]; rfl
    | comp n d c =>
      simp only [dagNodeNoSubst, Bool.and_eq_true] at hns'
      have hd := ih d (by simp [DagNode.children]) hns'.1
      dsimp only
      split_ifs
      · exact hd _
      · rfl
      · obtain ⟨os, hc⟩ := Option.isSome_iff_exists.mp (ih c (by simp [DagNode.children]) hns'.2 w)
        simp only [hc, Option.isSome_map]
        clear hc
        induction os with
        | nil => rfl
        | cons o rest ihr =>
          obtain ⟨_, ho⟩ := Option.isSome_iff_exists.mp (hd o)
          obtain ⟨_, hr⟩ := Option.isSome_iff_exists.mp ihr
          simp only [Dag.outPreimagesCollect, ho, hr, Option.isSome_some]

/-- On any sub-DAG without `.subst` nodes, `outPreimagesDesc` returns `some []` for every wire
`w ≥ D.inputs i + K.size i`. -/
theorem outPreimagesDesc_eq_nil_of_ge {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {fuel i w : ℕ}
    (hi : i < fuel) (hiN : i < D.nodes.length)
    (hns : (dagNoSubst D).getD i false = true) (hw : D.inputs i + K.size i ≤ w) :
    D.outPreimagesDesc K D.allGates fuel i w = some [] := by
  have hsome :=
    outPreimagesDesc_isSome_of_noSubst hD (K := K) (AG := D.allGates) fuel i hi hiN hns w
  obtain ⟨os, hres⟩ := Option.isSome_iff_exists.mp hsome
  rw [hres]
  congr 1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o ho
  have hspec := (D.outPreimagesDesc_spec hD hB hK fuel i hi w os hres o).1 ho
  have hlt := (hB.1 i).2 w (List.mem_of_getElem? hspec.2)
  rw [← (hK i).1] at hlt
  exact hw.not_gt hlt

private theorem dagNodeNoSubst_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × AugNode => dagNodeNoSubst p.2 (fun j => p.1.getD j false))
      (encProd (encList encBool) eAugNode) encBool := by
  let encL := encList encBool
  have hacc := fst encL eAugNode
  have hget : ∀ {β : Type} (encB : β ↪ List Bool) (idx : (List Bool × β) → ℕ),
      ComputableInPolyTime idx (encProd encL encB) encUnary →
      ComputableInPolyTime (fun p : List Bool × β => p.1.getD (idx p) false)
        (encProd encL encB) encBool := fun encB _ hidx =>
    listGetDWithInput (fst encL encB) hidx false
  have hres := (eAugNodeData_elim_polyTime
    (const true)
    (const true)
    (bool_and'
      (hget _ _ (fst' (snd' (snd encL (encProd encNat (encProd encUnary encUnary))))))
      (hget _ _ (snd' (snd' (snd encL (encProd encNat (encProd encUnary encUnary)))))))
    (bool_and'
      (hget _ _ (fst' (snd' (snd encL (encProd encNat (encProd encUnary encUnary))))))
      (hget _ _ (snd' (snd' (snd encL (encProd encNat (encProd encUnary encUnary)))))))
    (hget _ _ (snd' (snd' (snd encL (encProd encNat (encProd encNat encUnary))))))
    (bool_and'
      (hget _ _ (fst' (snd' (snd' (snd encL
        (encProd encNat (encProd encNat (encProd encUnary encUnary))))))))
      (hget _ _ (snd' (snd' (snd' (snd encL
        (encProd encNat (encProd encNat (encProd encUnary encUnary)))))))))
    (const true)
    (const false)
    (const true)
    (bool_and'
      (hget _ _ (fst' (snd' (snd encL
        (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))))))
      (hget _ _ (fst' (snd' (snd' (snd encL
        (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))))))))
    (const true)).comp (hacc.prod (augNodeToData_polyTime (snd encL eAugNode)))
  refine hres.of_enc_eq fun p => ?_
  apply congrArg encBool
  rcases p with ⟨acc, nd⟩
  cases nd <;> simp [dagNodeNoSubst, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]

/-- Polynomial-time computability of `dagNoSubst`. -/
theorem dagNoSubst_polyTime {γ : Type} {encIn : γ ↪ List Bool} {D : γ → AugDag}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun x => dagNoSubst (D x)) encIn (encList encBool) :=
  dagTable_bool_polyTime hD dagNodeNoSubst dagNodeNoSubst_polyTime

end NoSubst

/-! ### Section 2: Continuation stack machine `outPreimagesBounded` -/

section OutPreimagesBounded

/-- Continuation frame for bounded-step `outPreimagesDesc`. -/
inductive PreCont where
  | mapAdd (off : ℕ)
  | appSecond (fuel d wR oc : ℕ)
  | appJoin (osL : List ℕ) (oc : ℕ)
  | compCollect (fuel d : ℕ)
  | compNext (fuel d : ℕ) (acc rem : List ℕ)
  deriving DecidableEq, Inhabited

enc_inductive ePreCont : PreCont where
  | mapAdd : encNat
  | appSecond : encUnary, encUnary, encNat, encNat
  | appJoin : (encList encNat), encNat
  | compCollect : encUnary, encUnary
  | compNext : encUnary, encUnary, (encList encNat), (encList encNat)

attribute [nolint defsWithUnderscore] ePreCont_toSum ePreCont_elim

/-- Machine state for bounded-step `outPreimagesDesc`. -/
inductive PreState where
  | call (fuel i w : ℕ) (ks : List PreCont)
  | ret (val : Option (List ℕ)) (ks : List PreCont)
  | fail
  deriving DecidableEq, Inhabited

enc_inductive ePreState : PreState where
  | call : encUnary, encUnary, encNat, (encList ePreCont)
  | ret : (encOption (encList encNat)), (encList ePreCont)
  | fail

attribute [nolint defsWithUnderscore] ePreState_toSum ePreState_elim

/-- Parameter bundle for `preRunStep`: `(((D, K), (AG, NS)), (outSteps, cap, wireCap))`. -/
abbrev PrePar := ((AugDag × DagCache) × (List Bool × List Bool)) × (ℕ × ℕ × ℕ)

/-- Encoding of `PrePar`. -/
def ePrePar : PrePar ↪ List Bool :=
  encProd
    (encProd (encProd eAugDag eDagCache) (encProd (encList encBool) (encList encBool)))
    (encProd encUnary (encProd encUnary encNat))

/-- Guarded return of a preimage list `xs`: checks `xs.length ≤ cap` and entries `≤ wireCap`. -/
def preRetList (cap wireCap : ℕ) (xs : List ℕ) (ks : List PreCont) : PreState :=
  if xs.length ≤ cap ∧ xs.all (fun v => decide (v ≤ wireCap)) then .ret (some xs) ks
  else .fail

/-- Generous wire cap for `outPreimagesBounded` from initial query `w0` and fuel `fuel`. -/
def preWireCap (D : AugDag) (K : DagCache) (fuel w0 : ℕ) : ℕ :=
  dagWireCap D K + w0 + fuel * (K.outputs.foldl max 0)

theorem preWireCap_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {fuel w0 : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hw0 : ComputableInPolyTime w0 encIn encNat) :
    ComputableInPolyTime (fun x => preWireCap (D x) (K x) (fuel x) (w0 x)) encIn encNat := by
  unfold preWireCap
  exact binary_add' (binary_add' (dagWireCap_polyTime hD hK) hw0)
    (binary_mul' (unary_to_binary.comp hfuel) (listMax_binary (eDagCache_outputs_polyTime hK)))

/-- One step of the `PreState` continuation machine. -/
def preRunStep (par : PrePar) (st : PreState) : PreState :=
  let D := (Prod.fst ∘ Prod.fst ∘ Prod.fst) par
  let K := (Prod.snd ∘ Prod.fst ∘ Prod.fst) par
  let AG := (Prod.fst ∘ Prod.snd ∘ Prod.fst) par
  let NS := (Prod.snd ∘ Prod.snd ∘ Prod.fst) par
  let outSteps := (Prod.fst ∘ Prod.snd) par
  let cap := (Prod.fst ∘ Prod.snd ∘ Prod.snd) par
  let wireCap := (Prod.snd ∘ Prod.snd ∘ Prod.snd) par
  match st with
  | .fail => .fail
  | .ret none _ => .ret none []
  | .ret (some xs) [] => .ret (some xs) []
  | .ret (some xs) (k :: ks) =>
    match k with
    | .mapAdd off => preRetList cap wireCap (xs.map (off + ·)) ks
    | .appSecond f d wR oc =>
      if wR ≤ wireCap then .call f d wR (.appJoin xs oc :: ks) else .fail
    | .appJoin osL oc => preRetList cap wireCap (osL ++ xs.map (oc + ·)) ks
    | .compCollect f d =>
      match xs with
      | [] => .ret (some []) ks
      | o :: rest =>
        if o ≤ wireCap then .call f d o (.compNext f d [] rest :: ks) else .fail
    | .compNext f d acc rem =>
      let acc' := acc ++ xs
      match rem with
      | [] => preRetList cap wireCap acc'.dedup ks
      | o :: rest =>
        if o ≤ wireCap ∧ acc'.length ≤ cap * cap then
          .call f d o (.compNext f d acc' rest :: ks)
        else .fail
  | .call fuel i w ks =>
    if w ≤ wireCap then
      match fuel with
      | 0 => .ret none []
      | f + 1 =>
        if NS.getD i false && decide (D.inputs i + K.size i ≤ w) then
          .ret (some []) ks
        else
          match D.nodes[i]? with
          | none => .ret (some []) ks
          | some (.leaf _ cd) =>
            preRetList cap wireCap
              ((List.range cd.2.length).filter fun o => cd.2[o]? == some w) ks
          | some (.gen _ fam t) =>
            let outs := (DagCodeFamily.member fam t).2
            preRetList cap wireCap
              ((List.range outs.length).filter fun o => outs[o]? == some w) ks
          | some (.wire _ m e) =>
            preRetList cap wireCap (wirePreimagesBounded e cap w m) ks
          | some (.subst n m ρ) =>
            if w < n then preRetList cap wireCap (substPreimagesBounded ρ cap w m) ks
            else .ret none []
          | some (.propagate count) =>
            if 2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧
                (w - 2 * count) / 2 - 1 < count then
              preRetList cap wireCap [(w - 2 * count) / 2 - 1] ks
            else .ret (some []) ks
          | some (.append n c d) =>
            let sc := K.size c
            let oc := K.outputCount c
            if w < n then .call f c w (.appSecond f d w oc :: ks)
            else if w < n + sc then .call f c w ks
            else .call f c w (.appSecond f d (w - sc) oc :: ks)
          | some (.parallel n p a b) =>
            let sa := K.size a
            let oa := K.outputCount a
            if w < n then .call f a w ks
            else if w < n + p then .call f b (w - n) (.mapAdd oa :: ks)
            else if w < n + p + sa then .call f a (w - p) ks
            else .call f b (w - (n + sa)) (.mapAdd oa :: ks)
          | some (.replicate n k c) =>
            let sc := K.size c
            let oc := K.outputCount c
            if w < k * n then
              if n = 0 then .ret (some []) ks
              else .call f c (w % n) (.mapAdd (w / n * oc) :: ks)
            else if 0 < sc ∧ (w - k * n) / sc < k then
              let q := (w - k * n) / sc
              let u := n + (w - k * n) % sc
              if u ≤ wireCap then .call f c u (.mapAdd (q * oc) :: ks) else .fail
            else .ret (some []) ks
          | some (.comp n d c) =>
            let sc := K.size c
            let mc := K.outputCount c
            if n + sc ≤ w then
              let w' := mc + (w - (n + sc))
              if w' ≤ wireCap then .call f d w' ks else .fail
            else if AG.getD d false then .ret (some []) ks
            else .call f c w (.compCollect f d :: ks)
          | some (.pi n k fam) =>
            if n ≤ w then
              let g := w - n
              if g < memberSizeSum fam k then
                let t := dagLocate (memberSizeSum fam) k g
                let off := memberSizeSum fam t
                let outOff := memberOutputSum fam t
                let outs := (DagCodeFamily.member fam t).2
                preRetList cap wireCap
                  (((List.range outs.length).filter fun r =>
                    outs[r]?.map (Circuit.shiftCodeWire n off) == some w).map (outOff + ·)) ks
              else .ret (some []) ks
            else
              let ts := (augFamilyInputMembersBounded fam n k w).filter (· < k)
              preRetList cap wireCap
                ((ts.flatMap fun t =>
                  let outOff := memberOutputSum fam t
                  let outs := (DagCodeFamily.member fam t).2
                  ((List.range outs.length).filter fun r => outs[r]? == some w).map
                    (outOff + ·)).dedup) ks
          | some (.balanced _ op unit k _) =>
            if k = 0 then .call f unit w ks
            else
              let outs := if k = 1 then K.outputCount i else K.outputCount op
              if outs ≤ cap then
                preRetList cap wireCap
                  ((List.range cap).filter fun o =>
                    decide (o < outs) &&
                      (outDescBounded D K outSteps (f + 1) i o == some (some w))) ks
              else .fail
    else .fail

/-- Run `preRunStep` for `steps` iterations. -/
def preRun (par : PrePar) (steps : ℕ) (st : PreState) : PreState :=
  (preRunStep par)^[steps] st

/-- Bounded-step output-preimage descent: returns `some (D.outPreimagesDesc K AG fuel i w)` when
`outSteps`, `cap`, `steps` suffice, and `none` otherwise. -/
def outPreimagesBounded (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps cap steps fuel i w : ℕ) : Option (Option (List ℕ)) :=
  let par : PrePar := (((D, K), (AG, dagNoSubst D)), (outSteps, cap, preWireCap D K fuel w))
  match preRun par steps (.call fuel i w []) with
  | .ret val [] => some val
  | _ => none

private theorem preRetList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {cap wireCap : γ → ℕ} {xs : γ → List ℕ} {ks : γ → List PreCont}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hwcap : ComputableInPolyTime wireCap encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hks : ComputableInPolyTime ks encIn (encList ePreCont)) :
    ComputableInPolyTime (fun x => preRetList (cap x) (wireCap x) (xs x) (ks x))
      encIn ePreState := by
  unfold preRetList
  have hlen : ComputableInPolyTime (fun x => (xs x).length) encIn encUnary :=
    (length_list encNat).comp hxs
  have hleLen := binary_le' (unary_to_binary.comp hlen) (unary_to_binary.comp hcap)
  have hall : ComputableInPolyTime
      (fun x => (xs x).all (fun v => decide (v ≤ wireCap x))) encIn encBool :=
    allWith (test := fun p : ℕ × ℕ => decide (p.2 ≤ p.1))
      (binary_le' (snd encNat encNat) (fst encNat encNat)) hwcap hxs
  have hcond := bool_and' hleLen hall
  have hres := hcond.ite
    (ePreState_ret_polyTime ((optionSome (encList encNat)).comp hxs) hks)
    (const (encOut := ePreState) .fail)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg ePreState
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

/-- Test whether an optional binary number is a specified value. -/
theorem optionNat_beq_some_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {opt : γ → Option ℕ} {w : γ → ℕ}
    (hopt : ComputableInPolyTime opt encIn (encOption encNat))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => opt x == some (w x)) encIn encBool := by
  have h := optionElimPair hopt (const false)
    (binary_beq' (snd encIn encNat) (hw.comp (fst encIn encNat)))
  refine h.of_enc_eq fun x => ?_
  apply congrArg encBool
  cases opt x <;> simp

private theorem optionOptionNat_beq_some_some_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {opt : γ → Option (Option ℕ)} {w : γ → ℕ}
    (hopt : ComputableInPolyTime opt encIn (encOption (encOption encNat)))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => opt x == some (some (w x))) encIn encBool := by
  have h := optionElimPair hopt (const false)
    (optionNat_beq_some_polyTime (snd encIn (encOption encNat))
      (hw.comp (fst encIn (encOption encNat))))
  refine h.of_enc_eq fun x => ?_
  apply congrArg encBool
  cases opt x with
  | none => simp
  | some inner => cases inner <;> simp

private theorem augDag_inputs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {i : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (D x).inputs (i x)) encIn encNat := by
  have hns := augDag_nodes_polyTime hD
  have hget := listGetElem?_binary hns (unary_to_binary.comp hi)
  have hres := optionElimPair hget (const 0)
    ((eAugNodeData_elim_polyTime
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (binary_mul' (fst' (snd' (snd encIn _))) (fst' (snd encIn _)))
      (binary_add' (fst' (snd encIn _)) (fst' (snd' (snd encIn _))))
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (fst' (snd encIn _))
      (binary_mul' (const 2) (snd encIn encNat))).comp
      ((fst encIn eAugNode).prod (augNodeToData_polyTime (snd encIn eAugNode))))
  refine hres.of_enc_eq fun x => ?_
  apply congrArg encNat
  dsimp only [Function.comp_apply, Dag.inputs]
  cases hnd : (D x).nodes[i x]? with
  | none => rfl
  | some nd =>
    cases nd <;> simp [DagNode.inputs, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum]; omega

-- Explicit code and generated code use the same search over output positions.
private theorem outputPositions_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {outs : γ → List ℕ} {w : γ → ℕ}
    (houts : ComputableInPolyTime outs encIn (encList encNat))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun x => (List.range (outs x).length).filter fun i => (outs x)[i]? == some (w x))
      encIn (encList encNat) :=
  filterWithInput (test := fun x i => (outs x)[i]? == some (w x))
    (listRange_unary ((length_list encNat).comp houts))
    (optionNat_beq_some_polyTime
      (listGetElem?_binary (houts.comp (fst encIn encNat)) (snd encIn encNat))
      (hw.comp (fst encIn encNat)))

private theorem offsetPositions_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {off : γ → ℕ} {xs : γ → List ℕ}
    (hoff : ComputableInPolyTime off encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (xs x).map (off x + ·)) encIn (encList encNat) :=
  mapWithInput (f := fun x i => off x + i) hxs
    (binary_add' (hoff.comp (fst encIn encNat)) (snd encIn encNat))

private abbrev encPreCall :=
  encProd ePrePar
    (encProd encUnary (encProd encUnary (encProd encNat (encList ePreCont))))

-- Read the node descriptor and enter the appropriate child or return a result.
private theorem preRunStep_call_polyTime :
    ComputableInPolyTime (fun q : PrePar × (ℕ × ℕ × ℕ × List PreCont) =>
      let (fuel, i, w, ks) := q.2
      preRunStep q.1 (.call fuel i w ks))
      encPreCall ePreState := by
  poly_fields ⟨⟨⟨⟨hD, hK⟩, hAG, hNS⟩, houtS, hcap, hwcap⟩, hfuel, hi, hw, hks⟩ from
    encPreCall
  have hf := unary_sub' hfuel (const 1)
  have hnsList := augDag_nodes_polyTime hD
  have hget := listGetElem?_binary hnsList (unary_to_binary.comp hi)
  have hshort := bool_and' (listGetDWithInput hNS hi false)
    (binary_le'
      (binary_add' (augDag_inputs_polyTime hD hi) (dagCache_size_polyTime hK hi)) hw)
  have hbody := optionElimPair hget (ePreState_ret_polyTime (const (some [])) hks)
    ((eAugNodeData_elim_polyTime
      -- leaf
      (by
        poly_fields ⟨hp, _, _, houts⟩ from encProd encPreCall (encProd encNat encCode)
        exact preRetList_polyTime (hcap.comp hp) (hwcap.comp hp)
          (outputPositions_polyTime houts (hw.comp hp)) (hks.comp hp))
      -- gen
      (by
        poly_fields ⟨hp, _, hfam, ht⟩ from
          encProd encPreCall (encProd encNat (encProd eAugFamily encNat))
        have houts := snd' (augFamily_memberCode_polyTime hfam ht)
        exact preRetList_polyTime (hcap.comp hp) (hwcap.comp hp)
          (outputPositions_polyTime houts (hw.comp hp)) (hks.comp hp))
      -- comp
      (by
        poly_fields ⟨hp, hn, hd, hc⟩ from
          encProd encPreCall (encProd encNat (encProd encUnary encUnary))
        have hf' := hf.comp hp; have hw' := hw.comp hp; have hks' := hks.comp hp
        have hK2 := hK.comp hp; have hwcap2 := hwcap.comp hp
        have hsc := dagCache_size_polyTime hK2 hc
        have hmc := dagCache_outputCount_polyTime hK2 hc
        have hwNext := binary_add' hmc (binary_sub' hw' (binary_add' hn hsc))
        exact ite_decide (binary_le' (binary_add' hn hsc) hw')
          (ite_decide (binary_le' hwNext hwcap2)
            (ePreState_call_polyTime hf' hd hwNext hks')
            (const (encOut := ePreState) .fail))
          ((listGetDWithInput (hAG.comp hp) hd false).ite
            (ePreState_ret_polyTime (const (some [])) hks')
            (ePreState_call_polyTime hf' hc hw'
              (cons' (ePreCont_compCollect_polyTime hf' hd) hks'))))
      -- append
      (by
        poly_fields ⟨hp, hn, hc, hd⟩ from
          encProd encPreCall (encProd encNat (encProd encUnary encUnary))
        have hf' := hf.comp hp; have hw' := hw.comp hp; have hks' := hks.comp hp
        have hK2 := hK.comp hp
        have hsc := dagCache_size_polyTime hK2 hc
        have hoc := dagCache_outputCount_polyTime hK2 hc
        exact ite_decide (binary_lt' hw' hn)
          (ePreState_call_polyTime hf' hc hw'
            (cons' (ePreCont_appSecond_polyTime hf' hd hw' hoc) hks'))
          (ite_decide (binary_lt' hw' (binary_add' hn hsc))
            (ePreState_call_polyTime hf' hc hw' hks')
            (ePreState_call_polyTime hf' hc hw'
              (cons' (ePreCont_appSecond_polyTime hf' hd (binary_sub' hw' hsc) hoc) hks'))))
      -- replicate
      (by
        poly_fields ⟨hp, hn, hk, hc⟩ from
          encProd encPreCall (encProd encNat (encProd encNat encUnary))
        have hf' := hf.comp hp; have hw' := hw.comp hp; have hks' := hks.comp hp
        have hK2 := hK.comp hp; have hwcap2 := hwcap.comp hp
        have hsc := dagCache_size_polyTime hK2 hc
        have hoc := dagCache_outputCount_polyTime hK2 hc
        have hkn := binary_mul' hk hn
        have hq2 := binary_div' (binary_sub' hw' hkn) hsc
        have hu := binary_add' hn (binary_mod' (binary_sub' hw' hkn) hsc)
        exact ite_decide (binary_lt' hw' hkn)
          (ite_decide (binary_eq' hn (const 0))
            (ePreState_ret_polyTime (const (some [])) hks')
            (ePreState_call_polyTime hf' hc (binary_mod' hw' hn)
              (cons' (ePreCont_mapAdd_polyTime (binary_mul' (binary_div' hw' hn) hoc)) hks')))
          ((bool_and' (binary_lt' (const 0) hsc) (binary_lt' hq2 hk)).ite
            (ite_decide (binary_le' hu hwcap2)
              (ePreState_call_polyTime hf' hc hu
                (cons' (ePreCont_mapAdd_polyTime (binary_mul' hq2 hoc)) hks'))
              (const (encOut := ePreState) .fail))
            (ePreState_ret_polyTime (const (some [])) hks')))
      -- parallel
      (by
        poly_fields ⟨hp, hn, hpp, ha', hb'⟩ from
          encProd encPreCall (encProd encNat (encProd encNat (encProd encUnary encUnary)))
        have hf' := hf.comp hp; have hw' := hw.comp hp; have hks' := hks.comp hp
        have hK2 := hK.comp hp
        have hsa := dagCache_size_polyTime hK2 ha'
        have hoa := dagCache_outputCount_polyTime hK2 ha'
        exact ite_decide (binary_lt' hw' hn)
          (ePreState_call_polyTime hf' ha' hw' hks')
          (ite_decide (binary_lt' hw' (binary_add' hn hpp))
            (ePreState_call_polyTime hf' hb' (binary_sub' hw' hn)
              (cons' (ePreCont_mapAdd_polyTime hoa) hks'))
            (ite_decide (binary_lt' hw' (binary_add' (binary_add' hn hpp) hsa))
              (ePreState_call_polyTime hf' ha' (binary_sub' hw' hpp) hks')
              (ePreState_call_polyTime hf' hb' (binary_sub' hw' (binary_add' hn hsa))
                (cons' (ePreCont_mapAdd_polyTime hoa) hks')))))
      -- wire
      (by
        poly_fields ⟨hp, _, hm, he⟩ from
          encProd encPreCall (encProd encNat (encProd encNat eWireExpr))
        exact preRetList_polyTime (hcap.comp hp) (hwcap.comp hp)
          (wirePreimagesBounded_polyTime he (hcap.comp hp) (hw.comp hp) hm) (hks.comp hp))
      -- subst
      (by
        poly_fields ⟨hp, hn, hm, hρ⟩ from
          encProd encPreCall (encProd encNat (encProd encNat eSubstExpr))
        have hw' := hw.comp hp
        exact ite_decide (binary_lt' hw' hn)
          (preRetList_polyTime (hcap.comp hp) (hwcap.comp hp)
            (substPreimagesBounded_polyTime hρ (hcap.comp hp) hw' hm) (hks.comp hp))
          (const (encOut := ePreState) (.ret none [])))
      -- pi
      (by
        let encB := encProd encPreCall (encProd encNat (encProd encNat eAugFamily))
        poly_fields ⟨hp, hn, hk, hfam⟩ from encB
        have hw' := hw.comp hp; have hks' := hks.comp hp
        have hcap2 := hcap.comp hp; have hwcap2 := hwcap.comp hp
        have hg := binary_sub' hw' hn
        have htot := augFamily_sizeSum_polyTime hfam hk
        have ht := dagLocate_polyTime hfam hk hg
          (augFamily_sizeSum_polyTime (fst eAugFamily encNat) (snd eAugFamily encNat))
        have hoff := augFamily_sizeSum_polyTime hfam ht
        have houtOff := augFamily_outputSum_polyTime hfam ht
        have houts := snd' (augFamily_memberCode_polyTime hfam ht)
        have hshift := mapWithInput
          (f := fun b o =>
            let t := dagLocate (memberSizeSum b.2.2.2) b.2.2.1 (b.1.2.2.2.1 - b.2.1)
            Cslib.Circuits.Circuit.shiftCodeWire b.2.1 (memberSizeSum b.2.2.2 t) o)
          houts (shiftCodeWire_polyTime (hn.comp (fst encB encNat))
            (hoff.comp (fst encB encNat)) (snd encB encNat))
        have hmap1 := offsetPositions_polyTime houtOff (outputPositions_polyTime hshift hw')
        have hts := filterWithInput
          (test := fun b t => decide (t < b.2.2.1))
          (augFamily_inputMembersBounded_polyTime hfam hn hk hw')
          (binary_lt' (snd encB encNat) (hk.comp (fst encB encNat)))
        have hflat := flatMapWithInput
          (f := fun b t =>
            let outs := (DagCodeFamily.member b.2.2.2 t).2
            let outOff := memberOutputSum b.2.2.2 t
            ((List.range outs.length).filter
              (fun o => outs[o]? == some b.1.2.2.2.1)).map (outOff + ·))
          hts
          (by
            poly_fields ⟨hb, ht'⟩ from encProd encB encNat
            have houts' := snd' (augFamily_memberCode_polyTime (hfam.comp hb) ht')
            exact offsetPositions_polyTime (augFamily_outputSum_polyTime (hfam.comp hb) ht')
              (outputPositions_polyTime houts' (hw'.comp hb)))
        exact ite_decide (binary_le' hn hw')
          (ite_decide (binary_lt' hg htot)
            (preRetList_polyTime hcap2 hwcap2 hmap1 hks')
            (ePreState_ret_polyTime (const (some [])) hks'))
          (preRetList_polyTime hcap2 hwcap2 (listDedup_polyTime hflat) hks'))
      -- balanced
      (by
        let encB := encProd encPreCall
          (encProd encNat (encProd encUnary (encProd encUnary (encProd encNat eAugFamily))))
        poly_fields ⟨hp, _, hop, hunit, hk, _⟩ from encB
        have hf' := hf.comp hp; have hfuel' := hfuel.comp hp
        have hi' := hi.comp hp; have hw' := hw.comp hp; have hks' := hks.comp hp
        have hD2 := hD.comp hp; have hK2 := hK.comp hp
        have houtS2 := houtS.comp hp; have hcap2 := hcap.comp hp
        have hwcap2 := hwcap.comp hp
        have houts := ite_decide (binary_eq' hk (const 1))
          (dagCache_outputCount_polyTime hK2 hi') (dagCache_outputCount_polyTime hK2 hop)
        have hrng := listRange_unary hcap2
        have hfilt := filterWithInput
          (test := fun b o =>
            let outs :=
              if b.2.2.2.2.1 = 1 then b.1.1.1.1.2.outputCount b.1.2.2.1
              else b.1.1.1.1.2.outputCount b.2.2.1
            decide (o < outs) &&
              (outDescBounded b.1.1.1.1.1 b.1.1.1.1.2 b.1.1.2.1 b.1.2.1 b.1.2.2.1 o ==
                some (some b.1.2.2.2.1)))
          hrng
          (by
            poly_fields ⟨hb2, ho2⟩ from encProd encB encNat
            exact bool_and' (binary_lt' ho2 (houts.comp hb2))
              (optionOptionNat_beq_some_some_polyTime
                (outDescBounded_polyTime (hD2.comp hb2) (hK2.comp hb2) (houtS2.comp hb2)
                  (hfuel'.comp hb2) (hi'.comp hb2) ho2)
                (hw'.comp hb2)))
        exact ite_decide (binary_eq' hk (const 0))
          (ePreState_call_polyTime hf' hunit hw' hks')
          (ite_decide (binary_le' houts (unary_to_binary.comp hcap2))
            (preRetList_polyTime hcap2 hwcap2 hfilt hks')
            (const (encOut := ePreState) .fail)))
      -- propagate
      (by
        poly_fields ⟨hp, hcnt⟩ from encProd encPreCall encNat
        have hw' := hw.comp hp; have hks' := hks.comp hp
        have h2c := binary_mul' (const 2) hcnt
        have hsub := binary_sub' hw' h2c
        have hval := binary_sub' (binary_div' hsub (const 2)) (const 1)
        have hc1 := binary_le' (binary_add' h2c (const 2)) hw'
        have hc2 := binary_eq' (binary_mod' hsub (const 2)) (const 0)
        have hc3 := binary_lt' hval hcnt
        exact (bool_and' hc1 (bool_and' hc2 hc3)).ite
          (preRetList_polyTime (hcap.comp hp) (hwcap.comp hp) (cons' hval (const [])) hks')
          (ePreState_ret_polyTime (const (some [])) hks'))).comp
      ((fst encPreCall eAugNode).prod (augNodeToData_polyTime (snd encPreCall eAugNode))))
  have result := ite_decide (binary_le' hw hwcap)
    (ite_decide (binary_eq' (unary_to_binary.comp hfuel) (const 0))
      (const (encOut := ePreState) (.ret none []))
      (hshort.ite (ePreState_ret_polyTime (const (some [])) hks) hbody))
    (const (encOut := ePreState) .fail)
  refine result.of_enc_eq fun q => ?_
  apply congrArg ePreState
  rcases q with ⟨⟨⟨⟨D, K⟩, ⟨AG, NS⟩⟩, ⟨outSteps, cap, wireCap⟩⟩, fuel, i, w, ks⟩
  simp only [Function.comp_apply, preRunStep]
  by_cases hw : w ≤ wireCap
  · simp only [hw, ↓reduceIte]
    cases fuel with
    | zero => simp
    | succ f =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hsh : (NS.getD i false && decide (D.inputs i + K.size i ≤ w)) = true
      · simp only [hsh, ↓reduceIte]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        cases hnd : D.nodes[i]? with
        | none => rfl
        | some nd =>
          cases nd <;>
            simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
              Sum.elim_inl, Sum.elim_inr]
          case gen => rfl
          case pi =>
            simp only [List.length_map, List.getElem?_map]
            rfl
          case replicate | propagate => simp only [Bool.and_eq_true, decide_eq_true_eq]
  · simp only [hw, ↓reduceIte]

private abbrev encPreRet :=
  encProd ePrePar
    (encProd (encOption (encList encNat)) (encList ePreCont))

-- Resume the top continuation with the result of the completed search.
private theorem preRunStep_ret_polyTime :
    ComputableInPolyTime (fun q : PrePar × (Option (List ℕ) × List PreCont) =>
      let (val, ks) := q.2
      preRunStep q.1 (.ret val ks))
      encPreRet ePreState := by
  poly_fields ⟨⟨_, _, hcap, hwcap⟩, hval, hks⟩ from encPreRet
  have result := optionElimPair hval (const (encOut := ePreState) (.ret none []))
    (by
      let encW := encProd encPreRet (encList encNat)
      poly_fields ⟨hr, hxs⟩ from encW
      have hks' := hks.comp hr; have hcap2 := hcap.comp hr; have hwcap2 := hwcap.comp hr
      have hempty := (listIsEmpty' ePreCont).comp hks'
      have hhd : ComputableInPolyTime
          (fun p => (p.1.2.2 : List PreCont).headD (.mapAdd 0)) encW ePreCont :=
        (headD (encA := ePreCont) (encL := encList ePreCont) (.mapAdd 0)).comp hks'
      have htl := (listTail ePreCont).comp hks'
      have hpop := (ePreCont_elim_polyTime
        -- mapAdd
        (by
          poly_fields ⟨hp, hoff⟩ from encProd encW encNat
          exact preRetList_polyTime (hcap2.comp hp) (hwcap2.comp hp)
            (offsetPositions_polyTime hoff (hxs.comp hp)) (htl.comp hp))
        -- appSecond
        (by
          poly_fields ⟨hp, hf', hd, hwR, hoc⟩ from
            encProd encW (encProd encUnary (encProd encUnary (encProd encNat encNat)))
          exact ite_decide (binary_le' hwR (hwcap2.comp hp))
            (ePreState_call_polyTime hf' hd hwR
              (cons' (ePreCont_appJoin_polyTime (hxs.comp hp) hoc) (htl.comp hp)))
            (const (encOut := ePreState) .fail))
        -- appJoin
        (by
          poly_fields ⟨hp, hosL, hoc⟩ from encProd encW (encProd (encList encNat) encNat)
          have hmapped := offsetPositions_polyTime hoc (hxs.comp hp)
          have hcat := (listAppend encNat).comp (hosL.prod hmapped)
          exact preRetList_polyTime (hcap2.comp hp) (hwcap2.comp hp) hcat (htl.comp hp))
        -- compCollect
        (by
          poly_fields ⟨hp, hf', hd⟩ from encProd encW (encProd encUnary encUnary)
          have hxs' := hxs.comp hp; have htl' := htl.comp hp
          have ho := (headD (encA := encNat) (encL := encList encNat) 0).comp hxs'
          have hrest := (listTail encNat).comp hxs'
          exact ((listIsEmpty' encNat).comp hxs').ite
            (ePreState_ret_polyTime (const (some [])) htl')
            (ite_decide (binary_le' ho (hwcap2.comp hp))
              (ePreState_call_polyTime hf' hd ho
                (cons' (ePreCont_compNext_polyTime hf' hd (const []) hrest) htl'))
              (const (encOut := ePreState) .fail)))
        -- compNext
        (by
          poly_fields ⟨hp, hf', hd, hacc, hrem⟩ from
            encProd encW
              (encProd encUnary (encProd encUnary (encProd (encList encNat) (encList encNat))))
          have hcap3 := hcap2.comp hp; have hwcap3 := hwcap2.comp hp; have htl' := htl.comp hp
          have hacc' := (listAppend encNat).comp (hacc.prod (hxs.comp hp))
          have ho := (headD (encA := encNat) (encL := encList encNat) 0).comp hrem
          have hrest := (listTail encNat).comp hrem
          have hcapB := unary_to_binary.comp hcap3
          have hlenOk := binary_le' (unary_to_binary.comp ((length_list encNat).comp hacc'))
            (binary_mul' hcapB hcapB)
          exact ((listIsEmpty' encNat).comp hrem).ite
            (preRetList_polyTime hcap3 hwcap3 (listDedup_polyTime hacc') htl')
            ((bool_and' (binary_le' ho hwcap3) hlenOk).ite
              (ePreState_call_polyTime hf' hd ho
                (cons' (ePreCont_compNext_polyTime hf' hd hacc' hrest) htl'))
              (const (encOut := ePreState) .fail)))).comp (id'.prod hhd)
      exact hempty.ite
        (ePreState_ret_polyTime ((optionSome (encList encNat)).comp hxs) (const [])) hpop)
  refine result.of_enc_eq fun q => ?_
  apply congrArg ePreState
  rcases q with ⟨⟨⟨⟨D, K⟩, ⟨AG, NS⟩⟩, ⟨outSteps, cap, wireCap⟩⟩, val, ks⟩
  simp only [Function.comp_apply, preRunStep]
  cases val with
  | none => rfl
  | some xs =>
    cases ks with
    | nil => simp
    | cons k rest =>
      simp only [Option.elim_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons]
      cases k <;> simp only [ePreCont_elim, ePreCont_toSum, Sum.elim_inr, Sum.elim_inl]
      case compCollect => cases xs <;> simp
      case compNext f d acc rem => cases rem <;> simp

private theorem preRunStep_polyTime :
    ComputableInPolyTime (fun q : PrePar × PreState => preRunStep q.1 q.2)
      (encProd ePrePar ePreState) ePreState := by
  have h := ePreState_elim_polyTime preRunStep_call_polyTime preRunStep_ret_polyTime
    (const (encOut := ePreState) .fail)
  exact h.of_enc_eq fun q => by
    apply congrArg ePreState
    rcases q with ⟨par, st⟩
    cases st <;> simp [ePreState_elim, ePreState_toSum]
    rfl

private def preContOk (U B C : ℕ) : PreCont → Prop
  | .mapAdd off => off.size ≤ B
  | .appSecond f d wR oc => f ≤ U ∧ d ≤ U ∧ wR.size ≤ B ∧ oc.size ≤ B
  | .appJoin osL oc => osL.length ≤ C ∧ (∀ v ∈ osL, v.size ≤ B) ∧ oc.size ≤ B
  | .compCollect f d => f ≤ U ∧ d ≤ U
  | .compNext f d acc rem =>
    f ≤ U ∧ d ≤ U ∧ acc.length ≤ C * C ∧ rem.length ≤ C ∧
      (∀ v ∈ acc, v.size ≤ B) ∧ (∀ v ∈ rem, v.size ≤ B)

private theorem length_preList_le {xs : List ℕ} {M B : ℕ} (hl : xs.length ≤ M)
    (hm : ∀ v ∈ xs, v.size ≤ B) : (encList encNat xs).length ≤ M * (2 * B + 1) := by
  have h := length_encList_le_of_forall encNat xs B (fun v hv => by
    simpa only [length_encNat_eq_size] using hm v hv)
  exact h.trans (Nat.mul_le_mul_right _ hl)

private theorem length_ePreCont_le {U B C : ℕ} {k : PreCont} (hk : preContOk U B C k) :
    (ePreCont k).length ≤ 10 * U + 10 * B + 2 * (C * C + C) * (2 * B + 1) + 28 := by
  have splitBudget : 2 * (C * C + C) * (2 * B + 1) =
      2 * (C * C * (2 * B + 1)) + 2 * (C * (2 * B + 1)) := by ring
  cases k <;>
    simp only [preContOk, ePreCont_apply, ePreCont_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encNat_eq_size, length_encProd, encUnary_apply,
      List.length_replicate] at hk ⊢
  case' appJoin =>
    obtain ⟨hlen, hmem, hoc⟩ := hk
    have hleft := length_preList_le hlen hmem
  case' compNext =>
    obtain ⟨hf, hd, haL, hrL, haM, hrM⟩ := hk
    have hacc := length_preList_le haL haM
    have hrem := length_preList_le hrL hrM
  all_goals omega

private def preStateOk (L U B C : ℕ) : PreState → Prop
  | .fail => True
  | .call f i w ks =>
    f ≤ U ∧ i ≤ U ∧ w.size ≤ B ∧ ks.length ≤ L ∧ ∀ k ∈ ks, preContOk U B C k
  | .ret none ks => ks.length ≤ L ∧ ∀ k ∈ ks, preContOk U B C k
  | .ret (some xs) ks =>
    xs.length ≤ C ∧ (∀ v ∈ xs, v.size ≤ B) ∧ ks.length ≤ L ∧
      ∀ k ∈ ks, preContOk U B C k

private theorem preContOk.cons {ks : List PreCont} {k : PreCont} {L U B C : ℕ}
    (hlen : ks.length ≤ L) (hks : ∀ c ∈ ks, preContOk U B C c) (hk : preContOk U B C k) :
    (k :: ks).length ≤ L + 1 ∧ ∀ c ∈ k :: ks, preContOk U B C c :=
  ⟨Nat.succ_le_succ hlen, List.forall_mem_cons.mpr ⟨hk, hks⟩⟩

private theorem preRunStep_ok (par : PrePar) {L U B : ℕ}
    (hU : (encList eAugNode par.1.1.1.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode par.1.1.1.nodes).length + (eDagCache par.1.1.2).length +
      2 * par.2.2.2.size + 4 ≤ B)
    {st : PreState} (hok : preStateOk L U B par.2.2.1 st) :
    preStateOk (L + 1) U B par.2.2.1 (preRunStep par st) := by
  rcases par with ⟨⟨⟨D, K⟩, ⟨AG, NS⟩⟩, ⟨outSteps, cap, wireCap⟩⟩
  dsimp only at hU hB hok ⊢
  have hRetOk : ∀ xs ks, ks.length ≤ L + 1 → (∀ k ∈ ks, preContOk U B cap k) →
      preStateOk (L + 1) U B cap (preRetList cap wireCap xs ks) := fun xs ks hl hks => by
    unfold preRetList
    split_ifs with hcond
    · refine ⟨hcond.1, fun v hv => ?_, hl, hks⟩
      have hall := List.all_eq_true.1 hcond.2 v hv
      exact (Nat.size_le_size (of_decide_eq_true hall)).trans (by omega)
    · trivial
  cases st with
  | fail => trivial
  | ret val ks =>
    cases val with
    | none => exact ⟨by simp, by simp⟩
    | some xs =>
      obtain ⟨hxsL, hxsM, hlen, hks⟩ := hok
      cases ks with
      | nil => exact ⟨hxsL, hxsM, by simp, by simp⟩
      | cons k rest =>
        obtain ⟨hk, hrest⟩ := List.forall_mem_cons.mp hks
        rw [List.length_cons] at hlen
        have htail : rest.length ≤ L := by omega
        have hrl := htail.trans (Nat.le_succ _)
        cases k with
        | mapAdd | appJoin => exact hRetOk _ rest hrl hrest
        | appSecond f d wR oc =>
          obtain ⟨hf, hd, hwR, hoc⟩ := hk
          dsimp only [preRunStep, Function.comp_apply]
          split_ifs with h1
          · refine ⟨hf, hd, (Nat.size_le_size h1).trans (by omega), preContOk.cons htail hrest ?_⟩
            exact ⟨hxsL, hxsM, hoc⟩
          · trivial
        | compCollect f d =>
          obtain ⟨hf, hd⟩ := hk
          dsimp only [preRunStep, Function.comp_apply]
          cases xs with
          | nil => exact ⟨by simp, by simp, hrl, hrest⟩
          | cons o tl =>
            dsimp only
            split_ifs with h1
            · refine ⟨hf, hd, (Nat.size_le_size h1).trans (by omega), preContOk.cons htail hrest ?_⟩
              exact ⟨hf, hd, by simp, by simp at hxsL; omega, by simp,
                fun v hv => hxsM v (List.mem_cons_of_mem _ hv)⟩
            · trivial
        | compNext f d acc rem =>
          obtain ⟨hf, hd, haL, hrL, haM, hrM⟩ := hk
          dsimp only [preRunStep, Function.comp_apply]
          cases rem with
          | nil => exact hRetOk _ rest hrl hrest
          | cons o tl =>
            dsimp only
            split_ifs with h1
            · refine ⟨hf, hd, (Nat.size_le_size h1.1).trans (by omega),
                preContOk.cons htail hrest ?_⟩
              exact ⟨hf, hd, h1.2, by simp at hrL; omega, List.forall_mem_append.mpr ⟨haM, hxsM⟩,
                (List.forall_mem_cons.mp hrM).2⟩
            · trivial
  | call fuel i w ks =>
    obtain ⟨hf, hi, hw, hlen, hks⟩ := hok
    have hkl : ks.length ≤ L + 1 := by omega
    dsimp only [preRunStep, Function.comp_apply]
    by_cases hwCap : w ≤ wireCap
    · simp only [hwCap, ↓reduceIte]
      have hwS : w.size ≤ wireCap.size := Nat.size_le_size hwCap
      cases fuel with
      | zero => exact ⟨by simp, by simp⟩
      | succ f =>
        dsimp only
        split_ifs
        · exact ⟨by simp, by simp, hkl, hks⟩
        · cases hnd : D.nodes[i]? with
          | none => exact ⟨by simp, by simp, hkl, hks⟩
          | some nd =>
            have hfields := (payload_le_length_eAugNode _).trans
              (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
            cases nd with
            | leaf | gen | wire => exact hRetOk _ ks hkl hks
            | subst n m ρ =>
              dsimp only; split_ifs
              · exact hRetOk _ ks hkl hks
              · exact ⟨by simp, by simp⟩
            | propagate count =>
              dsimp only; split_ifs
              · exact hRetOk _ ks hkl hks
              · exact ⟨by simp, by simp, hkl, hks⟩
            | pi n k fam =>
              dsimp only; split_ifs
              · exact hRetOk _ ks hkl hks
              · exact ⟨by simp, by simp, hkl, hks⟩
              · exact hRetOk _ ks hkl hks
            | balanced n op unit k fam =>
              dsimp only at hfields
              dsimp only; split_ifs
              · exact ⟨by omega, by omega, hw, hkl, hks⟩
              · exact hRetOk _ ks hkl hks
              · trivial
              · exact hRetOk _ ks hkl hks
              · trivial
            | append n c d =>
              dsimp only at hfields
              have hoc := size_dagCache_outputCount_le K c
              dsimp only; split_ifs
              · refine ⟨by omega, by omega, hw, preContOk.cons hlen hks ?_⟩
                exact ⟨by omega, by omega, hw, by omega⟩
              · exact ⟨by omega, by omega, hw, hkl, hks⟩
              · refine ⟨by omega, by omega, hw, preContOk.cons hlen hks ?_⟩
                exact ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hw,
                  by omega⟩
            | parallel n p a b =>
              dsimp only at hfields
              have hoa := size_dagCache_outputCount_le K a
              dsimp only; split_ifs
              · exact ⟨by omega, by omega, hw, hkl, hks⟩
              · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hw,
                  preContOk.cons hlen hks ?_⟩
                dsimp only [preContOk]; omega
              · exact ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hw,
                  hkl, hks⟩
              · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.sub_le _ _)).trans hw,
                  preContOk.cons hlen hks ?_⟩
                dsimp only [preContOk]; omega
            | replicate n k c =>
              dsimp only at hfields
              have hoc := size_dagCache_outputCount_le K c
              dsimp only; split_ifs with h1 h2 h3 h4
              · exact ⟨by simp, by simp, hkl, hks⟩
              · refine ⟨by omega, by omega, (Nat.size_le_size (Nat.mod_le _ _)).trans hw,
                  preContOk.cons hlen hks ?_⟩
                have hmulS := size_mul_le (w / n) (K.outputCount c)
                have hdivS := Nat.size_le_size (Nat.div_le_self w n)
                dsimp only [preContOk]; omega
              · refine ⟨by omega, by omega, (Nat.size_le_size h4).trans (by omega),
                  preContOk.cons hlen hks ?_⟩
                have hmulS := size_mul_le ((w - k * n) / K.size c) (K.outputCount c)
                have hdivS := (Nat.size_le_size (Nat.div_le_self (w - k * n) (K.size c))).trans
                  (Nat.size_le_size (Nat.sub_le w (k * n)))
                dsimp only [preContOk]; omega
              · trivial
              · exact ⟨by simp, by simp, hkl, hks⟩
            | comp n d c =>
              dsimp only at hfields
              dsimp only; split_ifs with h1 h2 h3
              · exact ⟨by omega, by omega, (Nat.size_le_size h2).trans (by omega), hkl, hks⟩
              · trivial
              · exact ⟨by simp, by simp, hkl, hks⟩
              · refine ⟨by omega, by omega, hw, preContOk.cons hlen hks ?_⟩
                exact ⟨by omega, by omega⟩
    · simp only [hwCap, ↓reduceIte]; trivial

private theorem length_ePreState_le {L U B C : ℕ} {st : PreState} (hok : preStateOk L U B C st) :
    (ePreState st).length ≤
      6 * U + 6 * B + 2 * C * (2 * B + 1) +
        L * (20 * U + 20 * B + 4 * (C * C + C) * (2 * B + 1) + 57) + 16 := by
  have stack {ks : List PreCont} (hl : ks.length ≤ L) (hm : ∀ k ∈ ks, preContOk U B C k) :
      (encList ePreCont ks).length ≤
        L * (20 * U + 20 * B + 4 * (C * C + C) * (2 * B + 1) + 57) := by
    have h := length_encList_le_of_forall ePreCont ks _ (fun k hk => length_ePreCont_le (hm k hk))
    exact h.trans (Nat.mul_le_mul hl (le_of_eq (by ring)))
  rcases st with ⟨f, i, w, ks⟩ | ⟨_ | xs, ks⟩ | _ <;>
    simp only [preStateOk, ePreState_apply, ePreState_toSum, encSum_inl, encSum_inr,
      List.length_cons, encUnit_apply, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size, encOption_none, encOption_some] at hok ⊢
  · obtain ⟨hf, hi, hw, hl, hm⟩ := hok
    have := stack hl hm
    omega
  · have := stack hok.1 hok.2
    omega
  · obtain ⟨hxs, hmem, hl, hm⟩ := hok
    have hks := stack hl hm
    have hlist := length_preList_le hxs hmem
    rw [Nat.mul_assoc 2 C]
    omega
  · omega

/-- Polynomial-time computability of `outPreimagesBounded` in unary `outSteps`, `cap`, `steps`,
`fuel`, `i` and binary `w`. -/
theorem outPreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps cap steps fuel i w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (houtS : ComputableInPolyTime outSteps encIn encUnary)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime
      (fun x => outPreimagesBounded (D x) (K x) (AG x) (outSteps x) (cap x) (steps x)
        (fuel x) (i x) (w x))
      encIn (encOption (encOption (encList encNat))) := by
  have hwcap := preWireCap_polyTime hD hK hfuel hw
  have hpar : ComputableInPolyTime
      (fun x => (((D x, K x), (AG x, dagNoSubst (D x))),
        (outSteps x, cap x, preWireCap (D x) (K x) (fuel x) (w x))))
      encIn ePrePar :=
    ((hD.prod hK).prod (hAG.prod (dagNoSubst_polyTime hD))).prod
      (houtS.prod (hcap.prod hwcap))
  have hst0 := ePreState_call_polyTime hfuel hi hw (const (encOut := encList ePreCont) [])
  let U : γ → ℕ := fun x => (encList eAugNode (D x).nodes).length + fuel x + i x + 4
  let B : γ → ℕ := fun x =>
    (encList eAugNode (D x).nodes).length + (eDagCache (K x)).length +
      2 * (preWireCap (D x) (K x) (fuel x) (w x)).size + (w x).size + 4
  have hiter := (iterateWith_spec
    (step := fun p st => preRunStep p st) hpar hsteps hst0 preRunStep_polyTime
    (fun x s st => preStateOk s (U x) (B x) (cap x) st)
    (fun x => ⟨by dsimp only [U]; omega, by dsimp only [U]; omega,
      by dsimp only [B]; omega, by simp, by simp⟩)
    (fun x s st _ hok => preRunStep_ok _ (by dsimp only [U]; omega) (by dsimp only [B]; omega) hok)
    (size := fun x =>
      6 * U x + 6 * B x + 2 * cap x * (2 * B x + 1) +
        steps x * (20 * U x + 20 * B x + 4 * (cap x * cap x + cap x) * (2 * B x + 1) + 57) + 16)
    (by
      have hfPB := hfuel.polyBounded
      have hiPB := hi.polyBounded
      have hcapPB := hcap.polyBounded
      have hstPB := hsteps.polyBounded
      have hwPB := (binary_size.comp hw).polyBounded
      have hwcPB := (binary_size.comp hwcap).polyBounded
      have hUPB : PolyBounded (fun x => (encIn x).length) U :=
        (((augDag_nodes_polyTime hD).polyBounded_length.add hfPB).add hiPB).add
          (PolyBounded.const 4)
      have hBPB : PolyBounded (fun x => (encIn x).length) B :=
        ((((augDag_nodes_polyTime hD).polyBounded_length.add hK.polyBounded_length).add
          ((PolyBounded.const 2).mul hwcPB)).add hwPB).add (PolyBounded.const 4)
      have h2B1 := ((PolyBounded.const 2).mul hBPB).add (PolyBounded.const 1)
      have hCC := (hcapPB.mul hcapPB).add hcapPB
      exact (((((PolyBounded.const 6).mul hUPB).add ((PolyBounded.const 6).mul hBPB)).add
        (((PolyBounded.const 2).mul hcapPB).mul h2B1)).add
        (hstPB.mul (((((PolyBounded.const 20).mul hUPB).add ((PolyBounded.const 20).mul hBPB)).add
          (((PolyBounded.const 4).mul hCC).mul h2B1)).add (PolyBounded.const 57)))).add
        (PolyBounded.const 16))
    (fun x s st hs hok => by
      have hle := length_ePreState_le hok
      have hmul := Nat.mul_le_mul_right
        (20 * U x + 20 * B x + 4 * (cap x * cap x + cap x) * (2 * B x + 1) + 57) hs
      exact hle.trans (Nat.add_le_add_right (Nat.add_le_add_left hmul _) _))).1
  have hres := (ePreState_elim_polyTime
    (const (encOut := encOption (encOption (encList encNat))) none)
    (by
      have hp := snd encIn (encProd (encOption (encList encNat)) (encList ePreCont))
      exact ((listIsEmpty' ePreCont).comp (snd' hp)).ite
        ((optionSome (encOption (encList encNat))).comp (fst' hp))
        (const none))
    (const none)).comp (id'.prod hiter)
  refine hres.of_enc_eq fun x => ?_
  apply congrArg (encOption (encOption (encList encNat)))
  dsimp only [Function.comp_apply, outPreimagesBounded, preRun]
  cases (preRunStep (((D x, K x), (AG x, dagNoSubst (D x))),
      (outSteps x, cap x, preWireCap (D x) (K x) (fuel x) (w x))))^[steps x]
      (.call (fuel x) (i x) (w x) []) with
  | fail => rfl
  | call _ _ _ _ => rfl
  | ret val ks =>
    cases ks with
    | nil => simp [ePreState_elim, ePreState_toSum]
    | cons _ _ => simp [ePreState_elim, ePreState_toSum]

/-! ### Section 3: Compositional execution bound `PreExecBound` -/

/-- Exact execution bound for `preRunStep` on node `i` of `(D, K)` with `D.allGates` and
`dagNoSubst D`: for every `fuel` (`i < fuel ≤ D.nodes.length`), every wire `w`, every `wireCap`
satisfying `dagWireCap D K ≤ wireCap` and `w + fuel * (K.outputs.foldl max 0) ≤ wireCap`, and
every continuation stack `ks`, `preRunStep` computes `D.outPreimagesDesc K D.allGates fuel i w`
in at most `steps` steps and returns a list of length `≤ cap`. -/
def PreExecBound (D : AugDag) (K : DagCache) (outSteps cap i steps : ℕ) : Prop :=
  ∀ fuel w wireCap ks, i < fuel → fuel ≤ D.nodes.length →
    dagWireCap D K ≤ wireCap → w + fuel * (K.outputs.foldl max 0) ≤ wireCap →
    let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
    match D.outPreimagesDesc K D.allGates fuel i w with
    | some os =>
      os.length ≤ cap ∧
        ∃ s ≤ steps, (preRunStep par)^[s] (.call fuel i w ks) = .ret (some os) ks
    | none =>
      ∃ s ≤ steps, (preRunStep par)^[s] (.call fuel i w ks) = .ret none []

theorem PreExecBound.mono {D : AugDag} {K : DagCache} {outSteps cap i s₁ s₂ : ℕ}
    (h : PreExecBound D K outSteps cap i s₁) (hle : s₁ ≤ s₂) :
    PreExecBound D K outSteps cap i s₂ := fun fuel w wireCap ks hf hfn hwc hw => by
  have h1 := h fuel w wireCap ks hf hfn hwc hw
  cases hv : D.outPreimagesDesc K D.allGates fuel i w with
  | none =>
    rw [hv] at h1; obtain ⟨s, hs, hr⟩ := h1; exact ⟨s, hs.trans hle, hr⟩
  | some os =>
    rw [hv] at h1; obtain ⟨hL, s, hs, hr⟩ := h1; exact ⟨hL, s, hs.trans hle, hr⟩

/-- Exact agreement of `outPreimagesBounded` with `Dag.outPreimagesDesc` under `PreExecBound`. -/
theorem outPreimagesBounded_eq {D : AugDag} {K : DagCache} {outSteps cap steps fuel i w : ℕ}
    (hExec : PreExecBound D K outSteps cap i steps)
    (hi : i < fuel) (hfn : fuel ≤ D.nodes.length) :
    outPreimagesBounded D K D.allGates outSteps cap steps fuel i w =
      some (D.outPreimagesDesc K D.allGates fuel i w) := by
  unfold outPreimagesBounded preRun
  dsimp only
  have h := hExec fuel w (preWireCap D K fuel w) [] hi hfn
    (by unfold preWireCap; omega) (by unfold preWireCap; omega)
  cases hv : D.outPreimagesDesc K D.allGates fuel i w with
  | none =>
    rw [hv] at h
    obtain ⟨_, hs, hrun⟩ := h
    rw [iterate_add_of_fixed _ hrun rfl hs]
  | some os =>
    rw [hv] at h
    obtain ⟨_, _, hs, hrun⟩ := h
    rw [iterate_add_of_fixed _ hrun rfl hs]

private theorem preRetList_of_outPre {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {fuel i w cap wireCap : ℕ} {os : List ℕ} {ks : List PreCont}
    (hi : i < fuel) (hwc : dagWireCap D K ≤ wireCap)
    (hres : D.outPreimagesDesc K D.allGates fuel i w = some os)
    (hlen : os.length ≤ cap) :
    preRetList cap wireCap os ks = .ret (some os) ks := by
  unfold preRetList
  have hall : os.all (fun v => decide (v ≤ wireCap)) = true := by
    rw [List.all_eq_true]
    intro o ho
    have hlt := ((D.outPreimagesDesc_spec hD hB hK fuel i hi w os hres o).1 ho).1
    have hko := dagWireCap_outputCount_lt (D := D) (K := K) (j := i)
    rw [(hK i).2.1] at hko
    exact decide_eq_true (by omega)
  simp only [hlen, hall, and_self, ↓reduceIte]

private theorem preRunStep_noSubst_short {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap wireCap fuel i w : ℕ} {ks : List PreCont}
    (hi : i < fuel) (hiN : i < D.nodes.length) (hwCap : w ≤ wireCap)
    (hsh : ((dagNoSubst D).getD i false && decide (D.inputs i + K.size i ≤ w)) = true) :
    D.outPreimagesDesc K D.allGates fuel i w = some [] ∧
      (preRunStep (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap)))^[1]
        (.call fuel i w ks) = .ret (some []) ks := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
  have hnil := outPreimagesDesc_eq_nil_of_ge hD hB hK hi hiN hsh.1 hsh.2
  refine ⟨hnil, ?_⟩
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh.1, hsh.2,
      decide_true, Bool.and_self, ↓reduceIte]

private theorem filter_range_cap_eq {cap outs : ℕ} (hle : outs ≤ cap) (p : ℕ → Bool) :
    (List.range cap).filter (fun o => decide (o < outs) && p o) = (List.range outs).filter p := by
  have heq : cap = outs + (cap - outs) := by omega
  rw [heq, List.range_add, List.filter_append]
  have h1 : (List.range outs).filter (fun o => decide (o < outs) && p o) =
      (List.range outs).filter p := by
    refine List.filter_congr fun o ho => ?_
    rw [List.mem_range] at ho
    simp [ho]
  have h2 : ((List.range (cap - outs)).map (outs + ·)).filter (fun o => decide (o < outs) && p o) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho
    simp only [List.mem_map, List.mem_range] at ho
    obtain ⟨j, _, rfl⟩ := ho
    simp
  rw [h1, h2, List.append_nil]

-- A child call either returns to its continuation with a bounded list, or
-- aborts the whole stack. Only a successful call runs the offset continuation.
private abbrev PreCallResult (par : PrePar) (cap steps : ℕ) (start : PreState)
    (ks : List PreCont) (res : Option (List ℕ)) : Prop :=
  match res with
  | some os =>
    os.length ≤ cap ∧ ∃ s ≤ steps, (preRunStep par)^[s] start = .ret (some os) ks
  | none => ∃ s ≤ steps, (preRunStep par)^[s] start = .ret none []

private theorem PreExecBound.tailCall {D : AugDag} {K : DagCache}
    {outSteps cap steps budget c f u wireCap : ℕ} {ks : List PreCont} {start : PreState}
    (hC : PreExecBound D K outSteps cap c steps)
    (hStep : preRunStep (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      start = .call f c u ks)
    (hc : c < f) (hf : f ≤ D.nodes.length) (hwc : dagWireCap D K ≤ wireCap)
    (hu : u + f * K.outputs.foldl max 0 ≤ wireCap) (hs : steps + 1 ≤ budget) :
    PreCallResult (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      cap budget start ks (D.outPreimagesDesc K D.allGates f c u) := by
  have run := hC f u wireCap ks hc hf hwc hu
  cases hv : D.outPreimagesDesc K D.allGates f c u with
  | none =>
    rw [hv] at run
    obtain ⟨s, ht, hr⟩ := run
    exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, hStep, hr]⟩
  | some os =>
    rw [hv] at run
    obtain ⟨hlen, s, ht, hr⟩ := run
    exact ⟨hlen, s + 1, by omega, by rw [Function.iterate_succ_apply, hStep, hr]⟩

private theorem PreExecBound.mapAdd {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {outSteps cap steps budget i w c f u wireCap off : ℕ} {ks : List PreCont}
    (hC : PreExecBound D K outSteps cap c steps)
    (hStep : preRunStep (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      (.call (f + 1) i w ks) = .call f c u (.mapAdd off :: ks))
    (hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
      (D.outPreimagesDesc K D.allGates f c u).map (·.map (off + ·)))
    (hi : i < f + 1) (hc : c < f) (hf : f ≤ D.nodes.length) (hwc : dagWireCap D K ≤ wireCap)
    (hu : u + f * K.outputs.foldl max 0 ≤ wireCap) (hs : steps + 2 ≤ budget) :
    PreCallResult (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      cap budget (.call (f + 1) i w ks) ks (D.outPreimagesDesc K D.allGates (f + 1) i w) := by
  have run := hC.tailCall hStep hc hf hwc hu le_rfl
  rw [hEq]
  cases hv : D.outPreimagesDesc K D.allGates f c u with
  | none =>
    rw [hv] at run
    obtain ⟨s, ht, hr⟩ := run
    exact ⟨s, by omega, hr⟩
  | some os =>
    rw [hv] at run
    obtain ⟨hlen, s, ht, hr⟩ := run
    have hlen' : (os.map (off + ·)).length ≤ cap := by simpa only [List.length_map] using hlen
    refine ⟨hlen', s + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', hr]
    exact preRetList_of_outPre hD hB hK hi hwc (by rw [hEq, hv]; rfl) hlen'

-- All rules use positive fuel and return immediately on an out-of-range wire
-- in a substitution-free sub-DAG. Only the remaining case depends on the node.
private theorem PreExecBound.of_not_short {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D) {outSteps cap i steps : ℕ}
    (hs : 1 ≤ steps)
    (h : ∀ (f w wireCap : ℕ) (ks : List PreCont), i < f + 1 → f + 1 ≤ D.nodes.length →
      dagWireCap D K ≤ wireCap → w + (f + 1) * K.outputs.foldl max 0 ≤ wireCap →
      i < D.nodes.length → w ≤ wireCap →
      ¬ ((dagNoSubst D).getD i false && decide (D.inputs i + K.size i ≤ w)) = true →
      let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      PreCallResult par cap steps (.call (f + 1) i w ks) ks
        (D.outPreimagesDesc K D.allGates (f + 1) i w)) :
    PreExecBound D K outSteps cap i steps := by
  intro fuel w wireCap ks hi hfn hwc hw
  have hiN := hi.trans_le hfn
  have hwCap : w ≤ wireCap := by omega
  by_cases hsh : ((dagNoSubst D).getD i false && decide (D.inputs i + K.size i ≤ w)) = true
  · obtain ⟨hnil, hstep⟩ := preRunStep_noSubst_short hD hB hK hi hiN hwCap hsh
    rw [hnil]
    exact ⟨Nat.zero_le _, 1, hs, hstep⟩
  · cases fuel with
    | zero => omega
    | succ f => exact h f w wireCap ks hi hfn hwc hw hiN hwCap hsh

theorem preExecBound_leaf {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hcap : cd.2.length ≤ cap) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      set os := (List.range cd.2.length).filter fun o => cd.2[o]? == some w
      have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some os := by
        simp only [Dag.outPreimagesDesc, hx, os]
      have hlen : os.length ≤ cap :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hcap)
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
        Bool.false_eq_true, ↓reduceIte, hx]
      exact preRetList_of_outPre hD hB hK hi hwc hres hlen

theorem preExecBound_gen {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n t : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.gen n fam t)) (hcap : 2 ≤ cap) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      set outs := (DagCodeFamily.member fam t).2
      set os := (List.range outs.length).filter fun o => outs[o]? == some w
      have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some os := by
        simp only [Dag.outPreimagesDesc, hx, outs, os]
      have hlen : os.length ≤ cap := by
        have h1 : os.length ≤ outs.length :=
          (List.length_filter_le _ _).trans (by rw [List.length_range])
        have h2 : outs.length ≤ 2 := by
          change (fam.memberCode t).2.length ≤ 2
          cases fam with
          | broadcastSources _ _ _ => simp [AugFamily.memberCode]
          | broadcastLinks _ _ _ =>
            simp only [AugFamily.memberCode]
            split_ifs <;> simp
          | adjacentRow _ _ _ => simp [AugFamily.memberCode]
        omega
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
        Bool.false_eq_true, ↓reduceIte, hx]
      exact preRetList_of_outPre hD hB hK hi hwc hres hlen

theorem preExecBound_wire {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg) (hfan : e.fanout ≤ cap) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some (e.preimages w m) := by
        simp only [Dag.outPreimagesDesc, hx]
      have hlen : (e.preimages w m).length ≤ cap :=
        (WireExpr.length_preimages_le hnd w m).trans hfan
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
        Bool.false_eq_true, ↓reduceIte, hx, wirePreimagesBounded_eq hnd hfan]
      exact preRetList_of_outPre hD hB hK hi hwc hres hlen

theorem preExecBound_subst {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hnd : ρ.Nondeg) (hfan : substFanoutPos ρ ≤ cap) :
    PreExecBound D K outSteps cap i 1 := fun fuel w wireCap ks hi hfn hwc hw => by
  have hwCap : w ≤ wireCap := by omega
  have hnsF : (dagNoSubst D).getD i false = false := by
    rw [dagNoSubst_getD_of_getElem? hD hx]; rfl
  cases fuel with
  | zero => omega
  | succ f =>
    by_cases hwn : w < n
    · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some (ρ.preimages w m) := by
        simp only [Dag.outPreimagesDesc, hx, hwn, ↓reduceIte]
      have hlen : (ρ.preimages w m).length ≤ cap :=
        ((SubstExpr.length_preimages_le hnd w m).trans (fanout_le_substFanoutPos ρ)).trans hfan
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hnsF,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, hx, hwn, substPreimagesBounded_eq hnd hfan]
      exact preRetList_of_outPre hD hB hK hi hwc hres hlen
    · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = none := by
        simp only [Dag.outPreimagesDesc, hx, hwn, ↓reduceIte]
      rw [hres]
      refine ⟨1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hnsF,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, hx, hwn]

theorem preExecBound_propagate {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) (hcap : 1 ≤ cap) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      by_cases hp :
          2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧ (w - 2 * count) / 2 - 1 < count
      · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w =
            some [(w - 2 * count) / 2 - 1] := by
          simp only [Dag.outPreimagesDesc, hx, hp.1, hp.2.1, hp.2.2, and_self, ↓reduceIte]
        rw [hres]
        refine ⟨by simp [hcap], 1, le_rfl, ?_⟩
        simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
          Bool.false_eq_true, ↓reduceIte, hx, hp.1, hp.2.1, hp.2.2, and_self]
        exact preRetList_of_outPre hD hB hK hi hwc hres (by simp [hcap])
      · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some [] := by
          simp only [Dag.outPreimagesDesc, hx, hp, ↓reduceIte]
        rw [hres]
        refine ⟨Nat.zero_le _, 1, le_rfl, ?_⟩
        simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
          Bool.false_eq_true, ↓reduceIte, hx, hp]

theorem preExecBound_pi {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n k B : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (hvb : augFamilyValidBounds fam n k)
    (hOut : OutPreBound D K i B) (hBcap : B ≤ cap) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      obtain ⟨os, hres, hosL⟩ := hOut (f + 1) w hi hfn
      have hres0 := hres
      have hlen : os.length ≤ cap := hosL.trans hBcap
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
        Bool.false_eq_true, ↓reduceIte, hx]
      simp only [Dag.outPreimagesDesc, hx] at hres
      by_cases hnw : n ≤ w
      · simp only [hnw, ↓reduceIte] at hres ⊢
        by_cases hg : w - n < memberSizeSum fam k
        · simp only [hg, ↓reduceIte, Option.some.injEq] at hres ⊢
          rw [hres]
          exact preRetList_of_outPre hD hB hK hi hwc hres0 hlen
        · simp only [hg, ↓reduceIte, Option.some.injEq] at hres ⊢
          rw [hres]
      · simp only [hnw, ↓reduceIte, Option.some.injEq] at hres ⊢
        rw [augFamilyInputMembersBounded_eq hvb, hres]
        exact preRetList_of_outPre hD hB hK hi hwc hres0 hlen

theorem preExecBound_balanced_pos {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n op unit k : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hk : k ≠ 0)
    (houts : (if k = 1 then K.outputCount i else K.outputCount op) ≤ cap)
    (hOS : dagOutSteps D i ≤ outSteps) :
    PreExecBound D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      set outs := if k = 1 then K.outputCount i else K.outputCount op
      set os := (List.range outs).filter fun o => D.outDesc K (f + 1) i o == some w
      have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some os := by
        simp only [Dag.outPreimagesDesc, hx, hk, ↓reduceIte, outs, os]
      have hlen : os.length ≤ cap :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; exact houts)
      rw [hres]
      refine ⟨hlen, 1, le_rfl, ?_⟩
      simp only [Function.iterate_one, preRunStep, Function.comp_apply, hwCap, hsh,
        Bool.false_eq_true, ↓reduceIte, hx, hk]
      have houtsLe : (if k = 1 then K.outputCount i else K.outputCount op) ≤ cap := houts
      simp only [houtsLe, ↓reduceIte]
      have hfiltEq : (List.range cap).filter (fun o =>
          decide (o < outs) &&
            (outDescBounded D K outSteps (f + 1) i o == some (some w))) = os := by
        rw [filter_range_cap_eq houts]
        refine List.filter_congr fun o _ => ?_
        rw [outDescBounded_eq hD hB hK hi hiN hOS]
        cases D.outDesc K (f + 1) i o <;> simp
      change preRetList cap wireCap ((List.range cap).filter fun o =>
        decide (o < outs) && (outDescBounded D K outSteps (f + 1) i o == some (some w))) ks = _
      rw [hfiltEq]
      exact preRetList_of_outPre hD hB hK hi hwc hres hlen

theorem preExecBound_balanced_zero {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n op unit sU : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.balanced n op unit 0 fam))
    (hU : PreExecBound D K outSteps cap unit sU) :
    PreExecBound D K outSteps cap i (sU + 1) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have huLt : unit < i := hD.lt hx (by simp [DagNode.children])
      have hStep1 : preRunStep (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
          (.call (f + 1) i w ks) = .call f unit w ks := by
        simp only [preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx]
      simp only [Dag.outPreimagesDesc, hx, ↓reduceIte]
      refine hU.tailCall hStep1 (by omega) (by omega) hwc ?_ le_rfl
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ f)) w).trans hw

theorem preExecBound_parallel {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n p a b sa sb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (hA : PreExecBound D K outSteps cap a sa) (hB' : PreExecBound D K outSteps cap b sb) :
    PreExecBound D K outSteps cap i (max sa sb + 2) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have haLt : a < i := hD.lt hx (by simp [DagNode.children])
      have hbLt : b < i := hD.lt hx (by simp [DagNode.children])
      have hfMul : f * K.outputs.foldl max 0 ≤ (f + 1) * K.outputs.foldl max 0 :=
        Nat.mul_le_mul_right _ (Nat.le_succ f)
      set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      by_cases h1 : w < n
      · have hStep1 : preRunStep par (.call (f + 1) i w ks) = .call f a w ks := by
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, h1]
        simp only [Dag.outPreimagesDesc, hx, h1, ↓reduceIte]
        exact hA.tailCall hStep1 (by omega) (by omega) hwc (by omega) (by omega)
      · by_cases h2 : w < n + p
        · have hStep1 : preRunStep par (.call (f + 1) i w ks) =
              .call f b (w - n) (.mapAdd (K.outputCount a) :: ks) := by
            simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
              ↓reduceIte, hx, h1, h2]
          have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
              (D.outPreimagesDesc K D.allGates f b (w - n)).map
                (·.map (K.outputCount a + ·)) := by
            simp only [Dag.outPreimagesDesc, hx, h1, h2, ↓reduceIte]
          exact PreExecBound.mapAdd hD hB hK hB' hStep1 hEq hi (by omega) (by omega)
            hwc (by omega) (by omega)
        · by_cases h3 : w < n + p + K.size a
          · have hStep1 : preRunStep par (.call (f + 1) i w ks) = .call f a (w - p) ks := by
              simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
                ↓reduceIte, hx, h1, h2, h3]
            simp only [Dag.outPreimagesDesc, hx, h1, h2, h3, ↓reduceIte]
            exact hA.tailCall hStep1 (by omega) (by omega) hwc (by omega) (by omega)
          · have hStep1 : preRunStep par (.call (f + 1) i w ks) =
                .call f b (w - (n + K.size a)) (.mapAdd (K.outputCount a) :: ks) := by
              simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
                ↓reduceIte, hx, h1, h2, h3]
            have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
                (D.outPreimagesDesc K D.allGates f b (w - (n + K.size a))).map
                  (·.map (K.outputCount a + ·)) := by
              simp only [Dag.outPreimagesDesc, hx, h1, h2, h3, ↓reduceIte]
            exact PreExecBound.mapAdd hD hB hK hB' hStep1 hEq hi (by omega) (by omega)
              hwc (by omega) (by omega)

theorem preExecBound_replicate {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n k c sc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c))
    (hC : PreExecBound D K outSteps cap c sc) :
    PreExecBound D K outSteps cap i (sc + 2) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
      have hcLtN : c < D.nodes.length := by omega
      have hWB := hB.2.2.2.1 i n k c hx
      have hfMul : f * K.outputs.foldl max 0 ≤ (f + 1) * K.outputs.foldl max 0 :=
        Nat.mul_le_mul_right _ (Nat.le_succ f)
      set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      by_cases h1 : w < k * n
      · by_cases hn0 : n = 0
        · subst hn0; simp at h1
        · have hStep1 : preRunStep par (.call (f + 1) i w ks) =
              .call f c (w % n) (.mapAdd (w / n * K.outputCount c) :: ks) := by
            simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
              ↓reduceIte, hx, h1, hn0]
          have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
              (D.outPreimagesDesc K D.allGates f c (w % n)).map
                (·.map (w / n * K.outputCount c + ·)) := by
            simp only [Dag.outPreimagesDesc, hx, h1, hn0, ↓reduceIte]
          exact PreExecBound.mapAdd hD hB hK hC hStep1 hEq hi (by omega) (by omega)
            hwc (by have := Nat.mod_le w n; omega) le_rfl
      · by_cases h2 : 0 < K.size c ∧ (w - k * n) / K.size c < k
        · set q := (w - k * n) / K.size c
          set u := n + (w - k * n) % K.size c
          have huLt : u < D.inputs c + K.size c := by
            rw [hWB]; have := Nat.mod_lt (w - k * n) h2.1; omega
          have huCap : u < dagWireCap D K := lt_trans huLt (dagWireCap_inputs_add_size_lt hcLtN)
          have huLeW : u ≤ w := by
            have hkn : n ≤ k * n := by
              have hqLt : (w - k * n) / K.size c < k := h2.2
              have hkPos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
                rw [hk0] at hqLt; exact Nat.not_lt_zero _ hqLt
              calc n = 1 * n := (Nat.one_mul n).symm
                _ ≤ k * n := Nat.mul_le_mul_right n hkPos
            have hmod := Nat.mod_le (w - k * n) (K.size c)
            omega
          have hStep1 : preRunStep par (.call (f + 1) i w ks) =
              .call f c u (.mapAdd (q * K.outputCount c) :: ks) := by
            simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
              ↓reduceIte, hx, h1,
              h2.1, h2.2, and_self, show u ≤ wireCap by omega, q, u]
          have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
              (D.outPreimagesDesc K D.allGates f c u).map (·.map (q * K.outputCount c + ·)) := by
            simp only [Dag.outPreimagesDesc, hx, h1, h2.1, h2.2, and_self, ↓reduceIte, q, u]
          exact PreExecBound.mapAdd hD hB hK hC hStep1 hEq hi (by omega) (by omega)
            hwc (by omega) le_rfl
        · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some [] := by
            simp only [Dag.outPreimagesDesc, hx, h1, h2, ↓reduceIte]
          rw [hres]
          refine ⟨Nat.zero_le _, 1, by omega, ?_⟩
          simp only [Function.iterate_one, par, preRunStep, Function.comp_apply, hwCap, hsh,
            Bool.false_eq_true, ↓reduceIte, hx, h1, h2]

-- An append evaluates the left child and, outside its internal wires,
-- the right child. Allow the two budgets to depend on the queried wire:
-- for disjoint halves we need to pay full cost for at most one child.
private theorem PreExecBound.append_of_budget {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {outSteps cap i n c d sc budget B : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hC : PreExecBound D K outSteps cap c sc) (hsc : sc + 1 ≤ budget)
    (hLen : ∀ fuel w os, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some os → os.length ≤ B)
    (hBcap : B ≤ cap)
    (pair : ∀ (f w u wireCap : ℕ), c < f → d < f → f ≤ D.nodes.length →
      dagWireCap D K ≤ wireCap → w + f * K.outputs.foldl max 0 ≤ wireCap →
      u ≤ w → ((w < n ∧ u = w) ∨ n + K.size c ≤ w) →
      let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      ∃ l r : ℕ, l + r + 3 ≤ budget ∧
        (∀ ks, PreCallResult par cap l (.call f c w ks) ks
          (D.outPreimagesDesc K D.allGates f c w)) ∧
        (∀ ks, PreCallResult par cap r (.call f d u ks) ks
          (D.outPreimagesDesc K D.allGates f d u))) :
    PreExecBound D K outSteps cap i budget :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
      have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
      have hw' : w + f * K.outputs.foldl max 0 ≤ wireCap :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ f)) w).trans hw
      let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      by_cases mid : n ≤ w ∧ w < n + K.size c
      · have hStep : preRunStep par (.call (f + 1) i w ks) = .call f c w ks := by
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, mid.1.not_gt, mid.2]
        have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
            D.outPreimagesDesc K D.allGates f c w := by
          simp only [Dag.outPreimagesDesc, hx, mid.1.not_gt, mid.2, ↓reduceIte]
          cases D.outPreimagesDesc K D.allGates f c w <;> simp
        rw [hEq]
        exact hC.tailCall hStep (by omega) (by omega) hwc hw' hsc
      let u := if w < n then w else w - K.size c
      -- Outside the middle interval, both comparisons select the same branch.
      obtain ⟨hu, side, same⟩ : u ≤ w ∧ ((w < n ∧ u = w) ∨ n + K.size c ≤ w) ∧
          (w < n + K.size c ↔ w < n) := by
        unfold u
        split <;> omega
      obtain ⟨l, r, hb, left, right⟩ :=
        pair f w u wireCap (by omega) (by omega) (by omega) hwc hw' hu side
      let second := PreCont.appSecond f d u (K.outputCount c)
      have hStep : preRunStep par (.call (f + 1) i w ks) = .call f c w (second :: ks) := by
        by_cases h : w < n <;>
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, same, second, u, h]
      have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
          match D.outPreimagesDesc K D.allGates f c w, D.outPreimagesDesc K D.allGates f d u with
          | some osL, some osR => some (osL ++ osR.map (K.outputCount c + ·))
          | _, _ => none := by
        by_cases h : w < n <;> simp only [Dag.outPreimagesDesc, hx, same, u, h, ↓reduceIte] <;> rfl
      rw [hEq]
      specialize left (second :: ks)
      generalize D.outPreimagesDesc K D.allGates f c w = lhs at left hEq ⊢
      cases lhs with
      | none =>
        obtain ⟨s, hs, hr⟩ := left
        exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, hStep, hr]⟩
      | some osL =>
        obtain ⟨_, s, hs, hr⟩ := left
        let join := PreCont.appJoin osL (K.outputCount c)
        have hRight : (preRunStep par)^[s + 2] (.call (f + 1) i w ks) =
            .call f d u (join :: ks) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hStep, hr]
          simp only [par, preRunStep, Function.comp_apply, second, join, hu.trans hwCap, ↓reduceIte]
        specialize right (join :: ks)
        generalize D.outPreimagesDesc K D.allGates f d u = rhs at right hEq ⊢
        cases rhs with
        | none =>
          obtain ⟨t, ht, htRun⟩ := right
          exact ⟨t + (s + 2), by omega, by rw [Function.iterate_add_apply, hRight, htRun]⟩
        | some osR =>
          obtain ⟨_, t, ht, htRun⟩ := right
          have hL := (hLen _ w _ hi hfn hEq).trans hBcap
          refine ⟨hL, t + (s + 2) + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply', Function.iterate_add_apply, hRight, htRun]
          exact preRetList_of_outPre hD hB hK hi hwc hEq hL

theorem preExecBound_append {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n c d sc sd B : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hC : PreExecBound D K outSteps cap c sc) (hD' : PreExecBound D K outSteps cap d sd)
    (hLen : ∀ fuel w os, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some os → os.length ≤ B)
    (hBcap : B ≤ cap) :
    PreExecBound D K outSteps cap i (sc + sd + 4) :=
  PreExecBound.append_of_budget hD hB hK hx hC (by omega) hLen hBcap
    fun f w u wireCap hc hd hf hwc hw hu _ =>
      ⟨sc, sd, by omega, fun ks => hC f w wireCap ks hc hf hwc hw,
        fun ks => hD' f u wireCap ks hd hf hwc (by omega)⟩

theorem preExecBound_comp_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c sd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAG : AllGatesTrue D d)
    (hD' : PreExecBound D K outSteps cap d sd) :
    PreExecBound D K outSteps cap i (sd + 1) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
      set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      by_cases h1 : n + K.size c ≤ w
      · have hmcLe : K.outputCount c ≤ K.outputs.foldl max 0 :=
          getD_zero_le_foldl_max K.outputs c
        have hwNext : K.outputCount c + (w - (n + K.size c)) + f * K.outputs.foldl max 0 ≤
            wireCap := by
          have : (f + 1) * K.outputs.foldl max 0 =
              f * K.outputs.foldl max 0 + K.outputs.foldl max 0 := by ring
          omega
        have hStep1 : preRunStep par (.call (f + 1) i w ks) =
            .call f d (K.outputCount c + (w - (n + K.size c))) ks := by
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, h1,
            show K.outputCount c + (w - (n + K.size c)) ≤ wireCap by omega]
        simp only [Dag.outPreimagesDesc, hx, h1, ↓reduceIte]
        exact hD'.tailCall hStep1 (by omega) (by omega) hwc hwNext le_rfl
      · have hAG' : D.allGates.getD d false = true := hAG
        have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some [] := by
          simp only [Dag.outPreimagesDesc, hx, h1, hAG', ↓reduceIte]
        rw [hres]
        refine ⟨Nat.zero_le _, 1, by omega, ?_⟩
        simp only [Function.iterate_one, par, preRunStep, Function.comp_apply, hwCap, hsh,
          Bool.false_eq_true, ↓reduceIte, hx, h1, hAG']

private theorem preRun_compNext_eval {D : AugDag}
    {K : DagCache} {outSteps cap wireCap f d sd : ℕ}
    (hD' : PreExecBound D K outSteps cap d sd)
    (hdLt : d < f) (hfN : f ≤ D.nodes.length) (hwc : dagWireCap D K ≤ wireCap) :
    ∀ rem acc xs ks,
      (∀ o ∈ rem, o + f * (K.outputs.foldl max 0) ≤ wireCap) →
      acc.length + xs.length + rem.length * cap ≤ cap * cap + cap →
      xs.length ≤ cap →
      let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      match Dag.outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) rem with
      | none =>
        ∃ s ≤ rem.length * (sd + 1) + 1,
          (preRunStep par)^[s] (.ret (some xs) (.compNext f d acc rem :: ks)) = .ret none []
      | some ys =>
        ((acc ++ xs ++ ys).dedup.length ≤ cap →
          ((acc ++ xs ++ ys).dedup.all fun v => decide (v ≤ wireCap)) = true →
          ∃ s ≤ rem.length * (sd + 1) + 1,
            (preRunStep par)^[s] (.ret (some xs) (.compNext f d acc rem :: ks)) =
              .ret (some (acc ++ xs ++ ys).dedup) ks) := by
  intro rem
  induction rem with
  | nil =>
    intro acc xs ks _ _ _
    simp only [Dag.outPreimagesCollect, List.append_nil, List.length_nil, Nat.zero_mul,
      Nat.zero_add]
    intro hlen hall
    refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, preRunStep, Function.comp_apply, preRetList, hlen, hall,
      and_self, ↓reduceIte]
  | cons o rest ih =>
    intro acc xs ks hremCap haccBound hxsL
    set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
    have hoCap : o + f * K.outputs.foldl max 0 ≤ wireCap := hremCap o List.mem_cons_self
    have hacc : (acc ++ xs).length + rest.length * cap ≤ cap * cap := by
      rw [List.length_cons, Nat.succ_mul] at haccBound
      rw [List.length_append]
      omega
    have haccLen := (Nat.le_add_right _ _).trans hacc
    have hStep1 : preRunStep par (.ret (some xs) (.compNext f d acc (o :: rest) :: ks)) =
        .call f d o (.compNext f d (acc ++ xs) rest :: ks) := by
      simp only [par, preRunStep, Function.comp_apply, show o ≤ wireCap by omega, haccLen,
        and_self, ↓reduceIte]
    have hDo := hD' f o wireCap (.compNext f d (acc ++ xs) rest :: ks) hdLt hfN hwc hoCap
    simp only [Dag.outPreimagesCollect, List.length_cons, Nat.succ_mul]
    cases hdv : D.outPreimagesDesc K D.allGates f d o with
    | none =>
      rw [hdv] at hDo; obtain ⟨s1, hs1, hr1⟩ := hDo
      refine ⟨s1 + 1, ?_, ?_⟩
      · omega
      · rw [Function.iterate_succ_apply, hStep1, hr1]
    | some xs1 =>
      rw [hdv] at hDo; obtain ⟨hxs1L, s1, hs1, hr1⟩ := hDo
      have hRest := ih (acc ++ xs) xs1 ks
        (fun o' ho' => hremCap o' (List.mem_cons_of_mem _ ho'))
        (by omega) hxs1L
      cases hrv : Dag.outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) rest with
      | none =>
        rw [hrv] at hRest; obtain ⟨s2, hs2, hr2⟩ := hRest
        refine ⟨s2 + (s1 + 1), ?_, ?_⟩
        · omega
        · rw [Function.iterate_add_apply, Function.iterate_succ_apply, hStep1, hr1, hr2]
      | some ys =>
        rw [hrv] at hRest
        intro hlen hall
        rw [← List.append_assoc (acc ++ xs) xs1 ys] at hlen hall ⊢
        obtain ⟨s2, hs2, hr2⟩ := hRest hlen hall
        refine ⟨s2 + (s1 + 1), ?_, ?_⟩
        · omega
        · rw [Function.iterate_add_apply, Function.iterate_succ_apply, hStep1, hr1, hr2]

theorem preExecBound_comp {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c sc sd Bc B : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hC : PreExecBound D K outSteps cap c sc) (hD' : PreExecBound D K outSteps cap d sd)
    (hLenC : ∀ fuel w os, c < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel c w = some os → os.length ≤ Bc)
    (hBccap : Bc ≤ cap)
    (hLenI : ∀ fuel w os, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some os → os.length ≤ B)
    (hBcap : B ≤ cap) :
    PreExecBound D K outSteps cap i (sc + max Bc 1 * (sd + 1) + 4) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw
    hiN hwCap hsh => by
      have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
      have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
      have hmcLe : K.outputCount c ≤ K.outputs.foldl max 0 :=
        getD_zero_le_foldl_max K.outputs c
      have hMulStep : (f + 1) * K.outputs.foldl max 0 =
          f * K.outputs.foldl max 0 + K.outputs.foldl max 0 := by ring
      set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
      by_cases h1 : n + K.size c ≤ w
      · have hwNext : K.outputCount c + (w - (n + K.size c)) + f * K.outputs.foldl max 0 ≤
            wireCap := by omega
        have hStep1 : preRunStep par (.call (f + 1) i w ks) =
            .call f d (K.outputCount c + (w - (n + K.size c))) ks := by
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, h1,
            show K.outputCount c + (w - (n + K.size c)) ≤ wireCap by omega]
        simp only [Dag.outPreimagesDesc, hx, h1, ↓reduceIte]
        have := Nat.mul_le_mul_right (sd + 1) (le_max_right Bc 1)
        exact hD'.tailCall hStep1 (by omega) (by omega) hwc hwNext (by omega)
      · by_cases hAG : D.allGates.getD d false = true
        · have hres : D.outPreimagesDesc K D.allGates (f + 1) i w = some [] := by
            simp only [Dag.outPreimagesDesc, hx, h1, hAG, ↓reduceIte]
          rw [hres]
          refine ⟨Nat.zero_le _, 1, by omega, ?_⟩
          simp only [Function.iterate_one, par, preRunStep, Function.comp_apply, hwCap, hsh,
            Bool.false_eq_true, ↓reduceIte, hx, h1, hAG]
        · have hAGf : D.allGates.getD d false = false := Bool.eq_false_iff.2 hAG
          have hStep1 : preRunStep par (.call (f + 1) i w ks) =
              .call f c w (.compCollect f d :: ks) := by
            simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
              ↓reduceIte, hx, h1, hAGf]
          have hC' := hC f w wireCap (.compCollect f d :: ks) (by omega) (by omega) hwc
            (by omega)
          have hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
              match D.outPreimagesDesc K D.allGates f c w with
              | none => none
              | some os =>
                (Dag.outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) os).map
                  List.dedup := by
            simp only [Dag.outPreimagesDesc, hx, h1, hAGf, Bool.false_eq_true, ↓reduceIte]; rfl
          rw [hEq]
          cases hcv : D.outPreimagesDesc K D.allGates f c w with
          | none =>
            rw [hcv] at hC'; obtain ⟨s1, hs1, hr1⟩ := hC'
            exact ⟨s1 + 1, by omega, by
              rw [Function.iterate_succ_apply, hStep1, hr1]⟩
          | some os =>
            rw [hcv] at hC'; obtain ⟨_, s1, hs1, hr1⟩ := hC'
            have hosBc : os.length ≤ Bc := hLenC f w os (by omega) (by omega) hcv
            have hosCap : ∀ o ∈ os, o + f * K.outputs.foldl max 0 ≤ wireCap := fun o ho => by
              have hlt := ((D.outPreimagesDesc_spec hD hB hK f c (by omega) w os hcv o).1 ho).1
              rw [← (hK c).2.1] at hlt
              omega
            cases os with
            | nil =>
              simp only [Dag.outPreimagesCollect, Option.map_some, List.dedup_nil]
              refine ⟨Nat.zero_le _, s1 + 2, by omega, ?_⟩
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hStep1, hr1]
              rfl
            | cons o rest =>
              have hoCap := hosCap o List.mem_cons_self
              have hStep2 : preRunStep par (.ret (some (o :: rest)) (.compCollect f d :: ks)) =
                  .call f d o (.compNext f d [] rest :: ks) := by
                simp only [par, preRunStep, Function.comp_apply, show o ≤ wireCap by omega,
                  ↓reduceIte]
              have hCall : (preRunStep par)^[s1 + 2] (.call (f + 1) i w ks) =
                  .call f d o (.compNext f d [] rest :: ks) := by
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hStep1, hr1, hStep2]
              have hDo := hD' f o wireCap (.compNext f d [] rest :: ks)
                (by omega) (by omega) hwc hoCap
              dsimp only [Dag.outPreimagesCollect]
              cases hdv : D.outPreimagesDesc K D.allGates f d o with
              | none =>
                rw [hdv] at hDo; obtain ⟨s2, hs2, hr2⟩ := hDo
                have hmul : 1 * (sd + 1) ≤ max Bc 1 * (sd + 1) :=
                  Nat.mul_le_mul_right _ (le_max_right Bc 1)
                refine ⟨s2 + (s1 + 2), by omega, ?_⟩
                rw [Function.iterate_add_apply, hCall, hr2]
              | some xs0 =>
                rw [hdv] at hDo; obtain ⟨hxs0L, s2, hs2, hr2⟩ := hDo
                have hRest := preRun_compNext_eval hD' (by omega) (by omega) hwc
                  rest [] xs0 ks
                  (fun o' ho' => hosCap o' (List.mem_cons_of_mem _ ho'))
                  (by
                    have hrl : rest.length + 1 ≤ cap := by
                      have := hosBc.trans hBccap; simpa using this
                    have hmul : (rest.length + 1) * cap ≤ cap * cap :=
                      Nat.mul_le_mul_right cap hrl
                    rw [Nat.succ_mul] at hmul
                    simp only [List.length_nil, Nat.zero_add]; omega)
                  hxs0L
                have hmul : (rest.length + 1) * (sd + 1) ≤ max Bc 1 * (sd + 1) :=
                  Nat.mul_le_mul_right _ (le_trans (by simpa using hosBc) (le_max_left Bc 1))
                rw [Nat.succ_mul] at hmul
                cases hrv : Dag.outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) rest with
                | none =>
                  rw [hrv] at hRest; obtain ⟨s3, hs3, hr3⟩ := hRest
                  refine ⟨s3 + (s2 + (s1 + 2)), by omega, ?_⟩
                  rw [Function.iterate_add_apply, Function.iterate_add_apply, hCall, hr2, hr3]
                | some ys =>
                  rw [hrv] at hRest
                  have hFull : D.outPreimagesDesc K D.allGates (f + 1) i w =
                      some (xs0 ++ ys).dedup := by
                    rw [hEq, hcv]; simp only [Dag.outPreimagesCollect, hdv, hrv, Option.map_some]
                  have hL := (hLenI (f + 1) w _ hi hfn hFull).trans hBcap
                  have hall :
                      (([] ++ xs0 ++ ys).dedup.all fun v => decide (v ≤ wireCap)) = true := by
                    rw [List.all_eq_true]
                    intro v hv
                    simp only [List.nil_append] at hv
                    have hlt := ((D.outPreimagesDesc_spec hD hB hK (f + 1) i hi w _ hFull v).1 hv).1
                    have hko := dagWireCap_outputCount_lt (D := D) (K := K) (j := i)
                    rw [(hK i).2.1] at hko
                    exact decide_eq_true (by omega)
                  obtain ⟨s3, hs3, hr3⟩ := hRest (by simpa using hL) hall
                  refine ⟨hL, s3 + (s2 + (s1 + 2)), by omega, ?_⟩
                  simp only [List.nil_append] at hr3
                  rw [Function.iterate_add_apply, Function.iterate_add_apply, hCall, hr2, hr3]

end OutPreimagesBounded

/-! ### Section 4: `buildUnhalves` short-circuit, `NodeOk`, and sort/broadcast/checker bounds -/

section StructuralBounds

open BitonicSort (arity mergeTraceSize sortTraceSize)
open WireExpr (idE shiftE)

private theorem dagNoSubst_leaf {D : AugDag} (hD : D.ChildrenEarlier) {i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) : (dagNoSubst D).getD i false = true := by
  rw [dagNoSubst_getD_of_getElem? hD hx]; rfl

private theorem dagNoSubst_wire {D : AugDag} (hD : D.ChildrenEarlier) {i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) : (dagNoSubst D).getD i false = true := by
  rw [dagNoSubst_getD_of_getElem? hD hx]; rfl

private theorem dagNoSubst_replicate {D : AugDag} (hD : D.ChildrenEarlier) {i n k c : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c)) (hc : (dagNoSubst D).getD c false = true) :
    (dagNoSubst D).getD i false = true := by
  rw [dagNoSubst_getD_of_getElem? hD hx]; exact hc

private theorem dagNoSubst_append {D : AugDag} (hD : D.ChildrenEarlier) {i n c d : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : (dagNoSubst D).getD c false = true) (hd : (dagNoSubst D).getD d false = true) :
    (dagNoSubst D).getD i false = true := by
  rw [dagNoSubst_getD_of_getElem? hD hx]; simp only [dagNodeNoSubst, hc, hd, Bool.and_self]

private theorem dagNoSubst_comp {D : AugDag} (hD : D.ChildrenEarlier) {i n d c : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hd : (dagNoSubst D).getD d false = true) (hc : (dagNoSubst D).getD c false = true) :
    (dagNoSubst D).getD i false = true := by
  rw [dagNoSubst_getD_of_getElem? hD hx]; simp only [dagNodeNoSubst, hd, hc, Bool.and_self]

private theorem preRun_comp_wire_nil {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap wireCap fuel i n d c m w : ℕ} {e : WireExpr}
    {ks : List PreCont}
    (hx : D.nodes[i]? = some (.comp n d c)) (hxc : D.nodes[c]? = some (.wire n m e))
    (hnd : e.Nondeg) (hfan : e.fanout ≤ cap)
    (hi : i < fuel) (hfn : fuel ≤ D.nodes.length) (hwCap : w ≤ wireCap)
    (hwn : w < n) (heNil : e.preimages w m = []) :
    let par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
    D.outPreimagesDesc K D.allGates fuel i w = some [] ∧
      ∃ s ≤ 3, (preRunStep par)^[s] (.call fuel i w ks) = .ret (some []) ks := by
  dsimp only
  have hiN : i < D.nodes.length := by omega
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  have hcN : c < D.nodes.length := by omega
  set par : PrePar := (((D, K), (D.allGates, dagNoSubst D)), (outSteps, cap, wireCap))
  by_cases hsh : ((dagNoSubst D).getD i false && decide (D.inputs i + K.size i ≤ w)) = true
  · obtain ⟨hnil, hstep⟩ := preRunStep_noSubst_short hD hB hK hi hiN hwCap hsh
    exact ⟨hnil, 1, by omega, hstep⟩
  · cases fuel with
    | zero => omega
    | succ f =>
      have hnotge : ¬ n + K.size c ≤ w := by omega
      by_cases hAG : D.allGates.getD d false = true
      · refine ⟨by simp only [Dag.outPreimagesDesc, hx, hnotge, hAG, ↓reduceIte],
          1, by omega, ?_⟩
        simp only [Function.iterate_one, par, preRunStep, Function.comp_apply, hwCap, hsh,
          Bool.false_eq_true, ↓reduceIte, hx, hnotge, hAG]
      · have hAGf : D.allGates.getD d false = false := Bool.eq_false_iff.2 hAG
        have hStep1 : preRunStep par (.call (f + 1) i w ks) =
            .call f c w (.compCollect f d :: ks) := by
          simp only [par, preRunStep, Function.comp_apply, hwCap, hsh, Bool.false_eq_true,
            ↓reduceIte, hx, hnotge, hAGf]
        cases f with
        | zero => omega
        | succ f' =>
          have hStep3 : preRunStep par (.ret (some []) (.compCollect (f' + 1) d :: ks)) =
              .ret (some []) ks := rfl
          by_cases hshc :
              ((dagNoSubst D).getD c false && decide (D.inputs c + K.size c ≤ w)) = true
          · obtain ⟨hnilC, hStep2⟩ :=
              preRunStep_noSubst_short hD hB hK (fuel := f' + 1) (outSteps := outSteps)
                (cap := cap) (ks := .compCollect (f' + 1) d :: ks)
                (by omega) hcN hwCap hshc
            rw [Function.iterate_one] at hStep2
            refine ⟨?_, 3, le_rfl, ?_⟩
            · unfold Dag.outPreimagesDesc
              rw [hx]
              simp only [hnotge, hAGf, Bool.false_eq_true, ↓reduceIte]
              rw [hnilC]; rfl
            · have h3 : (preRunStep par)^[3] (.call (f' + 1 + 1) i w ks) =
                  preRunStep par (preRunStep par (preRunStep par (.call (f' + 1 + 1) i w ks))) :=
                rfl
              rw [h3, hStep1, hStep2, hStep3]
          · have hnilC : D.outPreimagesDesc K D.allGates (f' + 1) c w = some [] := by
              simp only [Dag.outPreimagesDesc, hxc, heNil]
            have hStep2 : preRunStep par (.call (f' + 1) c w (.compCollect (f' + 1) d :: ks)) =
                .ret (some []) (.compCollect (f' + 1) d :: ks) := by
              simp only [par, preRunStep, Function.comp_apply, hwCap, hshc, Bool.false_eq_true,
                ↓reduceIte, hxc, wirePreimagesBounded_eq hnd hfan, heNil, preRetList,
                List.length_nil, Nat.zero_le, List.all_nil, and_self]
            refine ⟨?_, 3, le_rfl, ?_⟩
            · unfold Dag.outPreimagesDesc
              rw [hx]
              simp only [hnotge, hAGf, Bool.false_eq_true, ↓reduceIte]
              rw [hnilC]; rfl
            · have h3 : (preRunStep par)^[3] (.call (f' + 1 + 1) i w ks) =
                  preRunStep par (preRunStep par (preRunStep par (.call (f' + 1 + 1) i w ks))) :=
                rfl
              rw [h3, hStep1, hStep2, hStep3]

/-- Non-branching `PreExecBound` for `buildUnhalves`'s `.append inp lc rc`: on `w < inp`, `sl` and
`sr` are disjoint so one child finishes in `≤ 3` steps; on `w ≥ inp + K.size lc`, `lc` hits the
`dagNoSubst` short-circuit in 1 step. Total steps: `max sLc sRc + 7` (avoiding `2^d` blowup). -/
theorem preExecBound_unhalves_append {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap app inp lc rc l sl rt sr mL mR sLc sRc B : ℕ} {eL eR : WireExpr}
    (hxApp : D.nodes[app]? = some (.append inp lc rc))
    (hxLc : D.nodes[lc]? = some (.comp inp l sl))
    (hxRc : D.nodes[rc]? = some (.comp inp rt sr))
    (hxSl : D.nodes[sl]? = some (.wire inp mL eL))
    (hxSr : D.nodes[sr]? = some (.wire inp mR eR))
    (hndL : eL.Nondeg) (hfanL : eL.fanout ≤ cap)
    (hndR : eR.Nondeg) (hfanR : eR.fanout ≤ cap)
    (hDisj : ∀ w < inp, eL.preimages w mL = [] ∨ eR.preimages w mR = [])
    (hNoSubLc : (dagNoSubst D).getD lc false = true)
    (hLc : PreExecBound D K outSteps cap lc sLc) (hRc : PreExecBound D K outSteps cap rc sRc)
    (hLenApp : ∀ fuel w os, app < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel app w = some os → os.length ≤ B)
    (hBcap : B ≤ cap) :
    PreExecBound D K outSteps cap app (max sLc sRc + 7) :=
  PreExecBound.append_of_budget hD hB hK hxApp hLc (by omega) hLenApp hBcap
    fun f w u wireCap hl hr hf hwc hw hu hwire => by
      have hwCap : w ≤ wireCap := by omega
      have right (ks : List PreCont) := hRc f u wireCap ks hr hf hwc (by omega)
      rcases hwire with ⟨hIn, huEq⟩ | hHigh
      · subst u
        rcases hDisj w hIn with heL | heR
        · refine ⟨3, sRc, by omega, ?_, right⟩
          intro ks
          obtain ⟨hnil, run⟩ := preRun_comp_wire_nil hD hB hK hxLc hxSl hndL hfanL
            hl hf hwCap hIn heL (ks := ks) (outSteps := outSteps)
          rw [hnil]
          exact ⟨Nat.zero_le _, run⟩
        · refine ⟨sLc, 3, by omega, fun ks => hLc f w wireCap ks hl hf hwc hw, ?_⟩
          intro ks
          obtain ⟨hnil, run⟩ := preRun_comp_wire_nil hD hB hK hxRc hxSr hndR hfanR
            hr hf hwCap hIn heR (ks := ks) (outSteps := outSteps)
          rw [hnil]
          exact ⟨Nat.zero_le _, run⟩
      · refine ⟨1, sRc, by omega, ?_, right⟩
        intro ks
        have hsh : ((dagNoSubst D).getD lc false && decide (D.inputs lc + K.size lc ≤ w)) =
            true := by
          simp only [hNoSubLc, Dag.inputs, hxLc, Bool.true_and, decide_eq_true_eq]
          exact hHigh
        obtain ⟨hnil, run⟩ := preRunStep_noSubst_short hD hB hK hl (hl.trans_le hf) hwCap hsh
          (ks := ks) (cap := cap) (outSteps := outSteps)
        rw [hnil]
        exact ⟨Nat.zero_le _, 1, le_rfl, run⟩

/-- Combined per-node bounds: `dagOutSteps`, output-preimage length bound (even for `.subst`
nodes), and `PreExecBound`. -/
structure NodeOk (D : AugDag) (K : DagCache) (outSteps cap i os B ps : ℕ) : Prop where
  outS : dagOutSteps D i ≤ os
  preB : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
    D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ B
  exec : PreExecBound D K outSteps cap i ps

/-- Global budget invariant for all nodes `< m` in `D`. -/
def AllNodesOk (D : AugDag) (K : DagCache) (m outSteps cap preSteps : ℕ) : Prop :=
  ∀ j < m, dagOutSteps D j ≤ outSteps ∧ PreExecBound D K outSteps cap j preSteps

private theorem NodeOk.mono {D : AugDag} {K : DagCache}
    {outSteps cap i os₁ os₂ B₁ B₂ ps₁ ps₂ : ℕ}
    (h : NodeOk D K outSteps cap i os₁ B₁ ps₁)
    (hos : os₁ ≤ os₂) (hB : B₁ ≤ B₂) (hps : ps₁ ≤ ps₂) :
    NodeOk D K outSteps cap i os₂ B₂ ps₂ :=
  ⟨h.outS.trans hos,
   fun f w os hf hfn he => (h.preB f w os hf hfn he).trans hB,
   h.exec.mono hps⟩

private theorem allNodesOk_zero (D : AugDag) (K : DagCache) (outSteps cap preSteps : ℕ) :
    AllNodesOk D K 0 outSteps cap preSteps := fun _ hj => absurd hj (Nat.not_lt_zero _)

private theorem AllNodesOk.push {D : AugDag} {K : DagCache} {s s' : DagState} {x : AugNode}
    {i outSteps cap preSteps os B ps : ℕ}
    (hAll : AllNodesOk D K s.nodes.length outSteps cap preSteps) (hp : s.push x = (s', i))
    (hNew : NodeOk D K outSteps cap i os B ps) (hos : os ≤ outSteps) (hps : ps ≤ preSteps) :
    AllNodesOk D K s'.nodes.length outSteps cap preSteps := by
  have hlen : s'.nodes.length = s.nodes.length + 1 := by
    simpa only [hp] using DagState.push_length s x
  have hi : i = s.nodes.length := by simpa only [hp] using DagState.push_index s x
  intro j hj
  rw [hlen] at hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
  · exact hAll j h
  · rw [h.trans hi.symm]
    exact ⟨hNew.outS.trans hos, hNew.exec.mono hps⟩

-- In the absence of substitutions the conditional length bound is total.
private theorem NodeOk.outPreBound {D : AugDag} {K : DagCache}
    {outSteps cap i os B ps : ℕ} (h : NodeOk D K outSteps cap i os B ps)
    (hD : D.ChildrenEarlier) (hns : (dagNoSubst D).getD i false = true) :
    OutPreBound D K i B := by
  intro fuel w hi hf
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
    (outPreimagesDesc_isSome_of_noSubst hD (K := K) (AG := D.allGates) fuel i hi
      (hi.trans_le hf) hns w)
  exact ⟨xs, hxs, h.preB fuel w xs hi hf hxs⟩

private theorem no_output_of_empty_preimage {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D) {i w fuel : ℕ} (hi : i < fuel)
    (hempty : D.outPreimagesDesc K D.allGates fuel i w = some []) :
    ∀ o : ℕ, (D.code i).2[o]? ≠ some w := by
  intro o ho
  have hlt := List.getElem?_eq_some_iff.mp ho
  exact List.not_mem_nil ((D.outPreimagesDesc_spec hD hB hK fuel i hi w [] hempty o).2
    ⟨hlt.choose, ho⟩)

private theorem preLenBound_of_out {D : AugDag} {K : DagCache} {i B : ℕ}
    (hOut : OutPreBound D K i B) :
    ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ B :=
  fun f w os hf hfn he => by
    obtain ⟨os', h', hl⟩ := hOut f w hf hfn
    rw [he] at h'; cases h'; exact hl

private theorem nodeOk_leaf {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hcap : cd.2.length ≤ cap) :
    NodeOk D K outSteps cap i 1 cd.2.length 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   preLenBound_of_out (outPreBound_leaf hx),
   preExecBound_leaf hD hB hK hx hcap⟩

private theorem nodeOk_leaf_nodup {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hnd : cd.2.Nodup) (hcap : cd.2.length ≤ cap) :
    NodeOk D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   preLenBound_of_out (outPreBound_leaf_nodup hx hnd),
   preExecBound_leaf hD hB hK hx hcap⟩

private theorem nodeOk_wire {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg) (hfan : e.fanout ≤ cap) :
    NodeOk D K outSteps cap i 1 e.fanout 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   preLenBound_of_out (outPreBound_wire hx hnd),
   preExecBound_wire hD hB hK hx hnd hfan⟩

private theorem nodeOk_wire_inj {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg) (hfan : e.fanout ≤ cap)
    (hinj : ∀ a < m, ∀ b < m, e.eval a = e.eval b → a = b) :
    NodeOk D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   fun fuel w osL hi _ he => by
     cases fuel with
     | zero => omega
     | succ f =>
       simp only [Dag.outPreimagesDesc, hx, Option.some.injEq] at he
       subst he
       exact WireExpr.length_preimages_le_one hinj w,
   preExecBound_wire hD hB hK hx hnd hfan⟩

private theorem nodeOk_subst {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hnd : ρ.Nondeg) (hfan : substFanoutPos ρ ≤ cap) :
    NodeOk D K outSteps cap i 1 (substFanoutPos ρ) 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   fun fuel w osL hi _ he => by
     cases fuel with
     | zero => omega
     | succ f =>
       simp only [Dag.outPreimagesDesc, hx] at he
       split_ifs at he
       · cases he
         exact (SubstExpr.length_preimages_le hnd w m).trans (fanout_le_substFanoutPos ρ),
   preExecBound_subst hD hB hK hx hnd hfan⟩

private theorem nodeOk_propagate {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) (hcap : 1 ≤ cap) :
    NodeOk D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   preLenBound_of_out (outPreBound_propagate hx),
   preExecBound_propagate hD hB hK hx hcap⟩

private theorem nodeOk_pi {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n k B : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n k fam)) (hvb : augFamilyValidBounds fam n k)
    (hOut : OutPreBound D K i B) (hBcap : B ≤ cap) :
    NodeOk D K outSteps cap i 1 B 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   preLenBound_of_out hOut,
   preExecBound_pi hD hB hK hx hvb hOut hBcap⟩

private theorem nodeOk_parallel {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n p a b osA osB Ba Bb psA psB : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (hA : NodeOk D K outSteps cap a osA Ba psA) (hB' : NodeOk D K outSteps cap b osB Bb psB) :
    NodeOk D K outSteps cap i (max osA osB + 2) (max Ba Bb) (max psA psB + 2) := by
  have haLt : a < i := hD.lt hx (by simp [DagNode.children])
  have hbLt : b < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_parallel hD hB hK hx hA.exec hB'.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
    have := hA.outS; have := hB'.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split_ifs at he
      · exact (hA.preB f w osL (by omega) (by omega) he).trans (le_max_left _ _)
      · obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa using (hB'.preB f (w - n) xs (by omega) (by omega) hv).trans (le_max_right _ _)
      · exact (hA.preB f (w - p) osL (by omega) (by omega) he).trans (le_max_left _ _)
      · obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa using (hB'.preB f _ xs (by omega) (by omega) hv).trans (le_max_right _ _)

private theorem nodeOk_replicate {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n k c osC Bc psC : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c))
    (hC : NodeOk D K outSteps cap c osC Bc psC) :
    NodeOk D K outSteps cap i (osC + 2) Bc (psC + 2) := by
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_replicate hD hB hK hx hC.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]; have := hC.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split_ifs at he
      · cases he; simp
      · obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa using hC.preB f (w % n) xs (by omega) (by omega) hv
      · obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
        simpa using hC.preB f _ xs (by omega) (by omega) hv
      · cases he; simp

private theorem nodeOk_append {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n c d osC osD Bc Bd psC psD : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hC : NodeOk D K outSteps cap c osC Bc psC) (hD' : NodeOk D K outSteps cap d osD Bd psD)
    (hBcap : Bc + Bd ≤ cap) :
    NodeOk D K outSteps cap i (max osC osD + 2) (Bc + Bd) (psC + psD + 4) := by
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  have hLen : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ Bc + Bd := by
    intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split at he
      · rename_i left right hleft hright
        cases he
        have hLc := hC.preB f w left (by omega) (by omega) hleft
        have hLd : right.length ≤ Bd := by
          split_ifs at hright
          · exact hD'.preB f _ right (by omega) (by omega) hright
          · cases hright; simp
          · exact hD'.preB f _ right (by omega) (by omega) hright
        rw [List.length_append, List.length_map]
        exact Nat.add_le_add hLc hLd
      · cases he
  refine ⟨?_, hLen, preExecBound_append hD hB hK hx hC.exec hD'.exec hLen hBcap⟩
  rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
  have := hC.outS; have := hD'.outS; omega

private theorem nodeOk_comp_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c osD osC Bd Bc psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAG : AllGatesTrue D d)
    (hD' : NodeOk D K outSteps cap d osD Bd psD) (hC : NodeOk D K outSteps cap c osC Bc psC) :
    NodeOk D K outSteps cap i (osD + osC + 2) Bd (psD + 1) := by
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_comp_allGates hD hB hK hx hAG hD'.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
    have := hD'.outS; have := hC.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      have hAG' : D.allGates.getD d false = true := hAG
      simp only [Dag.outPreimagesDesc, hx, hAG', ↓reduceIte] at he
      split_ifs at he
      · exact hD'.preB f _ osL (by omega) (by omega) he
      · cases he; simp

private theorem nodeOk_comp {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c osD osC Bd Bc psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : NodeOk D K outSteps cap d osD Bd psD) (hC : NodeOk D K outSteps cap c osC Bc psC)
    (hBccap : Bc ≤ cap) (hBcap : max Bd (Bc * Bd) ≤ cap) :
    NodeOk D K outSteps cap i (osD + osC + 2) (max Bd (Bc * Bd))
      (psC + max Bc 1 * (psD + 1) + 4) := by
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  have hLen : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ max Bd (Bc * Bd) := by
    intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split_ifs at he with h1 h2
      · exact (hD'.preB f _ osL (by omega) (by omega) he).trans (le_max_left _ _)
      · cases he; simp
      · split at he
        · cases he
        · rename_i xs hcv
          have hLc := hC.preB f w xs (by omega) (by omega) hcv
          have hcol : ∀ ys zs, Dag.outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) ys =
              some zs → zs.length ≤ ys.length * Bd := by
            intro ys
            induction ys with
            | nil => intro zs hz; simp only [Dag.outPreimagesCollect] at hz; cases hz; simp
            | cons o rest ih =>
              intro zs hz
              rw [Dag.outPreimagesCollect] at hz
              split at hz
              · rename_i first tail hf ht
                cases hz
                rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
                exact Nat.add_le_add (ih tail ht) (hD'.preB f o first (by omega) (by omega) hf)
              · cases hz
          obtain ⟨zs, hrv, rfl⟩ := Option.map_eq_some_iff.mp he
          have hdedup := (List.dedup_sublist zs).length_le.trans (hcol xs zs hrv)
          exact (hdedup.trans (Nat.mul_le_mul_right Bd hLc)).trans (le_max_right _ _)
  refine ⟨?_, hLen, preExecBound_comp hD hB hK hx hC.exec hD'.exec hC.preB hBccap hLen hBcap⟩
  rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
  have := hD'.outS; have := hC.outS; omega

private theorem nodeOk_comp_of_out {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c osD osC Bd Bc B psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : NodeOk D K outSteps cap d osD Bd psD) (hC : NodeOk D K outSteps cap c osC Bc psC)
    (hOut : OutPreBound D K i B) (hBccap : Bc ≤ cap) (hBcap : B ≤ cap) :
    NodeOk D K outSteps cap i (osD + osC + 2) B (psC + max Bc 1 * (psD + 1) + 4) :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
      have := hD'.outS; have := hC.outS; omega,
   preLenBound_of_out hOut,
   preExecBound_comp hD hB hK hx hC.exec hD'.exec hC.preB hBccap
     (preLenBound_of_out hOut) hBcap⟩

private theorem nodeOk_idE {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m : ℕ}
    (hx : D.nodes[i]? = some (.wire n m idE)) (hcap : 1 ≤ cap) :
    NodeOk D K outSteps cap i 1 1 1 :=
  (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK hx (by simp [WireExpr.Nondeg])
    (by simpa only [WireExpr.fanout] using hcap)).mono le_rfl (by simp [WireExpr.fanout]) le_rfl

private theorem nodeOk_shiftE {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n m s : ℕ}
    (hx : D.nodes[i]? = some (.wire n m (shiftE s))) (hcap : 1 ≤ cap) :
    NodeOk D K outSteps cap i 1 1 1 :=
  (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK hx (by simp [WireExpr.Nondeg])
    (by simpa only [WireExpr.fanout] using hcap)).mono le_rfl (by simp [WireExpr.fanout]) le_rfl

-- For a positive upstream bound, the product already covers unshifted outputs.
-- This is the form used by the circuit builders below.
private theorem nodeOk_comp_pos {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c osD osC Bd Bc psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : NodeOk D K outSteps cap d osD Bd psD) (hC : NodeOk D K outSteps cap c osC Bc psC)
    (hpos : 1 ≤ Bc) (hc : Bc ≤ cap) (hcap : Bc * Bd ≤ cap) :
    NodeOk D K outSteps cap i (osD + osC + 2) (Bc * Bd) (psC + Bc * (psD + 1) + 4) := by
  have hmax : max Bd (Bc * Bd) = Bc * Bd := max_eq_right (Nat.le_mul_of_pos_left _ hpos)
  have h := nodeOk_comp hD hB hK hx hD' hC hc (hmax.le.trans hcap)
  rwa [hmax, max_eq_left hpos] at h

-- Unit upstream fanout preserves the downstream bound.
private theorem nodeOk_comp_one {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap i n d c osD osC Bd psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : NodeOk D K outSteps cap d osD Bd psD) (hC : NodeOk D K outSteps cap c osC 1 psC)
    (hcap : max 1 Bd ≤ cap) :
    NodeOk D K outSteps cap i (osD + osC + 2) Bd (psC + psD + 5) := by
  obtain ⟨hc, hd⟩ := max_le_iff.mp hcap
  simpa only [one_mul, ← Nat.add_assoc] using
    nodeOk_comp_pos hD hB hK hx hD' hC le_rfl hc (by simpa using hd)

/-! ### Wire-expression fanout bounds for sort, broadcast, and checker -/

private theorem nondeg_gatherExpr (n r : ℕ) (hr : 0 < r) : (DagSort.gatherExpr n r).Nondeg := by
  simp [DagSort.gatherExpr, WireExpr.Nondeg]; omega

private theorem fanout_gatherExpr (n r : ℕ) : (DagSort.gatherExpr n r).fanout ≤ 4 * r + 2 := by
  simp only [DagSort.gatherExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem nondeg_layerScatterExpr (n r : ℕ) :
    (DagSort.layerScatterExpr n r).Nondeg := by
  simp [DagSort.layerScatterExpr, WireExpr.Nondeg]

private theorem fanout_layerScatterExpr (n r : ℕ) :
    (DagSort.layerScatterExpr n r).fanout ≤ 2 * r + 4 := by
  simp only [DagSort.layerScatterExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem nondeg_collectExpr (a b n r : ℕ) : (DagSort.collectExpr a b n r).Nondeg := by
  simp [DagSort.collectExpr, WireExpr.Nondeg]

private theorem fanout_collectExpr (a b n r : ℕ) : (DagSort.collectExpr a b n r).fanout = 4 := by
  simp [DagSort.collectExpr, WireExpr.fanout]

private theorem nondeg_unlayerGatherExpr (n r : ℕ) (hr : 0 < r) :
    (DagSort.unlayerGatherExpr n r).Nondeg := by
  simp [DagSort.unlayerGatherExpr, WireExpr.Nondeg]; omega

private theorem fanout_unlayerGatherExpr (n r : ℕ) :
    (DagSort.unlayerGatherExpr n r).fanout ≤ 6 * r + 6 := by
  simp only [DagSort.unlayerGatherExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem nondeg_scatterExpr (n r : ℕ) (hr : 0 < r) : (DagSort.scatterExpr n r).Nondeg := by
  simp [DagSort.scatterExpr, WireExpr.Nondeg]; omega

private theorem fanout_scatterExpr (n r : ℕ) :
    (DagSort.scatterExpr n r).fanout ≤ 2 * r + 2 := by
  simp only [DagSort.scatterExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem nondeg_selectExpr (a t r α β : ℕ) :
    (DagSort.selectExpr a t r α β).Nondeg := by
  simp [DagSort.selectExpr, WireExpr.Nondeg]

private theorem fanout_selectExpr (a t r α β : ℕ) :
    (DagSort.selectExpr a t r α β).fanout = 2 := by
  simp [DagSort.selectExpr, WireExpr.fanout]

private theorem eval_selectExpr_pre (a t r α β i : ℕ) :
    (DagSort.selectExpr a t r α β).eval i =
      if i < a * 2 then α * 2 + i else t * 2 + β * r + (i - a * 2) := by
  simp only [DagSort.selectExpr, WireExpr.eval, Nat.mod_zero, one_mul]
  split <;> omega

private theorem selectExpr_inj_pre {a t r α β : ℕ} (hle : α + a ≤ t) :
    ∀ x y, (DagSort.selectExpr a t r α β).eval x = (DagSort.selectExpr a t r α β).eval y →
      x = y := by
  intro x y hxy
  rw [eval_selectExpr_pre, eval_selectExpr_pre] at hxy
  split_ifs at hxy <;> omega

private theorem selectExpr_disjoint (a b n r w : ℕ) :
    (DagSort.selectExpr a (a + b) r 0 0).preimages w (a * 2 + n * r) = [] ∨
    (DagSort.selectExpr b (a + b) r a n).preimages w (b * 2 + n * r) = [] := by
  by_contra h
  push Not at h
  rcases List.exists_mem_of_ne_nil _ h.1 with ⟨j1, hj1⟩
  rcases List.exists_mem_of_ne_nil _ h.2 with ⟨j2, hj2⟩
  have h1 := WireExpr.mem_preimages.1 hj1
  have h2 := WireExpr.mem_preimages.1 hj2
  rw [eval_selectExpr_pre] at h1 h2
  split_ifs at h1 h2 <;> omega

private theorem fanout_broadcastOutputExpr (count h width : ℕ) :
    (broadcastOutputExpr count h width).fanout ≤ h + width + 2 := by
  unfold broadcastOutputExpr
  split_ifs
  · simp [WireExpr.fanout]
  · simp only [WireExpr.fanout]; split_ifs <;> omega

private theorem fanout_answerWiringExpr (h width : ℕ) :
    (answerWiringExpr h width).fanout ≤ width + 1 := by
  unfold answerWiringExpr
  split_ifs
  · simp [WireExpr.fanout]
  · simp only [WireExpr.fanout]; split_ifs; omega

private theorem fanout_payloadPinExpr (k r : ℕ) :
    (payloadPinExpr k r).fanout ≤ r + 1 := by
  unfold payloadPinExpr
  split_ifs
  · simp [WireExpr.fanout]
  · simp only [WireExpr.fanout]; split_ifs; omega

/-! ### `buildSortTraceAux`, `buildSortTrace`, and `buildBitonicSort` bounds -/

private theorem buildLayer_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r n cmp : ℕ} {st : DagState}
    (hr : 0 < r) (hcap : 4 * r + 4 ≤ cap) (hOS : 9 ≤ outSteps) (hPS : 10 ≤ preSteps)
    (hIn : (st.buildLayer r n cmp).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hAGcmp : AllGatesTrue D cmp) (hPreCmp : OutPreBound D K cmp 1)
    (hArgCmp : ArgPrevOk D K 0 cmp 1)
    (hCmp : NodeOk D K outSteps cap cmp 1 1 1) :
    AllNodesOk D K (st.buildLayer r n cmp).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildLayer r n cmp).2 9 1 10 := by
  have hInv := buildLayer_invariants hD hB hK hIn hAGcmp hPreCmp hArgCmp
  dsimp only [DagState.buildLayer] at hIn hInv ⊢
  rcases hr1 : st.push (.wire ((n + n) * r) (n * (r + r)) (DagSort.gatherExpr n r)) with ⟨s1, g⟩
  rcases hr2 : s1.push (.replicate (r + r) n cmp) with ⟨s2, rep⟩
  rcases hr3 : s2.push (.comp ((n + n) * r) rep g) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (n * (2 + (r + r))) (n * 2 + (n + n) * r)
    (DagSort.layerScatterExpr n r)) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp ((n + n) * r) w inner) with ⟨s5, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn hInv ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (nondeg_gatherExpr n r hr) ((fanout_gatherExpr n r).trans (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_replicate hD hB hK h2x hCmp
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h2x hAGcmp
  have hN3 := nodeOk_comp_allGates hD hB hK h3x hAGrep hN2 hN1
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h4x
    (nondeg_layerScatterExpr n r) ((fanout_layerScatterExpr n r).trans (by omega))
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap res 9 1 10 :=
    (nodeOk_comp_of_out hD hB hK h5x hN4 hN3 hInv.2.1 (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem collectExpr_inj (a b n r : ℕ) :
    ∀ x < (a + b) * 2 + (n + n) * r, ∀ y < (a + b) * 2 + (n + n) * r,
      (DagSort.collectExpr a b n r).eval x = (DagSort.collectExpr a b n r).eval y → x = y := by
  intro x hx y hy hxy
  simp only [DagSort.collectExpr, WireExpr.eval, Nat.mod_zero, one_mul] at hxy
  split_ifs at hxy <;> omega

private theorem buildHalves_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps a b n r l rt osL osR psL psR : ℕ}
    {st : DagState}
    (hcap : 4 ≤ cap) (hOS : max osL osR + 5 ≤ outSteps) (hPS : max psL psR + 8 ≤ preSteps)
    (hIn : (st.buildHalves a b n r l rt).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hL : NodeOk D K outSteps cap l osL 1 psL) (hR : NodeOk D K outSteps cap rt osR 1 psR) :
    AllNodesOk D K (st.buildHalves a b n r l rt).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildHalves a b n r l rt).2
        (max osL osR + 5) 1 (max psL psR + 8) := by
  dsimp only [DagState.buildHalves] at hIn ⊢
  rcases hr1 : st.push (.parallel (n * r) (n * r) l rt) with ⟨s1, par⟩
  rcases hr2 : s1.push (.wire (a * 2 + n * r + (b * 2 + n * r))
    ((a + b) * 2 + (n + n) * r) (DagSort.collectExpr a b n r)) with ⟨s2, w⟩
  rcases hr3 : s2.push (.comp ((n + n) * r) w par) with ⟨s3, res⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hN1 : NodeOk D K outSteps cap par (max osL osR + 2) 1 (max psL psR + 2) :=
    (nodeOk_parallel hD hB hK h1x hL hR).mono le_rfl (by simp) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_wire_inj (outSteps := outSteps) (cap := cap) hD hB hK h2x
    (nondeg_collectExpr a b n r) (by rw [fanout_collectExpr]; omega) (collectExpr_inj a b n r)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap res (max osL osR + 5) 1 (max psL psR + 8) :=
    (nodeOk_comp_one hD hB hK h3x hN2 hN1 (by omega)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hN3⟩

private theorem buildChain_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps input a b n m r fst snd osF osS psF psS : ℕ} {st : DagState}
    (hcap : 1 ≤ cap) (hOS : osF + osS + 8 ≤ outSteps) (hPS : psF + psS + 14 ≤ preSteps)
    (hIn : (st.buildChain input a b n m r fst snd).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hF : NodeOk D K outSteps cap fst osF 1 psF) (hS : NodeOk D K outSteps cap snd osS 1 psS) :
    AllNodesOk D K (st.buildChain input a b n m r fst snd).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildChain input a b n m r fst snd).2
        (osF + osS + 8) 1 (psF + psS + 14) := by
  dsimp only [DagState.buildChain] at hIn ⊢
  rcases hr1 : st.push (.wire (a * 2) (a * 2) idE) with ⟨s1, idn⟩
  rcases hr2 : s1.push (.parallel (a * 2) (n * r) idn snd) with ⟨s2, par⟩
  rcases hr3 : s2.push (.comp input par fst) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) idE) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp input w inner) with ⟨s5, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x hcap
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap par (osS + 3) 1 (psS + 3) :=
    (nodeOk_parallel hD hB hK h2x hN1 hS).mono (by omega) (by simp) (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap inner (osF + osS + 5) 1 (psF + psS + 8) :=
    (nodeOk_comp_one hD hB hK h3x hN2 hF (max_le hcap hcap)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h4x hcap
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap res (osF + osS + 8) 1 (psF + psS + 14) :=
    (nodeOk_comp_one hD hB hK h5x hN4 hN3 (max_le hcap hcap)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem buildSortTraceAux_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r cmpT cmpF : ℕ}
    (hr : 0 < r) (hcap : 4 * r + 4 ≤ cap)
    (hAGcT : AllGatesTrue D cmpT) (hAGcF : AllGatesTrue D cmpF)
    (hPrecT : OutPreBound D K cmpT 1) (hPrecF : OutPreBound D K cmpF 1)
    (hArgcT : ArgPrevOk D K 0 cmpT 1) (hArgcF : ArgPrevOk D K 0 cmpF 1)
    (hCmpT : NodeOk D K outSteps cap cmpT 1 1 1) (hCmpF : NodeOk D K outSteps cap cmpF 1 1 1) :
    ∀ d (st : DagState),
      25 * d * d + 50 * d + 1 ≤ outSteps →
      35 * d * d + 70 * d + 1 ≤ preSteps →
      (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      AllNodesOk D K st.nodes.length outSteps cap preSteps →
      let res := DagState.buildSortTraceAux r cmpT cmpF d st
      AllNodesOk D K res.1.nodes.length outSteps cap preSteps ∧
        NodeOk D K outSteps cap res.2.1 (25 * d + 1) 1 (35 * d + 1) ∧
        NodeOk D K outSteps cap res.2.2.1 (25 * d + 1) 1 (35 * d + 1) ∧
        NodeOk D K outSteps cap res.2.2.2.1 (25 * d * d + 50 * d + 1) 1
          (35 * d * d + 70 * d + 1) ∧
        NodeOk D K outSteps cap res.2.2.2.2 (25 * d * d + 50 * d + 1) 1
          (35 * d * d + 70 * d + 1)
  | 0, st, hOS, hPS, hIn, hAll => by
    dsimp only [DagState.buildSortTraceAux] at hIn ⊢
    rcases hr1 : st.push (.wire r r idE) with ⟨s1, id0⟩
    rw [hr1] at hIn; dsimp only at hIn ⊢
    obtain ⟨-, h1x⟩ := hIn.of_push hr1
    have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
    have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
    exact ⟨hA1, hN1, hN1, hN1, hN1⟩
  | d + 1, st, hOS, hPS, hIn, hAll => by
    refine buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    dsimp only
    have hOSstep : 25 * (d + 1) * (d + 1) + 50 * (d + 1) + 1 =
        25 * d * d + 100 * d + 76 := by ring
    have hPSstep : 35 * (d + 1) * (d + 1) + 70 * (d + 1) + 1 =
        35 * d * d + 140 * d + 106 := by ring
    obtain ⟨hA0, hNmT, hNmF, hNsT, hNsF⟩ := buildSortTraceAux_ok hD hB hK hr hcap
      hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF hCmpT hCmpF d st
      (by omega) (by omega) (by rw [hr0]; exact hIn0) hAll
    rw [hr0] at hA0 hNmT hNmF hNsT hNsF
    obtain ⟨hA1, hNlT⟩ := buildLayer_ok hD hB hK hr hcap (by omega) (by omega)
      (by rw [hr1]; exact hIn1) hA0 hAGcT hPrecT hArgcT hCmpT
    rw [hr1] at hA1 hNlT
    obtain ⟨hA2, hNlF⟩ := buildLayer_ok hD hB hK hr hcap (by omega) (by omega)
      (by rw [hr2]; exact hIn2) hA1 hAGcF hPrecF hArgcF hCmpF
    rw [hr2] at hA2 hNlF
    obtain ⟨hA3, hNhmT⟩ := buildHalves_ok hD hB hK (osL := 25 * d + 1) (osR := 25 * d + 1)
      (psL := 35 * d + 1) (psR := 35 * d + 1) (by omega) (by omega) (by omega)
      (by rw [hr3]; exact hIn3) hA2 hNmT hNmT
    rw [hr3] at hA3 hNhmT
    obtain ⟨hA4, hNhmF⟩ := buildHalves_ok hD hB hK (osL := 25 * d + 1) (osR := 25 * d + 1)
      (psL := 35 * d + 1) (psR := 35 * d + 1) (by omega) (by omega) (by omega)
      (by rw [hr4]; exact hIn4) hA3 hNmF hNmF
    rw [hr4] at hA4 hNhmF
    obtain ⟨hA5, hNmT'⟩ := buildChain_ok hD hB hK (osF := 9)
      (osS := max (25 * d + 1) (25 * d + 1) + 5)
      (psF := 10) (psS := max (35 * d + 1) (35 * d + 1) + 8) (by omega) (by omega) (by omega)
      (by rw [hr5]; exact hIn5) hA4 hNlT hNhmT
    rw [hr5] at hA5 hNmT'
    obtain ⟨hA6, hNmF'⟩ := buildChain_ok hD hB hK (osF := 9)
      (osS := max (25 * d + 1) (25 * d + 1) + 5)
      (psF := 10) (psS := max (35 * d + 1) (35 * d + 1) + 8) (by omega) (by omega) (by omega)
      (by rw [hr6]; exact hIn6) hA5 hNlF hNhmF
    rw [hr6] at hA6 hNmF'
    obtain ⟨hA7, hNhs⟩ := buildHalves_ok hD hB hK
      (osL := 25 * d * d + 50 * d + 1) (osR := 25 * d * d + 50 * d + 1)
      (psL := 35 * d * d + 70 * d + 1) (psR := 35 * d * d + 70 * d + 1)
      (by omega) (by omega) (by omega) (by rw [hr7]; exact hIn7) hA6 hNsT hNsF
    rw [hr7] at hA7 hNhs
    have hNmT'' : NodeOk D K outSteps cap mT' (25 * (d + 1) + 1) 1 (35 * (d + 1) + 1) :=
      hNmT'.mono (by omega) le_rfl (by omega)
    have hNmF'' : NodeOk D K outSteps cap mF' (25 * (d + 1) + 1) 1 (35 * (d + 1) + 1) :=
      hNmF'.mono (by omega) le_rfl (by omega)
    obtain ⟨hA8, hNsT'⟩ := buildChain_ok hD hB hK
      (osF := max (25 * d * d + 50 * d + 1) (25 * d * d + 50 * d + 1) + 5)
      (osS := 25 * (d + 1) + 1)
      (psF := max (35 * d * d + 70 * d + 1) (35 * d * d + 70 * d + 1) + 8)
      (psS := 35 * (d + 1) + 1) (by omega) (by omega) (by omega)
      (by rw [hr8]; exact hIn8) hA7 hNhs hNmT''
    rw [hr8] at hA8 hNsT'
    obtain ⟨hA9, hNsF'⟩ := buildChain_ok hD hB hK
      (osF := max (25 * d * d + 50 * d + 1) (25 * d * d + 50 * d + 1) + 5)
      (osS := 25 * (d + 1) + 1)
      (psF := max (35 * d * d + 70 * d + 1) (35 * d * d + 70 * d + 1) + 8)
      (psS := 35 * (d + 1) + 1) (by omega) (by omega) (by omega)
      (by rw [hr9]; exact hIn) hA8 hNhs hNmF''
    rw [hr9] at hA9 hNsF'
    exact ⟨hA9, hNmT'', hNmF'',
      hNsT'.mono (by omega) le_rfl (by omega),
      hNsF'.mono (by omega) le_rfl (by omega)⟩

private theorem buildSortTrace_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps k r d : ℕ}
    {key : Fin k → Fin r} {st : DagState}
    (hr : 0 < r) (hcap : 4 * r + 4 ≤ cap)
    (hOS : 25 * d * d + 50 * d + 1 ≤ outSteps)
    (hPS : 35 * d * d + 70 * d + 1 ≤ preSteps)
    (hIn : (st.buildSortTrace key d).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildSortTrace key d).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildSortTrace key d).2
        (25 * d * d + 50 * d + 1) 1 (35 * d * d + 70 * d + 1) := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  rcases hr1 : st.push (.leaf (r + r) (comparator key true).code) with ⟨s1, cmpT⟩
  rcases hr2 : s1.push (.leaf (r + r) (comparator key false).code) with ⟨s2, cmpF⟩
  rcases hr3 : DagState.buildSortTraceAux r cmpT cmpF d s2 with ⟨s3, mT, mF, sT, sF⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  have hIn2 : s2.InDag D := (buildSortTraceAux_extends ..).inDag (by rw [hr3]; exact hIn)
  obtain ⟨-, h1x, h2x⟩ := dag_pushes hIn2 [hr1, hr2]
  have hLenT : (comparator key true).code.2.length = 2 + (r + r) := by
    simp [Circuit.code]
  have hLenF : (comparator key false).code.2.length = 2 + (r + r) := by
    simp [Circuit.code]
  have hPT := comparator_props key true
  have hPF := comparator_props key false
  have hN1 := nodeOk_leaf_nodup (outSteps := outSteps) (cap := cap) hD hB hK h1x hPT.2.1 (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_leaf_nodup (outSteps := outSteps) (cap := cap) hD hB hK h2x hPF.2.1 (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  obtain ⟨hA3, _, _, hNsT, _⟩ := buildSortTraceAux_ok hD hB hK hr hcap
    (allGates_leaf hD h1x hPT.1) (allGates_leaf hD h2x hPF.1)
    (outPreBound_leaf_nodup h1x hPT.2.1) (outPreBound_leaf_nodup h2x hPF.2.1)
    (argPrevOk_leaf h1x) (argPrevOk_leaf h2x) hN1 hN2 d s2 hOS hPS
    (by rw [hr3]; exact hIn) hA2
  rw [hr3] at hA3 hNsT
  exact ⟨hA3, hNsT⟩

private theorem buildBitonicSort_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps k r d : ℕ}
    {key : Fin k → Fin r} {st : DagState}
    (hr : 0 < r) (hcap : 4 * r + 4 ≤ cap)
    (hOS : 25 * d * d + 50 * d + 4 ≤ outSteps)
    (hPS : 35 * d * d + 70 * d + 7 ≤ preSteps)
    (hIn : (st.buildBitonicSort key d).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildBitonicSort key d).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildBitonicSort key d).2
        (25 * d * d + 50 * d + 4) 1 (35 * d * d + 70 * d + 7) := by
  dsimp only [DagState.buildBitonicSort] at hIn ⊢
  rcases hr1 : st.buildSortTrace key d with ⟨s1, srt⟩
  rcases hr2 : s1.push (.wire (sortTraceSize d * 2 + arity d * r) (arity d * r)
    (shiftE (sortTraceSize d * 2))) with ⟨s2, w⟩
  rcases hr3 : s2.push (.comp (arity d * r) w srt) with ⟨s3, res⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn1, h2x, h3x⟩ := dag_pushes hIn [hr2, hr3]
  obtain ⟨hA1, hNsrt⟩ := buildSortTrace_ok hD hB hK (d := d) hr hcap (by omega) (by omega)
    (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNsrt
  have hN2 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h2x (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap res (25 * d * d + 50 * d + 4) 1 (35 * d * d + 70 * d + 7) :=
    (nodeOk_comp_one hD hB hK h3x hN2 hNsrt (by omega)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hN3⟩

/-! ### `buildUnlayer`, `buildUnhalves`, `buildUnchain`, and `buildUnsort` bounds -/

private theorem buildUnlayer_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r n sw : ℕ} {st : DagState}
    (hr : 0 < r) (hcap : 6 * r + 6 ≤ cap) (hOS : 9 ≤ outSteps) (hPS : 10 ≤ preSteps)
    (hIn : (st.buildUnlayer r n sw).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hNSsw : (dagNoSubst D).getD sw false = true)
    (hAGsw : AllGatesTrue D sw) (hPreSw : OutPreBound D K sw 1)
    (hArgSw : ArgPrevOk D K 0 sw 1)
    (hSw : NodeOk D K outSteps cap sw 1 1 1) :
    AllNodesOk D K (st.buildUnlayer r n sw).1.nodes.length outSteps cap preSteps ∧
      (dagNoSubst D).getD (st.buildUnlayer r n sw).2 false = true ∧
      NodeOk D K outSteps cap (st.buildUnlayer r n sw).2 9 1 10 := by
  have hInv := buildUnlayer_invariants hD hB hK hIn hAGsw hPreSw hArgSw
  dsimp only [DagState.buildUnlayer] at hIn hInv ⊢
  rcases hr1 : st.push (.wire (n * 2 + (n + n) * r) (n * (2 + (r + r)))
    (DagSort.unlayerGatherExpr n r)) with ⟨s1, g⟩
  rcases hr2 : s1.push (.replicate (2 + (r + r)) n sw) with ⟨s2, rep⟩
  rcases hr3 : s2.push (.comp (n * 2 + (n + n) * r) rep g) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (n * (r + r)) ((n + n) * r)
    (DagSort.scatterExpr n r)) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp (n * 2 + (n + n) * r) w inner) with ⟨s5, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn hInv ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (nondeg_unlayerGatherExpr n r hr) ((fanout_unlayerGatherExpr n r).trans (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_replicate hD hB hK h2x hSw
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h2x hAGsw
  have hN3 := nodeOk_comp_allGates hD hB hK h3x hAGrep hN2 hN1
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h4x
    (nondeg_scatterExpr n r hr) ((fanout_scatterExpr n r).trans (by omega))
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap res 9 1 10 :=
    (nodeOk_comp_of_out hD hB hK h5x hN4 hN3 hInv.2.1 (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hNS5 : (dagNoSubst D).getD res false = true :=
    dagNoSubst_comp hD h5x (dagNoSubst_wire hD h4x)
      (dagNoSubst_comp hD h3x (dagNoSubst_replicate hD h2x hNSsw) (dagNoSubst_wire hD h1x))
  exact ⟨hA5, hNS5, hN5⟩

private theorem buildUnhalves_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps a b n r l rt osL osR psL psR : ℕ} {st : DagState}
    (hcap : 2 ≤ cap) (hOS : max osL osR + 8 ≤ outSteps) (hPS : max psL psR + 19 ≤ preSteps)
    (hIn : (st.buildUnhalves a b n r l rt).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hNSl : (dagNoSubst D).getD l false = true) (hNSr : (dagNoSubst D).getD rt false = true)
    (hL : NodeOk D K outSteps cap l osL 1 psL) (hR : NodeOk D K outSteps cap rt osR 1 psR) :
    AllNodesOk D K (st.buildUnhalves a b n r l rt).1.nodes.length outSteps cap preSteps ∧
      (dagNoSubst D).getD (st.buildUnhalves a b n r l rt).2 false = true ∧
      NodeOk D K outSteps cap (st.buildUnhalves a b n r l rt).2
        (max osL osR + 8) 1 (max psL psR + 19) := by
  dsimp only [DagState.buildUnhalves] at hIn ⊢
  set inp := (a + b) * 2 + (n + n) * r
  rcases hr1 : st.push (.wire inp (a * 2 + n * r) (DagSort.selectExpr a (a + b) r 0 0)) with
    ⟨s1, sl⟩
  rcases hr2 : s1.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a n)) with
    ⟨s2, sr⟩
  rcases hr3 : s2.push (.comp inp l sl) with ⟨s3, lc⟩
  rcases hr4 : s3.push (.comp inp rt sr) with ⟨s4, rc⟩
  rcases hr5 : s4.push (.append inp lc rc) with ⟨s5, app⟩
  rcases hr6 : s5.push (.wire (n * r + n * r) ((n + n) * r) idE) with ⟨s6, w⟩
  rcases hr7 : s6.push (.comp inp w app) with ⟨s7, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  have hN1 := nodeOk_wire_inj (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun x _ y _ h => selectExpr_inj_pre (by omega) x y h)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_wire_inj (outSteps := outSteps) (cap := cap) hD hB hK h2x
    (nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun x _ y _ h => selectExpr_inj_pre (by omega) x y h)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap lc (osL + 3) 1 (psL + 6) :=
    (nodeOk_comp_one hD hB hK h3x hL hN1 (by omega)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap rc (osR + 3) 1 (psR + 6) :=
    (nodeOk_comp_one hD hB hK h4x hR hN2 (by omega)).mono (by omega) le_rfl (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hNSlc : (dagNoSubst D).getD lc false = true :=
    dagNoSubst_comp hD h3x hNSl (dagNoSubst_wire hD h1x)
  have hNSrc : (dagNoSubst D).getD rc false = true :=
    dagNoSubst_comp hD h4x hNSr (dagNoSubst_wire hD h2x)
  have happ : app < D.nodes.length := (List.getElem?_eq_some_iff.mp h5x).choose
  have hlc := (hD.lt h5x (j := lc) (by simp [DagNode.children])).trans happ
  have hrc := (hD.lt h5x (j := rc) (by simp [DagNode.children])).trans happ
  have hPre : OutPreBound D K app 1 := by
    refine outPreBound_append_disj hD hB hK h5x (hN3.outPreBound hD hNSlc)
      (hN4.outPreBound hD hNSrc) ?_
    intro w0 hw
    rcases selectExpr_disjoint a b n r w0 with heL | heR
    · left
      exact no_output_of_empty_preimage hD hB hK hlc
        (preRun_comp_wire_nil hD hB hK (cap := cap) h3x h1x (nondeg_selectExpr _ _ _ _ _)
          (by rw [fanout_selectExpr]; omega) hlc le_rfl le_rfl hw heL
          (ks := []) (outSteps := outSteps)).1
    · right
      exact no_output_of_empty_preimage hD hB hK hrc
        (preRun_comp_wire_nil hD hB hK (cap := cap) h4x h2x (nondeg_selectExpr _ _ _ _ _)
          (by rw [fanout_selectExpr]; omega) hrc le_rfl le_rfl hw heR
          (ks := []) (outSteps := outSteps)).1
  have hLenApp := preLenBound_of_out hPre
  have hN5 : NodeOk D K outSteps cap app (max osL osR + 5) 1 (max psL psR + 13) := by
    refine ⟨?_, hLenApp, (preExecBound_unhalves_append hD hB hK h5x h3x h4x h1x h2x
      (nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
      (nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
      (fun w0 _ => selectExpr_disjoint a b n r w0) hNSlc hN3.exec hN4.exec
      hLenApp (by omega)).mono (by omega)⟩
    rw [dagOutSteps_of_getElem? hD h5x]; simp only [dagOutStepsStep]
    have := hN3.outS; have := hN4.outS; omega
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h6x (by omega)
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap res (max osL osR + 8) 1 (max psL psR + 19) :=
    (nodeOk_comp_one hD hB hK h7x hN6 hN5 (by omega)).mono (by omega) le_rfl (by omega)
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hNS7 : (dagNoSubst D).getD res false = true :=
    dagNoSubst_comp hD h7x (dagNoSubst_wire hD h6x) (dagNoSubst_append hD h5x hNSlc hNSrc)
  exact ⟨hA7, hNS7, hN7⟩

private theorem buildUnchain_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps a b n r fst snd osF osS psF psS : ℕ} {st : DagState}
    (hcap : 2 ≤ cap) (hOS : osF + osS + 7 ≤ outSteps) (hPS : psF + psS + 16 ≤ preSteps)
    (hIn : (st.buildUnchain a b n r fst snd).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps)
    (hNSf : (dagNoSubst D).getD fst false = true) (hNSs : (dagNoSubst D).getD snd false = true)
    (hF : NodeOk D K outSteps cap fst osF 1 psF) (hS : NodeOk D K outSteps cap snd osS 1 psS) :
    AllNodesOk D K (st.buildUnchain a b n r fst snd).1.nodes.length outSteps cap preSteps ∧
      (dagNoSubst D).getD (st.buildUnchain a b n r fst snd).2 false = true ∧
      NodeOk D K outSteps cap (st.buildUnchain a b n r fst snd).2
        (osF + osS + 7) 1 (psF + psS + 16) := by
  dsimp only [DagState.buildUnchain] at hIn ⊢
  set inp := (a + b) * 2 + n * r
  rcases hr1 : st.push (.wire inp (a * 2) idE) with ⟨s1, w⟩
  rcases hr2 : s1.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a 0)) with
    ⟨s2, sel⟩
  rcases hr3 : s2.push (.comp inp snd sel) with ⟨s3, sc⟩
  rcases hr4 : s3.push (.append inp w sc) with ⟨s4, app⟩
  rcases hr5 : s4.push (.comp inp fst app) with ⟨s5, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_wire_inj (outSteps := outSteps) (cap := cap) hD hB hK h2x
    (nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun x _ y _ h => selectExpr_inj_pre (by omega) x y h)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap sc (osS + 3) 1 (psS + 6) :=
    (nodeOk_comp_one hD hB hK h3x hS hN2 (by omega)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hNSw := dagNoSubst_wire hD h1x
  have hNSsc := dagNoSubst_comp hD h3x hNSs (dagNoSubst_wire hD h2x)
  have happ : app < D.nodes.length := (List.getElem?_eq_some_iff.mp h4x).choose
  have hsc := (hD.lt h4x (j := sc) (by simp [DagNode.children])).trans happ
  have hPre : OutPreBound D K app 1 := by
    refine outPreBound_append_disj hD hB hK h4x (hN1.outPreBound hD hNSw)
      (hN3.outPreBound hD hNSsc) ?_
    intro w0 hw
    by_cases hwa : w0 < a * 2
    · right
      have heNil : (DagSort.selectExpr b (a + b) r a 0).preimages w0 (b * 2 + n * r) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro j hj
        have h := WireExpr.mem_preimages.1 hj
        rw [eval_selectExpr_pre] at h
        split_ifs at h <;> omega
      exact no_output_of_empty_preimage hD hB hK hsc
        (preRun_comp_wire_nil hD hB hK (cap := cap) h3x h2x (nondeg_selectExpr _ _ _ _ _)
          (by rw [fanout_selectExpr]; omega) hsc le_rfl le_rfl hw heNil
          (ks := []) (outSteps := outSteps)).1
    · left
      intro o ho
      rw [hD.code_eq h1x] at ho
      simp only [DagNode.eval, getElem?_map_range] at ho
      split_ifs at ho
      simp only [WireExpr.wire_eq_eval, idE, WireExpr.eval, Option.some.injEq] at ho
      omega
  have hLenApp := preLenBound_of_out hPre
  have hN4 : NodeOk D K outSteps cap app (osS + 5) 1 (psS + 11) := by
    refine ⟨?_, hLenApp, (preExecBound_append hD hB hK h4x hN1.exec hN3.exec hLenApp
      (by omega)).mono (by omega)⟩
    rw [dagOutSteps_of_getElem? hD h4x]; simp only [dagOutStepsStep]
    have := hN1.outS; have := hN3.outS; omega
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap res (osF + osS + 7) 1 (psF + psS + 16) :=
    (nodeOk_comp_one hD hB hK h5x hF hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hNS5 : (dagNoSubst D).getD res false = true :=
    dagNoSubst_comp hD h5x hNSf (dagNoSubst_append hD h4x hNSw hNSsc)
  exact ⟨hA5, hNS5, hN5⟩

private theorem buildUnsortAux_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r sw : ℕ}
    (hr : 0 < r) (hcap : 6 * r + 6 ≤ cap)
    (hNSsw : (dagNoSubst D).getD sw false = true)
    (hAGsw : AllGatesTrue D sw) (hPreSw : OutPreBound D K sw 1)
    (hArgSw : ArgPrevOk D K 0 sw 1)
    (hSw : NodeOk D K outSteps cap sw 1 1 1) :
    ∀ d (st : DagState),
      25 * d * d + 50 * d + 1 ≤ outSteps →
      50 * d * d + 100 * d + 1 ≤ preSteps →
      (DagState.buildUnsortAux r sw d st).1.InDag D →
      AllNodesOk D K st.nodes.length outSteps cap preSteps →
      let res := DagState.buildUnsortAux r sw d st
      AllNodesOk D K res.1.nodes.length outSteps cap preSteps ∧
        (dagNoSubst D).getD res.2.1 false = true ∧
        (dagNoSubst D).getD res.2.2 false = true ∧
        NodeOk D K outSteps cap res.2.1 (25 * d + 1) 1 (50 * d + 1) ∧
        NodeOk D K outSteps cap res.2.2 (25 * d * d + 50 * d + 1) 1
          (50 * d * d + 100 * d + 1)
  | 0, st, hOS, hPS, hIn, hAll => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    rcases hr1 : st.push (.wire r r idE) with ⟨s1, id0⟩
    rw [hr1] at hIn; dsimp only at hIn ⊢
    obtain ⟨-, h1x⟩ := hIn.of_push hr1
    have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
    have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
    exact ⟨hA1, dagNoSubst_wire hD h1x, dagNoSubst_wire hD h1x, hN1, hN1⟩
  | d + 1, st, hOS, hPS, hIn, hAll => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    set n := arity d; set mt := mergeTraceSize d; set stz := sortTraceSize d
    rcases hr0 : DagState.buildUnsortAux r sw d st with ⟨s0, um, us⟩
    rcases hr1 : s0.buildUnlayer r n sw with ⟨s1, ul⟩
    rcases hr2 : s1.buildUnhalves mt mt n r um um with ⟨s2, uhm⟩
    rcases hr3 : s2.buildUnchain n (mt + mt) (n + n) r ul uhm with ⟨s3, um'⟩
    rcases hr4 : s3.buildUnhalves stz stz n r us us with ⟨s4, uhs⟩
    rcases hr5 : s4.buildUnchain (stz + stz) (mergeTraceSize (d + 1)) (n + n) r uhs um' with
      ⟨s5, us'⟩
    simp only [hr0, hr1, hr2, hr3, hr4, hr5] at hIn ⊢
    have hIn4 : s4.InDag D := (buildUnchain_extends ..).inDag (by rw [hr5]; exact hIn)
    have hIn3 : s3.InDag D := (buildUnhalves_extends ..).inDag (by rw [hr4]; exact hIn4)
    have hIn2 : s2.InDag D := (buildUnchain_extends ..).inDag (by rw [hr3]; exact hIn3)
    have hIn1 : s1.InDag D := (buildUnhalves_extends ..).inDag (by rw [hr2]; exact hIn2)
    have hIn0 : s0.InDag D := (buildUnlayer_extends ..).inDag (by rw [hr1]; exact hIn1)
    have hOSstep : 25 * (d + 1) * (d + 1) + 50 * (d + 1) + 1 =
        25 * d * d + 100 * d + 76 := by ring
    have hPSstep : 50 * (d + 1) * (d + 1) + 100 * (d + 1) + 1 =
        50 * d * d + 200 * d + 151 := by ring
    obtain ⟨hA0, hNSum, hNSus, hNum, hNus⟩ := buildUnsortAux_ok hD hB hK hr hcap hNSsw
      hAGsw hPreSw hArgSw hSw d st (by omega) (by omega) (by rw [hr0]; exact hIn0) hAll
    rw [hr0] at hA0 hNSum hNSus hNum hNus
    obtain ⟨hA1, hNSul, hNul⟩ := buildUnlayer_ok hD hB hK hr hcap (by omega) (by omega)
      (by rw [hr1]; exact hIn1) hA0 hNSsw hAGsw hPreSw hArgSw hSw
    rw [hr1] at hA1 hNSul hNul
    obtain ⟨hA2, hNSuhm, hNuhm⟩ := buildUnhalves_ok hD hB hK
      (osL := 25 * d + 1) (osR := 25 * d + 1) (psL := 50 * d + 1) (psR := 50 * d + 1)
      (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1 hNSum hNSum hNum hNum
    rw [hr2] at hA2 hNSuhm hNuhm
    obtain ⟨hA3, hNSum', hNum'⟩ := buildUnchain_ok hD hB hK
      (osF := 9) (osS := max (25 * d + 1) (25 * d + 1) + 8)
      (psF := 10) (psS := max (50 * d + 1) (50 * d + 1) + 19)
      (by omega) (by omega) (by omega) (by rw [hr3]; exact hIn3) hA2 hNSul hNSuhm hNul hNuhm
    rw [hr3] at hA3 hNSum' hNum'
    obtain ⟨hA4, hNSuhs, hNuhs⟩ := buildUnhalves_ok hD hB hK
      (osL := 25 * d * d + 50 * d + 1) (osR := 25 * d * d + 50 * d + 1)
      (psL := 50 * d * d + 100 * d + 1) (psR := 50 * d * d + 100 * d + 1)
      (by omega) (by omega) (by omega) (by rw [hr4]; exact hIn4) hA3 hNSus hNSus hNus hNus
    rw [hr4] at hA4 hNSuhs hNuhs
    have hNum'' : NodeOk D K outSteps cap um' (25 * (d + 1) + 1) 1 (50 * (d + 1) + 1) :=
      hNum'.mono (by omega) le_rfl (by omega)
    obtain ⟨hA5, hNSus', hNus'⟩ := buildUnchain_ok hD hB hK
      (osF := max (25 * d * d + 50 * d + 1) (25 * d * d + 50 * d + 1) + 8)
      (osS := 25 * (d + 1) + 1)
      (psF := max (50 * d * d + 100 * d + 1) (50 * d * d + 100 * d + 1) + 19)
      (psS := 50 * (d + 1) + 1) (by omega) (by omega) (by omega)
      (by rw [hr5]; exact hIn) hA4 hNSuhs hNSum' hNuhs hNum''
    rw [hr5] at hA5 hNSus' hNus'
    exact ⟨hA5, hNSum', hNSus', hNum'', hNus'.mono (by omega) le_rfl (by omega)⟩

private theorem buildUnsort_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps width d : ℕ} {st : DagState}
    (hw : 0 < width) (hcap : 6 * width + 6 ≤ cap)
    (hOS : 25 * d * d + 50 * d + 1 ≤ outSteps)
    (hPS : 50 * d * d + 100 * d + 1 ≤ preSteps)
    (hIn : (st.buildUnsort width d).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildUnsort width d).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildUnsort width d).2
        (25 * d * d + 50 * d + 1) 1 (50 * d * d + 100 * d + 1) := by
  dsimp only [DagState.buildUnsort] at hIn ⊢
  rcases hr1 : st.push (.leaf (2 + (width + width)) (compareSwapCircuit.switch width).code) with
    ⟨s1, sw⟩
  rcases hr2 : DagState.buildUnsortAux width sw d s1 with ⟨s2, um, us⟩
  simp only [hr1, hr2] at hIn ⊢
  have hIn1 : s1.InDag D := (buildUnsortAux_extends ..).inDag (by rw [hr2]; exact hIn)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hLenSw : (compareSwapCircuit.switch width).code.2.length = width + width := by
    simp [Circuit.code]
  have hN1 := nodeOk_leaf_nodup (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (switch_outputs_nodup width) (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  obtain ⟨hA2, _, _, _, hNus⟩ := buildUnsortAux_ok hD hB hK hw hcap (dagNoSubst_leaf hD h1x)
    (allGates_leaf hD h1x (switch_allGates width))
    (outPreBound_leaf_nodup h1x (switch_outputs_nodup width))
    (argPrevOk_leaf h1x) hN1 d s1 hOS hPS (by rw [hr2]; exact hIn) hA1
  rw [hr2] at hA2 hNus
  exact ⟨hA2, hNus⟩

/-! ### `buildBroadcast`, `buildRouteValues`, and `buildTraceCheck` bounds -/

private theorem buildBroadcast_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps count k width : ℕ} {st : DagState}
    (hcnt : 0 < count) (hcap : max (2 * width + 1) (k + width + 4) ≤ cap)
    (hOS : 16 ≤ outSteps) (hPS : 18 ≤ preSteps)
    (hIn : (st.buildBroadcast count k width).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildBroadcast count k width).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildBroadcast count k width).2 16 1 18 := by
  have hInv := buildBroadcast_invariants hD hB hK (budget := 0) hIn
  dsimp only [DagState.buildBroadcast] at hIn hInv ⊢
  set R := k + 1 + width; set inp := count * R
  rcases hr1 : st.push (.pi inp (width * count) (.broadcastSources count k width)) with
    ⟨s1, srcs⟩
  rcases hr2 : s1.push (.pi inp count (.broadcastLinks count k width)) with ⟨s2, lnks⟩
  rcases hr3 : s2.push (.append inp srcs lnks) with ⟨s3, app1⟩
  rcases hr4 : s3.push (.propagate count) with ⟨s4, prop⟩
  rcases hr5 : s4.push (.replicate (count + count) width prop) with ⟨s5, rep⟩
  rcases hr6 : s5.push (.wire (width * count + count) (width * (count + count))
    (scansWireExpr count width width)) with ⟨s6, scw⟩
  rcases hr7 : s6.push (.comp (width * count + count) rep scw) with ⟨s7, scans⟩
  rcases hr8 : s7.push (.comp inp scans app1) with ⟨s8, vals⟩
  rcases hr9 : s8.push (.wire inp inp idE) with ⟨s9, idn⟩
  rcases hr10 : s9.push (.append inp idn vals) with ⟨s10, app2⟩
  rcases hr11 : s10.push (.wire (inp + width * count) inp
    (broadcastOutputExpr count (k + 1) width)) with ⟨s11, outw⟩
  rcases hr12 : s11.push (.comp inp outw app2) with ⟨s12, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12] at hIn hInv ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12]
  have hOut1 : OutPreBound D K srcs 1 :=
    outPreBound_pi_allGates_one h1x
      (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
      (fun t => by simp [DagCodeFamily.member, AugFamily.memberCode])
  have hN1 := nodeOk_pi (outSteps := outSteps) (cap := cap) hD hB hK h1x
    ⟨by omega, le_rfl, le_rfl⟩ hOut1 (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hOut2 : OutPreBound D K lnks 1 :=
    outPreBound_pi_allGates_one h2x
      (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
      (fun t => by simp only [DagCodeFamily.member, AugFamily.memberCode]; split_ifs <;> simp)
  have hN2 := nodeOk_pi (outSteps := outSteps) (cap := cap) hD hB hK h2x le_rfl hOut2 (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 := nodeOk_append hD hB hK h3x hN1 hN2 (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_propagate (outSteps := outSteps) (cap := cap) hD hB hK h4x (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 := nodeOk_replicate hD hB hK h5x hN4
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h6x
    (nondeg_scansWireExpr count width width)
    ((fanout_scansWireExpr count width width).trans (by omega))
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h5x (allGates_propagate hD h4x)
  have hN7 := nodeOk_comp_allGates hD hB hK h7x hAGrep hN5 hN6
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hAGscans : AllGatesTrue D scans := allGates_comp_left hD h7x hAGrep
  have hN8 := nodeOk_comp_allGates hD hB hK h8x hAGscans hN7 hN3
  have hA8 := hA7.push hr8 hN8 (by omega) (by omega)
  have hN9 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h9x (by omega)
  have hA9 := hA8.push hr9 hN9 (by omega) (by omega)
  have hN10 := nodeOk_append hD hB hK h10x hN9 hN8 (by omega)
  have hA10 := hA9.push hr10 hN10 (by omega) (by omega)
  have hcap2 : k + width + 4 ≤ cap := le_trans (le_max_right _ _) hcap
  have hN11 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h11x
    (nondeg_broadcastOutputExpr count (k + 1) width)
    ((fanout_broadcastOutputExpr count (k + 1) width).trans (by omega))
  have hA11 := hA10.push hr11 hN11 (by omega) (by omega)
  have hN12 : NodeOk D K outSteps cap res 16 1 18 :=
    (nodeOk_comp_of_out hD hB hK h12x hN11 hN10 hInv.1 (by omega) (by omega)).mono
      (by omega) le_rfl (by simp only [show max (1 + 1) 1 = 2 by decide]; omega)
  have hA12 := hA11.push hr12 hN12 (by omega) (by omega)
  exact ⟨hA12, hN12⟩

private theorem answerWiringExpr_inj (n h width : ℕ) :
    ∀ a < n * width, ∀ b < n * width,
      (answerWiringExpr h width).eval a = (answerWiringExpr h width).eval b → a = b := by
  intro a ha b hb hab
  have he1 := eval_answerWiringExpr n h width ⟨a, ha⟩
  have he2 := eval_answerWiringExpr n h width ⟨b, hb⟩
  have hval := he1.symm.trans (hab.trans he2)
  set pa := finProdFinEquiv.symm (⟨a, ha⟩ : Fin (n * width))
  set pb := finProdFinEquiv.symm (⟨b, hb⟩ : Fin (n * width))
  have hfin : finProdFinEquiv (pa.1, Fin.natAdd h pa.2) =
      finProdFinEquiv (pb.1, Fin.natAdd h pb.2) := Fin.ext hval
  have hprod := finProdFinEquiv.injective hfin
  have h1 : pa.1 = pb.1 := (Prod.mk.inj hprod).1
  have h2 : pa.2 = pb.2 := Fin.natAdd_injective _ _ (Prod.mk.inj hprod).2
  have hsym : pa = pb := Prod.ext h1 h2
  exact congrArg Fin.val (finProdFinEquiv.symm.injective hsym)

private theorem buildRouteValues_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps k d width : ℕ} {st : DagState}
    (hw : 0 < width) (hcap : 6 * (k + 1 + width) + 6 ≤ cap)
    (hOS : 50 * d * d + 100 * d + 27 ≤ outSteps)
    (hPS : 85 * d * d + 170 * d + 38 ≤ preSteps)
    (hIn : (st.buildRouteValues k d width).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildRouteValues k d width).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildRouteValues k d width).2
        (50 * d * d + 100 * d + 27) 1 (85 * d * d + 170 * d + 38) := by
  dsimp only [DagState.buildRouteValues] at hIn ⊢
  set h := k + 1; set n := arity d; set tr := sortTraceSize d * 2
  set key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  rcases hr1 : st.buildSortTrace key d with ⟨s1, srt⟩
  rcases hr2 : s1.buildBroadcast n k width with ⟨s2, bc⟩
  rcases hr3 : s2.push (.wire (n * (h + width)) (n * width) (answerWiringExpr h width)) with
    ⟨s3, aw⟩
  rcases hr4 : s3.push (.comp (n * (h + width)) aw bc) with ⟨s4, ans⟩
  rcases hr5 : s4.push (.wire tr tr idE) with ⟨s5, idn⟩
  rcases hr6 : s5.push (.parallel tr (n * (h + width)) idn ans) with ⟨s6, par⟩
  rcases hr7 : s6.push (.comp (n * (h + width)) par srt) with ⟨s7, mid⟩
  rcases hr8 : s7.buildUnsort width d with ⟨s8, us⟩
  rcases hr9 : s8.push (.comp (n * (h + width)) us mid) with ⟨s9, res⟩
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn
  dsimp only at hIn ⊢
  obtain ⟨hIn8, h9x⟩ := hIn.of_push hr9
  have hIn7 : s7.InDag D := (buildUnsort_extends ..).inDag (by rw [hr8]; exact hIn8)
  obtain ⟨hIn2, h3x, h4x, h5x, h6x, h7x⟩ := dag_pushes hIn7 [hr3, hr4, hr5, hr6, hr7]
  have hIn1 : s1.InDag D := (buildBroadcast_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hsq1 : 25 * d * d + 25 * d * d = 50 * d * d := by ring
  have hsq2 : 35 * d * d + 50 * d * d = 85 * d * d := by ring
  obtain ⟨hA1, hNsrt⟩ := buildSortTrace_ok hD hB hK (r := h + width) (d := d)
    (by omega) (by omega) (by omega) (by omega) (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNsrt
  have hnPos : 0 < n := by simp [n]
  obtain ⟨hA2, hNbc⟩ := buildBroadcast_ok hD hB hK (k := k) (width := width)
    hnPos (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNbc
  have hN3 := nodeOk_wire_inj (outSteps := outSteps) (cap := cap) hD hB hK h3x
    (nondeg_answerWiringExpr h width) ((fanout_answerWiringExpr h width).trans (by omega))
    (answerWiringExpr_inj n h width)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap ans 19 1 24 :=
    (nodeOk_comp_one hD hB hK h4x hN3 hNbc (by omega)).mono (by omega) le_rfl (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h5x (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap par 21 1 26 :=
    (nodeOk_parallel hD hB hK h6x hN5 hN4).mono (by omega) (by simp) (by omega)
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap mid (25 * d * d + 50 * d + 24) 1 (35 * d * d + 70 * d + 32) :=
    (nodeOk_comp_one hD hB hK h7x hN6 hNsrt (by omega)).mono (by omega) le_rfl (by omega)
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  obtain ⟨hA8, hNus⟩ := buildUnsort_ok hD hB hK (width := width) (d := d)
    hw (by omega) (by omega) (by omega) (by rw [hr8]; exact hIn8) hA7
  rw [hr8] at hA8 hNus
  have hN9 : NodeOk D K outSteps cap res (50 * d * d + 100 * d + 27) 1
      (85 * d * d + 170 * d + 38) :=
    (nodeOk_comp_one hD hB hK h9x hNus hN7 (by omega)).mono (by omega) le_rfl (by omega)
  have hA9 := hA8.push hr9 hN9 (by omega) (by omega)
  exact ⟨hA9, hN9⟩

/-- A balanced code over `range k` is the interval code from `0`. -/
private theorem balancedCode_range_eq (n k : ℕ) (op unit) (B) :
    Circuit.balancedCode n op unit ((List.range k).map B) = dagBalancedRange n op unit B 0 k := by
  rw [dagBalancedRange, List.range_eq_range']

private theorem buildTraceCheck_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps d a w : ℕ} {st : DagState}
    (hcap : 4 * ((a + d) + ((a + (w + w)) + 1)) + 4 ≤ cap)
    (hOS : 25 * d * d + 54 * d + 20 ≤ outSteps)
    (hPS : 35 * d * d + 70 * d + 13 ≤ preSteps)
    (hIn : (st.buildTraceCheck d a w).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildTraceCheck d a w).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildTraceCheck d a w).2
        (25 * d * d + 54 * d + 20) 1 2 := by
  dsimp only [DagState.buildTraceCheck] at hIn ⊢
  set k := a + d; set r := (a + (w + w)) + 1; set inp := arity d * (k + r)
  rcases hr1 : st.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d with ⟨s1, srt⟩
  rcases hr2 : s1.push (.wire inp (2 ^ d * r) (payloadPinExpr k r)) with ⟨s2, pin⟩
  rcases hr3 : s2.push (.comp inp pin srt) with ⟨s3, mid⟩
  rcases hr4 : s3.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code) with ⟨s4, op⟩
  rcases hr5 : s4.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code) with ⟨s5, unit⟩
  rcases hr6 : s5.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w)) with
    ⟨s6, adj⟩
  rcases hr7 : s6.push (.comp inp adj mid) with ⟨s7, res⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hIn ⊢
  obtain ⟨hBefore6, h6x, h7x⟩ := dag_pushes hIn [hr6, hr7]
  have h5In : (s4.push (.leaf (2 ^ d * r)
      (Formula.const (n := 2 ^ d * r) true).toCircuit.code)).1.InDag D := by
    rw [hr5]; exact hBefore6
  have h5x : D.nodes[unit]? = some (.leaf (2 ^ d * r)
      (Formula.const (n := 2 ^ d * r) true).toCircuit.code) := by
    have := DagState.inDag_push_getElem? h5In; rwa [hr5] at this
  have h4In : (s3.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)).1.InDag D := by
    rw [hr4]; exact DagState.inDag_push_prev h5In
  have h4x : D.nodes[op]? = some (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code) := by
    have := DagState.inDag_push_getElem? h4In; rwa [hr4] at this
  obtain ⟨hBefore3, h3x⟩ := DagState.InDag.of_push (DagState.inDag_push_prev h4In) hr3
  obtain ⟨hIn1, h2x⟩ := hBefore3.of_push hr2
  obtain ⟨hA1, hNsrt⟩ := buildBitonicSort_ok hD hB hK (r := k + r) (d := d)
    (by omega) (by omega) (by omega) (by omega) (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNsrt
  have hN2 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h2x
    (nondeg_payloadPinExpr k r) ((fanout_payloadPinExpr k r).trans (by omega))
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap mid (25 * d * d + 50 * d + 7) (r + 1)
      (35 * d * d + 70 * d + 13) :=
    (nodeOk_comp_one hD hB hK h3x hN2 hNsrt
      (by have := fanout_payloadPinExpr k r; omega)).mono
      (by omega) (fanout_payloadPinExpr k r) (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hOpLen : (Circuit.oneGate (σ := signature) .and id).code.2.length = 1 := by
    simp [Circuit.code]
  have hN4 : NodeOk D K outSteps cap op 1 1 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h4x
      (by omega)).mono le_rfl (by omega) le_rfl
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hUnitLen : (Formula.const (n := 2 ^ d * r) true).toCircuit.code.2.length = 1 := by
    simp [Circuit.code]
  have hN5 : NodeOk D K outSteps cap unit 1 1 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h5x
      (by omega)).mono le_rfl (by omega) le_rfl
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hKop : K.outputCount op = 1 := by
    rw [(hK op).2.1, hD.code_eq h4x]; simp [DagNode.eval, Circuit.code_oneGate]
  have hKadj : K.outputCount adj = 1 := by
    rw [(hK adj).2.1, hD.code_eq h6x, DagNode.eval, balancedCode_range_eq,
      ← dagBalOutputs_eq (h := Nat.two_pow_pos d)]
    unfold dagBalOutputs
    split_ifs
    · simp [DagCodeFamilySums.memberOutputSum, AugFamily.outputSum]
    · rw [← (hK op).2.1, hKop]
  have hOutAdj : dagOutSteps D adj ≤ 4 * d + 10 := by
    rw [dagOutSteps_of_getElem? hD h6x]; simp only [dagOutStepsStep]
    have hne0 : 2 ^ d ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos d)
    split_ifs with h0 h1
    · exact absurd h0 hne0
    · omega
    · have hbf : dagBalFuel (2 ^ d) ≤ d + 2 := by simp [dagBalFuel]
      have hopS := hN4.outS
      have hmul : dagBalFuel (2 ^ d) * (dagOutSteps D op + 3) ≤ (d + 2) * 4 :=
        Nat.mul_le_mul hbf (by omega)
      omega
  have hAdjOuts : (if 2 ^ d = 1 then K.outputCount adj else K.outputCount op) ≤ cap := by
    split_ifs <;> omega
  have hN6 : NodeOk D K outSteps cap adj (4 * d + 10) 1 1 :=
    ⟨hOutAdj,
     preLenBound_of_out (outPreBound_balanced_pos h6x (Nat.two_pow_pos d) hKop hKadj),
     preExecBound_balanced_pos hD hB hK h6x (Nat.ne_of_gt (Nat.two_pow_pos d)) hAdjOuts
       (hOutAdj.trans (by omega))⟩
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hAGop : AllGatesTrue D op := allGates_leaf hD h4x (by
    intro w0 hw0; simp [Circuit.code_oneGate] at hw0; omega)
  have hAGadj : AllGatesTrue D adj := allGates_balanced hD h6x
    (fun h0 => absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos d)))
    (fun h1 w0 hw0 => by
      simp only [DagCodeFamily.member, AugFamily.memberCode, List.mem_singleton] at hw0
      rw [hw0, AugFamily.output_row]; dsimp only [r]; omega)
    (fun _ => hAGop)
  have hN7 : NodeOk D K outSteps cap res (25 * d * d + 54 * d + 20) 1 2 :=
    (nodeOk_comp_allGates hD hB hK h7x hAGadj hN6 hN3).mono (by omega) le_rfl le_rfl
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  exact ⟨hA7, hN7⟩

/-! ### Section 5: `AllNodesOk` across all components of `buildAugmentedGraphRaw` -/

private theorem substFanoutPos_compactLookupSubstExprRaw (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    substFanoutPos (compactLookupSubstExprRaw w ticks progLen opcodes argsA argsB argsC) ≤
      pcBits progLen + 1 + (5 + (w + (w + w))) + 11 := by
  unfold compactLookupSubstExprRaw; dsimp only
  by_cases hk : pcBits progLen = 0
  · simp only [hk, ↓reduceIte, substFanoutPos]; omega
  · simp only [hk, ↓reduceIte, substFanoutPos, WireExpr.fanout]; split_ifs <;> omega

private theorem substFanoutPos_recordExpr (d a w : ℕ) :
    substFanoutPos (DagWires.recordExpr d a w) ≤ 4 * ((a + d) + ((a + (w + w)) + 1)) + 2 := by
  simp only [DagWires.recordExpr, substFanoutPos, WireExpr.fanout]
  split_ifs <;> omega

private theorem substFanoutPos_advicePrefixSliceExpr (a w Z adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    substFanoutPos (DagWires.advicePrefixSliceExpr a w Z adviceLen base addrsSlice valsSlice) ≤
      5 := by
  simp [DagWires.advicePrefixSliceExpr, substFanoutPos, WireExpr.fanout]

private theorem substFanoutPos_adviceSubstSliceExpr (a w adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    let d := Nat.clog 2 (adviceLen + n)
    substFanoutPos (DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice) ≤
      20 * ((a + d) + ((a + (w + w)) + 1)) + 10 := by
  dsimp only; unfold DagWires.adviceSubstSliceExpr; simp only [substFanoutPos]
  have h1 := substFanoutPos_recordExpr (Nat.clog 2 (adviceLen + n)) a w
  have h2 := substFanoutPos_advicePrefixSliceExpr a w
    (2 ^ Nat.clog 2 (adviceLen + n) - (adviceLen + n)) adviceLen base addrsSlice valsSlice
  have hmul := Nat.mul_le_mul h2 h1
  omega

private theorem substFanoutPos_readTraceExpr (a w u base : ℕ) :
    substFanoutPos (DagWires.readTraceExpr a w u base) ≤ ((a + (w + 1)) + 1) + 4 := by
  simp only [DagWires.readTraceExpr, substFanoutPos, WireExpr.fanout]
  split_ifs <;> omega

private theorem substFanoutPos_commandExpr (a w d u : ℕ) (srcE : WireExpr) :
    substFanoutPos (DagWires.commandExpr a w d u srcE) ≤ ((a + (w + 1)) + 1) + 5 := by
  simp only [DagWires.commandExpr, substFanoutPos, WireExpr.fanout]
  split_ifs <;> omega

private theorem buildCompactLookupRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps w ticks : ℕ} {L : ClockLeaves}
    {st : DagState} (hticks : 1 ≤ ticks)
    (hcap : 6 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))) + 11 ≤ cap)
    (hOS : 50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 33 ≤ outSteps)
    (hPS : 85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 45 ≤ preSteps)
    (hIn : (st.buildCompactLookupRaw w ticks L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildCompactLookupRaw w ticks L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildCompactLookupRaw w ticks L).2
        (50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
          batchLookupCircuit.depth ticks (pcBits L.progLen) +
          100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 33)
        1
        (85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
          batchLookupCircuit.depth ticks (pcBits L.progLen) +
          170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 45) := by
  dsimp only [DagState.buildCompactLookupRaw] at hIn ⊢
  set k := pcBits L.progLen
  set v := 5 + (w + (w + w))
  set R := k + 1 + v
  set d := batchLookupCircuit.depth ticks k
  have hd : 1 ≤ d := by
    change 1 ≤ Nat.clog 2 (ticks + 2 ^ k)
    have h2 : 1 < ticks + 2 ^ k := by have := Nat.two_pow_pos k; omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using h2)
  set expr := compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC
  rcases hr1 : st.push (.subst (ticks * k) (arity d * R) expr) with ⟨s1, sub⟩
  rcases hr2 : s1.buildRouteValues k d v with ⟨s2, rt⟩
  rcases hr3 : s2.push (.comp (ticks * k) rt sub) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (arity d * v) (ticks * v) idE) with ⟨s4, outw⟩
  rcases hr5 : s4.push (.comp (ticks * k) outw inner) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨hIn2, h3x, h4x, h5x⟩ := dag_pushes hIn [hr3, hr4, hr5]
  have hIn1 : s1.InDag D := (buildRouteValues_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hN1 := nodeOk_subst (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (nondeg_compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC)
    ((substFanoutPos_compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB
      L.argsC).trans (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  obtain ⟨hA2, hNrt⟩ := buildRouteValues_ok hD hB hK (k := k) (d := d) (width := v)
    (by omega) (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNrt
  have hAGrt : AllGatesTrue D rt := by
    have h := buildRouteValues_allGates hD hB hK hd (by rw [hr2]; exact hIn2); rwa [hr2] at h
  have hN3 : NodeOk D K outSteps cap inner (50 * d * d + 100 * d + 30) 1
      (85 * d * d + 170 * d + 39) :=
    (nodeOk_comp_allGates hD hB hK h3x hAGrt hNrt hN1).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h4x (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap idx (50 * d * d + 100 * d + 33) 1
      (85 * d * d + 170 * d + 45) :=
    (nodeOk_comp_one hD hB hK h5x hN4 hN3 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem buildAdviceTraceCheckSlice_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps a w n adviceLen base : ℕ}
    {addrsSlice valsSlice : List ℕ} {st : DagState}
    (hd : 1 ≤ Nat.clog 2 (adviceLen + n))
    (hcap : 20 * ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)) + 10 ≤ cap)
    (hOS : 25 * Nat.clog 2 (adviceLen + n) * Nat.clog 2 (adviceLen + n) +
      54 * Nat.clog 2 (adviceLen + n) + 23 ≤ outSteps)
    (hPS : 35 * Nat.clog 2 (adviceLen + n) * Nat.clog 2 (adviceLen + n) +
      70 * Nat.clog 2 (adviceLen + n) + 13 ≤ preSteps)
    (hIn : (st.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice).1.1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    let res := st.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice
    AllNodesOk D K res.1.1.nodes.length outSteps cap preSteps ∧
      AllGatesTrue D res.1.2 ∧
      NodeOk D K outSteps cap res.1.2
        (25 * Nat.clog 2 (adviceLen + n) * Nat.clog 2 (adviceLen + n) +
          54 * Nat.clog 2 (adviceLen + n) + 23) 1 3 := by
  dsimp only [DagState.buildAdviceTraceCheckSlice] at hIn ⊢
  set d := Nat.clog 2 (adviceLen + n)
  set inp := n * ((a + w) + 1)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set mid := arity d * RW
  set expr := DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice
  rcases hr1 : st.push (.subst inp mid expr) with ⟨s1, sub⟩
  rcases hr2 : s1.buildTraceCheck d a w with ⟨s2, tc⟩
  rcases hr3 : s2.push (.comp inp tc sub) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildTraceCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hN1 := nodeOk_subst (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (DagWires.nondeg_adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice)
    ((substFanoutPos_adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice).trans
      (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  obtain ⟨hA2, hNtc⟩ := buildTraceCheck_ok hD hB hK (d := d) (a := a) (w := w)
    (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNtc
  have hAGtc : AllGatesTrue D tc := by
    have h := buildTraceCheck_allGates hD hB hK hd (by rw [hr2]; exact hIn2); rwa [hr2] at h
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hAGtc
  have hN3 : NodeOk D K outSteps cap idx (25 * d * d + 54 * d + 23) 1 3 :=
    (nodeOk_comp_allGates hD hB hK h3x hAGtc hNtc hN1).mono (by omega) le_rfl le_rfl
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hAGidx, hN3⟩

private theorem buildAdviceTraceCheck_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps a w n : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ w))} {st : DagState}
    (hd : 1 ≤ Nat.clog 2 (advice.length + n))
    (hcap : 20 * ((a + Nat.clog 2 (advice.length + n)) + ((a + (w + w)) + 1)) + 10 ≤ cap)
    (hOS : 25 * Nat.clog 2 (advice.length + n) * Nat.clog 2 (advice.length + n) +
      54 * Nat.clog 2 (advice.length + n) + 23 ≤ outSteps)
    (hPS : 35 * Nat.clog 2 (advice.length + n) * Nat.clog 2 (advice.length + n) +
      70 * Nat.clog 2 (advice.length + n) + 13 ≤ preSteps)
    (hIn : (st.buildAdviceTraceCheck n advice).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildAdviceTraceCheck n advice).1.nodes.length outSteps cap preSteps ∧
      AllGatesTrue D (st.buildAdviceTraceCheck n advice).2 ∧
      NodeOk D K outSteps cap (st.buildAdviceTraceCheck n advice).2
        (25 * Nat.clog 2 (advice.length + n) * Nat.clog 2 (advice.length + n) +
          54 * Nat.clog 2 (advice.length + n) + 23) 1 3 := by
  have hfull := DagState.buildAdviceTraceCheckSlice_full (s := st) n advice
  rw [← hfull] at hIn ⊢
  exact buildAdviceTraceCheckSlice_ok hD hB hK hd hcap hOS hPS hIn hAll

private theorem buildAugmentedReadCheck_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps a w u n base : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))} {st : DagState}
    (hd : 1 ≤ Nat.clog 2 (advice.length + (u + n)))
    (hcap : 20 * ((a + Nat.clog 2 (advice.length + (u + n))) +
      ((a + ((w + 1) + (w + 1))) + 1)) + 10 ≤ cap)
    (hOS : 25 * Nat.clog 2 (advice.length + (u + n)) * Nat.clog 2 (advice.length + (u + n)) +
      54 * Nat.clog 2 (advice.length + (u + n)) + 26 ≤ outSteps)
    (hPS : 35 * Nat.clog 2 (advice.length + (u + n)) * Nat.clog 2 (advice.length + (u + n)) +
      70 * Nat.clog 2 (advice.length + (u + n)) + 13 ≤ preSteps)
    (hIn : (st.buildAugmentedReadCheck u n advice base).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildAugmentedReadCheck u n advice base).1.nodes.length outSteps cap
        preSteps ∧
      AllGatesTrue D (st.buildAugmentedReadCheck u n advice base).2 ∧
      NodeOk D K outSteps cap (st.buildAugmentedReadCheck u n advice base).2
        (25 * Nat.clog 2 (advice.length + (u + n)) * Nat.clog 2 (advice.length + (u + n)) +
          54 * Nat.clog 2 (advice.length + (u + n)) + 26) 1 4 := by
  dsimp only [DagState.buildAugmentedReadCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1
  set inp := u * raw + n
  set mid := (u + n) * raw
  set d := Nat.clog 2 (advice.length + (u + n))
  change 25 * d * d + 54 * d + 26 ≤ outSteps at hOS
  rcases hr1 : st.push (.subst inp mid (DagWires.readTraceExpr a w u base)) with ⟨s1, subR⟩
  rcases hr2 : s1.buildAdviceTraceCheck (a := a) (w := w + 1) (u + n) advice with ⟨s2, atc⟩
  rcases hr3 : s2.push (.comp inp atc subR) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildAdviceTraceCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hN1 := nodeOk_subst (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (DagWires.nondeg_readTraceExpr a w u base)
    ((substFanoutPos_readTraceExpr a w u base).trans (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  obtain ⟨hA2, hAGatc, hNatc⟩ := buildAdviceTraceCheck_ok hD hB hK
    (a := a) (w := w + 1) (n := u + n) (advice := advice) hd hcap
    (by change 25 * d * d + 54 * d + 23 ≤ outSteps; omega) hPS (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hAGatc hNatc
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hAGatc
  have hN3 : NodeOk D K outSteps cap idx (25 * d * d + 54 * d + 26) 1 4 :=
    (nodeOk_comp_allGates hD hB hK h3x hAGatc hNatc hN1).mono
      (by change (25 * d * d + 54 * d + 23) + 1 + 2 ≤ _; omega) le_rfl le_rfl
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hAGidx, hN3⟩

private theorem buildAugmentedWriterCheck_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps a w d_cmd u n base : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))} {srcE : WireExpr} {st : DagState}
    (hd : 1 ≤ Nat.clog 2 (advice.length + ((d_cmd + u) + n)))
    (hcap : 20 * ((a + Nat.clog 2 (advice.length + ((d_cmd + u) + n))) +
      ((a + ((w + 1) + (w + 1))) + 1)) + 10 ≤ cap)
    (hOS : 25 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) *
      Nat.clog 2 (advice.length + ((d_cmd + u) + n)) +
      54 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) + 29 ≤ outSteps)
    (hPS : 35 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) *
      Nat.clog 2 (advice.length + ((d_cmd + u) + n)) +
      70 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) + 13 ≤ preSteps)
    (hIn : (st.buildAugmentedWriterCheck d_cmd u n advice srcE base).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildAugmentedWriterCheck d_cmd u n advice srcE base).1.nodes.length
        outSteps cap preSteps ∧
      AllGatesTrue D (st.buildAugmentedWriterCheck d_cmd u n advice srcE base).2 ∧
      NodeOk D K outSteps cap (st.buildAugmentedWriterCheck d_cmd u n advice srcE base).2
        (25 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) *
          Nat.clog 2 (advice.length + ((d_cmd + u) + n)) +
          54 * Nat.clog 2 (advice.length + ((d_cmd + u) + n)) + 29) 1 5 := by
  dsimp only [DagState.buildAugmentedWriterCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1
  set inp := d_cmd + (u * raw + n)
  set mid := (d_cmd + u) * raw + n
  set d := Nat.clog 2 (advice.length + ((d_cmd + u) + n))
  change 25 * d * d + 54 * d + 29 ≤ outSteps at hOS
  rcases hr1 : st.push (.subst inp mid (DagWires.commandExpr a w d_cmd u srcE)) with ⟨s1, subC⟩
  rcases hr2 : s1.buildAugmentedReadCheck (a := a) (w := w) (d_cmd + u) n advice base with
    ⟨s2, rc⟩
  rcases hr3 : s2.push (.comp inp rc subC) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildAugmentedReadCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hN1 := nodeOk_subst (outSteps := outSteps) (cap := cap) hD hB hK h1x
    (DagWires.nondeg_commandExpr a w d_cmd u srcE)
    ((substFanoutPos_commandExpr a w d_cmd u srcE).trans (by omega))
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  obtain ⟨hA2, hAGrc, hNrc⟩ := buildAugmentedReadCheck_ok hD hB hK
    (a := a) (w := w) (u := d_cmd + u) (n := n) (base := base) (advice := advice) hd hcap
    (by change 25 * d * d + 54 * d + 26 ≤ outSteps; omega) hPS (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hAGrc hNrc
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hAGrc
  have hN3 : NodeOk D K outSteps cap idx (25 * d * d + 54 * d + 29) 1 5 :=
    (nodeOk_comp_allGates hD hB hK h3x hAGrc hNrc hN1).mono
      (by change (25 * d * d + 54 * d + 26) + 1 + 2 ≤ _; omega) le_rfl le_rfl
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hAGidx, hN3⟩

private theorem buildShiftRows_ok {Dg : AugDag} (hD : Dg.ChildrenEarlier) (hB : Dg.WiresBounded)
    {K : DagCache} (hK : K.Valid Dg) {outSteps cap preSteps D S t : ℕ} {st : DagState}
    (hcap : 2 ≤ cap) (hOS : 6 ≤ outSteps) (hPS : 12 ≤ preSteps)
    (hIn : (st.buildShiftRows D S t).1.InDag Dg)
    (hAll : AllNodesOk Dg K st.nodes.length outSteps cap preSteps) :
    AllNodesOk Dg K (st.buildShiftRows D S t).1.nodes.length outSteps cap preSteps ∧
      NodeOk Dg K outSteps cap (st.buildShiftRows D S t).2 6 2 12 := by
  dsimp only [DagState.buildShiftRows] at hIn ⊢
  set front := D + t * D
  set inp := front + t * S
  rcases hr1 : st.push (.wire front (t * D) idE) with ⟨s1, pre⟩
  rcases hr2 : s1.push (.wire inp front idE) with ⟨s2, ca⟩
  rcases hr3 : s2.push (.comp inp pre ca) with ⟨s3, left⟩
  rcases hr4 : s3.push (.wire inp (t * S) (shiftE front)) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp left right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h2x (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk Dg K outSteps cap left 4 1 7 :=
    (nodeOk_comp_one hD hB hK h3x hN1 hN2 (by omega)).mono (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h4x (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk Dg K outSteps cap idx 6 2 12 :=
    (nodeOk_append hD hB hK h5x hN3 hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem buildPrepare_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w k t : ℕ} {st : DagState}
    (hr : 0 < r) (hw : 0 < w) (hk : 0 < k)
    (hcap : 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2) ≤ cap)
    (hOS : 13 ≤ outSteps) (hPS : 2 * w + 35 ≤ preSteps)
    (hIn : (st.buildPrepare r w k t).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildPrepare r w k t).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildPrepare r w k t).2
        13 (1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)) (2 * w + 35) := by
  dsimp only [DagState.buildPrepare] at hIn ⊢
  set rowW := (r + 2) * k
  set inp := t * rowW + t * (w + 1)
  set fRP := 2 * (r * w + (w + 1)) + 2
  have hfRP : 1 ≤ fRP := by omega
  have hw2le : w + 2 ≤ (w + 2) * fRP := Nat.le_mul_of_pos_right _ hfRP
  have hfRPle : fRP ≤ (w + 2) * fRP := Nat.le_mul_of_pos_left _ (by omega)
  rcases hr1 : st.push (.wire inp (t * rowW) idE) with ⟨s1, rows⟩
  rcases hr2 : s1.push (.wire inp (t * (w + 1)) (shiftE (t * rowW))) with ⟨s2, slots⟩
  rcases hr3 : s2.push (.wire rowW (2 * k) idE) with ⟨s3, hp⟩
  rcases hr4 : s3.push (.replicate rowW t hp) with ⟨s4, hpRep⟩
  rcases hr5 : s4.push (.comp inp hpRep rows) with ⟨s5, hs⟩
  rcases hr6 : s5.push (.wire rowW (r * w) (DagWires.regPinsExpr w k)) with ⟨s6, rp⟩
  rcases hr7 : s6.push (.replicate rowW t rp) with ⟨s7, rpRep⟩
  rcases hr8 : s7.push (.comp inp rpRep rows) with ⟨s8, rs⟩
  rcases hr9 : s8.push (.append inp rs slots) with ⟨s9, rsSlots⟩
  rcases hr10 : s9.push (.wire (t * (r * w) + t * (w + 1)) (t * (r * w + (w + 1)))
      (DagWires.rowPinsExpr (r * w) (w + 1) t)) with ⟨s10, rpins⟩
  rcases hr11 : s10.push (.comp inp rpins rsSlots) with ⟨s11, right⟩
  rcases hr12 : s11.push (.append inp hs right) with ⟨s12, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h2x (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h3x (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap hpRep 3 1 3 := nodeOk_replicate hD hB hK h4x hN3
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap hs 6 1 9 :=
    (nodeOk_comp_one hD hB hK h5x hN4 hN1 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap rp 1 (w + 1) 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h6x
      (DagWires.nondeg_regPinsExpr hk) ((DagWires.fanout_regPinsExpr w k).trans (by omega))).mono
      le_rfl (DagWires.fanout_regPinsExpr w k) le_rfl
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap rpRep 3 (w + 1) 3 := nodeOk_replicate hD hB hK h7x hN6
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hN8 : NodeOk D K outSteps cap rs 6 (w + 1) 9 :=
    nodeOk_comp_one hD hB hK h8x hN7 hN1 (by omega)
  have hA8 := hA7.push hr8 hN8 (by omega) (by omega)
  have hN9 : NodeOk D K outSteps cap rsSlots 8 (w + 2) 14 :=
    (nodeOk_append hD hB hK h9x hN8 hN2 (by omega)).mono (by omega) (by omega) (by omega)
  have hA9 := hA8.push hr9 hN9 (by omega) (by omega)
  have hN10 : NodeOk D K outSteps cap rpins 1 fRP 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h10x
      (DagWires.nondeg_rowPinsExpr t (Nat.mul_pos hr hw) (by omega))
      ((DagWires.fanout_rowPinsExpr (r * w) (w + 1) t).trans (by omega))).mono
      le_rfl (DagWires.fanout_rowPinsExpr (r * w) (w + 1) t) le_rfl
  have hA10 := hA9.push hr10 hN10 (by omega) (by omega)
  have hN11 : NodeOk D K outSteps cap right 11 ((w + 2) * fRP) (2 * w + 22) :=
    (nodeOk_comp_pos hD hB hK h11x hN10 hN9 (by omega) (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA11 := hA10.push hr11 hN11 (by omega) (by omega)
  have hN12 : NodeOk D K outSteps cap idx 13 (1 + (w + 2) * fRP) (2 * w + 35) :=
    (nodeOk_append hD hB hK h12x hN5 hN11 (by omega)).mono (by omega) le_rfl (by omega)
  have hA12 := hA11.push hr12 hN12 (by omega) (by omega)
  exact ⟨hA12, hN12⟩

private theorem buildInstructionDecoder_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps w : ℕ} {st : DagState}
    (hcap : 33 ≤ cap) (hOS : 6 ≤ outSteps) (hPS : 12 ≤ preSteps)
    (hIn : (st.buildInstructionDecoder w).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildInstructionDecoder w).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildInstructionDecoder w).2 6 33 12 := by
  dsimp only [DagState.buildInstructionDecoder] at hIn ⊢
  set argsW := w + (w + w); set inp := 5 + argsW
  rcases hr1 : st.push (.leaf 5 (mintermCircuit 5).code) with ⟨s1, mt⟩
  rcases hr2 : s1.push (.wire inp 5 idE) with ⟨s2, ca⟩
  rcases hr3 : s2.push (.comp inp mt ca) with ⟨s3, left⟩
  rcases hr4 : s3.push (.wire inp argsW (shiftE 5)) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp left right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hMtLen : (mintermCircuit 5).code.2.length = 32 := by simp [Circuit.code]
  have hN1 : NodeOk D K outSteps cap mt 1 32 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)).mono
      le_rfl (by omega) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h2x (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap left 4 32 7 :=
    nodeOk_comp_one hD hB hK h3x hN1 hN2 (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h4x (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap idx 6 33 12 :=
    (nodeOk_append hD hB hK h5x hN3 hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem buildFetchRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps w ticks : ℕ} {L : ClockLeaves}
    {st : DagState} (hticks : 1 ≤ ticks)
    (hcap : max (6 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))) + 11) 33 ≤ cap)
    (hOS : 50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 43 ≤ outSteps)
    (hPS : 85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 64 ≤ preSteps)
    (hIn : (st.buildFetchRaw w ticks L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildFetchRaw w ticks L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildFetchRaw w ticks L).2
        (50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
          batchLookupCircuit.depth ticks (pcBits L.progLen) +
          100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 43)
        33
        (85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
          batchLookupCircuit.depth ticks (pcBits L.progLen) +
          170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 64) := by
  dsimp only [DagState.buildFetchRaw] at hIn ⊢
  set k := pcBits L.progLen; set v := 5 + (w + (w + w)); set d := batchLookupCircuit.depth ticks k
  change 50 * d * d + 100 * d + 43 ≤ outSteps at hOS
  change 85 * d * d + 170 * d + 64 ≤ preSteps at hPS
  rcases hr1 : st.buildCompactLookupRaw w ticks L with ⟨s1, cl⟩
  rcases hr2 : s1.buildInstructionDecoder w with ⟨s2, dec⟩
  rcases hr3 : s2.push (.replicate v ticks dec) with ⟨s3, rep⟩
  rcases hr4 : s3.push (.comp (ticks * k) rep cl) with ⟨s4, idx⟩
  simp only [hr1, hr2, hr3, hr4] at hIn ⊢
  obtain ⟨hIn2, h3x, h4x⟩ := dag_pushes hIn [hr3, hr4]
  have hIn1 : s1.InDag D := (buildInstructionDecoder_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨hA1, hNcl⟩ := buildCompactLookupRaw_ok hD hB hK (w := w) (ticks := ticks) (L := L)
    hticks (by omega)
    (by change 50 * d * d + 100 * d + 33 ≤ outSteps; omega)
    (by change 85 * d * d + 170 * d + 45 ≤ preSteps; omega) (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNcl
  obtain ⟨hA2, hNdec⟩ := buildInstructionDecoder_ok hD hB hK
    (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNdec
  have hN3 : NodeOk D K outSteps cap rep 8 33 14 := nodeOk_replicate hD hB hK h3x hNdec
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap idx (50 * d * d + 100 * d + 43) 33
      (85 * d * d + 170 * d + 64) :=
    (nodeOk_comp_one hD hB hK h4x hN3 hNcl (by omega)).mono
      (by change 8 + (50 * d * d + 100 * d + 33) + 2 ≤ _; omega) le_rfl le_rfl
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  exact ⟨hA4, hN4⟩

private theorem buildFetchRowsRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps w k ticks : ℕ} {L : ClockLeaves}
    {st : DagState} (hticks : 1 ≤ ticks)
    (hcap : max (6 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))) + 11)
      (max 1 L.addrCode.2.length * 33) ≤ cap)
    (hOS : 50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 48 ≤ outSteps)
    (hPS : max 1 L.addrCode.2.length *
      (85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
        batchLookupCircuit.depth ticks (pcBits L.progLen) +
        170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 65) + 7 ≤ preSteps)
    (hIn : (st.buildFetchRowsRaw w k ticks L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildFetchRowsRaw w k ticks L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildFetchRowsRaw w k ticks L).2
        (50 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
          batchLookupCircuit.depth ticks (pcBits L.progLen) +
          100 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 48)
        (max 1 L.addrCode.2.length * 33)
        (max 1 L.addrCode.2.length *
          (85 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
            batchLookupCircuit.depth ticks (pcBits L.progLen) +
            170 * batchLookupCircuit.depth ticks (pcBits L.progLen) + 65) + 7) := by
  dsimp only [DagState.buildFetchRowsRaw] at hIn ⊢
  set Bad := max 1 L.addrCode.2.length
  set kp := pcBits L.progLen
  set d := batchLookupCircuit.depth ticks kp
  change 50 * d * d + 100 * d + 48 ≤ outSteps at hOS
  change Bad * (85 * d * d + 170 * d + 65) + 7 ≤ preSteps at hPS
  have hBad : 1 ≤ Bad := le_max_left _ _
  have h33le : 33 ≤ Bad * 33 := Nat.le_mul_of_pos_left _ hBad
  have hBadle : Bad ≤ Bad * 33 := Nat.le_mul_of_pos_right _ (by decide)
  have hPS1 : 85 * d * d + 170 * d + 65 ≤ Bad * (85 * d * d + 170 * d + 65) :=
    Nat.le_mul_of_pos_left _ hBad
  rcases hr1 : st.push (.leaf (2 * k) L.addrCode) with ⟨s1, ad⟩
  rcases hr2 : s1.push (.replicate (2 * k) ticks ad) with ⟨s2, rep⟩
  rcases hr3 : s2.buildFetchRaw w ticks L with ⟨s3, ft⟩
  rcases hr4 : s3.push (.comp (ticks * (2 * k)) ft rep) with ⟨s4, idx⟩
  simp only [hr1, hr2, hr3, hr4] at hIn ⊢
  obtain ⟨hIn3, h4x⟩ := hIn.of_push hr4
  have hIn2 : s2.InDag D := (buildFetchRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  obtain ⟨-, h1x, h2x⟩ := dag_pushes hIn2 [hr1, hr2]
  have hN1 : NodeOk D K outSteps cap ad 1 Bad 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h1x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap rep 3 Bad 3 := nodeOk_replicate hD hB hK h2x hN1
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  obtain ⟨hA3, hNft⟩ := buildFetchRaw_ok hD hB hK (w := w) (ticks := ticks) (L := L) hticks
    (by omega)
    (by change 50 * d * d + 100 * d + 43 ≤ outSteps; omega)
    (by change 85 * d * d + 170 * d + 64 ≤ preSteps; omega) (by rw [hr3]; exact hIn3) hA2
  rw [hr3] at hA3 hNft
  have hN4 : NodeOk D K outSteps cap idx (50 * d * d + 100 * d + 48) (Bad * 33)
      (Bad * (85 * d * d + 170 * d + 65) + 7) :=
    (nodeOk_comp_pos hD hB hK h4x hNft hN2 hBad (by omega) (by omega)).mono
      (by change (50 * d * d + 100 * d + 43) + 3 + 2 ≤ _; omega) le_rfl
      (by change 3 + Bad * (85 * d * d + 170 * d + 65) + 4 ≤ _; omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  exact ⟨hA4, hN4⟩

private theorem buildJointRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w : ℕ} {L : ClockLeaves}
    {st : DagState}
    (hcap : max 1 L.familyCode.2.length + max 1 L.aluCode.2.length ≤ cap)
    (hOS : 6 ≤ outSteps) (hPS : 12 ≤ preSteps)
    (hIn : (st.buildJointRaw r w L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildJointRaw r w L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildJointRaw r w L).2
        6 (max 1 L.familyCode.2.length + max 1 L.aluCode.2.length) 12 := by
  dsimp only [DagState.buildJointRaw] at hIn ⊢
  set inp := aluWidth w + (r * w + (w + 1)); set aluIn := aluWidth w + r * w
  set Bf := max 1 L.familyCode.2.length; set Ba := max 1 L.aluCode.2.length
  rcases hr1 : st.push (.leaf inp L.familyCode) with ⟨s1, fam⟩
  rcases hr2 : s1.push (.leaf aluIn L.aluCode) with ⟨s2, aluN⟩
  rcases hr3 : s2.push (.wire inp aluIn idE) with ⟨s3, pins⟩
  rcases hr4 : s3.push (.comp inp aluN pins) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp fam right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hN1 : NodeOk D K outSteps cap fam 1 Bf 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h1x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap aluN 1 Ba 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h2x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h3x (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap right 4 Ba 7 :=
    nodeOk_comp_one hD hB hK h4x hN2 hN3 (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap idx 6 (Bf + Ba) 12 :=
    (nodeOk_append hD hB hK h5x hN1 hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  exact ⟨hA5, hN5⟩

private theorem buildAfterFetch_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps a q n t rom c osR Br psR osC Bc psC : ℕ}
    {st : DagState} (hq : 0 < q) (hn : 0 < n) (hBc : 1 ≤ Bc)
    (hRom : NodeOk D K outSteps cap rom osR Br psR) (hC : NodeOk D K outSteps cap c osC Bc psC)
    (hcap : ((Br + 1) * (2 * (q + n) + 2)) * Bc ≤ cap)
    (hOS : osC + osR + 12 ≤ outSteps)
    (hPS : psR + 2 * Br + ((Br + 1) * (2 * (q + n) + 2)) * (psC + 3) + 21 ≤ preSteps)
    (hIn : (st.buildAfterFetch a q n t rom c).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildAfterFetch a q n t rom c).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildAfterFetch a q n t rom c).2
        (osC + osR + 12) (((Br + 1) * (2 * (q + n) + 2)) * Bc)
        (psR + 2 * Br + ((Br + 1) * (2 * (q + n) + 2)) * (psC + 3) + 21) := by
  dsimp only [DagState.buildAfterFetch] at hIn ⊢
  set inp := t * a + t * n
  set fRP := 2 * (q + n) + 2
  set Bmid := (Br + 1) * fRP
  have hfRPPos : 1 ≤ fRP := by omega
  have hBmidPos : 1 ≤ Bmid := Nat.mul_pos (by omega) hfRPPos
  have hBmidle : Bmid ≤ Bmid * Bc := Nat.le_mul_of_pos_right _ hBc
  have hBcle : Bc ≤ Bmid * Bc := Nat.le_mul_of_pos_left _ hBmidPos
  have hBr1le : Br + 1 ≤ Bmid := Nat.le_mul_of_pos_right (Br + 1) hfRPPos
  have hfRPle : fRP ≤ Bmid := Nat.le_mul_of_pos_left _ (by omega)
  have hpsC3 : psC + 3 ≤ Bmid * (psC + 3) := Nat.le_mul_of_pos_left _ hBmidPos
  rcases hr1 : st.push (.wire inp (t * a) idE) with ⟨s1, ca⟩
  rcases hr2 : s1.push (.comp inp rom ca) with ⟨s2, left⟩
  rcases hr3 : s2.push (.wire inp (t * n) (shiftE (t * a))) with ⟨s3, right⟩
  rcases hr4 : s3.push (.append inp left right) with ⟨s4, app⟩
  rcases hr5 : s4.push (.wire (t * q + t * n) (t * (q + n)) (DagWires.rowPinsExpr q n t)) with
    ⟨s5, rp⟩
  rcases hr6 : s5.push (.comp inp rp app) with ⟨s6, mid⟩
  rcases hr7 : s6.push (.replicate (q + n) t c) with ⟨s7, rep⟩
  rcases hr8 : s7.push (.comp inp rep mid) with ⟨s8, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap left (osR + 3) Br (psR + 6) :=
    (nodeOk_comp_one hD hB hK h2x hRom hN1 (by omega)).mono le_rfl le_rfl (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h3x (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap app (osR + 5) (Br + 1) (psR + 11) :=
    (nodeOk_append hD hB hK h4x hN2 hN3 (by omega)).mono (by omega) le_rfl (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap rp 1 fRP 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h5x
      (DagWires.nondeg_rowPinsExpr t hq hn)
      ((DagWires.fanout_rowPinsExpr q n t).trans (by omega))).mono
      le_rfl (DagWires.fanout_rowPinsExpr q n t) le_rfl
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap mid (osR + 8) Bmid (psR + 2 * Br + 17) :=
    (nodeOk_comp_pos hD hB hK h6x hN5 hN4 (by omega) (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap rep (osC + 2) Bc (psC + 2) :=
    nodeOk_replicate hD hB hK h7x hC
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hN8 : NodeOk D K outSteps cap idx (osC + osR + 12) (Bmid * Bc)
      (psR + 2 * Br + Bmid * (psC + 3) + 21) :=
    (nodeOk_comp_pos hD hB hK h8x hN7 hN6 hBmidPos (by omega) (by omega)).mono
      (by omega) le_rfl
      (by change psR + 2 * Br + 17 + Bmid * (psC + 3) + 4 ≤ _; omega)
  have hA8 := hA7.push hr8 hN8 (by omega) (by omega)
  exact ⟨hA8, hN8⟩

private theorem buildActionClockRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w k t : ℕ} {L : ClockLeaves}
    {st : DagState} (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 1 ≤ t)
    (hcap : max (6 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))) + 11)
      (actionClockOutPreBound L r w) ≤ cap)
    (hOS : 50 * batchLookupCircuit.depth t (pcBits L.progLen) *
      batchLookupCircuit.depth t (pcBits L.progLen) +
      100 * batchLookupCircuit.depth t (pcBits L.progLen) + 89 ≤ outSteps)
    (hPS : actionClockOutPreBound L r w *
      (85 * batchLookupCircuit.depth t (pcBits L.progLen) *
        batchLookupCircuit.depth t (pcBits L.progLen) +
        170 * batchLookupCircuit.depth t (pcBits L.progLen) + 113) + 96 ≤ preSteps)
    (hIn : (st.buildActionClockRaw r w k t L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildActionClockRaw r w k t L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildActionClockRaw r w k t L).2
        (50 * batchLookupCircuit.depth t (pcBits L.progLen) *
          batchLookupCircuit.depth t (pcBits L.progLen) +
          100 * batchLookupCircuit.depth t (pcBits L.progLen) + 89)
        (actionClockOutPreBound L r w)
        (actionClockOutPreBound L r w *
          (85 * batchLookupCircuit.depth t (pcBits L.progLen) *
            batchLookupCircuit.depth t (pcBits L.progLen) +
            170 * batchLookupCircuit.depth t (pcBits L.progLen) + 113) + 96) := by
  dsimp only [DagState.buildActionClockRaw] at hIn ⊢
  set rowW := (r + 2) * k
  set inp := (rowW + t * rowW) + t * (w + 1)
  set midIn := t * rowW + t * (w + 1)
  set kp := pcBits L.progLen; set d := batchLookupCircuit.depth t kp
  change 50 * d * d + 100 * d + 89 ≤ outSteps at hOS
  change actionClockOutPreBound L r w * (85 * d * d + 170 * d + 113) + 96 ≤ preSteps at hPS
  set Bad := max 1 L.addrCode.2.length
  set Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  set Bfr := Bad * 33
  set Bjt := max 1 L.familyCode.2.length + max 1 L.aluCode.2.length
  set Bmid := (Bfr + 1) * (2 * (aluWidth w + (r * w + (w + 1))) + 2)
  set Bfa := Bmid * Bjt
  have hBactEq : actionClockOutPreBound L r w = 2 * (Bpr * Bfa) := rfl
  have hBprPos : 1 ≤ Bpr := by omega
  have hBjtPos : 1 ≤ Bjt := by omega
  have hF1Pos : 1 ≤ 2 * (aluWidth w + (r * w + (w + 1))) + 2 := by omega
  have hF2Pos : 1 ≤ 2 * (r * w + (w + 1)) + 2 := by omega
  have hBmidPos : 1 ≤ Bmid := Nat.mul_pos (by omega) hF1Pos
  have hBfaPos : 1 ≤ Bfa := Nat.mul_pos hBmidPos hBjtPos
  have hBadBfr : Bad ≤ Bfr := Nat.le_mul_of_pos_right Bad (by decide)
  have hBfrBmid : Bfr ≤ Bmid :=
    le_trans (Nat.le_succ Bfr) (Nat.le_mul_of_pos_right (Bfr + 1) hF1Pos)
  have hBmidBfa : Bmid ≤ Bfa := Nat.le_mul_of_pos_right Bmid hBjtPos
  have hBjtBfa : Bjt ≤ Bfa := Nat.le_mul_of_pos_left Bjt hBmidPos
  have hBfaPrFa : Bfa ≤ Bpr * Bfa := Nat.le_mul_of_pos_left Bfa hBprPos
  have hBprPrFa : Bpr ≤ Bpr * Bfa := Nat.le_mul_of_pos_right Bpr hBfaPos
  have hPrFaAct : Bpr * Bfa ≤ actionClockOutPreBound L r w := by omega
  have hw2Bpr : w + 2 ≤ Bpr := by
    have h1 : w + 2 ≤ (w + 2) * (2 * (r * w + (w + 1)) + 2) :=
      Nat.le_mul_of_pos_right (w + 2) hF2Pos
    omega
  set Q := 85 * d * d + 170 * d
  have hPrFaPS : (2 * w + 35) + Bpr * (Bfa * (Q + 82) + 28 + 1) + 4 ≤
      (Bpr * Bfa) * (Q + 113) + 39 := by
    have h1 : Bpr * (Bfa * (Q + 82) + 28 + 1) = (Bpr * Bfa) * (Q + 82) + Bpr * 29 := by ring
    have h2 : Bpr * 29 + 2 * w ≤ (Bpr * Bfa) * 31 := by
      have : Bpr * 31 ≤ (Bpr * Bfa) * 31 := Nat.mul_le_mul_right 31 hBprPrFa
      omega
    have h3 : (Bpr * Bfa) * (Q + 113) = (Bpr * Bfa) * (Q + 82) + (Bpr * Bfa) * 31 := by ring
    omega
  have hFaPS : (Bad * (Q + 65) + 7) + 2 * Bfr + Bmid * (12 + 3) + 21 ≤ Bfa * (Q + 82) + 28 := by
    have h1 : Bad * (Q + 65) ≤ Bfa * (Q + 65) :=
      Nat.mul_le_mul_right (Q + 65) (hBadBfr.trans (hBfrBmid.trans hBmidBfa))
    have h2 : 2 * Bfr + Bmid * 15 ≤ Bfa * 17 := by
      have : Bmid * 15 ≤ Bfa * 15 := Nat.mul_le_mul_right 15 hBmidBfa
      omega
    have h3 : Bfa * (Q + 82) = Bfa * (Q + 65) + Bfa * 17 := by ring
    omega
  have hActPS : 12 + 2 * ((Bpr * Bfa) * (Q + 113) + 39 + 1) + 4 ≤
      actionClockOutPreBound L r w * (Q + 113) + 96 := by
    rw [hBactEq]; have : 2 * (Bpr * Bfa) * (Q + 113) = 2 * ((Bpr * Bfa) * (Q + 113)) := by ring
    omega
  have hBfaQ : Bfa * (Q + 82) + 28 ≤ (Bpr * Bfa) * (Q + 113) + 39 := by
    have : Bfa * (Q + 82) ≤ (Bpr * Bfa) * (Q + 113) := Nat.mul_le_mul hBfaPrFa (by omega)
    omega
  rcases hr1 : st.buildShiftRows rowW (w + 1) t with ⟨s1, sh⟩
  rcases hr2 : s1.buildPrepare r w k t with ⟨s2, pr⟩
  rcases hr3 : s2.buildFetchRowsRaw w k t L with ⟨s3, fr⟩
  rcases hr4 : s3.buildJointRaw r w L with ⟨s4, jt⟩
  rcases hr5 : s4.buildAfterFetch (2 * k) (aluWidth w) (r * w + (w + 1)) t fr jt with ⟨s5, fa⟩
  rcases hr6 : s5.push (.comp midIn fa pr) with ⟨s6, fromR⟩
  rcases hr7 : s6.push (.comp inp fromR sh) with ⟨s7, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hIn ⊢
  obtain ⟨hIn5, h6x, h7x⟩ := dag_pushes hIn [hr6, hr7]
  have hIn4 : s4.InDag D := (buildAfterFetch_extends ..).inDag (by rw [hr5]; exact hIn5)
  have hIn3 : s3.InDag D := (buildJointRaw_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildFetchRowsRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildPrepare_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨hA1, hNsh⟩ := buildShiftRows_ok hD hB hK
    (by omega) (by omega) (by omega) (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNsh
  obtain ⟨hA2, hNpr⟩ := buildPrepare_ok hD hB hK hr hw hk
    (by omega) (by omega) (by omega) (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNpr
  obtain ⟨hA3, hNfr⟩ := buildFetchRowsRaw_ok hD hB hK (w := w) (k := k) (ticks := t) (L := L) ht
    (by omega)
    (by change 50 * d * d + 100 * d + 48 ≤ outSteps; omega)
    (by change Bad * (Q + 65) + 7 ≤ preSteps; omega) (by rw [hr3]; exact hIn3) hA2
  rw [hr3] at hA3 hNfr
  obtain ⟨hA4, hNjt⟩ := buildJointRaw_ok hD hB hK (r := r) (w := w) (L := L)
    (by omega) (by omega) (by omega) (by rw [hr4]; exact hIn4) hA3
  rw [hr4] at hA4 hNjt
  obtain ⟨hA5, hNfa0⟩ := buildAfterFetch_ok hD hB hK (a := 2 * k) (q := aluWidth w)
    (n := r * w + (w + 1)) (t := t) (by unfold aluWidth; omega) (by omega) hBjtPos hNfr hNjt
    (by change Bfa ≤ cap; omega)
    (by change 6 + (50 * d * d + 100 * d + 48) + 12 ≤ outSteps; omega)
    (by change (Bad * (Q + 65) + 7) + 2 * Bfr + Bmid * (12 + 3) + 21 ≤ preSteps; omega)
    (by rw [hr5]; exact hIn5) hA4
  rw [hr5] at hA5 hNfa0
  have hNfa : NodeOk D K outSteps cap fa (50 * d * d + 100 * d + 66) Bfa (Bfa * (Q + 82) + 28) :=
    hNfa0.mono (by change 6 + (50 * d * d + 100 * d + 48) + 12 ≤ _; omega) le_rfl hFaPS
  have hN6 : NodeOk D K outSteps cap fromR (50 * d * d + 100 * d + 81) (Bpr * Bfa)
      ((Bpr * Bfa) * (Q + 113) + 39) :=
    (nodeOk_comp_pos hD hB hK h6x hNfa hNpr hBprPos (by omega)
      (by change Bpr * Bfa ≤ cap; omega)).mono
      (by omega) le_rfl hPrFaPS
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap idx (50 * d * d + 100 * d + 89) (actionClockOutPreBound L r w)
      (actionClockOutPreBound L r w * (Q + 113) + 96) :=
    (nodeOk_comp_pos hD hB hK h7x hN6 hNsh (by decide) (by omega) (by omega)).mono
      (by omega) hBactEq.ge hActPS
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  exact ⟨hA7, hN7⟩

private theorem buildJoin_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps n t a b l r osL Bl psL osR Br psR : ℕ}
    {st : DagState} (ha : 0 < a) (hb : 0 < b) (hBlPos : 1 ≤ Bl + Br)
    (hL : NodeOk D K outSteps cap l osL Bl psL) (hR : NodeOk D K outSteps cap r osR Br psR)
    (hcap : (Bl + Br) * (2 * (a + b) + 2) ≤ cap)
    (hOS : max osL osR + 5 ≤ outSteps) (hPS : psL + psR + 2 * (Bl + Br) + 8 ≤ preSteps)
    (hIn : (st.buildJoin n t a b l r).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildJoin n t a b l r).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildJoin n t a b l r).2
        (max osL osR + 5) ((Bl + Br) * (2 * (a + b) + 2)) (psL + psR + 2 * (Bl + Br) + 8) := by
  dsimp only [DagState.buildJoin] at hIn ⊢
  set fRP := 2 * (a + b) + 2
  have h1le : Bl + Br ≤ (Bl + Br) * fRP := Nat.le_mul_of_pos_right _ (by omega)
  have hfRPle : fRP ≤ (Bl + Br) * fRP := Nat.le_mul_of_pos_left _ hBlPos
  rcases hr1 : st.push (.append n l r) with ⟨s1, app⟩
  rcases hr2 : s1.push (.wire (t * a + t * b) (t * (a + b)) (DagWires.rowPinsExpr a b t)) with
    ⟨s2, rp⟩
  rcases hr3 : s2.push (.comp n rp app) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hN1 : NodeOk D K outSteps cap app (max osL osR + 2) (Bl + Br) (psL + psR + 4) :=
    nodeOk_append hD hB hK h1x hL hR (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap rp 1 fRP 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h2x
      (DagWires.nondeg_rowPinsExpr t ha hb)
      ((DagWires.fanout_rowPinsExpr a b t).trans (by omega))).mono
      le_rfl (DagWires.fanout_rowPinsExpr a b t) le_rfl
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap idx (max osL osR + 5) ((Bl + Br) * fRP)
      (psL + psR + 2 * (Bl + Br) + 8) :=
    (nodeOk_comp_pos hD hB hK h3x hN2 hN1 hBlPos (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hN3⟩

private theorem buildRowAux_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps Dw S t : ℕ} {st : DagState}
    (hDw : 0 < Dw) (hS : 0 < S)
    (hcap : (2 + 2 * (2 * (Dw + S) + 2)) * (2 * (Dw + (Dw + S)) + 2) ≤ cap)
    (hOS : 14 ≤ outSteps) (hPS : 2 * (2 * (2 * (Dw + S) + 2)) + 52 ≤ preSteps)
    (hIn : (st.buildRowAux Dw S t).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildRowAux Dw S t).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildRowAux Dw S t).2
        14 ((2 + 2 * (2 * (Dw + S) + 2)) * (2 * (Dw + (Dw + S)) + 2))
        (2 * (2 * (2 * (Dw + S) + 2)) + 52) := by
  dsimp only [DagState.buildRowAux] at hIn ⊢
  set inp := PublicClock.clockWidth Dw S t
  set Bns := 2 * (2 * (Dw + S) + 2)
  set Baux := (2 + Bns) * (2 * (Dw + (Dw + S)) + 2)
  have hFaux : 1 ≤ 2 * (Dw + (Dw + S)) + 2 := by omega
  have hBnsLe : Bns ≤ Baux := le_trans (Nat.le_add_left Bns 2) (Nat.le_mul_of_pos_right _ hFaux)
  rcases hr1 : st.buildShiftRows Dw S t with ⟨s1, sh⟩
  rcases hr2 : s1.push (.wire (t * Dw + t * S) (t * Dw) idE) with ⟨s2, ca1⟩
  rcases hr3 : s2.push (.comp inp ca1 sh) with ⟨s3, prior⟩
  rcases hr4 : s3.push (.wire (Dw + t * Dw) (t * Dw) (shiftE Dw)) with ⟨s4, na1⟩
  rcases hr5 : s4.push (.wire inp (Dw + t * Dw) idE) with ⟨s5, ca2⟩
  rcases hr6 : s5.push (.comp inp na1 ca2) with ⟨s6, next⟩
  rcases hr7 : s6.push (.wire inp (t * S) (shiftE (Dw + t * Dw))) with ⟨s7, slots⟩
  rcases hr8 : s7.buildJoin inp t Dw S next slots with ⟨s8, ns⟩
  rcases hr9 : s8.buildJoin inp t Dw (Dw + S) prior ns with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  have hIn8 : s8.InDag D := (buildJoin_extends ..).inDag (by rw [hr9]; exact hIn)
  have hIn7 : s7.InDag D := (buildJoin_extends ..).inDag (by rw [hr8]; exact hIn8)
  obtain ⟨hIn1, h2x, h3x, h4x, h5x, h6x, h7x⟩ := dag_pushes hIn7 [hr2, hr3, hr4, hr5, hr6, hr7]
  obtain ⟨hA1, hNsh⟩ := buildShiftRows_ok hD hB hK
    (by omega) (by omega) (by omega) (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNsh
  have hN2 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h2x (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap prior 9 2 20 :=
    (nodeOk_comp_pos hD hB hK h3x hN2 hNsh (by decide) (by omega) (by omega)).mono
      (by omega) (by simp) (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h4x (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h5x (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap next 4 1 7 :=
    (nodeOk_comp_one hD hB hK h6x hN4 hN5 (by omega)).mono (by omega) le_rfl (by omega)
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h7x (by omega)
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  obtain ⟨hA8, hNns⟩ := buildJoin_ok hD hB hK hDw hS (by omega) hN6 hN7
    (by omega) (by omega) (by omega) (by rw [hr8]; exact hIn8) hA7
  rw [hr8] at hA8 hNns
  obtain ⟨hA9, hNidx⟩ := buildJoin_ok hD hB hK (a := Dw) (b := Dw + S) hDw (by omega) (by omega)
    hN3 hNns (by omega) (by omega) (by omega) (by rw [hr9]; exact hIn) hA8
  rw [hr9] at hA9 hNidx
  exact ⟨hA9, hNidx.mono (by omega) le_rfl (by omega)⟩

private theorem buildComparisonBankRaw_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w k : ℕ} {L : ClockLeaves}
    {st : DagState}
    (hcap : max 1 L.allInputsCode.2.length *
      (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length) ≤ cap)
    (hOS : 9 ≤ outSteps)
    (hPS : 10 * (max 1 L.allInputsCode.2.length *
      (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length)) + 5 ≤ preSteps)
    (hIn : (st.buildComparisonBankRaw r w k L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildComparisonBankRaw r w k L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildComparisonBankRaw r w k L).2
        9 (max 1 L.allInputsCode.2.length * (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length))
        (10 * (max 1 L.allInputsCode.2.length *
          (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length)) + 5) := by
  dsimp only [DagState.buildComparisonBankRaw] at hIn ⊢
  set inp := OutputBuses.actionWidth r w +
    (OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
  set Ball := max 1 L.allInputsCode.2.length
  set Bsel := max 1 L.selCode.2.length
  set Bcmp := max 1 L.cmpCode.2.length
  set Bcb := Ball * (Bsel * Bcmp)
  have hBall : 1 ≤ Ball := le_max_left _ _
  have hBsel : 1 ≤ Bsel := le_max_left _ _
  have hBcmp : 1 ≤ Bcmp := le_max_left _ _
  have hSC : 1 ≤ Bsel * Bcmp := Nat.mul_pos hBsel hBcmp
  have hBselSC : Bsel ≤ Bsel * Bcmp := Nat.le_mul_of_pos_right _ hBcmp
  have hBcmpSC : Bcmp ≤ Bsel * Bcmp := Nat.le_mul_of_pos_left _ hBsel
  have hSCcb : Bsel * Bcmp ≤ Bcb := Nat.le_mul_of_pos_left _ hBall
  have hBallcb : Ball ≤ Bcb := Nat.le_mul_of_pos_right _ hSC
  have hPScb : 1 + Ball * (2 * Bsel + 7 + 1) + 4 ≤ 10 * Bcb + 5 := by
    rw [show 2 * Bsel + 7 + 1 = 2 * Bsel + 8 by omega]
    have h1 : 2 * Bsel + 8 ≤ 10 * (Bsel * Bcmp) := by omega
    have h2 : Ball * (2 * Bsel + 8) ≤ Ball * (10 * (Bsel * Bcmp)) := Nat.mul_le_mul_left Ball h1
    have h3 : Ball * (10 * (Bsel * Bcmp)) = 10 * Bcb := by ring
    omega
  rcases hr1 : st.push (.leaf inp L.allInputsCode) with ⟨s1, allN⟩
  rcases hr2 : s1.push (.leaf (13 * k) L.selCode) with ⟨s2, selN⟩
  rcases hr3 : s2.push (.leaf (10 * k) L.cmpCode) with ⟨s3, cmpN⟩
  rcases hr4 : s3.push (.comp (13 * k) cmpN selN) with ⟨s4, compN⟩
  rcases hr5 : s4.push (.replicate (13 * k) (r + 2) compN) with ⟨s5, repN⟩
  rcases hr6 : s5.push (.comp inp repN allN) with ⟨s6, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6]
  have hN1 : NodeOk D K outSteps cap allN 1 Ball 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h1x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap selN 1 Bsel 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h2x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap cmpN 1 Bcmp 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h3x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap compN 4 (Bsel * Bcmp) (2 * Bsel + 5) :=
    (nodeOk_comp_pos hD hB hK h4x hN3 hN2 hBsel (by omega) (by omega)).mono
      (by omega) le_rfl (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap repN 6 (Bsel * Bcmp) (2 * Bsel + 7) :=
    nodeOk_replicate hD hB hK h5x hN4
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap idx 9 Bcb (10 * Bcb + 5) :=
    (nodeOk_comp_pos hD hB hK h6x hN5 hN1 hBall (by omega) (by omega)).mono
      (by omega) le_rfl hPScb
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  exact ⟨hA6, hN6⟩

private theorem buildEmitRowRaw_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w k : ℕ} {L : ClockLeaves}
    {st : DagState}
    (hcap : 2 * max 1 L.emitCode.2.length ≤ cap)
    (hOS : 4 ≤ outSteps) (hPS : 9 ≤ preSteps)
    (hIn : (st.buildEmitRowRaw r w k L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildEmitRowRaw r w k L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildEmitRowRaw r w k L).2
        4 (2 * max 1 L.emitCode.2.length) 9 := by
  dsimp only [DagState.buildEmitRowRaw] at hIn ⊢
  set inp := OutputBuses.actionWidth r w +
    (OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
  set Bem := max 1 L.emitCode.2.length
  rcases hr1 : st.push (.wire inp (k + OutputBuses.packetWidth w) (DagWires.emitterPinsExpr r w k))
    with ⟨s1, pins⟩
  rw [hr1] at hIn; dsimp only at hIn ⊢
  rcases hr2 : s1.push (.leaf (k + OutputBuses.packetWidth w) L.emitCode) with ⟨s2, em⟩
  rcases hr3 : s2.push (.comp inp em pins) with ⟨s3, idx⟩
  simp only [hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hN1 : NodeOk D K outSteps cap pins 1 2 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h1x
      (DagWires.nondeg_emitterPinsExpr r w k)
      (by rw [DagWires.fanout_emitterPinsExpr]; omega)).mono
      le_rfl (by rw [DagWires.fanout_emitterPinsExpr]) le_rfl
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap em 1 Bem 1 :=
    (nodeOk_leaf (outSteps := outSteps) (cap := cap) hD hB hK h2x
      (le_trans (le_max_right 1 _) (by omega))).mono le_rfl (le_max_right 1 _) le_rfl
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 : NodeOk D K outSteps cap idx 4 (2 * Bem) 9 :=
    (nodeOk_comp_pos hD hB hK h3x hN2 hN1 (by decide) (by omega) (by omega)).mono
      (by omega) le_rfl le_rfl
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  exact ⟨hA3, hN3⟩

private theorem buildEventCircuitryRaw_ok {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps cap preSteps r w k t : ℕ} {L : ClockLeaves}
    {st : DagState} (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 1 ≤ t)
    (hcap : max (6 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))) + 11)
      (eventCircuitryOutPreBound L r w k) ≤ cap)
    (hOS : 50 * batchLookupCircuit.depth t (pcBits L.progLen) *
      batchLookupCircuit.depth t (pcBits L.progLen) +
      100 * batchLookupCircuit.depth t (pcBits L.progLen) + 109 ≤ outSteps)
    (hPS : eventCircuitryOutPreBound L r w k *
      (85 * batchLookupCircuit.depth t (pcBits L.progLen) *
        batchLookupCircuit.depth t (pcBits L.progLen) +
        170 * batchLookupCircuit.depth t (pcBits L.progLen) + 150) + 160 ≤ preSteps)
    (hIn : (st.buildEventCircuitryRaw r w k t L).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildEventCircuitryRaw r w k t L).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildEventCircuitryRaw r w k t L).2
        (50 * batchLookupCircuit.depth t (pcBits L.progLen) *
          batchLookupCircuit.depth t (pcBits L.progLen) +
          100 * batchLookupCircuit.depth t (pcBits L.progLen) + 109)
        (eventCircuitryOutPreBound L r w k)
        (eventCircuitryOutPreBound L r w k *
          (85 * batchLookupCircuit.depth t (pcBits L.progLen) *
            batchLookupCircuit.depth t (pcBits L.progLen) +
            170 * batchLookupCircuit.depth t (pcBits L.progLen) + 150) + 160) := by
  dsimp only [DagState.buildEventCircuitryRaw] at hIn ⊢
  set Dw := OutputBuses.rowWidth r k
  set inp := PublicClock.clockWidth Dw (w + 1) t
  set auxW := Dw + (Dw + (w + 1))
  set rowIn := OutputBuses.actionWidth r w + auxW
  set kp := pcBits L.progLen; set d := batchLookupCircuit.depth t kp
  set Q := 85 * d * d + 170 * d
  change 50 * d * d + 100 * d + 109 ≤ outSteps at hOS
  change eventCircuitryOutPreBound L r w k * (Q + 150) + 160 ≤ preSteps at hPS
  have hBactPos0 : 1 ≤ actionClockOutPreBound L r w := actionClockOutPreBound_pos L r w
  have hBecDef : eventCircuitryOutPreBound L r w k =
      ((actionClockOutPreBound L r w +
        (2 + 2 * (2 * (Dw + (w + 1)) + 2)) * (2 * (Dw + (Dw + (w + 1))) + 2)) *
        (2 * (OutputBuses.actionWidth r w + auxW) + 2)) *
      (max 1 L.allInputsCode.2.length *
        (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length) +
        2 * max 1 L.emitCode.2.length) := rfl
  generalize hBactG : actionClockOutPreBound L r w = Bact at hBactPos0 hBecDef
  generalize hBecG : eventCircuitryOutPreBound L r w k = Bec at hcap hPS hBecDef ⊢
  set Bns := 2 * (2 * (Dw + (w + 1)) + 2)
  set Baux := (2 + Bns) * (2 * (Dw + (Dw + (w + 1))) + 2)
  set Bjoin := (Bact + Baux) * (2 * (OutputBuses.actionWidth r w + auxW) + 2)
  set Bcb := max 1 L.allInputsCode.2.length *
    (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length)
  set Bem := 2 * max 1 L.emitCode.2.length
  have hFauxPos : 1 ≤ 2 * (Dw + (Dw + (w + 1))) + 2 := by omega
  have hFjoinPos : 1 ≤ 2 * (OutputBuses.actionWidth r w + auxW) + 2 := by omega
  have hBjoinPos : 1 ≤ Bjoin := Nat.mul_pos (by omega) hFjoinPos
  have hBemPos : 1 ≤ Bem := by omega
  have hBnsAux : Bns ≤ Baux :=
    le_trans (Nat.le_add_left Bns 2) (Nat.le_mul_of_pos_right _ hFauxPos)
  have hSumJoin : Bact + Baux ≤ Bjoin := Nat.le_mul_of_pos_right (Bact + Baux) hFjoinPos
  have hJoinBec : Bjoin ≤ Bec := by
    rw [hBecDef]; exact Nat.le_mul_of_pos_right Bjoin (by omega)
  have hBothBec : Bcb + Bem ≤ Bec := by
    rw [hBecDef]; exact Nat.le_mul_of_pos_left (Bcb + Bem) hBjoinPos
  have hJoinPS : (Bact * (Q + 113) + 96) + (2 * Bns + 52) + 2 * (Bact + Baux) + 8 ≤
      Bjoin * (Q + 117) + 156 := by
    have h1 : Bact * (Q + 113) ≤ Bjoin * (Q + 113) :=
      Nat.mul_le_mul_right (Q + 113) (le_trans (Nat.le_add_right Bact Baux) hSumJoin)
    have h2 : 2 * Bns + 2 * (Bact + Baux) ≤ Bjoin * 4 := by
      have : Bns ≤ Bact + Baux := le_trans hBnsAux (Nat.le_add_left Baux Bact)
      omega
    have h3 : Bjoin * (Q + 117) = Bjoin * (Q + 113) + Bjoin * 4 := by ring
    omega
  have hCbPS : 10 * Bcb + 22 ≤ Bec * (Q + 150) + 160 := by
    have h1 : 10 * Bcb ≤ Bec * 150 := by
      have : Bcb ≤ Bec := le_trans (Nat.le_add_right Bcb Bem) hBothBec
      omega
    have h2 : Bec * 150 ≤ Bec * (Q + 150) := Nat.mul_le_mul_left Bec (Nat.le_add_left 150 Q)
    omega
  have hIdxPS : (Bjoin * (Q + 117) + 156) + Bjoin * (10 * Bcb + 22 + 1) + 4 ≤
      Bec * (Q + 150) + 160 := by
    have h1 : Bjoin * (10 * Bcb + 22 + 1) = 10 * (Bjoin * Bcb) + Bjoin * 23 := by ring
    have h2 : 10 * (Bjoin * Bcb) ≤ 10 * Bec :=
      Nat.mul_le_mul_left 10
        (by rw [hBecDef]; exact Nat.mul_le_mul_left Bjoin (Nat.le_add_right _ _))
    have h4 : Bjoin * (Q + 140) ≤ Bec * (Q + 140) := Nat.mul_le_mul_right _ hJoinBec
    calc (Bjoin * (Q + 117) + 156) + Bjoin * (10 * Bcb + 22 + 1) + 4
        = (Bjoin * (Q + 140) + 10 * (Bjoin * Bcb)) + 160 := by rw [h1]; ring
      _ ≤ (Bec * (Q + 140) + 10 * Bec) + 160 := Nat.add_le_add_right (Nat.add_le_add h4 h2) 160
      _ = Bec * (Q + 150) + 160 := by ring
  rcases hr1 : st.buildActionClockRaw r w k t L with ⟨s1, act⟩
  rcases hr2 : s1.buildRowAux Dw (w + 1) t with ⟨s2, aux⟩
  rcases hr3 : s2.buildJoin inp t (OutputBuses.actionWidth r w) auxW act aux with ⟨s3, joined⟩
  rcases hr4 : s3.buildComparisonBankRaw r w k L with ⟨s4, cbank⟩
  rcases hr5 : s4.push (.replicate rowIn t cbank) with ⟨s5, bankRep⟩
  rcases hr6 : s5.buildEmitRowRaw r w k L with ⟨s6, em⟩
  rcases hr7 : s6.push (.replicate rowIn t em) with ⟨s7, emRep⟩
  rcases hr8 : s7.push (.append (t * rowIn) bankRep emRep) with ⟨s8, both⟩
  rcases hr9 : s8.push (.comp inp both joined) with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  obtain ⟨hIn6, h7x, h8x, h9x⟩ := dag_pushes hIn [hr7, hr8, hr9]
  have hIn5 : s5.InDag D := (buildEmitRowRaw_extends ..).inDag (by rw [hr6]; exact hIn6)
  obtain ⟨hIn4, h5x⟩ := hIn5.of_push hr5
  have hIn3 : s3.InDag D := (buildComparisonBankRaw_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildJoin_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildRowAux_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hActPSle : Bact * (Q + 113) + 96 ≤ preSteps := by
    have h1 : Bact * (Q + 113) ≤ Bec * (Q + 150) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hAuxPSle : 2 * Bns + 52 ≤ preSteps := by
    have hQ150 : 2 ≤ Q + 150 := by omega
    have : 2 * Bec ≤ Bec * (Q + 150) := by
      have := Nat.mul_le_mul_left Bec hQ150; omega
    omega
  have hJoinPSle : Bjoin * (Q + 117) + 156 ≤ preSteps :=
    le_trans (Nat.add_le_add (Nat.mul_le_mul hJoinBec (by omega)) (by decide : 156 ≤ 160)) hPS
  obtain ⟨hA1, hNact⟩ := buildActionClockRaw_ok hD hB hK (r := r) (w := w) (k := k) (t := t)
    (L := L) hr hw hk ht (by rw [hBactG]; omega)
    (by change 50 * d * d + 100 * d + 89 ≤ outSteps; omega)
    (by rw [hBactG]; change Bact * (Q + 113) + 96 ≤ preSteps; exact hActPSle)
    (by rw [hr1]; exact hIn1) hAll
  rw [hr1] at hA1 hNact; rw [hBactG] at hNact
  have hDwPos : 0 < Dw := Nat.mul_pos (by omega) hk
  have hBecCap : Bec ≤ cap := le_trans (le_max_right _ _) hcap
  have hBjoinCap : Bjoin ≤ cap := le_trans hJoinBec hBecCap
  have hBauxCap : Baux ≤ cap := le_trans (le_trans (Nat.le_add_left Baux Bact) hSumJoin) hBjoinCap
  have hBcbCap : Bcb ≤ cap := le_trans (le_trans (Nat.le_add_right Bcb Bem) hBothBec) hBecCap
  have hBemCap : Bem ≤ cap := le_trans (le_trans (Nat.le_add_left Bem Bcb) hBothBec) hBecCap
  have hCbPSle : 10 * Bcb + 22 ≤ preSteps := le_trans hCbPS hPS
  obtain ⟨hA2, hNaux⟩ := buildRowAux_ok hD hB hK (Dw := Dw) (S := w + 1) (t := t)
    hDwPos (by omega) hBauxCap (by omega) hAuxPSle (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hNaux
  have hActPos : 0 < OutputBuses.actionWidth r w := by simp [OutputBuses.actionWidth]
  obtain ⟨hA3, hNjoin0⟩ := buildJoin_ok hD hB hK (a := OutputBuses.actionWidth r w) (b := auxW)
    hActPos (by omega) (by omega) hNact hNaux
    hBjoinCap (by change max (50 * d * d + 100 * d + 89) 14 + 5 ≤ outSteps; omega)
    (le_trans hJoinPS hJoinPSle) (by rw [hr3]; exact hIn3) hA2
  rw [hr3] at hA3 hNjoin0
  have hNjoin : NodeOk D K outSteps cap joined (50 * d * d + 100 * d + 94) Bjoin
      (Bjoin * (Q + 117) + 156) :=
    hNjoin0.mono (by change max (50 * d * d + 100 * d + 89) 14 + 5 ≤ _; omega) le_rfl hJoinPS
  obtain ⟨hA4, hNcb⟩ := buildComparisonBankRaw_ok hD hB hK (r := r) (w := w) (k := k) (L := L)
    hBcbCap (by omega) (le_trans (by omega : 10 * Bcb + 5 ≤ 10 * Bcb + 22) hCbPSle)
    (by rw [hr4]; exact hIn4) hA3
  rw [hr4] at hA4 hNcb
  have hN5 : NodeOk D K outSteps cap bankRep 11 Bcb (10 * Bcb + 7) :=
    nodeOk_replicate hD hB hK h5x hNcb
  have hA5 := hA4.push hr5 hN5 (by omega)
    (le_trans (by omega : 10 * Bcb + 7 ≤ 10 * Bcb + 22) hCbPSle)
  obtain ⟨hA6, hNem⟩ := buildEmitRowRaw_ok hD hB hK (r := r) (w := w) (k := k) (L := L)
    hBemCap (by omega) (by omega) (by rw [hr6]; exact hIn6) hA5
  rw [hr6] at hA6 hNem
  have hN7 : NodeOk D K outSteps cap emRep 6 Bem 11 := nodeOk_replicate hD hB hK h7x hNem
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hN8 : NodeOk D K outSteps cap both 13 (Bcb + Bem) (10 * Bcb + 22) :=
    (nodeOk_append hD hB hK h8x hN5 hN7 (le_trans hBothBec hBecCap)).mono
      (by omega) le_rfl (by omega)
  have hA8 := hA7.push hr8 hN8 (by omega) hCbPSle
  have hN9 : NodeOk D K outSteps cap idx (50 * d * d + 100 * d + 109) Bec
      (Bec * (Q + 150) + 160) :=
    (nodeOk_comp_pos hD hB hK h9x hN8 hNjoin hBjoinPos (by omega)
      (hBecDef.ge.trans hBecCap)).mono (by omega) hBecDef.ge hIdxPS
  have hA9 := hA8.push hr9 hN9 hOS hPS
  exact ⟨hA9, hN9⟩

private theorem buildCheckMemorySlice_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps n checks t w adviceLen base out osOut Bout psOut : ℕ}
    {addrsSlice valsSlice : List ℕ} {st : DagState}
    (hd : 1 ≤ Nat.clog 2 (adviceLen + t)) (hBoutPos : 1 ≤ Bout)
    (hOut : NodeOk D K outSteps cap out osOut Bout psOut)
    (hcap : max (20 * (((w + 1) + Nat.clog 2 (adviceLen + t)) +
      (((w + 1) + (w + w)) + 1)) + 10) (Bout * 2) ≤ cap)
    (hOS : osOut + 25 * Nat.clog 2 (adviceLen + t) * Nat.clog 2 (adviceLen + t) +
      54 * Nat.clog 2 (adviceLen + t) + 30 ≤ outSteps)
    (hPS : max (35 * Nat.clog 2 (adviceLen + t) * Nat.clog 2 (adviceLen + t) +
      70 * Nat.clog 2 (adviceLen + t) + 13) (psOut + Bout * 10 + 4) ≤ preSteps)
    (hIn : (st.buildCheckMemorySlice n checks t w adviceLen base
      addrsSlice valsSlice out).1.1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    let res := st.buildCheckMemorySlice n checks t w adviceLen base addrsSlice valsSlice out
    AllNodesOk D K res.1.1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap res.1.2
        (osOut + 25 * Nat.clog 2 (adviceLen + t) * Nat.clog 2 (adviceLen + t) +
          54 * Nat.clog 2 (adviceLen + t) + 30)
        (Bout * 2) (psOut + Bout * 10 + 4) := by
  dsimp only [DagState.buildCheckMemorySlice] at hIn ⊢
  set outW := checks + t * EventOutput.outputWidth w
  set d := Nat.clog 2 (adviceLen + t)
  change max (20 * (((w + 1) + d) + (((w + 1) + (w + w)) + 1)) + 10) (Bout * 2) ≤ cap at hcap
  change osOut + 25 * d * d + 54 * d + 30 ≤ outSteps at hOS
  change max (35 * d * d + 70 * d + 13) (psOut + Bout * 10 + 4) ≤ preSteps at hPS
  rcases hr1 : st.push (.wire outW outW idE) with ⟨s1, idOut⟩
  rw [hr1] at hIn; dsimp only at hIn ⊢
  rcases hr2 : s1.push (.wire outW (t * EventOutput.probeWidth w) (DagWires.probePinsExpr checks w))
    with ⟨s2, pins⟩
  rw [hr2] at hIn; dsimp only at hIn ⊢
  rcases hr3 : s2.buildAdviceTraceCheckSlice (w + 1) w t adviceLen base addrsSlice valsSlice
    with ⟨⟨s3, atc⟩, subIdx⟩
  rw [hr3] at hIn; dsimp only at hIn ⊢
  rcases hr4 : s3.push (.comp outW atc pins) with ⟨s4, chk⟩
  rcases hr5 : s4.push (.append outW idOut chk) with ⟨s5, app⟩
  rcases hr6 : s5.push (.comp n app out) with ⟨s6, idx⟩
  simp only [hr4, hr5, hr6] at hIn ⊢
  obtain ⟨hIn3, h4x, h5x, h6x⟩ := dag_pushes hIn [hr4, hr5, hr6]
  have hIn2 : s2.InDag D := (buildAdviceTraceCheckSlice_extends ..).inDag (by rw [hr3]; exact hIn3)
  obtain ⟨-, h1x, h2x⟩ := dag_pushes hIn2 [hr1, hr2]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hPWle : EventOutput.probeWidth w ≤ cap := by
    simp only [EventOutput.probeWidth]; omega
  have hN2 : NodeOk D K outSteps cap pins 1 (EventOutput.probeWidth w) 1 :=
    (nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h2x
      (DagWires.nondeg_probePinsExpr checks w)
      (by rw [DagWires.fanout_probePinsExpr]; exact hPWle)).mono
      le_rfl (by rw [DagWires.fanout_probePinsExpr]) le_rfl
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  obtain ⟨hA3, hAGatc, hNatc⟩ := buildAdviceTraceCheckSlice_ok hD hB hK
    (a := w + 1) (w := w) (n := t) (adviceLen := adviceLen) (base := base) hd
    (by change 20 * (((w + 1) + d) + (((w + 1) + (w + w)) + 1)) + 10 ≤ cap; omega)
    (by change 25 * d * d + 54 * d + 23 ≤ outSteps; omega)
    (by change 35 * d * d + 70 * d + 13 ≤ preSteps; omega) (by rw [hr3]; exact hIn3) hA2
  rw [hr3] at hA3 hAGatc hNatc
  have hN4 : NodeOk D K outSteps cap chk (25 * d * d + 54 * d + 26) 1 4 :=
    (nodeOk_comp_allGates hD hB hK h4x hAGatc hNatc hN2).mono
      (by change (25 * d * d + 54 * d + 23) + 1 + 2 ≤ _; omega) le_rfl le_rfl
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap app (25 * d * d + 54 * d + 28) 2 9 :=
    (nodeOk_append hD hB hK h5x hN1 hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 : NodeOk D K outSteps cap idx (osOut + 25 * d * d + 54 * d + 30) (Bout * 2)
      (psOut + Bout * 10 + 4) :=
    (nodeOk_comp_pos hD hB hK h6x hN5 hOut hBoutPos (by omega) (by omega)).mono
      (by omega) le_rfl le_rfl
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  exact ⟨hA6, hN6⟩

private theorem buildClockOutputs_ok {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D)
    {outSteps cap preSteps x y n orig writ osO Bo psO osW Bw psW : ℕ} {st : DagState}
    (hO : NodeOk D K outSteps cap orig osO Bo psO)
    (hW : NodeOk D K outSteps cap writ osW Bw psW)
    (hcap : Bo + Bw + 1 ≤ cap)
    (hOS : max osO osW + 10 ≤ outSteps) (hPS : psO + psW + 27 ≤ preSteps)
    (hIn : (st.buildClockOutputs x y n orig writ).1.InDag D)
    (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
    AllNodesOk D K (st.buildClockOutputs x y n orig writ).1.nodes.length outSteps cap preSteps ∧
      NodeOk D K outSteps cap (st.buildClockOutputs x y n orig writ).2
        (max osO osW + 10) (Bo + Bw + 1) (psO + psW + 27) := by
  dsimp only [DagState.buildClockOutputs] at hIn ⊢
  rcases hr1 : st.push (.wire (x + y) x idE) with ⟨s1, ca1⟩
  rcases hr2 : s1.push (.comp (x + y) orig ca1) with ⟨s2, left⟩
  rcases hr3 : s2.push (.wire (x + y) y (shiftE x)) with ⟨s3, na1⟩
  rcases hr4 : s3.push (.comp (x + y) writ na1) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append (x + y) left right) with ⟨s5, app1⟩
  rcases hr6 : s5.push (.wire ((x + y) + n) (x + y) idE) with ⟨s6, ca2⟩
  rcases hr7 : s6.push (.comp ((x + y) + n) app1 ca2) with ⟨s7, mid⟩
  rcases hr8 : s7.push (.wire ((x + y) + n) n (shiftE (x + y))) with ⟨s8, na2⟩
  rcases hr9 : s8.push (.append ((x + y) + n) mid na2) with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  have hN1 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h1x (by omega)
  have hA1 := hAll.push hr1 hN1 (by omega) (by omega)
  have hN2 : NodeOk D K outSteps cap left (osO + 3) Bo (psO + 6) :=
    (nodeOk_comp_one hD hB hK h2x hO hN1 (by omega)).mono le_rfl le_rfl (by omega)
  have hA2 := hA1.push hr2 hN2 (by omega) (by omega)
  have hN3 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h3x (by omega)
  have hA3 := hA2.push hr3 hN3 (by omega) (by omega)
  have hN4 : NodeOk D K outSteps cap right (osW + 3) Bw (psW + 6) :=
    (nodeOk_comp_one hD hB hK h4x hW hN3 (by omega)).mono le_rfl le_rfl (by omega)
  have hA4 := hA3.push hr4 hN4 (by omega) (by omega)
  have hN5 : NodeOk D K outSteps cap app1 (max osO osW + 5) (Bo + Bw) (psO + psW + 16) :=
    (nodeOk_append hD hB hK h5x hN2 hN4 (by omega)).mono (by omega) le_rfl (by omega)
  have hA5 := hA4.push hr5 hN5 (by omega) (by omega)
  have hN6 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h6x (by omega)
  have hA6 := hA5.push hr6 hN6 (by omega) (by omega)
  have hN7 : NodeOk D K outSteps cap mid (max osO osW + 8) (Bo + Bw) (psO + psW + 22) :=
    (nodeOk_comp_one hD hB hK h7x hN5 hN6 (by omega)).mono le_rfl le_rfl (by omega)
  have hA7 := hA6.push hr7 hN7 (by omega) (by omega)
  have hN8 := nodeOk_shiftE (outSteps := outSteps) (cap := cap) hD hB hK h8x (by omega)
  have hA8 := hA7.push hr8 hN8 (by omega) (by omega)
  have hN9 : NodeOk D K outSteps cap idx (max osO osW + 10) (Bo + Bw + 1) (psO + psW + 27) :=
    (nodeOk_append hD hB hK h9x hN7 hN8 (by omega)).mono (by omega) le_rfl (by omega)
  have hA9 := hA8.push hr9 hN9 (by omega) (by omega)
  exact ⟨hA9, hN9⟩

/-- Maximum bitonic-network depth across all four sorting/checker subcircuits of
`buildAugmentedGraphRaw`. -/
def augMaxDepth (origL writL : ClockLeaves) (w n t adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let u := PublicCount.writerTicks W n t
  let nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  max (max (batchLookupCircuit.depth t (pcBits origL.progLen))
           (batchLookupCircuit.depth u (pcBits writL.progLen)))
      (max (Nat.clog 2 (adviceLen + t))
           (Nat.clog 2 ((t * 3 + u) + nReads)))

/-- Polynomial unary step bound for `outDescBounded` and `gateDescBounded` on every node of
`buildAugmentedGraphRaw`. -/
def augOutSteps (origL writL : ClockLeaves) (w n t adviceLen : ℕ) : ℕ :=
  let d := augMaxDepth origL writL w n t adviceLen
  100 * d * d + 208 * d + 185

/-- Polynomial unary wire-list capacity bound for `outPreimagesBounded` on every node of
`buildAugmentedGraphRaw`. -/
def augPreCap (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let d := augMaxDepth origL writL w n t adviceLen
  let kMax := max (pcBits origL.progLen) (pcBits writL.progLen)
  augOutPreBound origL writL r w n t pc + 80 * (w + 1) + 20 * d + 6 * kMax + 80

/-- Polynomial unary step bound for `outPreimagesBounded` on every node of
`buildAugmentedGraphRaw`. -/
def augPreSteps (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let d := augMaxDepth origL writL w n t adviceLen
  augOutPreBound origL writL r w n t pc * (85 * d * d + 170 * d + 172) + 355

/-- Every node of `DagState.buildAugmentedGraphRaw` satisfies `dagOutSteps ≤ augOutSteps` and
`PreExecBound` under `(augOutSteps, augPreCap, augPreSteps)`. -/
theorem buildAugmentedGraphRaw_all_bounds {origL writL : ClockLeaves}
    {r w n t pc adviceLen base : ℕ} {addrsSlice valsSlice : List ℕ}
    (hr : 1 ≤ r) (ht : 2 ≤ t)
    {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    (hEq : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrsSlice valsSlice).1) :
    AllNodesOk D K D.nodes.length
      (augOutSteps origL writL w n t adviceLen)
      (augPreCap origL writL r w n t pc adviceLen)
      (augPreSteps origL writL r w n t pc adviceLen) := by
  subst hEq
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := PublicCount.writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  set y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  set o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  set c := u * ((40 + 2) * 1)
  set v := c + u * EventOutput.outputWidth W
  set nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  set outW := (o + v) + nReads
  set dOrig := batchLookupCircuit.depth t (pcBits origL.progLen)
  set dWrit := batchLookupCircuit.depth u (pcBits writL.progLen)
  set dAdv := Nat.clog 2 (adviceLen + t)
  set dWchk := Nat.clog 2 ((t * 3 + u) + nReads)
  set dMax := augMaxDepth origL writL w n t adviceLen
  set BorigClk := eventCircuitryOutPreBound origL r W kOrig
  set Bw := eventCircuitryOutPreBound writL 40 W kWriter
  set Ball := augOutPreBound origL writL r w n t pc
  set outSteps := augOutSteps origL writL w n t adviceLen
  set cap := augPreCap origL writL r w n t pc adviceLen
  set preSteps := augPreSteps origL writL r w n t pc adviceLen
  have hOSdef : outSteps = 100 * dMax * dMax + 208 * dMax + 185 := rfl
  have hCapDef : cap = Ball + 80 * W + 20 * dMax +
      6 * max (pcBits origL.progLen) (pcBits writL.progLen) + 80 := rfl
  have hPSdef : preSteps = Ball * (85 * dMax * dMax + 170 * dMax + 172) + 355 := rfl
  have hBallDef : Ball = (BorigClk * 2 + Bw + 1) * 2 := rfl
  have hBorigPos : 1 ≤ BorigClk := eventCircuitryOutPreBound_pos origL r W kOrig
  have hDepth : max (max dOrig dWrit) (max dAdv dWchk) ≤ dMax := le_rfl
  simp only [max_le_iff] at hDepth
  obtain ⟨⟨hdOrig, hdWrit⟩, hdAdvLe, hdWchkLe⟩ := hDepth
  set Bo := BorigClk * 2
  set Bclk := Bo + Bw + 1
  have hBclkPos : 1 ≤ Bclk := Nat.succ_pos _
  have hBclkBall : Bclk ≤ Ball := Nat.le_mul_of_pos_right _ (by decide : 0 < 2)
  set Q := 85 * dMax * dMax + 170 * dMax
  -- Each machine pays a fixed multiple of its own squared depth.
  have scaledSquare (r : ℕ) {d : ℕ} (hd : d ≤ dMax) : r * d * d ≤ r * dMax * dMax :=
    Nat.mul_le_mul (Nat.mul_le_mul_left r hd) hd
  have hSumOS75 : 50 * dMax * dMax + 25 * dMax * dMax = 75 * dMax * dMax := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have hSumOS : 75 * dMax * dMax + 25 * dMax * dMax = 100 * dMax * dMax := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have hFullCap : Ball ≤ cap := by omega
  have hClockCap := hBclkBall.trans hFullCap
  have hsmall : 2 ≤ cap := (Nat.le_mul_of_pos_left _ hBclkPos).trans hFullCap
  have hOutOne : 1 ≤ outSteps := by omega
  have hPreEleven : 11 ≤ preSteps := by omega
  have hPreOne := Nat.le_trans (by decide : 1 ≤ 11) hPreEleven
  -- Every stage fits when its fanout, depth overhead and additive cost are bounded.
  have budget {A δ c : ℕ} (hA : A ≤ Ball) (hδ : δ ≤ 172) (hc : c ≤ 355) :
      A * (Q + δ) + c ≤ preSteps :=
    Nat.add_le_add (Nat.mul_le_mul hA (Nat.add_le_add_left hδ Q)) hc
  have check {d : ℕ} (hd : d ≤ dMax) :
      20 * (((W + 1) + d) + (((W + 1) + (W + W)) + 1)) + 10 ≤ cap ∧
      25 * d * d + 54 * d ≤ 25 * dMax * dMax + 54 * dMax ∧
      35 * d * d + 70 * d + 13 ≤ preSteps := by
    have hq : 35 * d * d + 70 * d ≤ Q :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (by decide) hd) hd)
        (Nat.mul_le_mul (by decide) hd)
    have room : Q + 172 ≤ preSteps :=
      (Nat.le_mul_of_pos_left _ (hBclkPos.trans hBclkBall)).trans (Nat.le_add_right _ 355)
    exact ⟨by omega, Nat.add_le_add (scaledSquare _ hd) (Nat.mul_le_mul_left _ hd),
      (Nat.add_le_add hq (by decide : 13 ≤ 172)).trans room⟩
  obtain ⟨hAdvCap, hAdvOut, hAdvPre⟩ := check hdAdvLe
  obtain ⟨hWchkCap, hWchkOut, hWchkPre⟩ := check hdWchkLe
  dsimp only [DagState.buildAugmentedGraphRaw] at hD hB hK ⊢
  rcases hr1 : DagState.empty.buildEventCircuitryRaw r W kOrig t origL with ⟨s1, origClock⟩
  rcases hr2 : s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrsSlice
      valsSlice origClock with ⟨⟨s2, orig⟩, subIdx⟩
  rcases hr3 : s2.buildEventCircuitryRaw 40 W kWriter u writL with ⟨s3, writ⟩
  rcases hr4 : s3.buildClockOutputs x y nReads orig writ with ⟨s4, clkOut⟩
  rcases hr5 : s4.push (.wire outW outW idE) with ⟨s5, idOut⟩
  rcases hr6 : s5.push (.wire outW (t * 3 + (u * EventOutput.probeWidth W + nReads))
      (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))) with
    ⟨s6, wIn⟩
  rcases hr7 : s6.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
      (DagWires.writerSourceExpr r W t) (PublicCount.writerBase r W t) with ⟨s7, wChk⟩
  rcases hr8 : s7.push (.comp outW wChk wIn) with ⟨s8, chk⟩
  rcases hr9 : s8.push (.append outW idOut chk) with ⟨s9, app⟩
  rcases hr10 : s9.push (.comp ((x + y) + nReads) app clkOut) with ⟨s10, root⟩
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10] at hD hB hK
  dsimp only at hD hB hK ⊢
  set D := s10.toDag root
  have hIn10 : s10.InDag D := ⟨le_rfl, fun _ _ => rfl⟩
  obtain ⟨hIn7, h8x, h9x, h10x⟩ := dag_pushes hIn10 [hr8, hr9, hr10]
  have hIn6 : s6.InDag D := (buildAugmentedWriterCheck_extends ..).inDag (by rw [hr7]; exact hIn7)
  obtain ⟨hIn4, h5x, h6x⟩ := dag_pushes hIn6 [hr5, hr6]
  have hIn3 : s3.InDag D := (buildClockOutputs_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildEventCircuitryRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildCheckMemorySlice_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hkOrig : 0 < kOrig := by simp [kOrig, RowAdjacency.busWidth]
  have hkWriter : 0 < kWriter := by simp [kWriter, RowAdjacency.busWidth]
  have huPos : 1 ≤ u := by simp [u, PublicCount.writerTicks]
  have hA0 : AllNodesOk D K DagState.empty.nodes.length outSteps cap preSteps :=
    allNodesOk_zero D K outSteps cap preSteps
  -- Both clocks fit the same event budget at the maximum lookup depth.
  have event {r' k ticks clock : ℕ} {L : ClockLeaves} {st st' : DagState}
      (hr' : 1 ≤ r') (hk : 1 ≤ k) (hticks : 1 ≤ ticks)
      (hd : batchLookupCircuit.depth ticks (pcBits L.progLen) ≤ dMax)
      (hp : pcBits L.progLen ≤ max (pcBits origL.progLen) (pcBits writL.progLen))
      (hsize : eventCircuitryOutPreBound L r' W k ≤ Ball)
      (run : st.buildEventCircuitryRaw r' W k ticks L = (st', clock)) (hIn : st'.InDag D)
      (hAll : AllNodesOk D K st.nodes.length outSteps cap preSteps) :
      AllNodesOk D K st'.nodes.length outSteps cap preSteps ∧
        NodeOk D K outSteps cap clock (50 * dMax * dMax + 100 * dMax + 109)
          (eventCircuitryOutPreBound L r' W k)
          (eventCircuitryOutPreBound L r' W k * (Q + 150) + 160) := by
    set d := batchLookupCircuit.depth ticks (pcBits L.progLen)
    set A := eventCircuitryOutPreBound L r' W k
    have ho : 50 * d * d + 100 * d + 109 ≤ 50 * dMax * dMax + 100 * dMax + 109 :=
      Nat.add_le_add_right (Nat.add_le_add (scaledSquare _ hd) (Nat.mul_le_mul_left _ hd)) _
    have hq : 85 * d * d + 170 * d ≤ Q :=
      Nat.add_le_add (scaledSquare _ hd) (Nat.mul_le_mul_left _ hd)
    have hpre : A * (85 * d * d + 170 * d + 150) + 160 ≤ A * (Q + 150) + 160 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hq _)) _
    have hroom : A * (Q + 150) + 160 ≤ preSteps := budget hsize (by decide) (by decide)
    obtain ⟨all, node⟩ := buildEventCircuitryRaw_ok hD hB hK (w := W) hr' (Nat.succ_pos w) hk hticks
      (L := L) (by omega) (ho.trans (by omega)) (hpre.trans hroom)
      (by rw [run]; exact hIn) hAll
    rw [run] at all node
    exact ⟨all, node.mono ho le_rfl hpre⟩
  obtain ⟨hA1, hN1⟩ := event hr hkOrig (Nat.le_of_succ_le ht) hdOrig (le_max_left _ _)
    (by change BorigClk ≤ Ball; omega) hr1 hIn1 hA0
  have hdAdv : 1 ≤ dAdv :=
    le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hMemCost : BorigClk * (Q + 150) + 160 + BorigClk * 10 + 4 =
      BorigClk * (Q + 160) + 164 := by
    rw [Nat.add_right_comm _ 160, Nat.add_assoc _ 160, ← Nat.mul_add]
  have hMemOut :
      50 * dMax * dMax + 100 * dMax + 109 + 25 * dAdv * dAdv + 54 * dAdv + 30 ≤
        75 * dMax * dMax + 154 * dMax + 139 := by omega
  obtain ⟨hA2, hN2_0⟩ := buildCheckMemorySlice_ok hD hB hK
    (n := x) (checks := t * ((r + 2) * 1)) (t := t) (w := W) (adviceLen := adviceLen)
    (base := base) hdAdv hBorigPos hN1
    (max_le hAdvCap (by change BorigClk * 2 ≤ cap; omega))
    (hMemOut.trans (by omega))
    (max_le hAdvPre (hMemCost.le.trans (budget (by omega) (by decide) (by decide))))
    (by rw [hr2]; exact hIn2) hA1
  rw [hr2] at hA2 hN2_0
  have hN2 : NodeOk D K outSteps cap orig (75 * dMax * dMax + 154 * dMax + 139) Bo
      (BorigClk * (Q + 160) + 164) :=
    hN2_0.mono hMemOut le_rfl hMemCost.le
  obtain ⟨hA3, hN3_0⟩ := event (by decide) hkWriter huPos hdWrit (le_max_right _ _)
    (by change Bw ≤ Ball; omega) hr3 hIn3 hA2
  have hN3 : NodeOk D K outSteps cap writ (50 * dMax * dMax + 100 * dMax + 109) Bw
      (Bw * (Q + 160) + 160) :=
    hN3_0.mono le_rfl le_rfl (Nat.add_le_add_right
      (Nat.mul_le_mul_left Bw (Nat.add_le_add_left (by decide : 150 ≤ 160) Q)) _)
  have hClockCost : BorigClk * (Q + 160) + 164 + (Bw * (Q + 160) + 160) + 27 =
      (BorigClk + Bw) * (Q + 160) + 351 := by
    rw [Nat.add_mul, Nat.add_add_add_comm, Nat.add_assoc _ (164 + 160)]
  have hClocks : BorigClk + Bw ≤ Bclk := by omega
  have hPS4 := hClockCost.le.trans
    (budget (hClocks.trans hBclkBall) (by decide) (by decide))
  obtain ⟨hA4, hN4_0⟩ := buildClockOutputs_ok hD hB hK hN2 hN3
    hClockCap (by omega) hPS4 (by rw [hr4]; exact hIn4) hA3
  rw [hr4] at hA4 hN4_0
  have hN4 : NodeOk D K outSteps cap clkOut (75 * dMax * dMax + 154 * dMax + 149) Bclk
      ((BorigClk + Bw) * (Q + 160) + 351) :=
    hN4_0.mono (by omega) le_rfl hClockCost.le
  have hN5 := nodeOk_idE (outSteps := outSteps) (cap := cap) hD hB hK h5x (Nat.le_of_succ_le hsmall)
  have hA5 := hA4.push hr5 hN5 hOutOne hPreOne
  have hWInFan : (DagWires.writerInputsExpr (t * 3) o c u w
      (DagWires.writerSourceExpr r W t)).fanout ≤ cap := by
    rw [show W = w + 1 from rfl, DagWires.fanout_writerInputsExpr]
    simp only [EventOutput.probeWidth]; omega
  have hN6 := nodeOk_wire (outSteps := outSteps) (cap := cap) hD hB hK h6x
    (DagWires.nondeg_writerInputsExpr _ _ _ _ _ (DagWires.nondeg_writerSourceExpr _ _ _)) hWInFan
  have hA6 := hA5.push hr6 hN6 hOutOne hPreOne
  have hdWchk : 1 ≤ dWchk :=
    le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hWriterOut : 25 * dMax * dMax + 54 * dMax + 34 ≤ outSteps := by omega
  obtain ⟨hA7, hAGwChk, hNwChk⟩ := buildAugmentedWriterCheck_ok hD hB hK (a := W + 1) (w := w)
    (d_cmd := t * 3) (u := u) (n := nReads) (advice := []) (srcE := DagWires.writerSourceExpr r W t)
    (base := PublicCount.writerBase r W t) (by simpa using hdWchk)
    (by simpa only [List.length_nil, Nat.zero_add] using hWchkCap)
    (by simpa only [List.length_nil, Nat.zero_add] using
      (Nat.add_le_add hWchkOut (by decide : 29 ≤ 34)).trans hWriterOut)
    (by simpa only [List.length_nil, Nat.zero_add] using hWchkPre)
    (by rw [hr7]; exact hIn7) hA6
  rw [hr7] at hA7 hAGwChk hNwChk
  simp only [List.length_nil, Nat.zero_add] at hNwChk
  have hN8 : NodeOk D K outSteps cap chk (25 * dMax * dMax + 54 * dMax + 32) 1 6 :=
    (nodeOk_comp_allGates hD hB hK h8x hAGwChk hNwChk hN6).mono
      (Nat.add_le_add_right hWchkOut 32) le_rfl le_rfl
  have hA8 := hA7.push hr8 hN8
    ((Nat.add_le_add_left (by decide : 32 ≤ 34) _).trans hWriterOut)
    ((by decide : 6 ≤ 11).trans hPreEleven)
  have hN9 : NodeOk D K outSteps cap app (25 * dMax * dMax + 54 * dMax + 34) 2 11 :=
    (nodeOk_append hD hB hK h9x hN5 hN8 hsmall).mono (by omega) le_rfl le_rfl
  have hA9 := hA8.push hr9 hN9 hWriterOut hPreEleven
  have hPS10 : ((BorigClk + Bw) * (Q + 160) + 351) + Bclk * (11 + 1) + 4 ≤ preSteps := by
    have h1 : (BorigClk + Bw) * (Q + 160) ≤ Bclk * (Q + 160) :=
      Nat.mul_le_mul_right (Q + 160) hClocks
    have h2 : Bclk * (Q + 160) + Bclk * (11 + 1) = Bclk * (Q + 172) :=
      (Nat.mul_add _ _ _).symm
    rw [Nat.add_right_comm _ 351, Nat.add_assoc _ 351]
    exact (Nat.add_le_add_right ((Nat.add_le_add_right h1 _).trans_eq h2) 355).trans
      (budget hBclkBall le_rfl le_rfl)
  have hN10 : NodeOk D K outSteps cap root outSteps Ball preSteps :=
    (nodeOk_comp_pos hD hB hK h10x hN9 hN4 hBclkPos hClockCap hFullCap).mono
      (by omega) hBallDef.ge hPS10
  exact hA9.push hr10 hN10 le_rfl le_rfl

/-! ### Polynomial-time computability of the global unary budget functions -/

/-- Unary `augMaxDepth` is computable in polynomial time. -/
theorem augMaxDepth_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {w n t adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augMaxDepth (origL z) (writL z) (w z) (n z) (t z) (adviceLen z))
      encIn encUnary := by
  unfold augMaxDepth
  have hW := unary_add' hw (const 1)
  have hWB := unary_to_binary.comp hW
  have hu := writerTicks_polyTime hWB hn ht
  have hnReads := bitCount_polyTime hWB hn ht
  have hdOrig := batchLookupDepth_polyTime ht
    (pcBits_polyTime (eClockLeaves_progLen_polyTime horig))
  have hdWrit := batchLookupDepth_polyTime hu
    (pcBits_polyTime (eClockLeaves_progLen_polyTime hwrit))
  have hdAdv := binary_clog_two.comp (binary_add' hadv ht)
  have hdWchk := binary_clog_two.comp
    (binary_add' (binary_add' (binary_mul' ht (const 3)) hu) hnReads)
  exact unary_max' (unary_max' hdOrig hdWrit) (unary_max' hdAdv hdWchk)

/-- Unary `augOutSteps` is computable in polynomial time. -/
theorem augOutSteps_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {w n t adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augOutSteps (origL z) (writL z) (w z) (n z) (t z) (adviceLen z))
      encIn encUnary := by
  unfold augOutSteps
  have hd := augMaxDepth_polyTime horig hwrit hw hn ht hadv
  exact unary_add'
    (unary_add' (unary_mul' (unary_mul' (const 100) hd) hd) (unary_mul' (const 208) hd))
    (const 185)

/-- Unary `augPreCap` is computable in polynomial time. -/
theorem augPreCap_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {r w n t pc adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augPreCap (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  unfold augPreCap
  have hd := augMaxDepth_polyTime horig hwrit hw hn ht hadv
  have hkMax := unary_max'
    (pcBits_polyTime (eClockLeaves_progLen_polyTime horig))
    (pcBits_polyTime (eClockLeaves_progLen_polyTime hwrit))
  have hB := augOutPreBound_polyTime horig hwrit hr hw hn ht hpc
  exact unary_add'
    (unary_add' (unary_add' (unary_add' hB (unary_mul' (const 80) (unary_add' hw (const 1))))
      (unary_mul' (const 20) hd)) (unary_mul' (const 6) hkMax))
    (const 80)

/-- Unary `augPreSteps` is computable in polynomial time. -/
theorem augPreSteps_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {origL writL : γ → ClockLeaves} {r w n t pc adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augPreSteps (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  unfold augPreSteps
  have hd := augMaxDepth_polyTime horig hwrit hw hn ht hadv
  have hB := augOutPreBound_polyTime horig hwrit hr hw hn ht hpc
  exact unary_add'
    (unary_mul' hB (unary_add'
      (unary_add' (unary_mul' (unary_mul' (const 85) hd) hd) (unary_mul' (const 170) hd))
      (const 172)))
    (const 355)

end StructuralBounds

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

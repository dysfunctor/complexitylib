/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagPrePolyTime
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceLocality
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-time predicate search for previous consumers

The first section bounds predicate evaluation and the output query inside a balanced
node. It also verifies the family condition `AllNodesFamOk` for `buildAugmentedGraphRaw`.

The second section implements `argPrevPredBounded` by descending and then unwinding
a stack of frames. The polynomial-time proof is by induction on the fixed fallback
budget. `CircuitDagOraclePolyTime` uses budget four for the full previous-consumer query.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-! ### Section 1: Encodings, `evalPredBounded`, `childSupportImage`, `dagBalOutBounded` -/

section PrevPrimitives

private theorem dagBalOut_succ {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] (n : ℕ)
    (fam : F) (sop oop : ℕ) (opOut : ℕ → Option ℕ) (fuel lo len o : ℕ) :
    dagBalOut n fam sop oop opOut (fuel + 1) lo len o =
      if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
      else (opOut o).map (dagBalWire n fam sop oop opOut fuel lo len) :=
  rfl

private theorem prev_length_encList_cons {α : Type} (enc : α ↪ List Bool) (a : α)
    (l : List α) :
    (encList enc (a :: l)).length = (encList enc l).length + (2 * (enc a).length + 1) := by
  simp only [Cslib.Encoding.length_encList, List.map_cons, List.sum_cons, List.length_cons]
  omega

private theorem prev_length_encList_append {α : Type} (enc : α ↪ List Bool)
    (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length =
      (encList enc l₁).length + (encList enc l₂).length := by
  simp only [Cslib.Encoding.length_encList, List.map_append, List.sum_append, List.length_append]
  omega

private theorem prev_unary_isZero {γ : Type} {encIn : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => decide (a x = 0)) encIn encBool :=
  (unary_le' ha (const 0)).of_enc_eq fun x => by congr 1; simp

/-- A miss chooses the alternate search, and a hit is shifted to the enclosing block. -/
private theorem prevResult_fallback_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {off : γ → ℕ} {r retry : γ → PrevResult}
    (hr : ComputableInPolyTime r encIn ePrevResult)
    (hoff : ComputableInPolyTime off encIn encNat)
    (hretry : ComputableInPolyTime retry encIn ePrevResult) :
    ComputableInPolyTime (fun x => match r x with
      | .hit j => PrevResult.hit (off x + j)
      | .unknown => .unknown
      | .miss => retry x) encIn ePrevResult := by
  have h := (ePrevResult_elim_polyTime
    (ePrevResult_hit_polyTime (binary_add' (hoff.comp (fst encIn encNat)) (snd encIn encNat)))
    (hretry.comp (fst encIn encUnit))
    (const (encOut := ePrevResult) .unknown)).comp (id'.prod hr)
  refine h.of_enc_eq fun x => ?_
  cases hrx : r x <;> simp [hrx, ePrevResult_elim, ePrevResult_toSum]

theorem prevResult_shift_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {off : γ → ℕ} {r : γ → PrevResult}
    (hoff : ComputableInPolyTime off encIn encNat)
    (hr : ComputableInPolyTime r encIn ePrevResult) :
    ComputableInPolyTime (fun x => (r x).shift (off x)) encIn ePrevResult := by
  refine (prevResult_fallback_polyTime hr hoff (const .miss)).of_enc_eq fun x => ?_
  cases r x <;> rfl

theorem prevResult_ofOption_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option ℕ}
    (ho : ComputableInPolyTime o encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => PrevResult.ofOption (o x)) encIn ePrevResult := by
  have h := optionElimPair ho (const (encOut := ePrevResult) .miss)
    (ePrevResult_hit_polyTime (snd encIn encNat))
  refine h.of_enc_eq fun x => ?_
  cases hox : o x <;> simp [PrevResult.ofOption]

theorem prevResult_max_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → PrevResult}
    (ha : ComputableInPolyTime a encIn ePrevResult)
    (hb : ComputableInPolyTime b encIn ePrevResult) :
    ComputableInPolyTime (fun x => (a x).max (b x)) encIn ePrevResult := by
  have h := (ePrevResult_elim_polyTime
    (by
      poly_fields ⟨h1, ha'⟩ from encProd encIn encNat
      exact (ePrevResult_elim_polyTime
        (ePrevResult_hit_polyTime
          (ite_decide (binary_le' (ha'.comp (fst _ _)) (snd _ _))
            (snd _ _) (ha'.comp (fst _ _))))
        (ePrevResult_hit_polyTime (ha'.comp (fst _ _)))
        (const (encOut := ePrevResult) .unknown)).comp (id'.prod (hb.comp h1)))
    (by
      have h1 := fst encIn encUnit
      exact (ePrevResult_elim_polyTime
        (ePrevResult_hit_polyTime (snd _ _))
        (const (encOut := ePrevResult) .miss)
        (const (encOut := ePrevResult) .unknown)).comp (id'.prod (hb.comp h1)))
    (const (encOut := ePrevResult) .unknown)).comp (id'.prod ha)
  refine h.of_enc_eq fun x => ?_
  cases hax : a x <;> cases hbx : b x <;>
    simp [hax, hbx, ePrevResult_elim, ePrevResult_toSum, PrevResult.max, Nat.max_def]

/-! #### Bounded-step `evalPredBounded` -/

/-- Bounded-step single `PredStep` evaluator using `outDescBounded`. -/
def evalPredStepBounded (D : AugDag) (K : DagCache) (outSteps outFuel : ℕ) :
    PredStep → ℕ → Option ℕ
  | .shift off, u => some (off + u)
  | .out c lim, u =>
    match outDescBounded D K outSteps outFuel c u with
    | some (some w) =>
      match lim with
      | none => some w
      | some n => if w < n then some w else none
    | _ => none

/-- Bounded-step wire-trace predicate evaluator matching `Dag.evalPred`. -/
def evalPredBounded (D : AugDag) (K : DagCache) (outSteps outFuel : ℕ) :
    List PredStep → ℕ → ℕ → Bool
  | [], target, u => u == target
  | s :: rest, target, u =>
    match evalPredStepBounded D K outSteps outFuel s u with
    | some v => evalPredBounded D K outSteps outFuel rest target v
    | none => false

/-- All node indices referenced in `.out c _` steps of `steps` are `< m`. -/
def PredStepsIn (m : ℕ) (steps : List PredStep) : Prop :=
  ∀ s ∈ steps, match s with | .shift _ => True | .out c _ => c < m

theorem predStepsIn_nil (m : ℕ) : PredStepsIn m [] := fun _ h => by simp at h

theorem predStepsIn_cons_shift {m : ℕ} {off : ℕ} {steps : List PredStep}
    (h : PredStepsIn m steps) : PredStepsIn m (.shift off :: steps) := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · trivial
  · exact h s hs

theorem predStepsIn_cons_out {m c : ℕ} {lim : Option ℕ} {steps : List PredStep}
    (hc : c < m) (h : PredStepsIn m steps) : PredStepsIn m (.out c lim :: steps) := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact hc
  · exact h s hs

theorem evalPredStepBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps outFuel : ℕ}
    (hOS : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps)
    (hOF : outFuel = D.nodes.length) {s : PredStep}
    (hs : match s with | .shift _ => True | .out c _ => c < D.nodes.length) (u : ℕ) :
    evalPredStepBounded D K outSteps outFuel s u = D.evalPredStep K outFuel s u := by
  cases s with
  | shift off => rfl
  | out c lim =>
    dsimp only at hs
    have hc : c < outFuel := hOF ▸ hs
    have hOut := outDescBounded_eq (o := u) hD hB hK hc hs (hOS c hs)
    simp only [evalPredStepBounded, Dag.evalPredStep, hOut]
    cases D.outDesc K outFuel c u with
    | none => rfl
    | some w => cases lim <;> rfl

theorem evalPredBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps outFuel : ℕ}
    (hOS : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps)
    (hOF : outFuel = D.nodes.length) :
    ∀ (steps : List PredStep), PredStepsIn D.nodes.length steps → ∀ target u : ℕ,
      evalPredBounded D K outSteps outFuel steps target u =
        D.evalPred K outFuel steps target u := by
  intro steps
  induction steps with
  | nil => intro _ _ _; rfl
  | cons s rest ih =>
    intro hIn target u
    have hs := hIn s List.mem_cons_self
    have hrest : PredStepsIn D.nodes.length rest := fun x hx => hIn x (List.mem_cons_of_mem _ hx)
    simp only [evalPredBounded, Dag.evalPred,
      evalPredStepBounded_eq hD hB hK hOS hOF hs u]
    cases D.evalPredStep K outFuel s u with
    | none => rfl
    | some v => exact ih hrest target v

private theorem outRunStep_ret_le (D : AugDag) (K : DagCache) (wireCap : ℕ) :
    ∀ s st, (match st with | .ret (some w) _ => w ≤ wireCap | _ => True) →
      match (outRunStep ((D, K), wireCap))^[s] st with
      | .ret (some w) _ => w ≤ wireCap
      | _ => True
  | 0, _, h => h
  | s + 1, st, h => by
    rw [Function.iterate_succ_apply]
    refine outRunStep_ret_le D K wireCap s _ ?_
    have hWire : ∀ w ks, match outRetWire wireCap w ks with
        | .ret (some v) _ => v ≤ wireCap | _ => True := fun w ks => by
      unfold outRetWire; split_ifs with hw <;> [exact hw; trivial]
    have hOpt : ∀ val ks, match outRetOpt wireCap val ks with
        | .ret (some v) _ => v ≤ wireCap | _ => True := fun val ks => by
      cases val with
      | none => trivial
      | some w => exact hWire w ks
    cases st with
    | fail => trivial
    | ret val ks =>
      cases val with
      | none => trivial
      | some w =>
        cases ks with
        | nil => exact h
        | cons k ks =>
          cases k with
          | shift _ _ | rep _ _ _ _ | parL _ _ | parR _ _ _ => exact hWire _ _
          | compC _ _ _ _ _ =>
            dsimp only [outRunStep, Function.comp_apply]
            split_ifs <;> first | trivial | exact hWire _ _
          | bal f balNode bf lo len =>
            dsimp only [outRunStep, Function.comp_apply]
            cases D.nodes[balNode]? with
            | none => trivial
            | some x =>
              cases x with
              | balanced n op unit k' fam =>
                cases bf <;> dsimp only <;>
                  split_ifs <;> first | exact Nat.zero_le _ | trivial | exact hWire _ _
              | _ => trivial
    | call fuel i o ks =>
      dsimp only [outRunStep, Function.comp_apply]
      split_ifs with ho
      · cases fuel with
        | zero => trivial
        | succ f =>
          cases D.nodes[i]? with
          | none => trivial
          | some x =>
            cases x with
            | leaf _ _ | gen _ _ _ => exact hOpt _ _
            | comp _ _ _ => trivial
            | append _ _ _ | replicate _ _ _ | parallel _ _ _ _ =>
              dsimp only; split_ifs <;> trivial
            | wire _ _ _ | subst _ _ _ =>
              dsimp only; split_ifs <;> first | trivial | exact hWire _ _
            | pi _ _ _ => dsimp only; split_ifs <;> first | trivial | exact hOpt _ _
            | balanced _ _ _ _ _ => dsimp only; split_ifs <;> first | trivial | exact hOpt _ _
            | propagate _ => dsimp only; split_ifs <;> first | trivial | exact hWire _ _
      · trivial

private theorem outDescBounded_le {D : AugDag} {K : DagCache} {steps fuel i o w : ℕ}
    (h : outDescBounded D K steps fuel i o = some (some w)) :
    w ≤ dagWireCap D K + o := by
  unfold outDescBounded outRun at h
  have hle := outRunStep_ret_le D K (dagWireCap D K + o) steps (.call fuel i o []) trivial
  cases hr : (outRunStep ((D, K), dagWireCap D K + o))^[steps] (.call fuel i o []) with
  | fail => rw [hr] at h; cases h
  | call _ _ _ _ => rw [hr] at h; cases h
  | ret val ks =>
    rw [hr] at h hle
    cases ks with
    | cons _ _ => cases h
    | nil =>
      cases val with
      | none => cases h
      | some v =>
        simp only [Option.some.injEq] at h
        subst h
        exact hle

private theorem evalPredStepBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {outSteps outFuel : γ → ℕ}
    {s : γ → PredStep} {u : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hs : ComputableInPolyTime s encIn ePredStep)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime
      (fun x => evalPredStepBounded (D x) (K x) (outSteps x) (outFuel x) (s x) (u x))
      encIn (encOption encNat) := by
  have h := (ePredStep_elim_polyTime
    ((optionSome encNat).comp (binary_add' (snd encIn encNat) (hu.comp (fst encIn encNat))))
    (by
      let enc1 := encProd encIn (encProd encUnary (encOption encNat))
      poly_fields ⟨hp, hc, hlim⟩ from enc1
      have hout := outDescBounded_polyTime (hD.comp hp) (hK.comp hp) (hOS.comp hp)
        (hOF.comp hp) hc (hu.comp hp)
      exact optionElimPair hout (const (encOut := encOption encNat) none)
        (optionElimPair (snd enc1 (encOption encNat)) (const (encOut := encOption encNat) none)
          (by
            let enc2 := encProd (encProd enc1 (encOption encNat)) encNat
            have hlim2 := hlim.comp (fst enc1 (encOption encNat) |>.comp (fst _ encNat))
            have hw2 := snd (encProd enc1 (encOption encNat)) encNat
            exact optionElimPair hlim2 ((optionSome encNat).comp hw2)
              (ite_decide (binary_lt' (hw2.comp (fst enc2 encNat)) (snd enc2 encNat))
                ((optionSome encNat).comp (hw2.comp (fst enc2 encNat)))
                (const (encOut := encOption encNat) none)))))).comp (id'.prod hs)
  refine h.of_enc_eq fun x => ?_
  apply congrArg (encOption encNat)
  cases hsx : s x with
  | shift off => simp [hsx, ePredStep_elim, ePredStep_toSum, evalPredStepBounded]
  | out c lim =>
    simp only [hsx, ePredStep_elim, ePredStep_toSum, Sum.elim_inr, Function.comp_apply,
      evalPredStepBounded]
    cases outDescBounded (D x) (K x) (outSteps x) (outFuel x) c (u x) with
    | none => rfl
    | some val =>
      cases val with
      | none => rfl
      | some w => cases lim <;> rfl

private abbrev EvalPredPar := (AugDag × DagCache) × (ℕ × ℕ)
private def eEvalPredPar : EvalPredPar ↪ List Bool :=
  encProd (encProd eAugDag eDagCache) (encProd encUnary encUnary)

private abbrev EvalPredState := List PredStep × Option ℕ
private def eEvalPredState : EvalPredState ↪ List Bool :=
  encProd (encList ePredStep) (encOption encNat)

private def evalPredIterStep (par : EvalPredPar) (st : EvalPredState) : EvalPredState :=
  match st with
  | ([], v) => ([], v)
  | (s :: rest, some u) => (rest, evalPredStepBounded par.1.1 par.1.2 par.2.1 par.2.2 s u)
  | (_ :: rest, none) => (rest, none)

private theorem evalPredIterStep_eval (par : EvalPredPar) (target : ℕ) :
    ∀ steps u,
      (match ((evalPredIterStep par)^[steps.length] (steps, some u)).2 with
       | some v => v == target
       | none => false) =
        evalPredBounded par.1.1 par.1.2 par.2.1 par.2.2 steps target u
  | [], _ => rfl
  | s :: rest, u => by
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [evalPredIterStep, evalPredBounded]
    cases evalPredStepBounded par.1.1 par.1.2 par.2.1 par.2.2 s u with
    | some v => exact evalPredIterStep_eval par target rest v
    | none =>
      have hnone : ∀ l, ((evalPredIterStep par)^[l.length] (l, none)).2 = none := by
        intro l
        induction l with
        | nil => rfl
        | cons _ tl ih =>
          rw [List.length_cons, Function.iterate_succ_apply]; exact ih
      rw [hnone]

private theorem evalPredIterStep_polyTime :
    ComputableInPolyTime (fun p : EvalPredPar × EvalPredState => evalPredIterStep p.1 p.2)
      (encProd eEvalPredPar eEvalPredState) eEvalPredState := by
  let enc0 := encProd eEvalPredPar eEvalPredState
  poly_fields ⟨hpar, hlist, hval⟩ from enc0
  have hempty := (listIsEmpty' ePredStep).comp hlist
  have hhd := (headD (encA := ePredStep) (encL := encList ePredStep) (.shift 0)).comp hlist
  have htl := (listTail ePredStep).comp hlist
  have hres := optionElimPair hval (const (encOut := encOption encNat) none)
    (by
      have hp1 := fst enc0 encNat
      have hpar1 := hpar.comp hp1
      exact evalPredStepBounded_polyTime (fst' (fst' hpar1)) (snd' (fst' hpar1))
        (fst' (snd' hpar1)) (snd' (snd' hpar1)) (hhd.comp hp1) (snd enc0 encNat))
  have h := hempty.ite ((const (encOut := encList ePredStep) []).prod hval) (htl.prod hres)
  refine h.of_enc_eq fun p => ?_
  apply congrArg eEvalPredState
  rcases p with ⟨par, st⟩
  rcases st with ⟨xs, val⟩
  cases xs with
  | nil => rfl
  | cons s rest => cases val <;> rfl

private theorem size_predStep_shift_le (off : ℕ) :
    off.size ≤ (ePredStep (.shift off)).length := by
  enc_len [ePredStep_apply, ePredStep_toSum, length_encNat_eq_size]

theorem evalPredBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {outSteps outFuel : γ → ℕ}
    {steps : γ → List PredStep} {target u : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn (encList ePredStep))
    (htarget : ComputableInPolyTime target encIn encNat)
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime
      (fun x => evalPredBounded (D x) (K x) (outSteps x) (outFuel x) (steps x) (target x) (u x))
      encIn encBool := by
  have hpar : ComputableInPolyTime (fun x => ((D x, K x), (outSteps x, outFuel x)))
      encIn eEvalPredPar := (hD.prod hK).prod (hOS.prod hOF)
  have hlen : ComputableInPolyTime (fun x => (steps x).length) encIn encUnary := by fun_prop
  have hst0 : ComputableInPolyTime (fun x => (steps x, some (u x))) encIn eEvalPredState :=
    hsteps.prod ((optionSome encNat).comp hu)
  have hwc := dagWireCap_polyTime hD hK
  let B : γ → ℕ := fun x =>
    (encList ePredStep (steps x)).length + (dagWireCap (D x) (K x)).size + (u x).size + 2
  have hiter := (iterateWith_spec
    (step := evalPredIterStep) hpar hlen hst0 evalPredIterStep_polyTime
    (fun x s st =>
      (encList ePredStep st.1).length ≤ (encList ePredStep (steps x)).length ∧
      (match st.2 with | some v => v.size ≤ B x + s | none => True))
    (fun x => ⟨le_rfl, by dsimp only [B]; omega⟩)
    (fun x s st _ hok => by
      rcases st with ⟨xs, val⟩
      obtain ⟨hxs, hv⟩ := hok
      dsimp only at hxs hv
      cases xs with
      | nil =>
        dsimp only [evalPredIterStep]
        refine ⟨hxs, ?_⟩
        cases val with
        | none => trivial
        | some v => dsimp only at hv ⊢; omega
      | cons hd tl =>
        have htl : (encList ePredStep tl).length ≤ (encList ePredStep (hd :: tl)).length := by
          rw [prev_length_encList_cons]; omega
        cases val with
        | none => exact ⟨htl.trans hxs, trivial⟩
        | some v =>
          dsimp only [evalPredIterStep]
          refine ⟨htl.trans hxs, ?_⟩
          cases hd with
          | shift off =>
            dsimp only [evalPredStepBounded]
            have hoff : off.size ≤ (encList ePredStep (.shift off :: tl)).length :=
              (size_predStep_shift_le off).trans
                (length_le_encList_of_mem ePredStep List.mem_cons_self)
            have hadd := size_add_le_max off v
            dsimp only [B] at hv ⊢
            omega
          | out c lim =>
            dsimp only [evalPredStepBounded]
            cases hout : outDescBounded (D x) (K x) (outSteps x) (outFuel x) c v with
            | none => trivial
            | some wopt =>
              cases wopt with
              | none => trivial
              | some w =>
                have hle := outDescBounded_le hout
                have hsz : w.size ≤ (dagWireCap (D x) (K x) + v).size := Nat.size_le_size hle
                have hadd := size_add_le_max (dagWireCap (D x) (K x)) v
                cases lim with
                | none => dsimp only [B] at hv ⊢; omega
                | some n =>
                  dsimp only
                  split_ifs
                  · dsimp only [B] at hv ⊢; omega
                  · trivial)
    (size := fun x => 4 * (encList ePredStep (steps x)).length + 2 * (B x + (steps x).length) + 10)
    (by
      have hstPB := hsteps.polyBounded_length
      have hlenPB := hlen.polyBounded
      have hwcPB := (binary_size.comp hwc).polyBounded
      have huPB := (binary_size.comp hu).polyBounded
      have hBPB : PolyBounded (fun x => (encIn x).length) B :=
        ((hstPB.add hwcPB).add huPB).add (PolyBounded.const 2)
      exact (((PolyBounded.const 4).mul hstPB).add
        ((PolyBounded.const 2).mul (hBPB.add hlenPB))).add (PolyBounded.const 10))
    (fun x s st hs hok => by
      rcases st with ⟨xs, val⟩
      obtain ⟨hxs, hv⟩ := hok
      dsimp only at hxs hv
      have hval : (encOption encNat val).length ≤ B x + s + 2 := by
        cases val with
        | none => simp [encOption_none]
        | some v =>
          rw [encOption_some, List.length_cons, length_encNat_eq_size]
          dsimp only at hv; omega
      have hpair : (eEvalPredState (xs, val)).length ≤
          2 * (encList ePredStep xs).length + (encOption encNat val).length + 4 := by
        enc_len [eEvalPredState]
      have hleB : B x + s ≤ B x + (steps x).length := Nat.add_le_add_left hs (B x)
      omega)).1
  have hres := optionElimPair (snd' hiter) (const false)
    (binary_beq' (snd encIn encNat) (htarget.comp (fst encIn encNat)))
  refine hres.of_enc_eq fun x => ?_
  apply congrArg encBool
  dsimp only [Function.comp_apply]
  rw [← evalPredIterStep_eval ((D x, K x), (outSteps x, outFuel x)) (target x) (steps x) (u x)]
  cases ((evalPredIterStep ((D x, K x), (outSteps x, outFuel x)))^[(steps x).length]
      (steps x, some (u x))).2 <;> rfl

/-! #### `childSupportImage` poly-time and size bound -/

theorem childSupportImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {c lo hi : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (D x).childSupportImage (K x) (c x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) (augDag_nodes_polyTime hD) hc
  have hdef := (const (encOut := encNat) 0).prod (dagCache_outputCount_polyTime hK hc)
  have h := optionElimPair hget hdef
    (by
      let enc1 := encProd encIn eAugNode
      poly_fields ⟨hp, hx⟩ from enc1
      have hdef1 := hdef.comp hp
      exact (eAugNodeData_elim_polyTime
        (hdef1.comp (fst enc1 _)) (hdef1.comp (fst enc1 _))
        (hdef1.comp (fst enc1 _)) (hdef1.comp (fst enc1 _))
        (hdef1.comp (fst enc1 _)) (hdef1.comp (fst enc1 _))
        (by
          have hp2 := hp.comp (fst enc1 (encProd encNat (encProd encNat eWireExpr)))
          have hpay := snd enc1 (encProd encNat (encProd encNat eWireExpr))
          exact wireExpr_inputImage_polyTime (snd' (snd' hpay)) (fst' (snd' hpay))
            (hlo.comp hp2) (hhi.comp hp2))
        (by
          have hp2 := hp.comp (fst enc1 (encProd encNat (encProd encNat eSubstExpr)))
          have hpay := snd enc1 (encProd encNat (encProd encNat eSubstExpr))
          exact substExpr_inputImage_polyTime (snd' (snd' hpay)) (fst' (snd' hpay))
            (hlo.comp hp2) (hhi.comp hp2))
        (hdef1.comp (fst enc1 _)) (hdef1.comp (fst enc1 _))
        (hdef1.comp (fst enc1 _))).comp (id'.prod (augNodeToData_polyTime hx)))
  refine h.of_enc_eq fun x => ?_
  apply congrArg (encProd encNat encNat)
  dsimp only [Function.comp_apply, Dag.childSupportImage]
  cases hx : (D x).nodes[c x]? with
  | none => rfl
  | some node => cases node <;> rfl

private theorem intervalUnion_snd_le {p q : ℕ × ℕ} {M : ℕ}
    (hb : p.2 ≤ M) (hd : q.2 ≤ M) :
    (intervalUnion p q).2 ≤ M := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  unfold intervalUnion; split_ifs <;> omega

private theorem shiftInterval_snd_le {c M : ℕ} {p : ℕ × ℕ} (hb : p.2 ≤ M) :
    (shiftInterval c p).2 ≤ c + M := by
  rcases p with ⟨a, b⟩
  unfold shiftInterval; split_ifs <;> omega

private theorem wireExpr_inputImage_snd_le : ∀ (f : WireExpr) (m lo hi : ℕ),
    (f.inputImage m lo hi).2 ≤ m
  | .affine _ _, m, _, _ => by unfold WireExpr.inputImage; split_ifs <;> omega
  | .digits _ (.affine _ _) _, m, _, _ => by
    unfold WireExpr.inputImage; dsimp only; split_ifs <;> omega
  | .cond 0 c loE hiE, m, lo, hi => by
    unfold WireExpr.inputImage
    refine intervalUnion_snd_le
      ((wireExpr_inputImage_snd_le loE (min c m) lo hi).trans (Nat.min_le_right _ _)) ?_
    unfold shiftInterval
    split_ifs with h
    · exact Nat.zero_le _
    · have h2 := wireExpr_inputImage_snd_le hiE (m - c) lo hi
      omega
  | .table _, m, _, _ | .comp _ _, m, _, _ | .cond (_ + 1) _ _ _, m, _, _
  | .digits _ (.table _) _, m, _, _ | .digits _ (.digits _ _ _) _, m, _, _
  | .digits _ (.cond _ _ _ _) _, m, _, _ | .digits _ (.comp _ _) _, m, _, _ => by
    simp only [WireExpr.inputImage]; split_ifs <;> omega

private def substCSum : SubstExpr → ℕ
  | .cond _ c loE hiE => c + max (substCSum loE) (substCSum hiE)
  | .bind s _ => substCSum s
  | _ => 0

private theorem substExpr_inputImage_snd_le : ∀ (s : SubstExpr) (m lo hi : ℕ),
    (s.inputImage m lo hi).2 ≤ m + substCSum s
  | .inp f, m, lo, hi => by
    simp only [SubstExpr.inputImage, substCSum, Nat.add_zero]
    exact wireExpr_inputImage_snd_le f m lo hi
  | .const _, _, _, _ | .bit _ _ _, _, _, _ | .adv _ _ _ _ _, _, _, _
  | .bitLsb _ _, _, _, _ | .advLsb _ _ _ _, _, _, _ => Nat.zero_le _
  | .cond 0 c loE hiE, m, lo, hi => by
    simp only [SubstExpr.inputImage, substCSum]
    refine intervalUnion_snd_le ?_ ?_
    · have h1 := substExpr_inputImage_snd_le loE (min c m) lo hi; omega
    · have h2 := shiftInterval_snd_le (c := c) (substExpr_inputImage_snd_le hiE (m - c) lo hi)
      omega
  | .cond (_ + 1) c loE hiE, m, lo, hi => by
    simp only [SubstExpr.inputImage, substCSum]
    refine intervalUnion_snd_le ?_ ?_
    · have h1 := substExpr_inputImage_snd_le loE m lo hi; omega
    · have h2 := shiftInterval_snd_le (c := c) (substExpr_inputImage_snd_le hiE m lo hi); omega
  | .bind s t, m, lo, hi => by
    simp only [SubstExpr.inputImage, substCSum]
    exact substExpr_inputImage_snd_le s m _ _

private theorem size_substCSum_le (s : SubstExpr) :
    (substCSum s).size ≤ (eSubstExpr s).length := by
  have haux : ∀ s : SubstExpr,
      (substCSum s).size ≤ (encList eSubstTok (substToFlat s)).length := by
    intro s
    induction s with
    | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
      simp [substCSum]
    | bind s t ihs _ =>
      simp only [substCSum, substToFlat]
      rw [prev_length_encList_cons, prev_length_encList_append]
      omega
    | cond k c loE hiE ihL ihH =>
      simp only [substCSum, substToFlat]
      rw [prev_length_encList_cons, prev_length_encList_append]
      have hadd := size_add_le_max c (max (substCSum loE) (substCSum hiE))
      have hmax : (max (substCSum loE) (substCSum hiE)).size ≤
          max (substCSum loE).size (substCSum hiE).size := by
        rcases le_total (substCSum loE) (substCSum hiE) with h | h
        · rw [max_eq_right h]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _
      have hcSize : c.size ≤ (eSubstTok (.cond k c (substToFlat loE).length)).length := by
        enc_len [eSubstTok_apply, eSubstTok_toSum, length_encNat_eq_size]
      omega
  exact haux s

theorem size_childSupportImage_snd_le (D : AugDag) (K : DagCache) (c lo hi : ℕ) :
    ((D.childSupportImage K c lo hi).2).size ≤
      (encList eAugNode D.nodes).length + (eDagCache K).length + 4 := by
  have hOutSz := size_dagCache_outputCount_le K c
  unfold Dag.childSupportImage
  cases hx : D.nodes[c]? with
  | none => exact hOutSz.trans (by omega)
  | some node =>
    have hfields := (payload_le_length_eAugNode _).trans
      (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))
    cases node with
    | wire n m f =>
      dsimp only at hfields
      have hle := Nat.size_le_size (wireExpr_inputImage_snd_le f m lo hi)
      dsimp only; omega
    | subst n m ρ =>
      dsimp only at hfields
      have hle := Nat.size_le_size (substExpr_inputImage_snd_le ρ m lo hi)
      have hadd := size_add_le_max m (substCSum ρ)
      have hcs := size_substCSum_le ρ
      dsimp only; omega
    | _ => exact hOutSz.trans (by omega)

/-! #### Bounded-step `dagBalOutBounded` via `outRun` -/

/-- Bounded-step evaluator for `dagBalOut` inside a `.balanced` node, reusing `outRun`. -/
def dagBalOutBounded (D : AugDag) (K : DagCache) (outSteps f balNode bf lo len o : ℕ) :
    Option ℕ :=
  match D.nodes[balNode]? with
  | some (.balanced _ op _ _ fam) =>
    if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
    else
      match bf with
      | 0 => none
      | bf' + 1 =>
        match outRun D K (dagWireCap D K + o) outSteps
            (.call f op o [.bal f balNode bf' lo len]) with
        | .ret val [] => val
        | _ => none
  | _ => none

theorem dagBalOutBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache}
    {outSteps f balNode bf lo len o : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hf : ComputableInPolyTime f encIn encUnary)
    (hbal : ComputableInPolyTime balNode encIn encUnary)
    (hbf : ComputableInPolyTime bf encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hlen : ComputableInPolyTime len encIn encNat)
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime
      (fun x => dagBalOutBounded (D x) (K x) (outSteps x) (f x) (balNode x) (bf x)
        (lo x) (len x) (o x))
      encIn (encOption encNat) := by
  have hget := ComputableInPolyTime.getElem? (encA := eAugNode) (augDag_nodes_polyTime hD) hbal
  have h := optionElimPair hget (const (encOut := encOption encNat) none)
    (by
      let enc1 := encProd encIn eAugNode
      poly_fields ⟨hp, hx⟩ from enc1
      have hnone1 := const (encIn := enc1) (encOut := encOption encNat) none
      exact (eAugNodeData_elim_polyTime
        (hnone1.comp (fst _ _)) (hnone1.comp (fst _ _))
        (hnone1.comp (fst _ _)) (hnone1.comp (fst _ _))
        (hnone1.comp (fst _ _)) (hnone1.comp (fst _ _))
        (hnone1.comp (fst _ _)) (hnone1.comp (fst _ _))
        (hnone1.comp (fst _ _))
        (by
          let encBal := encProd encNat (encProd encUnary (encProd encUnary
            (encProd encNat eAugFamily)))
          have hp2 := hp.comp (fst enc1 encBal)
          poly_fields ⟨_, _, hop, _, _, hfam⟩ from encProd enc1 encBal
          have hmemOut : ComputableInPolyTime
              (fun p : (γ × AugNode) × (ℕ × ℕ × ℕ × ℕ × AugFamily) =>
                (DagCodeFamily.member p.2.2.2.2.2 (lo p.1.1)).2[o p.1.1]?)
              (encProd enc1 encBal) (encOption encNat) := by
            have hm := snd' (augFamily_memberCode_polyTime hfam (hlo.comp hp2))
            have ho2 := ho.comp hp2
            have hlenM : ComputableInPolyTime
                (fun p : (γ × AugNode) × (ℕ × ℕ × ℕ × ℕ × AugFamily) =>
                  ((DagCodeFamily.member p.2.2.2.2.2 (lo p.1.1)).2).length)
                (encProd enc1 encBal) encUnary := by fun_prop
            have hgetU : ComputableInPolyTime
                (fun p : (γ × AugNode) × (ℕ × ℕ × ℕ × ℕ × AugFamily) =>
                  ((DagCodeFamily.member p.2.2.2.2.2 (lo p.1.1)).2)[
                    min ((DagCodeFamily.member p.2.2.2.2.2 (lo p.1.1)).2).length (o p.1.1)]?)
                (encProd enc1 encBal) (encOption encNat) := by
              have hmin := binary_min_unary' hlenM ho2
              fun_prop
            exact (ite_decide (binary_lt' ho2 (unary_to_binary.comp hlenM))
              hgetU (const (encOut := encOption encNat) none)).of_enc_eq fun p => by
                apply congrArg (encOption encNat)
                by_cases hlt : o p.1.1 < (DagCodeFamily.member p.2.2.2.2.2 (lo p.1.1)).2.length
                · simp [hlt, Nat.min_eq_right hlt.le]
                · simp [hlt]
          have hbf' := unary_sub' (hbf.comp hp2) (const 1)
          have hcont := eOutCont_bal_polyTime (hf.comp hp2) (hbal.comp hp2) hbf'
            (hlo.comp hp2) (hlen.comp hp2)
          have hst := eOutState_call_polyTime (hf.comp hp2) hop (ho.comp hp2)
            (cons' hcont (const []))
          have hwc := binary_add' (dagWireCap_polyTime (hD.comp hp2) (hK.comp hp2)) (ho.comp hp2)
          have hrun := outRun_polyTime (hD.comp hp2) (hK.comp hp2) hwc (hOS.comp hp2) hst
          have hret := (eOutState_elim_polyTime
            (const (encOut := encOption encNat) none)
            (by
              have hrp := snd (encProd enc1 encBal) (encProd (encOption encNat) (encList eOutCont))
              exact ((listIsEmpty' eOutCont).comp (snd' hrp)).ite (fst' hrp)
                (const (encOut := encOption encNat) none))
            (const (encOut := encOption encNat) none)).comp (id'.prod hrun)
          exact ite_decide (binary_le' (hlen.comp hp2) (const 1)) hmemOut
            (ite_decide (prev_unary_isZero (hbf.comp hp2))
              (const (encOut := encOption encNat) none) hret))
        (hnone1.comp (fst _ _))).comp (id'.prod (augNodeToData_polyTime hx)))
  refine h.of_enc_eq fun x => ?_
  apply congrArg (encOption encNat)
  dsimp only [Function.comp_apply, dagBalOutBounded]
  cases hx : (D x).nodes[balNode x]? with
  | none => rfl
  | some node =>
    cases node with
    | balanced n op unit k fam =>
      simp only [Option.elim_some, augNodeToData, eAugNodeData_elim, eAugNodeData_toSum,
        Sum.elim_inr, Sum.elim_inl]
      split_ifs with hlen1 hbf0
      · rfl
      · rw [hbf0]
      · cases hbfx : bf x with
        | zero => omega
        | succ bf' =>
          simp only [Nat.add_sub_cancel, eOutState_elim, eOutState_toSum]
          cases outRun (D x) (K x) (dagWireCap (D x) (K x) + o x) (outSteps x)
              (.call (f x) op (o x) [.bal (f x) (balNode x) bf' (lo x) (len x)]) with
          | fail => rfl
          | call _ _ _ _ => rfl
          | ret val ks =>
            cases ks <;> simp
    | _ => rfl

theorem dagBalOutBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps f balNode n op unit k bf lo len o : ℕ}
    {fam : AugFamily}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam))
    (hbalLt : balNode < D.nodes.length) (hopLt : op < f) (_ : f ≤ D.nodes.length)
    (hlen : 1 ≤ len) (hlo : lo + len ≤ k)
    (hpow : 2 * len ≤ 2 ^ bf) (hbfLe : bf ≤ dagBalFuel k)
    (hOS : dagOutSteps D balNode ≤ outSteps) :
    dagBalOutBounded D K outSteps f balNode bf lo len o =
      dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len o := by
  unfold dagBalOutBounded
  rw [hbal]
  dsimp only
  by_cases h1 : len ≤ 1
  · rw [ite_eq_left h1]
    cases bf with
    | zero => simp at hpow; omega
    | succ bf' => rw [dagBalOut_succ, ite_eq_left h1]
  · rw [ite_eq_right h1]
    cases bf with
    | zero => simp at hpow; omega
    | succ bf' =>
      rw [dagBalOut_succ, ite_eq_right h1]
      have hWB := hB.2.2.2.2.2.1 balNode n op unit k fam hbal
      have hopLtD : op < D.nodes.length := lt_trans (hD.lt hbal (by simp [DagNode.children])) hbalLt
      have hbalSteps : dagOutSteps D balNode = dagBalFuel k * (dagOutSteps D op + 3) + 2 := by
        rw [dagOutSteps_of_getElem? hD hbal]
        simp only [dagOutStepsStep]
        have hk2 : 2 ≤ k := by omega
        split_ifs <;> omega
      have evalOp := outRun_eval hD hB hK (wireCap := dagWireCap D K + o)
        (Nat.le_add_right _ _) f op hopLt hopLtD
      have hOpEval := evalOp o [.bal f balNode bf' lo len] (Nat.le_add_left _ _)
      cases hop : D.outDesc K f op o with
      | none =>
        rw [hop] at hOpEval
        obtain ⟨s1, hs1, hrun1⟩ := hOpEval
        have hs1Le : s1 ≤ outSteps := by
          have : 1 ≤ dagBalFuel k := by omega
          have hmul : 1 * (dagOutSteps D op + 3) ≤ dagBalFuel k * (dagOutSteps D op + 3) :=
            Nat.mul_le_mul_right _ this
          omega
        dsimp only [outRun]
        rw [iterate_add_of_fixed _ hrun1 rfl hs1Le]
        rfl
      | some w =>
        rw [hop] at hOpEval
        obtain ⟨s1, hs1, hrun1⟩ := hOpEval
        have hwOp : (D.code op).2[o]? = some w := by
          rwa [← D.outDesc_eq hD hK f op hopLt o]
        have hwLt : w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length := by
          have hmem : w ∈ (D.code op).2 := List.mem_of_getElem? hwOp
          have h1 := (hB.1 op).2 w hmem
          rw [hWB.2.1] at h1; exact h1
        obtain ⟨s2, hs2, hrun2, _⟩ := outRun_bal_eval hD hB hK (Nat.le_add_right _ _) hbal
          hbalLt hopLt evalOp bf' lo len (by omega) hlo hpow w [] hwLt
        have htot : s2 + s1 ≤ outSteps := by
          have hmul : (bf' + 1) * (dagOutSteps D op + 3) ≤
              dagBalFuel k * (dagOutSteps D op + 3) := Nat.mul_le_mul_right _ hbfLe
          rw [Nat.succ_mul] at hmul
          omega
        dsimp only [outRun]
        have hrun := (Function.iterate_add_apply _ s2 s1 _).trans
          ((congrArg _ hrun1).trans hrun2)
        rw [iterate_add_of_fixed _ hrun rfl htot]
        rfl

/-! #### `AllNodesFamOk` invariant for `buildAugmentedGraphRaw` -/

/-- Structural validity of every `.pi` and `.balanced` node for poly-time `inputMembers` and
`dagBalArgPrev` output-range capping. -/
def AugNodeFamOk (K : DagCache) (cap : ℕ) : AugNode → Prop
  | .pi n m fam => augFamilyValidBounds fam n m
  | .balanced n op _ m fam => augFamilyValidBounds fam n m ∧ (m = 0 ∨ K.outputCount op ≤ cap)
  | _ => True

/-- Every node in `D` satisfies `AugNodeFamOk K cap`. -/
def AllNodesFamOk (D : AugDag) (K : DagCache) (cap : ℕ) : Prop :=
  ∀ j < D.nodes.length, ∀ x, D.nodes[j]? = some x → AugNodeFamOk K cap x

private theorem push_famOk_iff {K : DagCache} {cap : ℕ} {s : DagState} {x : AugNode} :
    (∀ y ∈ (s.push x).1.nodes, AugNodeFamOk K cap y) ↔
      (∀ y ∈ s.nodes, AugNodeFamOk K cap y) ∧ AugNodeFamOk K cap x := by
  simp only [DagState.push, List.mem_append, List.mem_singleton]
  constructor
  · intro h; exact ⟨fun y hy => h y (Or.inl hy), h x (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ y (hy | rfl)
    · exact h1 y hy
    · exact h2

private theorem buildBroadcast_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {count k width : ℕ} (hcount : 0 < count) (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildBroadcast count k width).1.nodes, AugNodeFamOk K cap y := by
  dsimp only [DagState.buildBroadcast, DagState.push]
  simp only [List.mem_append, List.mem_singleton]
  rintro y ((((((((((((hy | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    rfl) | rfl)
  · exact hs y hy
  · exact ⟨by omega, le_rfl, le_rfl⟩
  · exact le_rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

private theorem buildLayer_famOk {K : DagCache} {cap : ℕ} {s : DagState} {r n cmp : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildLayer r n cmp).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildLayer
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem buildHalves_famOk {K : DagCache} {cap : ℕ} {s : DagState} {a b n r l rt : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildHalves a b n r l rt).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildHalves
  exact push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩

private theorem buildChain_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {input a b n m r fst snd : ℕ} (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildChain input a b n m r fst snd).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildChain
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem buildSortTraceAux_famOk {K : DagCache} {cap : ℕ} {r cmpT cmpF : ℕ} :
    ∀ d (s : DagState), (∀ y ∈ s.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (DagState.buildSortTraceAux r cmpT cmpF d s).1.nodes, AugNodeFamOk K cap y
  | 0, s, hs => by
    unfold DagState.buildSortTraceAux; exact push_famOk_iff.2 ⟨hs, trivial⟩
  | d + 1, s, hs => by
    unfold DagState.buildSortTraceAux; dsimp only
    exact buildChain_famOk (buildChain_famOk (buildHalves_famOk (buildChain_famOk
      (buildChain_famOk (buildHalves_famOk (buildHalves_famOk (buildLayer_famOk
        (buildLayer_famOk (buildSortTraceAux_famOk d s hs)))))))))

private theorem buildSortTrace_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {k r : ℕ} {key : Fin k → Fin r} {d : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildSortTrace key d).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildSortTrace; dsimp only
  exact buildSortTraceAux_famOk d _ (push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩)

private theorem buildBitonicSort_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {k r : ℕ} {key : Fin k → Fin r} {d : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildBitonicSort key d).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildBitonicSort; dsimp only
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨buildSortTrace_famOk hs, trivial⟩, trivial⟩

private theorem buildUnlayer_famOk {K : DagCache} {cap : ℕ} {s : DagState} {r n sw : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildUnlayer r n sw).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildUnlayer
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem buildUnhalves_famOk {K : DagCache} {cap : ℕ} {s : DagState} {a b n r l rt : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildUnhalves a b n r l rt).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildUnhalves
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      trivial⟩, trivial⟩, trivial⟩

private theorem buildUnchain_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {a b n r fst snd : ℕ} (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildUnchain a b n r fst snd).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildUnchain
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem buildUnsortAux_famOk {K : DagCache} {cap : ℕ} {r sw : ℕ} :
    ∀ d (s : DagState), (∀ y ∈ s.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (DagState.buildUnsortAux r sw d s).1.nodes, AugNodeFamOk K cap y
  | 0, s, hs => by
    unfold DagState.buildUnsortAux; exact push_famOk_iff.2 ⟨hs, trivial⟩
  | d + 1, s, hs => by
    unfold DagState.buildUnsortAux; dsimp only
    exact buildUnchain_famOk (buildUnhalves_famOk (buildUnchain_famOk (buildUnhalves_famOk
      (buildUnlayer_famOk (buildUnsortAux_famOk d s hs)))))

private theorem buildUnsort_famOk {K : DagCache} {cap : ℕ} {s : DagState} {width d : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildUnsort width d).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildUnsort; dsimp only
  exact buildUnsortAux_famOk d _ (push_famOk_iff.2 ⟨hs, trivial⟩)

private theorem buildRouteValues_famOk {K : DagCache} {cap : ℕ} {s : DagState} {k d width : ℕ}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildRouteValues k d width).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildRouteValues; dsimp only
  exact push_famOk_iff.2 ⟨buildUnsort_famOk (push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨buildBroadcast_famOk (by simp)
        (buildSortTrace_famOk hs),
        trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩), trivial⟩

private theorem buildTraceCheck_famOk {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache}
    (hK : K.Valid D)
    {cap : ℕ} (hcap : 1 ≤ cap) {s : DagState} {d a w : ℕ}
    (hIn : (s.buildTraceCheck d a w).1.InDag D)
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildTraceCheck d a w).1.nodes, AugNodeFamOk K cap y := by
  unfold DagState.buildTraceCheck at hIn ⊢; dsimp only at hIn ⊢
  set p1 := s.buildBitonicSort _ d
  have h1 : ∀ y ∈ p1.1.nodes, AugNodeFamOk K cap y := buildBitonicSort_famOk hs
  set p2 := p1.1.push _
  set p3 := p2.1.push _
  set p4 := p3.1.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)
  set p5 := p4.1.push _
  have h5 : ∀ y ∈ p5.1.nodes, AugNodeFamOk K cap y :=
    push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨h1, trivial⟩,
      trivial⟩, trivial⟩, trivial⟩
  have hIn6 : (p5.1.push (.balanced (2 ^ d * ((a + (w + w)) + 1)) p4.2 p5.2 (2 ^ d)
      (.adjacentRow (2 ^ d) a w))).1.InDag D := DagState.inDag_push_prev hIn
  have hIn5 : p5.1.InDag D := DagState.inDag_push_prev hIn6
  have hIn4 : p4.1.InDag D := DagState.inDag_push_prev hIn5
  have hopNode : D.nodes[p4.2]? = some (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code) :=
    DagState.inDag_push_getElem? hIn4
  have hopOut : K.outputCount p4.2 = 1 := by
    rw [(hK p4.2).2.1, hD.code_eq hopNode]
    simp [DagNode.eval, Circuit.code]
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨h5, ⟨le_rfl, Or.inr (by omega)⟩⟩, trivial⟩

private theorem buildAdviceTraceCheckSlice_famOk {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {cap : ℕ} (hcap : 1 ≤ cap) {s : DagState}
    {a w n adviceLen base : ℕ} {addrsSlice valsSlice : List ℕ}
    (hIn : (s.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice).1.1.InDag D)
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice).1.1.nodes,
      AugNodeFamOk K cap y := by
  unfold DagState.buildAdviceTraceCheckSlice at hIn ⊢; dsimp only at hIn ⊢
  set p1 := s.push _
  have h1 : ∀ y ∈ p1.1.nodes, AugNodeFamOk K cap y := push_famOk_iff.2 ⟨hs, trivial⟩
  have hInTC : (p1.1.buildTraceCheck (Nat.clog 2 (adviceLen + n)) a w).1.InDag D :=
    DagState.inDag_push_prev hIn
  exact push_famOk_iff.2 ⟨buildTraceCheck_famOk hD hK hcap hInTC h1, trivial⟩

private theorem buildAdviceTraceCheck_famOk {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {cap : ℕ} (hcap : 1 ≤ cap) {s : DagState}
    {a w n : ℕ} {advice : List (Fin (2 ^ a) × Fin (2 ^ w))}
    (hIn : (s.buildAdviceTraceCheck n advice).1.InDag D)
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildAdviceTraceCheck n advice).1.nodes, AugNodeFamOk K cap y := by
  have hfull := DagState.buildAdviceTraceCheckSlice_full (s := s) n advice
  rw [← hfull] at hIn ⊢
  exact buildAdviceTraceCheckSlice_famOk hD hK hcap hIn hs

private theorem buildAugmentedReadCheck_famOk {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {cap : ℕ} (hcap : 1 ≤ cap) {s : DagState}
    {a w u n base : ℕ} {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))}
    (hIn : (s.buildAugmentedReadCheck u n advice base).1.InDag D)
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildAugmentedReadCheck u n advice base).1.nodes,
      AugNodeFamOk K cap y := by
  unfold DagState.buildAugmentedReadCheck at hIn ⊢; dsimp only at hIn ⊢
  set p1 := s.push _
  have h1 : ∀ y ∈ p1.1.nodes, AugNodeFamOk K cap y := push_famOk_iff.2 ⟨hs, trivial⟩
  have hInATC : (p1.1.buildAdviceTraceCheck (a := a) (w := w + 1) (u + n) advice).1.InDag D :=
    DagState.inDag_push_prev hIn
  exact push_famOk_iff.2 ⟨buildAdviceTraceCheck_famOk hD hK hcap hInATC h1, trivial⟩

private theorem buildAugmentedWriterCheck_famOk {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {cap : ℕ} (hcap : 1 ≤ cap) {s : DagState}
    {a w d_cmd u n base : ℕ} {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))}
    {srcE : WireExpr}
    (hIn : (s.buildAugmentedWriterCheck d_cmd u n advice srcE base).1.InDag D)
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildAugmentedWriterCheck d_cmd u n advice srcE base).1.nodes,
      AugNodeFamOk K cap y := by
  unfold DagState.buildAugmentedWriterCheck at hIn ⊢; dsimp only at hIn ⊢
  set p1 := s.push _
  have h1 : ∀ y ∈ p1.1.nodes, AugNodeFamOk K cap y := push_famOk_iff.2 ⟨hs, trivial⟩
  have hInRC :
      (p1.1.buildAugmentedReadCheck (a := a) (w := w) (d_cmd + u) n advice base).1.InDag D :=
    DagState.inDag_push_prev hIn
  exact push_famOk_iff.2 ⟨buildAugmentedReadCheck_famOk hD hK hcap hInRC h1, trivial⟩

private theorem buildClockOutputs_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {x y n orig writ : ℕ} (hs : ∀ z ∈ s.nodes, AugNodeFamOk K cap z) :
    ∀ z ∈ (s.buildClockOutputs x y n orig writ).1.nodes, AugNodeFamOk K cap z := by
  unfold DagState.buildClockOutputs
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨push_famOk_iff.2 ⟨hs, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      trivial⟩, trivial⟩, trivial⟩, trivial⟩

private theorem buildEventCircuitryRaw_famOk {K : DagCache} {cap : ℕ} {s : DagState}
    {r w k t : ℕ} {L : ClockLeaves}
    (hs : ∀ y ∈ s.nodes, AugNodeFamOk K cap y) :
    ∀ y ∈ (s.buildEventCircuitryRaw r w k t L).1.nodes, AugNodeFamOk K cap y := by
  have hCL : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildCompactLookupRaw w t L).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildCompactLookupRaw; dsimp only
    exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨buildRouteValues_famOk (push_famOk_iff.2 ⟨h, trivial⟩), trivial⟩, trivial⟩, trivial⟩
  have hID : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildInstructionDecoder w).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildInstructionDecoder; dsimp only [DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  have hFR : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildFetchRowsRaw w k t L).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildFetchRowsRaw DagState.buildFetchRaw; dsimp only
    exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨hID _ (hCL _ (push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨h, trivial⟩, trivial⟩)),
        trivial⟩, trivial⟩, trivial⟩
  have hShift : ∀ (st : DagState) (rowW rows : ℕ),
      (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildShiftRows rowW (w + 1) rows).1.nodes, AugNodeFamOk K cap y :=
    fun st rowW rows h => by
      unfold DagState.buildShiftRows; dsimp only [DagState.push]
      simp only [List.mem_append, List.mem_singleton]
      intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
      exact h y hy
  have hJoin : ∀ (st : DagState) (inp rows aW bW aN bN : ℕ),
      (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildJoin inp rows aW bW aN bN).1.nodes, AugNodeFamOk K cap y :=
    fun st inp rows aW bW aN bN h => by
      unfold DagState.buildJoin
      exact push_famOk_iff.2 ⟨push_famOk_iff.2
        ⟨push_famOk_iff.2 ⟨h, trivial⟩, trivial⟩, trivial⟩
  have hPrep : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildPrepare r w k t).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildPrepare; dsimp only [DagState.buildShiftRows, DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  have hJnt : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildJointRaw r w L).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildJointRaw; dsimp only [DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  have hAF : ∀ (st : DagState) (a b c rows fN jN : ℕ),
      (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildAfterFetch a b c rows fN jN).1.nodes, AugNodeFamOk K cap y :=
    fun st a b c rows fN jN h => by
      unfold DagState.buildAfterFetch; dsimp only [DagState.push]
      simp only [List.mem_append, List.mem_singleton]
      intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
      exact h y hy
  have hRA : ∀ (st : DagState) (D w1 rows : ℕ), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildRowAux D w1 rows).1.nodes, AugNodeFamOk K cap y := fun st D w1 rows h => by
    unfold DagState.buildRowAux
    dsimp only [DagState.buildShiftRows, DagState.buildJoin, DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  have hCB : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildComparisonBankRaw r w k L).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildComparisonBankRaw; dsimp only [DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  have hER : ∀ (st : DagState), (∀ y ∈ st.nodes, AugNodeFamOk K cap y) →
      ∀ y ∈ (st.buildEmitRowRaw r w k L).1.nodes, AugNodeFamOk K cap y := fun st h => by
    unfold DagState.buildEmitRowRaw; dsimp only [DagState.push]
    simp only [List.mem_append, List.mem_singleton]
    intro y hy; repeat (rcases hy with hy | rfl; swap; trivial)
    exact h y hy
  unfold DagState.buildEventCircuitryRaw DagState.buildActionClockRaw; dsimp only
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2
    ⟨hER _ (push_famOk_iff.2 ⟨hCB _ (hJoin _ _ _ _ _ _ _ (hRA _ _ _ _
      (push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨hAF _ _ _ _ _ _ _ (hJnt _ (hFR _ (hPrep _
        (hShift s _ _ hs)))), trivial⟩, trivial⟩))), trivial⟩), trivial⟩, trivial⟩, trivial⟩

/-- Every `.pi` and `.balanced` node of `DagState.buildAugmentedGraphRaw` satisfies
`AugNodeFamOk K cap` whenever `1 ≤ cap`. -/
theorem buildAugmentedGraphRaw_fam_ok {origL writL : ClockLeaves}
    {r w n t pc adviceLen base : ℕ} {addrsSlice valsSlice : List ℕ}
    {D : AugDag} {K : DagCache} {cap : ℕ}
    (hEq : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrsSlice valsSlice).1)
    (hD : D.ChildrenEarlier) (hK : K.Valid D) (hcap : 1 ≤ cap) :
    AllNodesFamOk D K cap := by
  subst hEq
  dsimp only [DagState.buildAugmentedGraphRaw] at hD hK ⊢
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := PublicCount.writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  set y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  set nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  set p1 := DagState.empty.buildEventCircuitryRaw r W kOrig t origL
  set p2 := p1.1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrsSlice
    valsSlice p1.2
  set p3 := p2.1.1.buildEventCircuitryRaw 40 W kWriter u writL
  set p4 := p3.1.buildClockOutputs x y nReads p2.1.2 p3.2
  set p5 := p4.1.push _
  set p6 := p5.1.push _
  set p7 := p6.1.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (PublicCount.writerBase r W t)
  set p8 := p7.1.push _
  set p9 := p8.1.push _
  set p10 := p9.1.push _
  set D := p10.1.toDag p10.2
  have hIn10 : p10.1.InDag D := ⟨le_rfl, fun _ _ => rfl⟩
  have hIn9 : p9.1.InDag D := DagState.inDag_push_prev hIn10
  have hIn8 : p8.1.InDag D := DagState.inDag_push_prev hIn9
  have hIn7 : p7.1.InDag D := DagState.inDag_push_prev hIn8
  have hIn6 : p6.1.InDag D :=
    (buildAugmentedWriterCheck_extends p6.1 (a := W + 1) (w := w) (t * 3) u nReads []
      (DagWires.writerSourceExpr r W t) (PublicCount.writerBase r W t)).inDag hIn7
  have hIn5 : p5.1.InDag D := DagState.inDag_push_prev hIn6
  have hIn4 : p4.1.InDag D := DagState.inDag_push_prev hIn5
  have hIn3 : p3.1.InDag D :=
    (buildClockOutputs_extends p3.1 x y nReads p2.1.2 p3.2).inDag hIn4
  have hIn2 : p2.1.1.InDag D :=
    (buildEventCircuitryRaw_extends p2.1.1 40 W kWriter u writL).inDag hIn3
  have h1 : ∀ y ∈ p1.1.nodes, AugNodeFamOk K cap y :=
    buildEventCircuitryRaw_famOk (fun _ h => by simp [DagState.empty] at h)
  have h2 : ∀ y ∈ p2.1.1.nodes, AugNodeFamOk K cap y := by
    have hInCM : (p1.1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrsSlice
        valsSlice p1.2).1.1.InDag D := hIn2
    dsimp only [p2, DagState.buildCheckMemorySlice] at hInCM ⊢
    set a1 := p1.1.push _; set a2 := a1.1.push _
    have hA2 : ∀ y ∈ a2.1.nodes, AugNodeFamOk K cap y :=
      push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨h1, trivial⟩, trivial⟩
    have hInATC : (a2.1.buildAdviceTraceCheckSlice (W + 1) W t adviceLen base
        addrsSlice valsSlice).1.1.InDag D :=
      DagState.inDag_push_prev (DagState.inDag_push_prev (DagState.inDag_push_prev hInCM))
    have hATC := buildAdviceTraceCheckSlice_famOk hD hK hcap hInATC hA2
    exact push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨push_famOk_iff.2 ⟨hATC, trivial⟩, trivial⟩, trivial⟩
  have h3 : ∀ y ∈ p3.1.nodes, AugNodeFamOk K cap y := buildEventCircuitryRaw_famOk h2
  have h6 : ∀ y ∈ p6.1.nodes, AugNodeFamOk K cap y :=
    push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨buildClockOutputs_famOk h3, trivial⟩, trivial⟩
  have h7 : ∀ y ∈ p7.1.nodes, AugNodeFamOk K cap y :=
    buildAugmentedWriterCheck_famOk hD hK hcap hIn7 h6
  have h10 : ∀ y ∈ p10.1.nodes, AugNodeFamOk K cap y :=
    push_famOk_iff.2 ⟨push_famOk_iff.2
      ⟨push_famOk_iff.2 ⟨h7, trivial⟩, trivial⟩, trivial⟩
  intro j _ z hz
  exact h10 z (List.mem_of_getElem? hz)

end PrevPrimitives

/-! ### Section 2: `argPrevPredBounded` at fixed fallback budget -/

section ArgPrevPred

/-- Continuation frame for the 2-phase descent/unwind `argPrevPredBounded` machine. -/
inductive PredFrame where
  | shift (off : ℕ)
  | fallback (off : ℕ) (fuel c : ℕ) (steps : List PredStep) (target lo hi k : ℕ)
  | repFallback (n Ac lo hi qLo qMax : ℕ) (fuel c : ℕ) (steps : List PredStep) (target : ℕ)
  deriving DecidableEq, Inhabited

/-- Compact encoding of `PredFrame`. -/
enc_inductive ePredFrame : PredFrame where
  | shift : encNat
  | fallback : encNat, encUnary, encUnary, (encList ePredStep), encNat, encNat, encNat, encNat
  | repFallback : encNat, encNat, encNat, encNat, encNat, encNat, encUnary, encUnary,
      (encList ePredStep), encNat

attribute [nolint defsWithUnderscore] ePredFrame_toSum ePredFrame_elim

/-- Machine state for `argPrevPredBounded`: Phase 1 (`desc`) walks down a single path; Phase 2
(`unwind`) pops frames and invokes lower-budget fallbacks on `.miss`. -/
inductive PredState where
  | desc (fuel i : ℕ) (steps : List PredStep) (target lo hi k : ℕ) (frames : List PredFrame)
  | unwind (res : PrevResult) (frames : List PredFrame)
  deriving DecidableEq, Inhabited

/-- Compact encoding of `PredState`. -/
enc_inductive ePredState : PredState where
  | desc : encUnary, encUnary, (encList ePredStep), encNat, encNat, encNat, encNat,
      (encList ePredFrame)
  | unwind : ePrevResult, (encList ePredFrame)

attribute [nolint defsWithUnderscore] ePredState_toSum ePredState_elim

/-- Parameter bundle for `argPrevPredBounded`. -/
abbrev PredPar := (AugDag × DagCache) × (List Bool × ℕ × ℕ)

/-- Compact encoding of `PredPar`. -/
def ePredPar : PredPar ↪ List Bool :=
  encProd (encProd eAugDag eDagCache) (encProd (encList encBool) (encProd encUnary encUnary))

/-- Query tuple for a recursive fallback call to `argPrevPredBounded`. -/
abbrev PredQuery := (ℕ × ℕ) × (List PredStep × (ℕ × ℕ × ℕ × ℕ))

/-- Compact encoding of `PredQuery`. -/
def ePredQuery : PredQuery ↪ List Bool :=
  encProd (encProd encUnary encUnary)
    (encProd (encList ePredStep) (encProd encNat (encProd encNat (encProd encNat encNat))))

/-- Query tuple for a recursive fallback call to `replicatePrevLoopBounded` (always `lim = Ac`). -/
abbrev RepQuery :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (List PredStep × (ℕ × ℕ)))

/-- Compact encoding of `RepQuery`. -/
def eRepQuery : RepQuery ↪ List Bool :=
  encProd (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat))))
    (encProd (encProd encUnary encUnary)
      (encProd (encList ePredStep) (encProd encNat encNat)))

/-- A missing fallback means the search has exhausted its retry budget.
Such a search is inconclusive even if some copies are still eligible. -/
def predFallback {Q : Type} (lower : Option (PredPar → Q → PrevResult)) :
    PredPar → Q → PrevResult :=
  lower.getD fun _ _ => .unknown

/-- One step of the 2-phase `argPrevPredBounded` machine, parameterized by optional lower-budget
fallback evaluators `(lowerPred, lowerRep)`. -/
def predMachineStep
    (lowerPred : Option (PredPar → PredQuery → PrevResult))
    (lowerRep : Option (PredPar → RepQuery → PrevResult))
    (par : PredPar) (st : PredState) : PredState :=
  let D := (Prod.fst ∘ Prod.fst) par
  let K := (Prod.snd ∘ Prod.fst) par
  let AG := (Prod.fst ∘ Prod.snd) par
  let outSteps := (Prod.fst ∘ Prod.snd ∘ Prod.snd) par
  let outFuel := (Prod.snd ∘ Prod.snd ∘ Prod.snd) par
  match st with
  | .unwind res [] => .unwind res []
  | .unwind res (fr :: frames) =>
    match fr with
    | .shift off => .unwind (res.shift off) frames
    | .fallback off fuel c steps target lo hi k =>
      match res with
      | .hit j => .unwind (.hit (off + j)) frames
      | .unknown => .unwind .unknown frames
      | .miss =>
        .unwind (predFallback lowerPred par ((fuel, c), (steps, (target, lo, hi, k)))) frames
    | .repFallback n Ac lo hi qLo qMax fuel c steps target =>
      match res with
      | .hit j => .unwind (.hit (qMax * Ac + j)) frames
      | .unknown => .unwind .unknown frames
      | .miss =>
        .unwind (predFallback lowerRep par
          ((n, Ac, lo, hi, qLo), ((fuel, c), (steps, (target, qMax - 1))))) frames
  | .desc 0 _ _ _ _ _ _ frames => .unwind .unknown frames
  | .desc (f + 1) i steps target lo hi k frames =>
    if k = 0 ∨ hi ≤ lo then .unwind .miss frames
    else match D.nodes[i]? with
    | none | some (.wire ..) | some (.subst ..) => .unwind .miss frames
    | some (.leaf n cd) =>
      .unwind (PrevResult.ofOption (listPrevIdx (argWires cd)
        (fun u => decide (u < n) && evalPredBounded D K outSteps outFuel steps target u) k)) frames
    | some (.gen n fam t) =>
      .unwind (PrevResult.ofOption (listPrevIdx (argWires (DagCodeFamily.member fam t))
        (fun u => decide (u < n) && evalPredBounded D K outSteps outFuel steps target u) k)) frames
    | some (.append _ c d) =>
      let Ac := K.arity c
      if k ≤ Ac then .desc f c steps target lo hi k frames
      else
        let fr := if Ac = 0 then .shift 0 else .fallback Ac f c steps target lo hi Ac
        .desc f d steps target lo hi (k - Ac) (fr :: frames)
    | some (.parallel n _ a b) =>
      let Aa := K.arity a
      if k ≤ Aa ∨ hi ≤ n then .desc f a steps target lo (min hi n) (min k Aa) frames
      else
        let fr := if n ≤ lo then .shift Aa else .fallback Aa f a steps target lo (min hi n) Aa
        .desc f b (.shift n :: steps) target (lo - n) (hi - n) (k - Aa) (fr :: frames)
    | some (.comp n d c) =>
      let Ac := K.arity c
      if k ≤ Ac ∨ AG.getD c false then .desc f c steps target lo hi (min k Ac) frames
      else
        let sup := D.childSupportImage K c lo hi
        let fr := if Ac = 0 then .shift 0 else .fallback Ac f c steps target lo hi Ac
        if sup.2 ≤ sup.1 then
          if f = 0 then .unwind .unknown (fr :: frames) else .unwind .miss (fr :: frames)
        else .desc f d (.out c (some n) :: steps) target sup.1 sup.2 (k - Ac) (fr :: frames)
    | some (.replicate n m c) =>
      let Ac := K.arity c
      if Ac = 0 ∨ m = 0 ∨ n = 0 then .unwind .miss frames
      else
        let qLo := lo / n
        let qHi := min m ((hi + n - 1) / n)
        if qHi ≤ qLo then .unwind .miss frames
        else
          let qMax := min (qHi - 1) ((k - 1) / Ac)
          if qMax < qLo then .unwind .miss frames
          else
            let lim := min Ac (k - qMax * Ac)
            let lo' := if qMax = qLo then lo - qMax * n else 0
            let hi' := min n (hi - qMax * n)
            let fr := if qMax ≤ qLo then .shift (qMax * Ac)
              else .repFallback n Ac lo hi qLo qMax f c steps target
            .desc f c (.shift (qMax * n) :: steps) target lo' hi' lim (fr :: frames)
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unwind .unknown frames

/-- Run the 2-phase `argPrevPredBounded` machine for `2 * fuel + 1` steps. -/
def predRunWith
    (lowerPred : Option (PredPar → PredQuery → PrevResult))
    (lowerRep : Option (PredPar → RepQuery → PrevResult))
    (par : PredPar) (q : PredQuery) : PrevResult :=
  let ((fuel, node), steps, target, lo, hi, limit) := q
  let st := (predMachineStep lowerPred lowerRep par)^[2 * fuel + 1]
    (.desc fuel node steps target lo hi limit [])
  match st with
  | .unwind res [] => res
  | _ => .unknown

/-- Search the last eligible copy first. Only a miss with an earlier eligible copy
uses the lower-budget evaluator. -/
def repRunWith (search : PredPar → PredQuery → PrevResult)
    (retry : PredPar → RepQuery → PrevResult) (par : PredPar) (rq : RepQuery) : PrevResult :=
  let (n, Ac, lo, hi, qLo) := rq.1
  let child := (Prod.fst ∘ Prod.snd) rq
  let (steps, target, q) := (Prod.snd ∘ Prod.snd) rq
  let lo' := if q = qLo then lo - q * n else 0
  let hi' := min n (hi - q * n)
  match search par (child, (.shift (q * n) :: steps, (target, lo', hi', Ac))) with
  | .hit j => .hit (q * Ac + j)
  | .unknown => .unknown
  | .miss => if q ≤ qLo then .miss else retry par (rq.1, (child, (steps, (target, q - 1))))

/-- The predicate and replication queries share a fixed fallback budget.
At budget zero an attempted retry is unknown. -/
def argPrevPredPair :
    ℕ → (PredPar → PredQuery → PrevResult) × (PredPar → RepQuery → PrevResult)
  | 0 =>
    let search := predRunWith none none
    (search, repRunWith search fun _ _ => .unknown)
  | b + 1 =>
    let (pred, rep) := argPrevPredPair b
    let search := predRunWith (some pred) (some rep)
    (search, repRunWith search rep)

/-- Bounded-step poly-time evaluator for `Dag.argPrevPredDesc` at fixed fallback budget `b`. -/
def argPrevPredBounded (b : ℕ) (D : AugDag) (K : DagCache) (AG : List Bool)
    (outSteps outFuel fuel i : ℕ) (steps : List PredStep) (target lo hi k : ℕ) : PrevResult :=
  (argPrevPredPair b).1 ((D, K), (AG, outSteps, outFuel)) ((fuel, i), (steps, (target, lo, hi, k)))

/-! #### Exact agreement of `argPrevPredBounded` with `Dag.argPrevPredDesc` -/

/-- Descending under a frame and unwinding it cost one step each. -/
private theorem pred_push_pop {step : PredState → PredState} {start child result out : PredState}
    {f : ℕ} (run : ∃ s ≤ 2 * f + 1, step^[s] child = result)
    (push : step start = child) (pop : step result = out) :
    ∃ s ≤ 2 * (f + 1) + 1, step^[s] start = out := by
  obtain ⟨s, hs, hrun⟩ := run
  exact ⟨s + 1 + 1, by omega, by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, push, hrun, pop]⟩

private theorem predRunWith_steps_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {outSteps outFuel : ℕ}
    (hOS : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps)
    (hOF : outFuel = D.nodes.length)
    {AG : List Bool} {b : ℕ}
    {lp : Option (PredPar → PredQuery → PrevResult)}
    {lr : Option (PredPar → RepQuery → PrevResult)}
    (hlp : ∀ fuel i steps target lo hi k,
      fuel ≤ D.nodes.length → i < fuel → PredStepsIn D.nodes.length steps →
      predFallback lp ((D, K), (AG, outSteps, outFuel)) ((fuel, i), (steps, (target, lo, hi, k))) =
        match (generalizing := false) b with
        | 0 => .unknown
        | t + 1 => D.argPrevPredDesc K AG outFuel fuel t i steps target lo hi k)
    (hlr : ∀ n Ac lo hi qLo fuel c steps target q,
      fuel ≤ D.nodes.length → c < fuel → PredStepsIn D.nodes.length steps →
      predFallback lr ((D, K), (AG, outSteps, outFuel))
          ((n, Ac, lo, hi, qLo), ((fuel, c), (steps, (target, q)))) =
        match (generalizing := false) b with
        | 0 => .unknown
        | t + 1 => Dag.replicatePrevLoop n Ac lo hi qLo
          (fun b' q' lo' hi' lim' =>
            D.argPrevPredDesc K AG outFuel fuel b' c (.shift (q' * n) :: steps) target
              lo' hi' lim')
          t q Ac) :
    ∀ fuel i steps target lo hi k frames,
      fuel ≤ D.nodes.length → (fuel = 0 ∨ i < fuel) → PredStepsIn D.nodes.length steps →
      ∃ s ≤ 2 * fuel + 1,
        (predMachineStep lp lr ((D, K), (AG, outSteps, outFuel)))^[s]
          (.desc fuel i steps target lo hi k frames) =
          .unwind (D.argPrevPredDesc K AG outFuel fuel b i steps target lo hi k) frames := by
  set par : PredPar := ((D, K), (AG, outSteps, outFuel))
  intro fuel
  induction fuel with
  | zero =>
    intro i steps target lo hi k frames _ _ _
    exact ⟨1, by omega, rfl⟩
  | succ f ih =>
    intro i steps target lo hi k frames hfLen hif hStIn
    -- Append, parallel and composition differ only in when the left child can be skipped.
    have pop (left off stop : ℕ) (hl : left < f) (skip : Prop) [Decidable skip]
        (fr : PredFrame) (value : PrevResult)
        (shift : skip → fr = .shift off)
        (visit : ¬skip → fr = .fallback off f left steps target lo stop off) :
        predMachineStep lp lr par (.unwind value (fr :: frames)) =
          .unwind (match value with
            | .hit j => .hit (off + j)
            | .unknown => .unknown
            | .miss => if skip then .miss else match (generalizing := false) b with
              | 0 => .unknown
              | t + 1 => D.argPrevPredDesc K AG outFuel f t left steps target lo stop off)
            frames := by
      by_cases h : skip
      · rw [shift h]
        cases value <;> simp [predMachineStep, PrevResult.shift, h]
      rw [visit h]
      cases value with
      | hit | unknown => rfl
      | miss =>
        simp only [predMachineStep, h, ↓reduceIte]
        exact congrArg (PredState.unwind · frames) (hlp f left steps target lo stop off
          (by omega) hl hStIn)
    by_cases hbase : k = 0 ∨ hi ≤ lo
    · refine ⟨1, by omega, ?_⟩
      simp [predMachineStep, Dag.argPrevPredDesc, ite_eq_left hbase]
    · cases hx : D.nodes[i]? with
      | none =>
        refine ⟨1, by omega, ?_⟩
        simp only [Function.iterate_one, predMachineStep, Function.comp_apply, par,
          Dag.argPrevPredDesc,
          ite_eq_right hbase, hx]
      | some node =>
        have hch : ∀ j ∈ node.children, j < f := fun j hj => by
          have := hD.lt hx hj; omega
        cases node with
        | wire _ _ _ | subst _ _ _ | pi _ _ _ | balanced _ _ _ _ _ | propagate _ =>
          refine ⟨1, by omega, ?_⟩
          simp [predMachineStep, par, Dag.argPrevPredDesc, ite_eq_right hbase, hx]
        | leaf n _ | gen n _ _ =>
          refine ⟨1, by omega, ?_⟩
          simp only [Function.iterate_one, predMachineStep, Function.comp_apply, par,
            Dag.argPrevPredDesc,
            ite_eq_right hbase, hx]
          congr 2
          exact listPrevIdx_congr fun u _ => by
            rw [evalPredBounded_eq hD hB hK hOS hOF steps hStIn target u]
        | append n c d =>
          have hc := hch c (by simp [DagNode.children])
          have hd := hch d (by simp [DagNode.children])
          by_cases hkA : k ≤ K.arity c
          · obtain ⟨s1, hs1, hrun1⟩ := ih c steps target lo hi k frames
              (by omega) (Or.inr hc) hStIn
            refine ⟨s1 + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply]
            simp only [predMachineStep, Function.comp_apply, par, Dag.argPrevPredDesc,
              ite_eq_right hbase, hx,
              ite_eq_left hkA]
            exact hrun1
          · set Ac := K.arity c
            set fr := if Ac = 0 then PredFrame.shift 0 else .fallback Ac f c steps target lo hi Ac
            refine pred_push_pop (ih d steps target lo hi (k - Ac) (fr :: frames)
              (by omega) (Or.inr hd) hStIn) ?_ ?_
            · simp [predMachineStep, par, ite_eq_right hbase, hx, ite_eq_right hkA, Ac, fr]
            · simp only [Dag.argPrevPredDesc, ite_eq_right hbase, hx, Ac, ite_eq_right hkA]
              exact pop c Ac hi hc (Ac = 0) fr _ (by intro h; simp [fr, h])
                (by intro h; simp [fr, h])
        | parallel n p a bNode =>
          have ha := hch a (by simp [DagNode.children])
          have hb := hch bNode (by simp [DagNode.children])
          by_cases hkA : k ≤ K.arity a ∨ hi ≤ n
          · obtain ⟨s1, hs1, hrun1⟩ := ih a steps target lo (min hi n) (min k (K.arity a))
              frames (by omega) (Or.inr ha) hStIn
            refine ⟨s1 + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply]
            simp only [predMachineStep, Function.comp_apply, par, Dag.argPrevPredDesc,
              ite_eq_right hbase, hx,
              ite_eq_left hkA]
            exact hrun1
          · set Aa := K.arity a
            set fr := if n ≤ lo then PredFrame.shift Aa
              else .fallback Aa f a steps target lo (min hi n) Aa
            refine pred_push_pop (ih bNode (.shift n :: steps) target (lo - n) (hi - n)
              (k - Aa) (fr :: frames) (by omega) (Or.inr hb)
              (predStepsIn_cons_shift hStIn)) ?_ ?_
            · simp [predMachineStep, par, ite_eq_right hbase, hx, ite_eq_right hkA, Aa, fr]
            · simp only [Dag.argPrevPredDesc, ite_eq_right hbase, hx, Aa, ite_eq_right hkA]
              exact pop a Aa (min hi n) ha (n ≤ lo) fr _ (by intro h; simp [fr, h])
                (by intro h; simp [fr, h])
        | comp n d c =>
          have hc := hch c (by simp [DagNode.children])
          have hd := hch d (by simp [DagNode.children])
          by_cases hkA : k ≤ K.arity c ∨ AG.getD c false = true
          · obtain ⟨s1, hs1, hrun1⟩ := ih c steps target lo hi (min k (K.arity c))
              frames (by omega) (Or.inr hc) hStIn
            refine ⟨s1 + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply]
            simp only [predMachineStep, Function.comp_apply, par, Dag.argPrevPredDesc,
              ite_eq_right hbase, hx,
              ite_eq_left hkA]
            exact hrun1
          · set Ac := K.arity c
            set sup := D.childSupportImage K c lo hi
            set fr := if Ac = 0 then PredFrame.shift 0 else .fallback Ac f c steps target lo hi Ac
            have hrunD : ∃ s1 ≤ 2 * f + 2,
                (predMachineStep lp lr ((D, K), (AG, outSteps, outFuel)))^[s1]
                  (.desc (f + 1) i steps target lo hi k frames) =
                  .unwind (D.argPrevPredDesc K AG outFuel f b d (.out c (some n) :: steps) target
                    sup.1 sup.2 (k - Ac)) (fr :: frames) := by
              by_cases hsup : sup.2 ≤ sup.1
              · refine ⟨1, by omega, ?_⟩
                rw [Function.iterate_one]
                simp only [predMachineStep, Function.comp_apply, ite_eq_right hbase, hx,
                  ite_eq_right hkA,
                  Ac, sup, fr, ite_eq_left hsup]
                cases f with
                | zero => simp [Dag.argPrevPredDesc]
                | succ f' =>
                  have hcond : k - K.arity c = 0 ∨
                      (D.childSupportImage K c lo hi).2 ≤ (D.childSupportImage K c lo hi).1 :=
                    Or.inr hsup
                  simp only [Dag.argPrevPredDesc, ite_eq_left hcond, Nat.succ_ne_zero, ↓reduceIte]
              · obtain ⟨s0, hs0, hrun0⟩ := ih d (.out c (some n) :: steps) target sup.1 sup.2
                  (k - Ac) (fr :: frames) (by omega) (Or.inr hd)
                  (predStepsIn_cons_out (by omega) hStIn)
                refine ⟨s0 + 1, by omega, ?_⟩
                rw [Function.iterate_succ_apply]
                simp only [predMachineStep, Function.comp_apply, ite_eq_right hbase, hx,
                  ite_eq_right hkA,
                  Ac, sup, fr, ite_eq_right hsup]
                exact hrun0
            obtain ⟨s, hs, run⟩ := hrunD
            refine ⟨s + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply', run]
            simp only [Dag.argPrevPredDesc, ite_eq_right hbase, hx, Ac, ite_eq_right hkA]
            exact pop c Ac hi hc (Ac = 0) fr _ (by intro h; simp [fr, h])
              (by intro h; simp [fr, h])
        | replicate n m c =>
          have hc := hch c (by simp [DagNode.children])
          set Ac := K.arity c
          by_cases hzero : Ac = 0 ∨ m = 0 ∨ n = 0
          · refine ⟨1, by omega, ?_⟩
            simp only [Function.iterate_one, predMachineStep, Function.comp_apply, par,
              Dag.argPrevPredDesc,
              ite_eq_right hbase, hx, Ac, ite_eq_left hzero]
          · set qLo := lo / n
            set qHi := min m ((hi + n - 1) / n)
            by_cases hq1 : qHi ≤ qLo
            · refine ⟨1, by omega, ?_⟩
              simp only [Function.iterate_one, predMachineStep, Function.comp_apply, par,
                Dag.argPrevPredDesc,
                ite_eq_right hbase, hx, Ac, ite_eq_right hzero, qLo, qHi, ite_eq_left hq1]
            · set qMax := min (qHi - 1) ((k - 1) / Ac)
              by_cases hq2 : qMax < qLo
              · refine ⟨1, by omega, ?_⟩
                simp only [Function.iterate_one, predMachineStep, Function.comp_apply, par,
                  Dag.argPrevPredDesc,
                  ite_eq_right hbase, hx, Ac, ite_eq_right hzero, qLo, qHi, ite_eq_right hq1,
                  qMax, ite_eq_left hq2]
              · set lim := min Ac (k - qMax * Ac)
                set lo' := if qMax = qLo then lo - qMax * n else 0
                set hi' := min n (hi - qMax * n)
                set fr := if qMax ≤ qLo then PredFrame.shift (qMax * Ac)
                  else .repFallback n Ac lo hi qLo qMax f c steps target
                refine pred_push_pop (ih c (.shift (qMax * n) :: steps) target lo' hi' lim
                  (fr :: frames) (by omega) (Or.inr hc) (predStepsIn_cons_shift hStIn)) ?_ ?_
                · simp only [predMachineStep, Function.comp_apply, par, ite_eq_right hbase, hx, Ac,
                  ite_eq_right hzero,
                    qLo, qHi, ite_eq_right hq1, qMax, ite_eq_right hq2, lim, lo', hi', fr]
                simp only [Dag.argPrevPredDesc, ite_eq_right hbase, hx, ite_eq_right hzero,
                  ite_eq_right hq1, ite_eq_right hq2, Ac, qLo, qHi, qMax, lim]
                unfold Dag.replicatePrevLoop
                dsimp only
                cases hr : D.argPrevPredDesc K AG outFuel f b c (.shift (qMax * n) :: steps) target
                    lo' hi' lim with
                | hit _ | unknown =>
                  by_cases hqle : qMax ≤ qLo <;>
                    simp only [fr, hqle, ↓reduceIte, predMachineStep,
                      PrevResult.shift,
                      qMax, qLo, qHi, Ac]
                | miss =>
                  by_cases hqle : qMax ≤ qLo
                  · simp only [fr, hqle, ↓reduceIte, predMachineStep,
                    PrevResult.shift,
                      qMax, qLo, qHi, Ac]
                  · simp only [fr, hqle, ↓reduceIte, predMachineStep, qMax,
                    qLo, qHi, Ac]
                    exact congrArg (PredState.unwind · frames)
                      (hlr n Ac lo hi qLo f c steps target (qMax - 1) (by omega) hc hStIn)

private theorem argPrevPredPair_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {AG : List Bool} {outSteps outFuel : ℕ}
    (hOS : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps)
    (hOF : outFuel = D.nodes.length) :
    ∀ b,
      (∀ fuel i steps target lo hi k,
        fuel ≤ D.nodes.length → (fuel = 0 ∨ i < fuel) → PredStepsIn D.nodes.length steps →
        (argPrevPredPair b).1 ((D, K), (AG, outSteps, outFuel))
            ((fuel, i), (steps, (target, lo, hi, k))) =
          D.argPrevPredDesc K AG outFuel fuel b i steps target lo hi k) ∧
      (∀ n Ac lo hi qLo fuel c steps target q,
        fuel ≤ D.nodes.length → (fuel = 0 ∨ c < fuel) → PredStepsIn D.nodes.length steps →
        (argPrevPredPair b).2 ((D, K), (AG, outSteps, outFuel))
            ((n, Ac, lo, hi, qLo), ((fuel, c), (steps, (target, q)))) =
          Dag.replicatePrevLoop n Ac lo hi qLo
            (fun b' q' lo' hi' lim' =>
              D.argPrevPredDesc K AG outFuel fuel b' c (.shift (q' * n) :: steps) target
                lo' hi' lim')
            b q Ac)
  | 0 => by
    have hf0 : ∀ fuel i steps target lo hi k,
        fuel ≤ D.nodes.length → (fuel = 0 ∨ i < fuel) → PredStepsIn D.nodes.length steps →
        (argPrevPredPair 0).1 ((D, K), (AG, outSteps, outFuel))
            ((fuel, i), (steps, (target, lo, hi, k))) =
          D.argPrevPredDesc K AG outFuel fuel 0 i steps target lo hi k := by
      intro fuel i steps target lo hi k hfl hif hSt
      obtain ⟨s, hs, hrun⟩ := predRunWith_steps_eq hD hB hK hOS hOF (AG := AG) (b := 0)
        (lp := none) (lr := none) (by intros; rfl) (by intros; rfl)
        fuel i steps target lo hi k [] hfl hif hSt
      unfold argPrevPredPair predRunWith
      dsimp only
      rw [iterate_add_of_fixed _ hrun rfl hs]
    refine ⟨hf0, ?_⟩
    intro n Ac lo hi qLo fuel c steps target q hfl hcf hSt
    have h1 := hf0 fuel c (.shift (q * n) :: steps) target
      (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) Ac hfl hcf
      (predStepsIn_cons_shift hSt)
    dsimp only [argPrevPredPair] at h1
    unfold argPrevPredPair Dag.replicatePrevLoop
    dsimp only [repRunWith, Function.comp_apply]
    rw [h1]
    cases D.argPrevPredDesc K AG outFuel fuel 0 c (.shift (q * n) :: steps) target _ _ Ac <;> rfl
  | b' + 1 => by
    obtain ⟨ihF, ihR⟩ := argPrevPredPair_eq hD hB hK hOS hOF b'
    have hf1 : ∀ fuel i steps target lo hi k,
        fuel ≤ D.nodes.length → (fuel = 0 ∨ i < fuel) → PredStepsIn D.nodes.length steps →
        (argPrevPredPair (b' + 1)).1 ((D, K), (AG, outSteps, outFuel))
            ((fuel, i), (steps, (target, lo, hi, k))) =
          D.argPrevPredDesc K AG outFuel fuel (b' + 1) i steps target lo hi k := by
      intro fuel i steps target lo hi k hfl hif hSt
      obtain ⟨s, hs, hrun⟩ := predRunWith_steps_eq hD hB hK hOS hOF (AG := AG) (b := b' + 1)
        (lp := some (argPrevPredPair b').1) (lr := some (argPrevPredPair b').2)
        (fun fl i' st tg lo' hi' k' h1 h2 h3 =>
          ihF fl i' st tg lo' hi' k' h1 (Or.inr h2) h3)
        (fun n Ac lo' hi' qLo fl c' st tg q' h1 h2 h3 =>
          ihR n Ac lo' hi' qLo fl c' st tg q' h1 (Or.inr h2) h3)
        fuel i steps target lo hi k [] hfl hif hSt
      unfold argPrevPredPair predRunWith
      dsimp only
      rw [iterate_add_of_fixed _ hrun rfl hs]
    refine ⟨hf1, ?_⟩
    intro n Ac lo hi qLo fuel c steps target q hfl hcf hSt
    have h1 := hf1 fuel c (.shift (q * n) :: steps) target
      (if q = qLo then lo - q * n else 0) (min n (hi - q * n)) Ac hfl hcf
      (predStepsIn_cons_shift hSt)
    dsimp only [argPrevPredPair] at h1
    unfold argPrevPredPair Dag.replicatePrevLoop
    dsimp only [repRunWith, Function.comp_apply]
    rw [h1]
    cases D.argPrevPredDesc K AG outFuel fuel (b' + 1) c (.shift (q * n) :: steps) target _ _ Ac
    · rfl
    · split_ifs
      · rfl
      · exact ihR n Ac lo hi qLo fuel c steps target (q - 1) hfl hcf hSt
    · rfl

/-- Exact agreement of `argPrevPredBounded` with `Dag.argPrevPredDesc` under global `outSteps`. -/
theorem argPrevPredBounded_eq {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {AG : List Bool} {outSteps outFuel b fuel i : ℕ}
    {steps : List PredStep} {target lo hi k : ℕ}
    (hOS : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps)
    (hOF : outFuel = D.nodes.length) (hfl : fuel ≤ D.nodes.length)
    (hif : fuel = 0 ∨ i < fuel) (hSt : PredStepsIn D.nodes.length steps) :
    argPrevPredBounded b D K AG outSteps outFuel fuel i steps target lo hi k =
      D.argPrevPredDesc K AG outFuel fuel b i steps target lo hi k :=
  (argPrevPredPair_eq hD hB hK hOS hOF b).1 fuel i steps target lo hi k hfl hif hSt

/-! #### Polynomial-time computability of `argPrevPredBounded` at fixed budget `b` -/

-- Leaves and generated members search the same list of argument wires.
private theorem codePrevPred_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {outSteps outFuel n target k : γ → ℕ}
    {steps : γ → List PredStep} {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hs : ComputableInPolyTime steps encIn (encList ePredStep))
    (ht : ComputableInPolyTime target encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat)
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => PrevResult.ofOption
      (listPrevIdx (argWires (cd x)) (fun u => decide (u < n x) &&
        evalPredBounded (D x) (K x) (outSteps x) (outFuel x) (steps x) (target x) u) (k x)))
      encIn ePrevResult := by
  have hp := fst encIn encNat
  have hu := snd encIn encNat
  apply prevResult_ofOption_polyTime
  refine listPrevIdx_polyTime (argWires_polyTime hcd) ?_ hk
  exact bool_and' (binary_lt' hu (hn.comp hp))
    (evalPredBounded_polyTime (hD.comp hp) (hK.comp hp) (hOS.comp hp) (hOF.comp hp)
      (hs.comp hp) (ht.comp hp) hu)

private theorem predMachineStep_polyTime
    {lp : Option (PredPar → PredQuery → PrevResult)}
    {lr : Option (PredPar → RepQuery → PrevResult)}
    (hlp : ComputableInPolyTime (fun p : PredPar × PredQuery => predFallback lp p.1 p.2)
      (encProd ePredPar ePredQuery) ePrevResult)
    (hlr : ComputableInPolyTime (fun p : PredPar × RepQuery => predFallback lr p.1 p.2)
      (encProd ePredPar eRepQuery) ePrevResult) :
    ComputableInPolyTime (fun p : PredPar × PredState => predMachineStep lp lr p.1 p.2)
      (encProd ePredPar ePredState) ePredState := by
  let enc0 := encProd ePredPar ePredState
  poly_fields ⟨hpar, hst⟩ from enc0
  poly_fields ⟨⟨hD, hK⟩, hAG, hOS, hOF⟩ := hpar
  have h := (ePredState_elim_polyTime
    (by
      let encDesc := encProd encUnary (encProd encUnary (encProd (encList ePredStep)
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat (encList ePredFrame)))))))
      let enc1 := encProd enc0 encDesc
      poly_fields ⟨hp1, hfuel, hi, hsteps, htarget, hlo, hhi, hk, hfrs⟩ from enc1
      have hD1 := hD.comp hp1; have hK1 := hK.comp hp1; have hAG1 := hAG.comp hp1
      have hOS1 := hOS.comp hp1; have hOF1 := hOF.comp hp1
      have hf := unary_sub' hfuel (const 1)
      have hUnk := ePredState_unwind_polyTime (const (encOut := ePrevResult) .unknown) hfrs
      have hMiss := ePredState_unwind_polyTime (const (encOut := ePrevResult) .miss) hfrs
      have hget := ComputableInPolyTime.getElem? (encA := eAugNode) (augDag_nodes_polyTime hD1) hi
      have hnode := optionElimPair hget hMiss
        (by
          let enc2 := encProd enc1 eAugNode
          poly_fields ⟨hp2, hx⟩ from enc2
          have hD2 := hD1.comp hp2; have hK2 := hK1.comp hp2; have hAG2 := hAG1.comp hp2
          have hOS2 := hOS1.comp hp2; have hOF2 := hOF1.comp hp2
          have hf2 := hf.comp hp2; have hst2 := hsteps.comp hp2; have htg2 := htarget.comp hp2
          have hlo2 := hlo.comp hp2; have hhi2 := hhi.comp hp2; have hk2 := hk.comp hp2
          have hfrs2 := hfrs.comp hp2
          have hMiss2 := hMiss.comp hp2; have hUnk2 := hUnk.comp hp2
          exact (eAugNodeData_elim_polyTime
            (by
              poly_fields ⟨hp, hn, hcd⟩ from encProd enc2 (encProd encNat encCode)
              have hres := codePrevPred_polyTime (hD2.comp hp) (hK2.comp hp)
                (hOS2.comp hp) (hOF2.comp hp) (hst2.comp hp) (htg2.comp hp)
                hn (hk2.comp hp) hcd
              exact ePredState_unwind_polyTime hres (hfrs2.comp hp))
            (by
              poly_fields ⟨hp, hn, hfam, ht⟩ from
                encProd enc2 (encProd encNat (encProd eAugFamily encNat))
              have hres := codePrevPred_polyTime (hD2.comp hp) (hK2.comp hp)
                (hOS2.comp hp) (hOF2.comp hp) (hst2.comp hp) (htg2.comp hp)
                hn (hk2.comp hp) (augFamily_memberCode_polyTime hfam ht)
              exact ePredState_unwind_polyTime hres (hfrs2.comp hp))
            (by
              let encC := encProd encNat (encProd encUnary encUnary)
              poly_fields ⟨hp3, hn3, hd3, hc3⟩ from encProd enc2 encC
              have hAc := dagCache_arity_polyTime (hK2.comp hp3) hc3
              have hAGc := listGetDWithInput (hAG2.comp hp3) hc3 false
              have hcond := bool_or' (binary_le' (hk2.comp hp3) hAc) hAGc
              have hbr1 := ePredState_desc_polyTime (hf2.comp hp3) hc3 (hst2.comp hp3)
                (htg2.comp hp3) (hlo2.comp hp3) (hhi2.comp hp3)
                (binary_min' (hk2.comp hp3) hAc) (hfrs2.comp hp3)
              have hsup := childSupportImage_polyTime (hD2.comp hp3) (hK2.comp hp3) hc3
                (hlo2.comp hp3) (hhi2.comp hp3)
              have hfr := ite_decide (binary_beq' hAc (const 0))
                (ePredFrame_shift_polyTime (const 0))
                (ePredFrame_fallback_polyTime hAc (hf2.comp hp3) hc3 (hst2.comp hp3)
                  (htg2.comp hp3) (hlo2.comp hp3) (hhi2.comp hp3) hAc)
              have hfrs' := cons' hfr (hfrs2.comp hp3)
              have hstepC := ePredStep_out_polyTime hc3 ((optionSome encNat).comp hn3)
              have hbr2 := ite_decide (binary_le' (snd' hsup) (fst' hsup))
                (ite_decide (prev_unary_isZero (hf2.comp hp3))
                  (ePredState_unwind_polyTime (const (encOut := ePrevResult) .unknown) hfrs')
                  (ePredState_unwind_polyTime (const (encOut := ePrevResult) .miss) hfrs'))
                (ePredState_desc_polyTime (hf2.comp hp3) hd3 (cons' hstepC (hst2.comp hp3))
                  (htg2.comp hp3) (fst' hsup) (snd' hsup) (binary_sub' (hk2.comp hp3) hAc) hfrs')
              exact hcond.ite hbr1 hbr2)
            (by
              let encA := encProd encNat (encProd encUnary encUnary)
              poly_fields ⟨hp3, _, hc3, hd3⟩ from encProd enc2 encA
              have hAc := dagCache_arity_polyTime (hK2.comp hp3) hc3
              have hbr1 := ePredState_desc_polyTime (hf2.comp hp3) hc3 (hst2.comp hp3)
                (htg2.comp hp3) (hlo2.comp hp3) (hhi2.comp hp3) (hk2.comp hp3) (hfrs2.comp hp3)
              have hfr := ite_decide (binary_beq' hAc (const 0))
                (ePredFrame_shift_polyTime (const 0))
                (ePredFrame_fallback_polyTime hAc (hf2.comp hp3) hc3 (hst2.comp hp3)
                  (htg2.comp hp3) (hlo2.comp hp3) (hhi2.comp hp3) hAc)
              have hbr2 := ePredState_desc_polyTime (hf2.comp hp3) hd3 (hst2.comp hp3)
                (htg2.comp hp3) (hlo2.comp hp3) (hhi2.comp hp3) (binary_sub' (hk2.comp hp3) hAc)
                (cons' hfr (hfrs2.comp hp3))
              exact ite_decide (binary_le' (hk2.comp hp3) hAc) hbr1 hbr2)
            (by
              let encR := encProd encNat (encProd encNat encUnary)
              poly_fields ⟨hp3, hn3, hm3, hc3⟩ from encProd enc2 encR
              have hAc := dagCache_arity_polyTime (hK2.comp hp3) hc3
              have hzero := bool_or' (binary_beq' hAc (const 0))
                (bool_or' (binary_beq' hm3 (const 0)) (binary_beq' hn3 (const 0)))
              have hqLo := binary_div' (hlo2.comp hp3) hn3
              have hqHi := binary_min' hm3
                (binary_div' (binary_sub' (binary_add' (hhi2.comp hp3) hn3) (const 1)) hn3)
              have hqMax := binary_min' (binary_sub' hqHi (const 1))
                (binary_div' (binary_sub' (hk2.comp hp3) (const 1)) hAc)
              have hlim := binary_min' hAc (binary_sub' (hk2.comp hp3) (binary_mul' hqMax hAc))
              have hlo' := ite_decide (binary_beq' hqMax hqLo)
                (binary_sub' (hlo2.comp hp3) (binary_mul' hqMax hn3)) (const 0)
              have hhi' := binary_min' hn3 (binary_sub' (hhi2.comp hp3) (binary_mul' hqMax hn3))
              have hfr := ite_decide (binary_le' hqMax hqLo)
                (ePredFrame_shift_polyTime (binary_mul' hqMax hAc))
                (ePredFrame_repFallback_polyTime hn3 hAc (hlo2.comp hp3) (hhi2.comp hp3) hqLo
                  hqMax (hf2.comp hp3) hc3 (hst2.comp hp3) (htg2.comp hp3))
              have hbr := ePredState_desc_polyTime (hf2.comp hp3) hc3
                (cons' (ePredStep_shift_polyTime (binary_mul' hqMax hn3)) (hst2.comp hp3))
                (htg2.comp hp3) hlo' hhi' hlim (cons' hfr (hfrs2.comp hp3))
              exact hzero.ite (hMiss2.comp hp3)
                (ite_decide (binary_le' hqHi hqLo) (hMiss2.comp hp3)
                  (ite_decide (binary_lt' hqMax hqLo) (hMiss2.comp hp3) hbr)))
            (by
              let encP := encProd encNat (encProd encNat (encProd encUnary encUnary))
              poly_fields ⟨hp3, hn3, _, ha3, hb3⟩ from encProd enc2 encP
              have hAa := dagCache_arity_polyTime (hK2.comp hp3) ha3
              have hcond := bool_or' (binary_le' (hk2.comp hp3) hAa)
                (binary_le' (hhi2.comp hp3) hn3)
              have hbr1 := ePredState_desc_polyTime (hf2.comp hp3) ha3 (hst2.comp hp3)
                (htg2.comp hp3) (hlo2.comp hp3) (binary_min' (hhi2.comp hp3) hn3)
                (binary_min' (hk2.comp hp3) hAa) (hfrs2.comp hp3)
              have hfr := ite_decide (binary_le' hn3 (hlo2.comp hp3))
                (ePredFrame_shift_polyTime hAa)
                (ePredFrame_fallback_polyTime hAa (hf2.comp hp3) ha3 (hst2.comp hp3)
                  (htg2.comp hp3) (hlo2.comp hp3) (binary_min' (hhi2.comp hp3) hn3) hAa)
              have hbr2 := ePredState_desc_polyTime (hf2.comp hp3) hb3
                (cons' (ePredStep_shift_polyTime hn3) (hst2.comp hp3)) (htg2.comp hp3)
                (binary_sub' (hlo2.comp hp3) hn3) (binary_sub' (hhi2.comp hp3) hn3)
                (binary_sub' (hk2.comp hp3) hAa) (cons' hfr (hfrs2.comp hp3))
              exact hcond.ite hbr1 hbr2)
            (hMiss2.comp (fst _ _))
            (hMiss2.comp (fst _ _))
            (hUnk2.comp (fst _ _))
            (hUnk2.comp (fst _ _))
            (hUnk2.comp (fst _ _))).comp (id'.prod (augNodeToData_polyTime hx)))
      exact ite_decide (prev_unary_isZero hfuel) hUnk
        ((bool_or' (binary_beq' hk (const 0)) (binary_le' hhi hlo)).ite hMiss hnode))
    (by
      let encU := encProd ePrevResult (encList ePredFrame)
      let enc1 := encProd enc0 encU
      poly_fields ⟨hp1, hres, hfrs⟩ from enc1
      have hempty := (listIsEmpty' ePredFrame).comp hfrs
      have hfr := (headD (encA := ePredFrame) (encL := encList ePredFrame) (.shift 0)).comp hfrs
      have htl := (listTail ePredFrame).comp hfrs
      have hpar1 := hpar.comp hp1
      have hpop := (ePredFrame_elim_polyTime
        (ePredState_unwind_polyTime
          (prevResult_shift_polyTime (snd enc1 encNat) (hres.comp (fst _ _)))
          (htl.comp (fst _ _)))
        (by
          let encFb := encProd encNat (encProd encUnary (encProd encUnary
            (encProd (encList ePredStep) (encProd encNat (encProd encNat
              (encProd encNat encNat))))))
          poly_fields ⟨hp3, hfb⟩ from encProd enc1 encFb
          have hoff := fst' hfb
          have hq := (fst' (snd' hfb)).prod (fst' (snd' (snd' hfb))) |>.prod
            ((fst' (snd' (snd' (snd' hfb)))).prod (snd' (snd' (snd' (snd' hfb)))))
          have hmissRes := hlp.comp ((hpar1.comp hp3).prod hq)
          exact ePredState_unwind_polyTime
            (prevResult_fallback_polyTime (hres.comp hp3) hoff hmissRes) (htl.comp hp3))
        (by
          let encRf := encProd encNat (encProd encNat (encProd encNat (encProd encNat
            (encProd encNat (encProd encNat (encProd encUnary (encProd encUnary
              (encProd (encList ePredStep) encNat))))))))
          poly_fields ⟨hp3, hn3, hAc3, hlo3, hhi3, hqLo3, hqMax3, hfl3, hc3, hst3, htg3⟩ from
            encProd enc1 encRf
          have hrq := (hn3.prod (hAc3.prod (hlo3.prod (hhi3.prod hqLo3)))).prod
            ((hfl3.prod hc3).prod (hst3.prod (htg3.prod (binary_sub' hqMax3 (const 1)))))
          have hmissRes := hlr.comp ((hpar1.comp hp3).prod hrq)
          exact ePredState_unwind_polyTime (prevResult_fallback_polyTime
            (hres.comp hp3) (binary_mul' hqMax3 hAc3) hmissRes) (htl.comp hp3))).comp
        (id'.prod hfr)
      exact hempty.ite (ePredState_unwind_polyTime hres (const [])) hpop)).comp (id'.prod hst)
  refine h.of_enc_eq fun p => ?_
  apply congrArg ePredState
  rcases p with ⟨par, st⟩
  cases st with
  | unwind res frs =>
    cases frs with
    | nil => rfl
    | cons fr tl =>
      cases fr with
      | shift off => rfl
      | _ => cases res <;> rfl
  | desc fuel i steps target lo hi k frs =>
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [ePredState_elim, ePredState_toSum, Sum.elim_inl, Function.comp_apply,
        predMachineStep, Nat.add_sub_cancel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
        Nat.succ_ne_zero, ↓reduceIte]
      cases par.1.1.nodes[i]? with
      | none => rfl
      | some node => cases node <;> rfl

/-- Size bound invariant for `PredStep`. -/
private def predStepOk (U B : ℕ) : PredStep → Prop
  | .shift off => off.size ≤ B
  | .out c lim => c ≤ U ∧ match lim with | none => True | some n => n.size ≤ B

private theorem length_ePredStep_le {U B : ℕ} {s : PredStep} (hs : predStepOk U B s) :
    (ePredStep s).length ≤ 2 * U + 2 * B + 8 := by
  rcases s with off | ⟨c, _ | n⟩ <;>
    simp only [predStepOk, ePredStep_apply, ePredStep_toSum, encSum_inl, encSum_inr,
      length_encProd, encUnary_apply, List.length_replicate, encOption_none, encOption_some,
      List.length_cons, List.length_nil, length_encNat_eq_size] at hs ⊢ <;>
    omega

/-- Size bound invariant for `PredFrame`. -/
private def predFrameOk (S U B : ℕ) : PredFrame → Prop
  | .shift off => off.size ≤ B
  | .fallback off fuel c steps target lo hi k =>
    off.size ≤ B ∧ fuel ≤ U ∧ c ≤ U ∧ steps.length ≤ S ∧
    (∀ st ∈ steps, predStepOk U B st) ∧
    target.size ≤ B ∧ lo.size ≤ B ∧ hi.size ≤ B ∧ k.size ≤ B
  | .repFallback n Ac lo hi qLo qMax fuel c steps target =>
    n.size ≤ B ∧ Ac.size ≤ B ∧ lo.size ≤ B ∧ hi.size ≤ B ∧ qLo.size ≤ B ∧
    qMax.size ≤ B ∧ (qMax * Ac).size ≤ B ∧ fuel ≤ U ∧ c ≤ U ∧ steps.length ≤ S ∧
    (∀ st ∈ steps, predStepOk U B st) ∧ target.size ≤ B

private theorem predStepOk.mono {U B₁ B₂ : ℕ} {st : PredStep}
    (h : predStepOk U B₁ st) (hB : B₁ ≤ B₂) : predStepOk U B₂ st := by
  cases st with
  | shift _ => exact h.trans hB
  | out _ lim =>
    refine ⟨h.1, ?_⟩
    cases lim with
    | none => trivial
    | some _ => exact h.2.trans hB

private theorem predFrameOk_mono {S₁ S₂ U B₁ B₂ : ℕ}
    (hS : S₁ ≤ S₂) (hB : B₁ ≤ B₂)
    {fr : PredFrame} (h : predFrameOk S₁ U B₁ fr) : predFrameOk S₂ U B₂ fr := by
  cases fr with
  | shift _ => exact h.trans hB
  | fallback _ _ _ _ _ _ _ _ =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1.trans hB, h2, h3, h4.trans hS, fun x hx => (h5 x hx).mono hB,
      h6.trans hB, h7.trans hB, h8.trans hB, h9.trans hB⟩
  | repFallback _ _ _ _ _ _ _ _ _ _ =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h6m, h7, h8, h9, h10, h11⟩
    exact ⟨h1.trans hB, h2.trans hB, h3.trans hB, h4.trans hB, h5.trans hB, h6.trans hB,
      h6m.trans hB, h7, h8, h9.trans hS, fun x hx => (h10 x hx).mono hB, h11.trans hB⟩

/-- Frames and descent states both encode the list of predicate steps in a pair. -/
private theorem length_encPredSteps_le {S U B : ℕ} {steps : List PredStep}
    (hlen : steps.length ≤ S) (hall : ∀ st ∈ steps, predStepOk U B st) :
    2 * (encList ePredStep steps).length ≤ 8 * S * (U + B + 5) := by
  have h := length_encList_le_of_forall ePredStep steps (2 * U + 2 * B + 8)
    (fun x hx => length_ePredStep_le (hall x hx))
  have bound : (encList ePredStep steps).length ≤ S * (4 * (U + B + 5)) :=
    h.trans (Nat.mul_le_mul hlen (by omega))
  exact (Nat.mul_le_mul_left 2 bound).trans_eq (by ring)

private theorem length_ePredFrame_le {S U B : ℕ} {fr : PredFrame} (h : predFrameOk S U B fr) :
    (ePredFrame fr).length ≤ 20 * U + 64 * B + 8 * S * (U + B + 5) + 40 := by
  cases fr with
  | shift off =>
    simp only [predFrameOk] at h
    enc_len [ePredFrame_apply, ePredFrame_toSum, length_encNat_eq_size]
  | fallback off fuel c steps target lo hi k =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hsl := length_encPredSteps_le h4 h5
    enc_len [ePredFrame_apply, ePredFrame_toSum, length_encNat_eq_size]
  | repFallback n Ac lo hi qLo qMax fuel c steps target =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, _, h7, h8, h9, h10, h11⟩
    have hsl := length_encPredSteps_le h9 h10
    enc_len [ePredFrame_apply, ePredFrame_toSum, length_encNat_eq_size]

/-- Invariant for `PredState` after `s` iterations of `predMachineStep`. -/
private def predStateOk (L0 s U B : ℕ) : PredState → Prop
  | .desc fuel i steps target lo hi k frs =>
    fuel ≤ U ∧ i ≤ U ∧ steps.length ≤ L0 + s ∧
    (∀ st ∈ steps, predStepOk U (B + 2 * s) st) ∧
    target.size ≤ B + 2 * s ∧ lo.size ≤ B + 2 * s ∧
    hi.size ≤ B + 2 * s ∧ k.size ≤ B + 2 * s ∧
    frs.length ≤ s ∧ (∀ fr ∈ frs, predFrameOk (L0 + s) U (B + 2 * s) fr)
  | .unwind res frs =>
    (match res with | .hit j => j.size ≤ B + 2 * s | _ => True) ∧
    frs.length ≤ s ∧ (∀ fr ∈ frs, predFrameOk (L0 + s) U (B + 2 * s) fr)

private theorem size_div_le (a b : ℕ) : (a / b).size ≤ a.size :=
  Nat.size_le_size (Nat.div_le_self a b)

private theorem size_min_le_left (a b : ℕ) : (min a b).size ≤ a.size :=
  Nat.size_le_size (Nat.min_le_left a b)

private theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size :=
  Nat.size_le_size (Nat.sub_le a b)

private theorem listPrevIdx_lt {l : List ℕ} {P : ℕ → Bool} {k j : ℕ}
    (h : listPrevIdx l P k = some j) : j < k := by
  have h1 := (listPrevIdx_eq_some_iff.1 h).1
  omega

private def predFramesHitOk (kTop : ℕ) : ℕ → List PredFrame → Prop
  | kCur, [] => kCur ≤ kTop
  | kCur, fr :: frs =>
    match fr with
    | .shift off => predFramesHitOk kTop (off + kCur) frs
    | .fallback off _ _ _ _ _ _ kFb => kFb ≤ off ∧ predFramesHitOk kTop (off + kCur) frs
    | .repFallback _ Ac _ _ _ qMax _ _ _ _ =>
      1 ≤ qMax ∧ predFramesHitOk kTop (qMax * Ac + kCur) frs

private theorem predFramesHitOk_mono {kTop k1 k2 : ℕ} {frs : List PredFrame}
    (hle : k1 ≤ k2) (h : predFramesHitOk kTop k2 frs) : predFramesHitOk kTop k1 frs := by
  induction frs generalizing k1 k2 with
  | nil => exact hle.trans h
  | cons fr tl ih =>
    cases fr with
    | shift off => exact ih (by omega) h
    | fallback off _ _ _ _ _ _ kFb => exact ⟨h.1, ih (by omega) h.2⟩
    | repFallback _ Ac _ _ _ qMax _ _ _ _ => exact ⟨h.1, ih (by omega) h.2⟩

private theorem predRunWith_hit_lt
    {lp : Option (PredPar → PredQuery → PrevResult)}
    {lr : Option (PredPar → RepQuery → PrevResult)}
    (hlp : ∀ par q j, predFallback lp par q = .hit j → j < q.2.2.2.2.2)
    (hlr : ∀ par rq j, predFallback lr par rq = .hit j → j < (rq.2.2.2.2 + 1) * rq.1.2.1) :
    ∀ par q j, predRunWith lp lr par q = .hit j → j < q.2.2.2.2.2 := by
  intro par q j hj
  set kTop := q.2.2.2.2.2
  -- A hit needs a prefix ending just after its index. Other results need no slots,
  -- but the frames must still be valid because a miss can start a fallback.
  let needed : PrevResult → ℕ
    | .hit index => index + 1
    | _ => 0
  let valid : PredState → Prop
    | .desc _ _ _ _ _ _ k frs => predFramesHitOk kTop k frs
    | .unwind res frs => predFramesHitOk kTop (needed res) frs
  have hstep : ∀ s st, valid st → valid ((predMachineStep lp lr par)^[s] st) := by
    intro s
    induction s with
    | zero => intro _ h; exact h
    | succ s ih =>
      intro st h
      rw [Function.iterate_succ_apply]
      refine ih _ ?_
      cases st with
      | unwind res frs =>
        cases frs with
        | nil => exact h
        | cons fr tl =>
          change predFramesHitOk kTop (needed res) (fr :: tl) at h
          cases fr with
          | shift off =>
            refine predFramesHitOk_mono ?_ (show predFramesHitOk kTop (off + needed res) tl from h)
            cases res <;> simp [needed, PrevResult.shift, Nat.add_assoc]
          | fallback off fuel c steps target lo hi kFb =>
            obtain ⟨hkFb, tail⟩ := h
            cases res with
            | hit => exact tail
            | unknown => exact predFramesHitOk_mono (Nat.zero_le _) tail
            | miss =>
              dsimp only [predMachineStep, Function.comp_apply, valid]
              refine predFramesHitOk_mono ?_ tail
              cases hfn : predFallback lp par ((fuel, c), (steps, (target, lo, hi, kFb))) with
              | hit idx =>
                have hlt := hlp par _ idx hfn
                dsimp only [needed] at hlt ⊢
                omega
              | miss | unknown => exact Nat.zero_le _
          | repFallback n Ac lo hi qLo qMax fuel c steps target =>
            obtain ⟨hq, tail⟩ := h
            cases res with
            | hit => exact tail
            | unknown => exact predFramesHitOk_mono (Nat.zero_le _) tail
            | miss =>
              dsimp only [predMachineStep, Function.comp_apply, valid]
              refine predFramesHitOk_mono ?_ tail
              cases hfn : predFallback lr par ((n, Ac, lo, hi, qLo),
                  ((fuel, c), (steps, (target, qMax - 1)))) with
              | hit idx =>
                have hlt := hlr par _ idx hfn
                dsimp only [needed] at hlt ⊢
                rw [Nat.sub_add_cancel hq] at hlt
                omega
              | miss | unknown => exact Nat.zero_le _
      | desc fuel i steps target lo hi k frs =>
        obtain ⟨⟨D, K⟩, AG, os, ofuel⟩ := par
        change predFramesHitOk kTop k frs at h
        have empty := predFramesHitOk_mono (Nat.zero_le _) h
        cases fuel with
        | zero => exact empty
        | succ f =>
          dsimp only [predMachineStep, Function.comp_apply]
          by_cases hbase : k = 0 ∨ hi ≤ lo
          · rw [ite_eq_left hbase]; exact empty
          · rw [ite_eq_right hbase]
            cases hx : D.nodes[i]? with
            | none => exact empty
            | some node =>
              have lookup (ws : List ℕ) (test : ℕ → Bool) :
                  valid (.unwind (PrevResult.ofOption (listPrevIdx ws test k)) frs) := by
                cases hget : listPrevIdx ws test k with
                | none => exact empty
                | some idx => exact predFramesHitOk_mono (listPrevIdx_lt hget) h
              have push (c : ℕ) (hc : K.arity c ≤ k) :
                  predFramesHitOk kTop (k - K.arity c)
                    ((if K.arity c = 0 then PredFrame.shift 0
                      else .fallback (K.arity c) f c steps target lo hi
                        (K.arity c)) :: frs) := by
                split_ifs
                · dsimp only [predFramesHitOk]
                  exact predFramesHitOk_mono (by omega) h
                · exact ⟨le_rfl, predFramesHitOk_mono (by omega) h⟩
              cases node with
              | wire | subst | pi | balanced | propagate => exact empty
              | leaf | gen => exact lookup _ _
              | append _ c d =>
                dsimp only
                split
                · exact h
                · exact push c (by omega)
              | parallel n _ a bNode =>
                dsimp only
                split
                · exact predFramesHitOk_mono (Nat.min_le_left _ _) h
                · split
                  · dsimp only [valid, predFramesHitOk]
                    exact predFramesHitOk_mono (by omega) h
                  · exact ⟨le_rfl, predFramesHitOk_mono (by omega) h⟩
              | comp n d c =>
                dsimp only
                split
                · exact predFramesHitOk_mono (Nat.min_le_left _ _) h
                · have tail := push c (by omega)
                  split
                  · split <;> exact predFramesHitOk_mono (Nat.zero_le _) tail
                  · exact tail
              | replicate n m c =>
                dsimp only
                split
                · exact empty
                · split
                  · exact empty
                  · split
                    · exact empty
                    · set Ac := K.arity c
                      set qLo := lo / n
                      set qHi := min m ((hi + n - 1) / n)
                      set qMax := min (qHi - 1) ((k - 1) / Ac)
                      have hqMul : qMax * Ac ≤ k - 1 := by
                        have hle : qMax ≤ (k - 1) / Ac := Nat.min_le_right _ _
                        exact (Nat.mul_le_mul_right Ac hle).trans (Nat.div_mul_le_self (k - 1) Ac)
                      have hsum : qMax * Ac + min Ac (k - qMax * Ac) ≤ k := by omega
                      by_cases hqle : qMax ≤ qLo
                      · rw [ite_eq_left hqle]; dsimp only [valid, predFramesHitOk]
                        exact predFramesHitOk_mono hsum h
                      · rw [ite_eq_right hqle]; dsimp only [valid, predFramesHitOk]
                        have hqPos : 1 ≤ qMax := Nat.zero_lt_of_lt (Nat.lt_of_not_le hqle)
                        exact ⟨hqPos, predFramesHitOk_mono hsum h⟩
  have hfin := hstep (2 * q.1.1 + 1)
    (.desc q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 [])
    (le_rfl : predFramesHitOk kTop kTop [])
  unfold predRunWith at hj
  dsimp only at hj
  cases hst : (predMachineStep lp lr par)^[2 * q.1.1 + 1]
      (.desc q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 []) with
  | desc _ _ _ _ _ _ _ _ => rw [hst] at hj; cases hj
  | unwind res frs =>
    rw [hst] at hj hfin
    cases frs with
    | cons _ _ => cases hj
    | nil =>
      dsimp only at hj
      rw [hj] at hfin
      exact hfin

private theorem predMachineStep_ok
    {lp : Option (PredPar → PredQuery → PrevResult)}
    {lr : Option (PredPar → RepQuery → PrevResult)}
    (hlp : ∀ par q j, predFallback lp par q = .hit j → j < q.2.2.2.2.2)
    (hlr : ∀ par rq j, predFallback lr par rq = .hit j → j < (rq.2.2.2.2 + 1) * rq.1.2.1)
    {par : PredPar} {L0 s U B : ℕ} {st : PredState}
    (hU : (encList eAugNode par.1.1.nodes).length + 4 ≤ U)
    (hB : (encList eAugNode par.1.1.nodes).length + (eDagCache par.1.2).length + 12 ≤ B)
    (hok : predStateOk L0 s U B st) :
    predStateOk L0 (s + 1) U B (predMachineStep lp lr par st) := by
  obtain ⟨⟨D, K⟩, AG, os, ofuel⟩ := par
  dsimp only at hU hB
  have hFrMono : ∀ (frs : List PredFrame),
      (∀ fr ∈ frs, predFrameOk (L0 + s) U (B + 2 * s) fr) →
      ∀ fr ∈ frs, predFrameOk (L0 + (s + 1)) U (B + 2 * (s + 1)) fr := fun frs h fr hfr =>
    predFrameOk_mono (by omega) (by omega) (h fr hfr)
  have hAritySz (c : ℕ) : (K.arity c).size ≤ B :=
    (size_dagCache_arity_le K c).trans (by omega)
  cases st with
  | unwind res frs =>
    obtain ⟨hres, hlen, hfrs⟩ := hok
    cases frs with
    | nil =>
      refine ⟨?_, by simp, by simp⟩
      cases res with
      | hit j => dsimp only at hres ⊢; omega
      | miss | unknown => trivial
    | cons fr tl =>
      obtain ⟨top, tail⟩ := List.forall_mem_cons.mp hfrs
      have htlOk := hFrMono tl tail
      have htlLen : tl.length ≤ s + 1 := by simp at hlen; omega
      have unwind (value : PrevResult) (hit : ∀ j, value = .hit j → j.size ≤ B + 2 * (s + 1)) :
          predStateOk L0 (s + 1) U B (.unwind value tl) := by
        refine ⟨?_, htlLen, htlOk⟩
        cases value with
        | hit j => exact hit j rfl
        | miss | unknown => trivial
      cases res with
      | hit j =>
        dsimp only at hres
        have shifted (off : ℕ) (hoff : off.size ≤ B + 2 * s) :
            predStateOk L0 (s + 1) U B (.unwind (.hit (off + j)) tl) := by
          refine ⟨?_, htlLen, htlOk⟩
          dsimp only
          have := size_add_le_max off j
          omega
        cases fr with
        | shift off => exact shifted off top
        | fallback off _ _ _ _ _ _ _ => exact shifted off top.1
        | repFallback _ Ac _ _ _ qMax _ _ _ _ =>
          obtain ⟨_, _, _, _, _, _, hoff, _⟩ := top
          exact shifted (qMax * Ac) hoff
      | unknown => cases fr <;> exact ⟨trivial, htlLen, htlOk⟩
      | miss =>
        cases fr with
        | shift => exact ⟨trivial, htlLen, htlOk⟩
        | fallback off fuel c steps target lo hi kFb =>
          obtain ⟨_, _, _, _, _, _, _, _, hkFb⟩ := top
          refine unwind _ fun j hj => ?_
          have hlt := hlp ((D, K), AG, os, ofuel) _ j hj
          dsimp only at hlt
          exact (Nat.size_le_size hlt.le).trans (by omega)
        | repFallback n Ac lo hi qLo qMax fuel c steps target =>
          obtain ⟨_, hAc, _, _, _, _, hqMaxAc, _⟩ := top
          refine unwind _ fun j hj => ?_
          have hlt := hlr ((D, K), AG, os, ofuel) _ j hj
          dsimp only at hlt
          have hle : (qMax - 1 + 1) * Ac ≤ qMax * Ac + Ac := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))
          have := size_add_le_max (qMax * Ac) Ac
          exact (Nat.size_le_size (hlt.le.trans hle)).trans (by omega)
  | desc fuel i steps target lo hi k frs =>
    rcases hok with ⟨hfl, hiU, hsl, hstOk, htg, hlo, hhi, hk, hfrLen, hfrs⟩
    have hstOk' : ∀ x ∈ steps, predStepOk U (B + 2 * (s + 1)) x :=
      fun x hx => (hstOk x hx).mono (by omega)
    have hfrs' := hFrMono frs hfrs
    cases fuel with
    | zero => exact ⟨trivial, by omega, hfrs'⟩
    | succ f =>
      dsimp only [predMachineStep, Function.comp_apply]
      by_cases hbase : k = 0 ∨ hi ≤ lo
      · rw [ite_eq_left hbase]; exact ⟨trivial, by omega, hfrs'⟩
      · rw [ite_eq_right hbase]
        cases hx : D.nodes[i]? with
        | none => exact ⟨trivial, by omega, hfrs'⟩
        | some node =>
          have hfields := (payload_le_length_eAugNode _).trans
            (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hx))
          have lookup (ws : List ℕ) (test : ℕ → Bool) :
              predStateOk L0 (s + 1) U B
                (.unwind (PrevResult.ofOption (listPrevIdx ws test k)) frs) := by
            refine ⟨?_, by omega, hfrs'⟩
            cases h : listPrevIdx ws test k with
            | none => trivial
            | some j =>
              have := Nat.size_le_size (listPrevIdx_lt h).le
              dsimp only [PrevResult.ofOption]
              omega
          have push (c : ℕ) (hc : c ≤ U) : ∀ fr ∈
              (if K.arity c = 0 then PredFrame.shift 0
                else .fallback (K.arity c) f c steps target lo hi (K.arity c)) :: frs,
              predFrameOk (L0 + (s + 1)) U (B + 2 * (s + 1)) fr := by
            refine List.forall_mem_cons.mpr ⟨?_, hfrs'⟩
            split_ifs
            · simp [predFrameOk]
            · have := hAritySz c
              exact ⟨by omega, by omega, hc, by omega, hstOk', by omega, by omega, by omega,
                by omega⟩
          cases node with
          | wire _ _ _ | subst _ _ _ | pi _ _ _ | balanced _ _ _ _ _ | propagate _ =>
            exact ⟨trivial, by omega, hfrs'⟩
          | leaf | gen =>
            exact lookup _ _
          | append n c d =>
            dsimp only at hfields
            have hcU : c ≤ U := by omega
            have hdU : d ≤ U := by omega
            dsimp only
            by_cases hkA : k ≤ K.arity c
            · rw [ite_eq_left hkA]
              exact ⟨by omega, hcU, by omega, hstOk', by omega, by omega, by omega, by omega,
                by omega, hfrs'⟩
            · rw [ite_eq_right hkA]
              exact ⟨by omega, hdU, by omega, hstOk', by omega, by omega, by omega,
                (size_sub_le k _).trans (by omega), by simp; omega, push c hcU⟩
          | parallel n p a bNode =>
            dsimp only at hfields
            have hnSz : n.size ≤ B := by omega
            have haU : a ≤ U := by omega
            have hbU : bNode ≤ U := by omega
            have hAaSz := hAritySz a
            dsimp only
            by_cases hkA : k ≤ K.arity a ∨ hi ≤ n
            · rw [ite_eq_left hkA]
              exact ⟨by omega, haU, by omega, hstOk', by omega, by omega,
                (size_min_le_left hi n).trans (by omega),
                (size_min_le_left k _).trans (by omega), by omega, hfrs'⟩
            · rw [ite_eq_right hkA]
              refine ⟨by omega, hbU, by simp; omega, ?_, by omega,
                (size_sub_le lo n).trans (by omega), (size_sub_le hi n).trans (by omega),
                (size_sub_le k _).trans (by omega), by simp; omega, ?_⟩
              · exact List.forall_mem_cons.mpr ⟨hnSz.trans (by omega), hstOk'⟩
              · refine List.forall_mem_cons.mpr ⟨?_, hfrs'⟩
                split_ifs
                · exact hAaSz.trans (by omega)
                · exact ⟨by omega, by omega, haU, by omega, hstOk', by omega, by omega,
                    (size_min_le_left hi n).trans (by omega), by omega⟩
          | comp n d c =>
            dsimp only at hfields
            have hnSz : n.size ≤ B := by omega
            have hdU : d ≤ U := by omega
            have hcU : c ≤ U := by omega
            dsimp only
            by_cases hkA : k ≤ K.arity c ∨ AG.getD c false = true
            · rw [ite_eq_left hkA]
              exact ⟨by omega, hcU, by omega, hstOk', by omega, by omega, by omega,
                (size_min_le_left k _).trans (by omega), by omega, hfrs'⟩
            · rw [ite_eq_right hkA]
              by_cases hsup : (D.childSupportImage K c lo hi).2 ≤
                  (D.childSupportImage K c lo hi).1
              · rw [ite_eq_left hsup]
                split <;> exact ⟨trivial, by simp; omega, push c hcU⟩
              · rw [ite_eq_right hsup]
                have hsup2 := size_childSupportImage_snd_le D K c lo hi
                have hsup1 : (D.childSupportImage K c lo hi).1.size ≤
                    (D.childSupportImage K c lo hi).2.size :=
                  Nat.size_le_size (by omega)
                refine ⟨by omega, hdU, by simp; omega, ?_, by omega, by omega, by omega,
                  (size_sub_le k _).trans (by omega), by simp; omega, ?_⟩
                · exact List.forall_mem_cons.mpr ⟨⟨hcU, by omega⟩, hstOk'⟩
                · exact push c hcU
          | replicate n m c =>
            dsimp only at hfields
            have hcU : c ≤ U := by omega
            have hAcSz := hAritySz c
            dsimp only
            split
            · exact ⟨trivial, by omega, hfrs'⟩
            · split
              · exact ⟨trivial, by omega, hfrs'⟩
              · split
                · exact ⟨trivial, by omega, hfrs'⟩
                · set Ac := K.arity c
                  set qLo := lo / n
                  set qHi := min m ((hi + n - 1) / n)
                  set qMax := min (qHi - 1) ((k - 1) / Ac)
                  have hqLoSz : qLo.size ≤ B + 2 * s := (size_div_le lo n).trans hlo
                  have hqMaxM : qMax.size ≤ m.size :=
                    (size_min_le_left (qHi - 1) _).trans
                      ((size_sub_le qHi 1).trans (size_min_le_left m _))
                  have hqMaxNSz : (qMax * n).size ≤ B + 2 * (s + 1) := by
                    have := size_mul_le qMax n; omega
                  have hqMaxAcSz : (qMax * Ac).size ≤ B + 2 * (s + 1) := by
                    have := size_mul_le qMax Ac
                    have hAcLen : Ac.size ≤ (eDagCache K).length :=
                      size_dagCache_arity_le K c
                    omega
                  refine ⟨by omega, hcU, by simp; omega, ?_, by omega, ?_, ?_, ?_,
                    by simp; omega, ?_⟩
                  · exact List.forall_mem_cons.mpr ⟨hqMaxNSz, hstOk'⟩
                  · split_ifs
                    · exact (size_sub_le lo _).trans (by omega)
                    · simp
                  · exact (size_min_le_left n _).trans (by omega)
                  · exact (size_min_le_left Ac _).trans (by omega)
                  · refine List.forall_mem_cons.mpr ⟨?_, hfrs'⟩
                    split_ifs
                    · exact hqMaxAcSz
                    · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
                        hqMaxAcSz, by omega, hcU, by omega, hstOk', by omega⟩

private theorem length_ePredState_le {L0 s U B : ℕ} {st : PredState}
    (hok : predStateOk L0 s U B st) :
    (ePredState st).length ≤
      8 * U + 16 * (B + 2 * s) + 8 * (L0 + s) * (U + (B + 2 * s) + 5) +
        s * (40 * U + 128 * (B + 2 * s) + 16 * (L0 + s) * (U + (B + 2 * s) + 5) + 82) + 40 := by
  have hFrsL : ∀ frs : List PredFrame, frs.length ≤ s →
      (∀ fr ∈ frs, predFrameOk (L0 + s) U (B + 2 * s) fr) →
      (encList ePredFrame frs).length ≤
        s * (40 * U + 128 * (B + 2 * s) + 16 * (L0 + s) * (U + (B + 2 * s) + 5) + 82) := by
    intro frs hlen hall
    have h1 := length_encList_le_of_forall ePredFrame frs
      (20 * U + 64 * (B + 2 * s) + 8 * (L0 + s) * (U + (B + 2 * s) + 5) + 40)
      (fun x hx => length_ePredFrame_le (hall x hx))
    refine h1.trans (Nat.mul_le_mul hlen ?_)
    ring_nf
    omega
  cases st with
  | unwind res frs =>
    obtain ⟨hres, hlen, hall⟩ := hok
    have hfl := hFrsL frs hlen hall
    have hresL : (ePrevResult res).length ≤ B + 2 * s + 3 := by
      cases res <;>
        simp only [ePrevResult_apply, ePrevResult_toSum, encSum_inl, encSum_inr, encUnit_apply,
          List.length_cons, List.length_nil, length_encNat_eq_size] at hres ⊢ <;>
        omega
    enc_len [ePredState_apply, ePredState_toSum]
  | desc fuel i steps target lo hi k frs =>
    rcases hok with ⟨hfl, hiU, hsl, hstOk, htg, hlo, hhi, hk, hfrLen, hall⟩
    have hfl' := hFrsL frs hfrLen hall
    have hstL := length_encPredSteps_le hsl hstOk
    enc_len [ePredState_apply, ePredState_toSum, length_encNat_eq_size]

private theorem predStepOk_of_enc_le {U B : ℕ} {s : PredStep}
    (hU : (ePredStep s).length ≤ U) (hB : (ePredStep s).length ≤ B) :
    predStepOk U B s := by
  rcases s with off | ⟨c, _ | n⟩ <;>
    simp only [predStepOk, ePredStep_apply, ePredStep_toSum, encSum_inl, encSum_inr,
      length_encProd, encUnary_apply, List.length_replicate, encOption_none, encOption_some,
      List.length_cons, List.length_nil, length_encNat_eq_size, and_true] at hU hB ⊢ <;>
    omega

/-- Every hit is in the requested prefix. This also bounds the size of the value
that can be returned to the next step of the machine. -/
private structure SearchBound {Q : Type} (enc : Q ↪ List Bool) (limit : Q → ℕ)
    (run : PredPar → Q → PrevResult) : Prop where
  time : ComputableInPolyTime (fun p : PredPar × Q => run p.1 p.2)
    (encProd ePredPar enc) ePrevResult
  hit_lt : ∀ par q j, run par q = .hit j → j < limit q

private abbrev PredBound := SearchBound ePredQuery (fun q => q.2.2.2.2.2)
private abbrev RepBound := SearchBound eRepQuery (fun q => (q.2.2.2.2 + 1) * q.1.2.1)

private theorem unknown_bound {Q : Type} {enc : Q ↪ List Bool} {limit : Q → ℕ} :
    SearchBound enc limit (fun _ _ => .unknown) :=
  ⟨const (encOut := ePrevResult) .unknown, fun _ _ _ h => by cases h⟩

private theorem predRunWith_bound
    {lp : Option (PredPar → PredQuery → PrevResult)}
    {lr : Option (PredPar → RepQuery → PrevResult)}
    (hp : PredBound (predFallback lp)) (hr : RepBound (predFallback lr)) :
    PredBound (predRunWith lp lr) := by
  refine ⟨?_, predRunWith_hit_lt hp.hit_lt hr.hit_lt⟩
  let enc0 := encProd ePredPar ePredQuery
  poly_fields ⟨hpar, ⟨hfuel, hi⟩, hsteps, htarget, hlo, hhi, hk⟩ from enc0
  have hT := unary_add' (unary_mul' (const 2) hfuel) (const 1)
  have hst0 := ePredState_desc_polyTime hfuel hi hsteps htarget hlo hhi hk (const [])
  let L0 : PredPar × PredQuery → ℕ := fun p => p.2.2.1.length
  let U : PredPar × PredQuery → ℕ := fun p =>
    (encList eAugNode p.1.1.1.nodes).length + p.2.1.1 + p.2.1.2 +
      (encList ePredStep p.2.2.1).length + 4
  let B : PredPar × PredQuery → ℕ := fun p =>
    (encList eAugNode p.1.1.1.nodes).length + (eDagCache p.1.1.2).length +
      (encList ePredStep p.2.2.1).length + p.2.2.2.1.size + p.2.2.2.2.1.size +
      p.2.2.2.2.2.1.size + p.2.2.2.2.2.2.size + 12
  let T : PredPar × PredQuery → ℕ := fun p => 2 * p.2.1.1 + 1
  have hiter := (iterateWith_spec
    (step := predMachineStep lp lr) hpar hT hst0 (predMachineStep_polyTime hp.time hr.time)
    (fun p s st => predStateOk (L0 p) s (U p) (B p) st)
    (fun p => by
      refine ⟨by dsimp only [U]; omega, by dsimp only [U]; omega, by dsimp only [L0]; omega, ?_,
        by dsimp only [B]; omega, by dsimp only [B]; omega, by dsimp only [B]; omega,
        by dsimp only [B]; omega, by simp, by simp⟩
      intro x hx
      have hxL := length_le_encList_of_mem ePredStep hx
      exact predStepOk_of_enc_le (by dsimp only [U]; omega) (by dsimp only [B]; omega))
    (fun p s st _ hok =>
      predMachineStep_ok hp.hit_lt hr.hit_lt
        (by dsimp only [U]; omega) (by dsimp only [B]; omega) hok)
    (size := fun p =>
      8 * U p + 16 * (B p + 2 * T p) + 8 * (L0 p + T p) * (U p + (B p + 2 * T p) + 5) +
        T p * (40 * U p + 128 * (B p + 2 * T p) +
          16 * (L0 p + T p) * (U p + (B p + 2 * T p) + 5) + 82) + 40)
    (by
      have hNodesPB := (augDag_nodes_polyTime (fst' (fst' hpar))).polyBounded_length
      have hKPB := (snd' (fst' hpar)).polyBounded_length
      have hfPB := hfuel.polyBounded
      have hiPB := hi.polyBounded
      have hStPB := hsteps.polyBounded_length
      have hL0PB : PolyBounded (fun p => (enc0 p).length) L0 := by
        have hlen : ComputableInPolyTime L0 enc0 encUnary := by fun_prop
        exact hlen.polyBounded
      have htgPB := (binary_size.comp htarget).polyBounded
      have hloPB := (binary_size.comp hlo).polyBounded
      have hhiPB := (binary_size.comp hhi).polyBounded
      have hkPB := (binary_size.comp hk).polyBounded
      have hUPB : PolyBounded (fun p => (enc0 p).length) U :=
        ((((hNodesPB.add hfPB).add hiPB).add hStPB)).add (PolyBounded.const 4)
      have hBPB : PolyBounded (fun p => (enc0 p).length) B :=
        (((((((hNodesPB.add hKPB).add hStPB).add htgPB).add hloPB).add hhiPB).add hkPB)).add
          (PolyBounded.const 12)
      have hTPB : PolyBounded (fun p => (enc0 p).length) T :=
        ((PolyBounded.const 2).mul hfPB).add (PolyBounded.const 1)
      have hBT := hBPB.add ((PolyBounded.const 2).mul hTPB)
      have hLT := hL0PB.add hTPB
      have hInner := (hUPB.add hBT).add (PolyBounded.const 5)
      exact (((((PolyBounded.const 8).mul hUPB).add ((PolyBounded.const 16).mul hBT)).add
        (((PolyBounded.const 8).mul hLT).mul hInner)).add
        (hTPB.mul (((((PolyBounded.const 40).mul hUPB).add ((PolyBounded.const 128).mul hBT)).add
          (((PolyBounded.const 16).mul hLT).mul hInner)).add (PolyBounded.const 82)))).add
        (PolyBounded.const 40))
    (fun p s st hs hok => by
      have hle := length_ePredState_le hok
      have hsT : s ≤ T p := hs
      have hIn : U p + (B p + 2 * s) + 5 ≤ U p + (B p + 2 * T p) + 5 := by omega
      have hM1 : 8 * (L0 p + s) * (U p + (B p + 2 * s) + 5) ≤
          8 * (L0 p + T p) * (U p + (B p + 2 * T p) + 5) :=
        Nat.mul_le_mul (by omega) hIn
      have hM2 : 16 * (L0 p + s) * (U p + (B p + 2 * s) + 5) ≤
          16 * (L0 p + T p) * (U p + (B p + 2 * T p) + 5) :=
        Nat.mul_le_mul (by omega) hIn
      have hM3 : s * (40 * U p + 128 * (B p + 2 * s) +
            16 * (L0 p + s) * (U p + (B p + 2 * s) + 5) + 82) ≤
          T p * (40 * U p + 128 * (B p + 2 * T p) +
            16 * (L0 p + T p) * (U p + (B p + 2 * T p) + 5) + 82) :=
        Nat.mul_le_mul hsT (by omega)
      omega)).1
  have hres := (ePredState_elim_polyTime
    (const (encOut := ePrevResult) .unknown)
    (by
      have hp := snd enc0 (encProd ePrevResult (encList ePredFrame))
      exact ((listIsEmpty' ePredFrame).comp (snd' hp)).ite (fst' hp)
        (const (encOut := ePrevResult) .unknown))).comp (id'.prod hiter)
  refine hres.of_enc_eq fun p => ?_
  apply congrArg ePrevResult
  dsimp only [Function.comp_apply, predRunWith]
  cases (predMachineStep lp lr p.1)^[2 * p.2.1.1 + 1]
      (.desc p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 []) with
  | desc _ _ _ _ _ _ _ _ => rfl
  | unwind res frs => cases frs <;> simp [ePredState_elim, ePredState_toSum]

private theorem repRunWith_bound {search : PredPar → PredQuery → PrevResult}
    {retry : PredPar → RepQuery → PrevResult} (hs : PredBound search) (hr : RepBound retry) :
    RepBound (repRunWith search retry) := by
  constructor
  · poly_fields ⟨hpar, block, child, steps, target, hq⟩ from encProd ePredPar eRepQuery
    poly_fields ⟨hn, hAc, hlo, hhi, hqLo⟩ := block
    have off := binary_mul' hq hn
    have hlo' := ite_decide (binary_beq' hq hqLo) (binary_sub' hlo off) (const 0)
    have hhi' := binary_min' hn (binary_sub' hhi off)
    have shifted := cons' (ePredStep_shift_polyTime off) steps
    have hcall := hs.time.comp (hpar.prod (child.prod
      (shifted.prod (target.prod (hlo'.prod (hhi'.prod hAc))))))
    have hrec := hr.time.comp (hpar.prod
      (block.prod (child.prod (steps.prod (target.prod (binary_sub' hq (const 1)))))))
    have h := prevResult_fallback_polyTime hcall (binary_mul' hq hAc)
      (ite_decide (binary_le' hq hqLo) (const .miss) hrec)
    refine h.of_enc_eq ?_
    rintro ⟨par, ⟨n, Ac, lo, hi, qLo⟩, child, steps, target, q⟩
    rfl
  · rintro par ⟨⟨n, Ac, lo, hi, qLo⟩, child, steps, target, q⟩ j hj
    dsimp only [repRunWith, Function.comp_apply] at hj ⊢
    split at hj
    · rename_i i h
      cases hj
      have hi : i < Ac := hs.hit_lt par _ i h
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hi _
    · contradiction
    · split at hj
      · contradiction
      · exact (hr.hit_lt par _ j hj).trans_le (Nat.mul_le_mul_right Ac
          (Nat.succ_le_succ (Nat.sub_le q 1)))

private theorem argPrevPredPair_polyTime_and_lt : ∀ b,
    PredBound (argPrevPredPair b).1 ∧ RepBound (argPrevPredPair b).2
  | 0 => by
    have h := predRunWith_bound (lp := none) (lr := none) unknown_bound unknown_bound
    exact ⟨h, repRunWith_bound h unknown_bound⟩
  | b + 1 => by
    obtain ⟨p, r⟩ := argPrevPredPair_polyTime_and_lt b
    have h := predRunWith_bound (lp := some (argPrevPredPair b).1)
      (lr := some (argPrevPredPair b).2) p r
    exact ⟨h, repRunWith_bound h r⟩

/-- Polynomial-time computability of `argPrevPredBounded b` for any fixed fallback budget `b`. -/
theorem argPrevPredBounded_polyTime (b : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {D : γ → AugDag} {K : γ → DagCache} {AG : γ → List Bool}
    {outSteps outFuel fuel i : γ → ℕ} {steps : γ → List PredStep}
    {target lo hi k : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (hK : ComputableInPolyTime K encIn eDagCache)
    (hAG : ComputableInPolyTime AG encIn (encList encBool))
    (hOS : ComputableInPolyTime outSteps encIn encUnary)
    (hOF : ComputableInPolyTime outFuel encIn encUnary)
    (hfuel : ComputableInPolyTime fuel encIn encUnary)
    (hiPT : ComputableInPolyTime i encIn encUnary)
    (hsteps : ComputableInPolyTime steps encIn (encList ePredStep))
    (htarget : ComputableInPolyTime target encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => argPrevPredBounded b (D x) (K x) (AG x) (outSteps x) (outFuel x) (fuel x) (i x)
        (steps x) (target x) (lo x) (hi x) (k x))
      encIn ePrevResult :=
  (argPrevPredPair_polyTime_and_lt b).1.time.comp
    (((hD.prod hK).prod (hAG.prod (hOS.prod hOF))).prod
      ((hfuel.prod hiPT).prod (hsteps.prod (htarget.prod (hlo.prod (hhi.prod hk))))))

/-- Every hit returned by `argPrevPredBounded` is strictly less than `k`. -/
theorem argPrevPredBounded_hit_lt {b : ℕ} {D : AugDag} {K : DagCache} {AG : List Bool}
    {outSteps outFuel fuel i : ℕ} {steps : List PredStep} {target lo hi k j : ℕ}
    (h : argPrevPredBounded b D K AG outSteps outFuel fuel i steps target lo hi k = .hit j) :
    j < k :=
  (argPrevPredPair_polyTime_and_lt b).1.hit_lt _ _ j h

end ArgPrevPred

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

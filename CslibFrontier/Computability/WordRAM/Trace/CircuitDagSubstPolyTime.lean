/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagExprPolyTime
import all CslibFrontier.Computability.WordRAM.Trace.BroadcastSourceCode
import all CslibFrontier.Computability.WordRAM.Trace.BatcherEqualityTail
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Polynomial-time `SubstExpr` and `AugFamily` evaluators

This module extends `CircuitDagExprPolyTime` with polynomial-time constructors and evaluators for
`SubstExpr` and `AugFamily`:

* `SubstExpr` constructors, `SubstExpr.eval`, `SubstExpr.rangeBound`, `SubstExpr.constSupport`,
  `SubstExpr.inputImage`, and capped `substCandsBounded` / `substPreimagesBounded` (exact whenever
  `s.Nondeg` and `s.substFanoutPos ≤ cap`).
* `AugFamily` constructors, `memberCode`, `sizeSum`, `outputSum`, `aritySum`, `outputsAllGates`,
  and `AugFamily.inputMembersBounded` (exact whenever `AugFamily.ValidBounds fam n m`).
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-! ### Section 1: Small combinators and `SubstExpr` constructors -/

section Helpers

variable {γ α β δ : Type} {encIn : γ ↪ List Bool}
  {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encOut : δ ↪ List Bool}

/-- Uncurried `sumElimWithInput` avoiding higher-order unification issues. -/
theorem sumElimPair {v : γ → α ⊕ β} {l : γ × α → δ} {r : γ × β → δ}
    (hv : ComputableInPolyTime v encIn (encSum encA encB))
    (hl : ComputableInPolyTime l (encProd encIn encA) encOut)
    (hr : ComputableInPolyTime r (encProd encIn encB) encOut) :
    ComputableInPolyTime (fun x => (v x).elim (fun a => l (x, a)) (fun b => r (x, b)))
      encIn encOut :=
  sumElimWithInput (left := fun x a => l (x, a)) (right := fun x b => r (x, b)) hv hl hr

/-- Boolean equality of computed Booleans. -/
theorem bool_beq' {a b : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => a x == b x) encIn encBool :=
  ha.beq hb

/-- Constant De Morgan gate constructor `(op, wires)`. -/
theorem gate_mk_polyTime (op : Circuits.Boolean.Op) {ws : γ → List ℕ}
    (hws : ComputableInPolyTime ws encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (op, ws x)) encIn encGate :=
  (const (encOut := encOp) op).prod hws

end Helpers

section SubstExprCtors

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem substExpr_inp_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.inp (f x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_inp_polyTime hf) (const []))

theorem substExpr_const_polyTime {b : γ → Bool}
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => SubstExpr.const (b x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_const_polyTime hb) (const []))

theorem substExpr_bit_polyTime {f g : γ → WireExpr} {c : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hc : ComputableInPolyTime c encIn encNat)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bit (f x) (c x) (g x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_bit_polyTime hf hc hg) (const []))

theorem substExpr_adv_polyTime {base c : γ → ℕ} {sl : γ → List ℕ} {f g : γ → WireExpr}
    (hbase : ComputableInPolyTime base encIn encNat)
    (hsl : ComputableInPolyTime sl encIn (encList encNat))
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hc : ComputableInPolyTime c encIn encNat)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.adv (base x) (sl x) (f x) (c x) (g x))
      encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_adv_polyTime hbase hsl hf hc hg) (const []))

theorem substExpr_bitLsb_polyTime {f g : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bitLsb (f x) (g x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_bitLsb_polyTime hf hg) (const []))

theorem substExpr_advLsb_polyTime {base : γ → ℕ} {sl : γ → List ℕ} {f g : γ → WireExpr}
    (hbase : ComputableInPolyTime base encIn encNat)
    (hsl : ComputableInPolyTime sl encIn (encList encNat))
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.advLsb (base x) (sl x) (f x) (g x))
      encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_advLsb_polyTime hbase hsl hf hg) (const []))

theorem substExpr_cond_polyTime {R c : γ → ℕ} {lo hi : γ → SubstExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hlo : ComputableInPolyTime lo encIn eSubstExpr)
    (hhi : ComputableInPolyTime hi encIn eSubstExpr) :
    ComputableInPolyTime (fun x => SubstExpr.cond (R x) (c x) (lo x) (hi x)) encIn eSubstExpr := by
  have h1 := substToFlat_polyTime hlo
  have h2 := substToFlat_polyTime hhi
  have hlen : ComputableInPolyTime (fun x => (substToFlat (lo x)).length) encIn encUnary := by
    fun_prop
  exact of_substToFlat_polyTime
    (cons' (eSubstTok_cond_polyTime hR hc hlen) (append' h1 h2))

theorem substExpr_bind_polyTime {s t : γ → SubstExpr}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (ht : ComputableInPolyTime t encIn eSubstExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bind (s x) (t x)) encIn eSubstExpr := by
  have h1 := substToFlat_polyTime hs
  have h2 := substToFlat_polyTime ht
  have hlen : ComputableInPolyTime (fun x => (substToFlat (s x)).length) encIn encUnary := by
    fun_prop
  exact of_substToFlat_polyTime
    (cons' (eSubstTok_bind_polyTime hlen) (append' h1 h2))

theorem substExpr_comp_polyTime {t : γ → SubstExpr} {g : γ → WireExpr}
    (ht : ComputableInPolyTime t encIn eSubstExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.comp (t x) (g x)) encIn eSubstExpr :=
  substExpr_bind_polyTime (substExpr_inp_polyTime hg) ht

end SubstExprCtors

/-! ### Section 2: `SubstTok` size measure and stack evaluators -/

/-- Linear size budget for a single `SubstTok`. -/
private def substTokBits : SubstTok → ℕ
  | .inp f => (eWireExpr f).length + 4
  | .const _ => 4
  | .bit f c g => (eWireExpr f).length + c.size + (eWireExpr g).length + 4
  | .adv base sl f c g =>
    base.size + (encList encNat sl).length + (eWireExpr f).length + c.size +
      (eWireExpr g).length + 4
  | .bitLsb f g => (eWireExpr f).length + (eWireExpr g).length + 4
  | .advLsb base sl f g =>
    base.size + (encList encNat sl).length + (eWireExpr f).length + (eWireExpr g).length + 4
  | .cond R c loSz => R.size + c.size + loSz + 4
  | .bind sSz => sSz + 4

private theorem substTokBits_le_len (t : SubstTok) :
    substTokBits t ≤ (eSubstTok t).length + 4 := by
  cases t <;>
    simp only [substTokBits, eSubstTok_apply, eSubstTok_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd, length_encNat_eq_size, encUnary_apply,
      List.length_replicate] <;>
    omega

private theorem substTokBits_mem_le {toks : List SubstTok} {t : SubstTok} (ht : t ∈ toks) :
    substTokBits t ≤ (encList eSubstTok toks).length + 4 :=
  (substTokBits_le_len t).trans (Nat.add_le_add_right (length_le_encList_of_mem eSubstTok ht) 4)

/-! #### `SubstExpr.eval` stack evaluator -/

/-- Control command for stack evaluation of a flattened `SubstExpr`. -/
inductive SEvalCmd where
  | eval (pos j : ℕ)
  | bindRight (pos : ℕ)
  deriving DecidableEq, Inhabited

enc_inductive eSEvalCmd : SEvalCmd where
  | eval : encUnary, encNat
  | bindRight : encUnary

attribute [nolint defsWithUnderscore] eSEvalCmd_toSum eSEvalCmd_elim

/-- One stack-machine step for `SubstExpr.eval`. -/
def sEvalStep (toks : List SubstTok) :
    List SEvalCmd × List (ℕ ⊕ Bool) → List SEvalCmd × List (ℕ ⊕ Bool)
  | ([], vs) => ([], vs)
  | (.eval pos j :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, .inr false :: vs)
    | some (.inp f) => (cs, .inl (f.eval j) :: vs)
    | some (.const b) => (cs, .inr b :: vs)
    | some (.bit f c g) => (cs, .inr ((f.eval j).testBit (c - g.eval j)) :: vs)
    | some (.adv base sl f c g) =>
      (cs, .inr ((sl.getD (f.eval j - base) 0).testBit (c - g.eval j)) :: vs)
    | some (.bitLsb f g) => (cs, .inr ((f.eval j).testBit (g.eval j)) :: vs)
    | some (.advLsb base sl f g) =>
      (cs, .inr ((sl.getD (f.eval j - base) 0).testBit (g.eval j)) :: vs)
    | some (.cond R c loSz) =>
      if j % R < c then (.eval (pos + 1) j :: cs, vs)
      else (.eval (pos + 1 + loSz) (j - c) :: cs, vs)
    | some (.bind sSz) => (.eval (pos + 1) j :: .bindRight (pos + 1 + sSz) :: cs, vs)
  | (.bindRight pos :: cs, .inl p :: vs) => (.eval pos p :: cs, vs)
  | (.bindRight _ :: cs, .inr b :: vs) => (cs, .inr b :: vs)
  | (.bindRight _ :: cs, []) => (cs, [])

/-- Stack-machine evaluation of `SubstExpr.eval` starting at token `pos`. -/
def sEvalRun (toks : List SubstTok) (pos j : ℕ) : ℕ ⊕ Bool :=
  (((sEvalStep toks)^[3 * toks.length] ([.eval pos j], [])).2).headD (.inr false)

private def sEvalCmdOk (P B : ℕ) : SEvalCmd → Prop
  | .eval pos j => pos ≤ P ∧ j.size ≤ B
  | .bindRight pos => pos ≤ P

private def sEvalValOk (B : ℕ) : ℕ ⊕ Bool → Prop
  | .inl p => p.size ≤ B
  | .inr _ => True

private theorem length_eSEvalCmd_le {P B : ℕ} {c : SEvalCmd} (hc : sEvalCmdOk P B c) :
    (eSEvalCmd c).length ≤ 2 * P + B + 4 := by
  cases c <;>
    simp only [sEvalCmdOk, eSEvalCmd_apply, eSEvalCmd_toSum, encSum_inl, encSum_inr,
      List.length_cons, length_encProd, encUnary_apply, List.length_replicate,
      length_encNat_eq_size] at hc ⊢ <;>
    omega

private theorem length_encSum_evalVal_le {B : ℕ} {v : ℕ ⊕ Bool} (hv : sEvalValOk B v) :
    (encSum encNat encBool v).length ≤ B + 2 := by
  cases v with
  | inl p =>
    simp only [sEvalValOk] at hv
    simp only [encSum_inl, List.length_cons, length_encNat_eq_size]
    omega
  | inr b =>
    simp only [encSum_inr, List.length_cons]
    cases b <;> simp [encBool]

private def sEvalStateOk (C V P B : ℕ) (st : List SEvalCmd × List (ℕ ⊕ Bool)) : Prop :=
  StackBounds C V (sEvalCmdOk P B) (sEvalValOk B) st

private theorem sEvalStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SEvalCmd × List (ℕ ⊕ Bool)} (h : sEvalStateOk C V P B st) :
    let L := (encList eSubstTok toks).length + 4
    let M := 3 * L * (L + 4) + 6
    sEvalStateOk (C + 1) (V + 1) (P + L) (B + M) (sEvalStep toks st) := by
  dsimp only
  set L := (encList eSubstTok toks).length + 4
  set M := 3 * L * (L + 4) + 6
  refine StackBounds.step (step := sEvalStep toks) h (Nat.le_add_right ..) ?_
    ?_ (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [sEvalCmdOk] at hc ⊢ <;> omega
  · rintro (v | b) hv
    · exact Nat.le_trans hv (Nat.le_add_right ..)
    · trivial
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos j =>
      simp only [sEvalCmdOk] at hcmd
      simp only [sEvalStep]
      cases htok : toks[pos]? with
      | none => exact push _ trivial
      | some tok =>
        have htb := substTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | inp f =>
          simp only [substTokBits] at htb
          have hwf := wireEval_size_le f j
          have hfL : (eWireExpr f).length ≤ L := by omega
          have hmul : 3 * (eWireExpr f).length * ((eWireExpr f).length + 4) ≤ 3 * L * (L + 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfL) (by omega)
          exact push (.inl (f.eval j)) (by simp only [sEvalValOk]; omega)
        | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
          exact push _ trivial
        | cond R c loSz =>
          simp only [substTokBits] at htb
          have := Nat.size_le_size (Nat.sub_le j c)
          dsimp only
          split_ifs <;>
            simp only [StackBounds, List.length_cons, List.forall_mem_cons, sEvalCmdOk] <;>
            exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, hrest⟩, hvs'⟩
        | bind sSz =>
          simp only [substTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sEvalCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, by omega, hrest⟩, hvs'⟩
    | bindRight pos =>
      simp only [sEvalCmdOk] at hcmd
      rcases vs with _ | ⟨p | b, vs⟩
      · exact pop
      · rw [List.length_cons] at hV
        simp only [List.forall_mem_cons, sEvalValOk] at hvs'
        simp only [sEvalStep, StackBounds, List.length_cons, List.forall_mem_cons, sEvalCmdOk]
        exact ⟨by omega, by omega, ⟨⟨by omega, hvs'.1⟩, hrest⟩, hvs'.2⟩
      · exact pop

private theorem sEvalStep_polyTime :
    ComputableInPolyTime
      (fun q : List SubstTok × (List SEvalCmd × List (ℕ ⊕ Bool)) => sEvalStep q.1 q.2)
      (encProd (encList eSubstTok) (encProd (encList eSEvalCmd) (encList (encSum encNat encBool))))
      (encProd (encList eSEvalCmd) (encList (encSum encNat encBool))) := by
  let encVal := encSum encNat encBool
  let encToks := encList eSubstTok
  let encSt := encProd (encList eSEvalCmd) (encList encVal)
  let encQ := encProd encToks encSt
  poly_fields ⟨htoks, hcs, hvs⟩ from encQ
  have hhd := (head? eSEvalCmd).comp hcs
  have htl := (listTail eSEvalCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eSEvalCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hj⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eSubstTok) (htoks.comp hq) hpos
      exact optionElimPair hget
        ((htl.comp hq).prod
          (cons' ((sumInr encNat encBool).comp (const false)) (hvs.comp hq)))
        (eSubstTok_elim_polyTime
          (by
            poly_fields ⟨hp, hf⟩ from encProd encE eWireExpr
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInl encNat encBool).comp (wireExpr_eval_polyTime hf (hj.comp hp)))
                (hvs.comp (hq.comp hp))))
          (by
            poly_fields ⟨hp, hb⟩ from encProd encE encBool
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInr encNat encBool).comp hb) (hvs.comp (hq.comp hp))))
          (by
            let encB := encProd eWireExpr (encProd encNat eWireExpr)
            have hp := fst encE encB
            have hf := (fst _ _).comp (snd encE encB)
            have hc := (fst _ _).comp ((snd _ _).comp (snd encE encB))
            have hg := (snd _ _).comp ((snd _ _).comp (snd encE encB))
            have hbit := binary_testBit_binary (wireExpr_eval_polyTime hf (hj.comp hp))
              (binary_sub' hc (wireExpr_eval_polyTime hg (hj.comp hp)))
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInr encNat encBool).comp hbit) (hvs.comp (hq.comp hp))))
          (by
            let encA := encProd encNat (encProd (encList encNat)
              (encProd eWireExpr (encProd encNat eWireExpr)))
            poly_fields ⟨hp, hpl⟩ from encProd encE encA
            have hbase := (fst _ _).comp hpl
            have hsl := (fst _ _).comp ((snd _ _).comp hpl)
            have hf := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpl))
            have hc := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpl)))
            have hg := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpl)))
            have hwd := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hsl
              (binary_sub' (wireExpr_eval_polyTime hf (hj.comp hp)) hbase)
            have hbit := binary_testBit_binary hwd
              (binary_sub' hc (wireExpr_eval_polyTime hg (hj.comp hp)))
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInr encNat encBool).comp hbit) (hvs.comp (hq.comp hp))))
          (by
            let encB := encProd eWireExpr eWireExpr
            have hp := fst encE encB
            have hf := (fst _ _).comp (snd encE encB)
            have hg := (snd _ _).comp (snd encE encB)
            have hbit := binary_testBit_binary (wireExpr_eval_polyTime hf (hj.comp hp))
              (wireExpr_eval_polyTime hg (hj.comp hp))
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInr encNat encBool).comp hbit) (hvs.comp (hq.comp hp))))
          (by
            let encA := encProd encNat (encProd (encList encNat) (encProd eWireExpr eWireExpr))
            poly_fields ⟨hp, hpl⟩ from encProd encE encA
            have hbase := (fst _ _).comp hpl
            have hsl := (fst _ _).comp ((snd _ _).comp hpl)
            have hf := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpl))
            have hg := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpl))
            have hwd := listGetD_binary (encA := encNat) (encL := encList encNat) 0 hsl
              (binary_sub' (wireExpr_eval_polyTime hf (hj.comp hp)) hbase)
            have hbit := binary_testBit_binary hwd (wireExpr_eval_polyTime hg (hj.comp hp))
            exact (htl.comp (hq.comp hp)).prod
              (cons' ((sumInr encNat encBool).comp hbit) (hvs.comp (hq.comp hp))))
          (by
            let encC := encProd encNat (encProd encNat encUnary)
            have hp := fst encE encC
            have hR := (fst _ _).comp (snd encE encC)
            have hc := (fst _ _).comp ((snd _ _).comp (snd encE encC))
            have hlo := (snd _ _).comp ((snd _ _).comp (snd encE encC))
            have hcond := binary_lt' (binary_mod' (hj.comp hp) hR) hc
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            exact ite_decide hcond
              ((cons' (eSEvalCmd_eval_polyTime hp1 (hj.comp hp))
                (htl.comp (hq.comp hp))).prod (hvs.comp (hq.comp hp)))
              ((cons' (eSEvalCmd_eval_polyTime hp2 (binary_sub' (hj.comp hp) hc))
                (htl.comp (hq.comp hp))).prod (hvs.comp (hq.comp hp))))
          (by
            poly_fields ⟨hp, hsSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hsSz
            exact (cons' (eSEvalCmd_eval_polyTime hp1 (hj.comp hp))
              (cons' (eSEvalCmd_bindRight_polyTime hp2)
                (htl.comp (hq.comp hp)))).prod (hvs.comp (hq.comp hp)))))
    (by
      poly_fields ⟨hq, hpos⟩ from encProd encQ encUnary
      have hvh := (head? encVal).comp (hvs.comp hq)
      have hvt := (listTail encVal).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hv⟩ from encProd (encProd encQ encUnary) encVal
        exact sumElimPair hv
          (by
            poly_fields ⟨hr, hval⟩ from encProd (encProd (encProd encQ encUnary) encVal) encNat
            exact (cons' (eSEvalCmd_eval_polyTime (hpos.comp (hp.comp hr)) hval)
              (htl.comp (hq.comp (hp.comp hr)))).prod (hvt.comp (hp.comp hr)))
          (by
            poly_fields ⟨hr, hb⟩ from encProd (encProd (encProd encQ encUnary) encVal) encBool
            exact (htl.comp (hq.comp (hp.comp hr))).prod
              (cons' ((sumInr encNat encBool).comp hb) (hvt.comp (hp.comp hr)))))))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨toks, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos j =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eSEvalCmd_elim,
        eSEvalCmd_toSum, Sum.elim_inl, sEvalStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok => cases tok <;> simp [eSubstTok_elim, eSubstTok_toSum]
    | bindRight pos =>
      cases vs with
      | nil => rfl
      | cons v vs' => cases v <;> rfl

-- Substitution steps may invoke the nested wire machine.
private theorem substCost_bound (overhead : ℕ) :
    PolyBounded id (fun L => 3 * L * (L + overhead) + 6) :=
  (((PolyBounded.const 3).mul .self).mul (PolyBounded.self.add (.const overhead))).add (.const 6)

theorem sEvalRun_polyTime :
    ComputableInPolyTime (fun q : (List SubstTok × ℕ) × ℕ => sEvalRun q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eSubstTok) encUnary) encNat) (encSum encNat encBool) := by
  exact stackRun_polyTime eSubstTok eSEvalCmd (encSum encNat encBool) (.inr false) SEvalCmd.eval
    sEvalStep sEvalCmdOk sEvalValOk 1 4 4 _ (substCost_bound 4) (fun _ _ => ⟨le_rfl, le_rfl⟩)
    length_eSEvalCmd_le length_encSum_evalVal_le sEvalStep_ok
    (eSEvalCmd_eval_polyTime (fst _ _) (snd _ _)) sEvalStep_polyTime

private theorem sEvalStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (j : ℕ) (cs : List SEvalCmd) (vs : List (ℕ ⊕ Bool)) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sEvalStep toks)^[steps] (.eval pos j :: cs, vs) = (cs, s.eval j :: vs) := by
  induction s generalizing pos j cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    refine ⟨1, by simp [substToFlat], ?_⟩
    simp [sEvalStep, sub_head hsub, SubstExpr.eval]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    by_cases hc : j % R < c
    · obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) j cs vs
      refine ⟨s1 + 1, by simp [substToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [sEvalStep, h0, ite_eq_left hc, SubstExpr.eval]
      exact hr1
    · obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) (sub_right hsub) (j - c)
        cs vs
      refine ⟨s2 + 1, by simp [substToFlat]; omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one]
      simp only [sEvalStep, h0, ite_eq_right hc, SubstExpr.eval]
      exact hr2
  | bind s t ihS ihT =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihS (pos + 1) (sub_left hsub) j
      (.bindRight (pos + 1 + (substToFlat s).length) :: cs) vs
    cases hsv : s.eval j with
    | inl p =>
      obtain ⟨s2, hs2, hr2⟩ := ihT (pos + 1 + (substToFlat s).length) (sub_right hsub) p cs vs
      refine ⟨s2 + (1 + (s1 + 1)), by simp [substToFlat]; omega, ?_⟩
      simp only [Function.iterate_add_apply, Function.iterate_one, sEvalStep, h0]
      rw [hr1, hsv]
      simpa [sEvalStep, SubstExpr.eval, hsv] using hr2
    | inr b =>
      refine ⟨1 + (s1 + 1), by simp [substToFlat]; omega, ?_⟩
      simp only [Function.iterate_add_apply, Function.iterate_one, sEvalStep, h0]
      rw [hr1, hsv]
      simp [SubstExpr.eval, hsv]

theorem sEvalRun_eq (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (hlen : (substToFlat s).length ≤ toks.length) (j : ℕ) :
    sEvalRun toks pos j = s.eval j := by
  obtain ⟨steps, hsteps, hrun⟩ := sEvalStep_run toks pos s hsub j [] []
  have hfin := iterate_add_of_fixed (sEvalStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [sEvalRun, hfin]

theorem substExpr_eval_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {j : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (s x).eval (j x)) encIn (encSum encNat encBool) := by
  have h := sEvalRun_polyTime.comp (((substToFlat_polyTime hs).prod (const 0)).prod hj)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (sEvalRun_eq (substToFlat (s x)) 0 (s x) (fun k _ => by simp) le_rfl (j x)).symm

/-! #### `SubstExpr.rangeBound` stack evaluator -/

/-- Control command for stack evaluation of `SubstExpr.rangeBound`. -/
inductive SRangeCmd where
  | eval (pos n : ℕ)
  | apply (pos : ℕ)
  | maxOp
  deriving DecidableEq, Inhabited

enc_inductive eSRangeCmd : SRangeCmd where
  | eval : encUnary, encNat
  | apply : encUnary
  | maxOp

attribute [nolint defsWithUnderscore] eSRangeCmd_toSum eSRangeCmd_elim

/-- One stack-machine step for `SubstExpr.rangeBound`. -/
def sRangeStep (toks : List SubstTok) : List SRangeCmd × List ℕ → List SRangeCmd × List ℕ
  | ([], vs) => ([], vs)
  | (.eval pos n :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, 0 :: vs)
    | some (.inp f) => (cs, f.rangeBound n :: vs)
    | some (.const _) | some (.bit ..) | some (.adv ..)
    | some (.bitLsb ..) | some (.advLsb ..) => (cs, 0 :: vs)
    | some (.cond _ _ loSz) =>
      (.eval (pos + 1) n :: .eval (pos + 1 + loSz) n :: .maxOp :: cs, vs)
    | some (.bind sSz) => (.eval (pos + 1) n :: .apply (pos + 1 + sSz) :: cs, vs)
  | (.apply pos :: cs, v :: vs) => (.eval pos v :: cs, vs)
  | (.apply _ :: cs, []) => (cs, [])
  | (.maxOp :: cs, v2 :: v1 :: vs) => (cs, (max v1 v2) :: vs)
  | (.maxOp :: cs, vs) => (cs, vs)

/-- Stack-machine evaluation of `SubstExpr.rangeBound` starting at token `pos`. -/
def sRangeRun (toks : List SubstTok) (pos n : ℕ) : ℕ :=
  (((sRangeStep toks)^[3 * toks.length] ([.eval pos n], [])).2).headD 0

private def sRangeCmdOk (P B : ℕ) : SRangeCmd → Prop
  | .eval pos n => pos ≤ P ∧ n.size ≤ B
  | .apply pos => pos ≤ P
  | .maxOp => True

private theorem length_eSRangeCmd_le {P B : ℕ} {c : SRangeCmd} (hc : sRangeCmdOk P B c) :
    (eSRangeCmd c).length ≤ 2 * P + B + 4 := by
  cases c <;>
    simp only [sRangeCmdOk, eSRangeCmd_apply, eSRangeCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def sRangeStateOk (C V P B : ℕ) (st : List SRangeCmd × List ℕ) : Prop :=
  StackBounds C V (sRangeCmdOk P B) (fun v => v.size ≤ B) st

private theorem sRangeStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SRangeCmd × List ℕ} (h : sRangeStateOk C V P B st) :
    let L := (encList eSubstTok toks).length + 4
    let M := 3 * L * (L + 6) + 6
    sRangeStateOk (C + 2) (V + 1) (P + L) (B + M) (sRangeStep toks st) := by
  dsimp only
  set L := (encList eSubstTok toks).length + 4
  set M := 3 * L * (L + 6) + 6
  refine StackBounds.step (step := sRangeStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => h.trans (Nat.le_add_right ..)) (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [sRangeCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos j =>
      simp only [sRangeCmdOk] at hcmd
      simp only [sRangeStep]
      cases htok : toks[pos]? with
      | none => exact push 0 (by simp)
      | some tok =>
        have htb := substTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | inp f =>
          simp only [substTokBits] at htb
          have hwf := wireRangeBound_size_le f j
          have hfL : (eWireExpr f).length ≤ L := by omega
          have hmul : 3 * (eWireExpr f).length * ((eWireExpr f).length + 6) ≤ 3 * L * (L + 6) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfL) (by omega)
          exact push (f.rangeBound j) (by omega)
        | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
          exact push 0 (by simp)
        | cond _ _ loSz =>
          simp only [substTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sRangeCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial, hrest⟩,
            hvs'⟩
        | bind sSz =>
          simp only [substTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sRangeCmdOk]
          exact ⟨by omega, by omega, ⟨⟨by omega, by omega⟩, by omega, hrest⟩, hvs'⟩
    | apply pos =>
      simp only [sRangeCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons v vs' =>
        rw [List.length_cons] at hV
        simp only [sRangeStep, StackBounds, List.length_cons, List.forall_mem_cons, sRangeCmdOk]
        exact ⟨by omega, by omega, ⟨⟨by omega, hvs' v List.mem_cons_self⟩, hrest⟩,
          (List.forall_mem_cons.mp hvs').2⟩
    | maxOp =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        simp only [sRangeStep, StackBounds, List.length_cons, List.forall_mem_cons]
        exact ⟨by omega, by omega, hrest, by rw [max_def]; split <;> omega,
          hvs'.2.2⟩

theorem sRangeRun_size_le (toks : List SubstTok) (pos n : ℕ) :
    let L := (encList eSubstTok toks).length + 4
    (sRangeRun toks pos n).size ≤ n.size + 3 * toks.length * (3 * L * (L + 6) + 6) := by
  exact StackBounds.headD_size_le sRangeCmdOk (sRangeStep toks) 2 _ _
    (show sRangeCmdOk pos n.size (.eval pos n) from ⟨le_rfl, le_rfl⟩) (sRangeStep_ok toks) _

private theorem sRangeStep_polyTime :
    ComputableInPolyTime (fun q : List SubstTok × (List SRangeCmd × List ℕ) => sRangeStep q.1 q.2)
      (encProd (encList eSubstTok) (encProd (encList eSRangeCmd) (encList encNat)))
      (encProd (encList eSRangeCmd) (encList encNat)) := by
  let encToks := encList eSubstTok
  let encSt := encProd (encList eSRangeCmd) (encList encNat)
  let encQ := encProd encToks encSt
  poly_fields ⟨htoks, hcs, hvs⟩ from encQ
  have hhd := (head? eSRangeCmd).comp hcs
  have htl := (listTail eSRangeCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eSRangeCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hn⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eSubstTok) (htoks.comp hq) hpos
      have hzero {α : Type} (encX : α ↪ List Bool) :
          ComputableInPolyTime
            (fun p : ((List SubstTok × (List SRangeCmd × List ℕ)) × (ℕ × ℕ)) × α =>
              (p.1.1.2.1.tail, 0 :: p.1.1.2.2))
            (encProd encE encX) encSt :=
        (htl.comp (hq.comp (fst encE encX))).prod
          (cons' (const (encOut := encNat) 0) (hvs.comp (hq.comp (fst encE encX))))
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encNat) 0) (hvs.comp hq)))
        (eSubstTok_elim_polyTime
          (by
            poly_fields ⟨hp, hf⟩ from encProd encE eWireExpr
            exact (htl.comp (hq.comp hp)).prod
              (cons' (wireExpr_rangeBound_polyTime hf (hn.comp hp)) (hvs.comp (hq.comp hp))))
          (hzero encBool)
          (hzero (encProd eWireExpr (encProd encNat eWireExpr)))
          (hzero (encProd encNat (encProd (encList encNat)
            (encProd eWireExpr (encProd encNat eWireExpr)))))
          (hzero (encProd eWireExpr eWireExpr))
          (hzero (encProd encNat (encProd (encList encNat) (encProd eWireExpr eWireExpr))))
          (by
            let encC := encProd encNat (encProd encNat encUnary)
            have hp := fst encE encC
            have hlo := (snd _ _).comp ((snd _ _).comp (snd encE encC))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            exact (cons' (eSRangeCmd_eval_polyTime hp1 (hn.comp hp))
              (cons' (eSRangeCmd_eval_polyTime hp2 (hn.comp hp))
                (cons' eSRangeCmd_maxOp_polyTime (htl.comp (hq.comp hp))))).prod
              (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hsSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hsSz
            exact (cons' (eSRangeCmd_eval_polyTime hp1 (hn.comp hp))
              (cons' (eSRangeCmd_apply_polyTime hp2) (htl.comp (hq.comp hp)))).prod
              (hvs.comp (hq.comp hp)))))
    (by
      poly_fields ⟨hq, hpos⟩ from encProd encQ encUnary
      have hvh := (head? encNat).comp (hvs.comp hq)
      have hvt := (listTail encNat).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hv⟩ from encProd (encProd encQ encUnary) encNat
        exact (cons' (eSRangeCmd_eval_polyTime (hpos.comp hp) hv)
          (htl.comp (hq.comp hp))).prod (hvt.comp hp)))
    (by
      have args := snd encQ (encProd encNat encNat)
      exact (binaryStackWithInput htl hvs (binary_max' (fst' args) (snd' args))).comp
        (fst encQ encUnit)))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨toks, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos n =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eSRangeCmd_elim,
        eSRangeCmd_toSum, Sum.elim_inl, sRangeStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok => cases tok <;> simp [eSubstTok_elim, eSubstTok_toSum]
    | apply pos => cases vs <;> rfl
    | maxOp => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl

theorem sRangeRun_polyTime :
    ComputableInPolyTime (fun q : (List SubstTok × ℕ) × ℕ => sRangeRun q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eSubstTok) encUnary) encNat) encNat := by
  exact stackRun_polyTime eSubstTok eSRangeCmd encNat 0 SRangeCmd.eval sRangeStep sRangeCmdOk
    (fun B v => v.size ≤ B) 2 4 4 _ (substCost_bound 6)
    (fun _ _ => ⟨le_rfl, le_rfl⟩) length_eSRangeCmd_le
    (by intros; rw [length_encNat_eq_size]; omega) sRangeStep_ok
    (eSRangeCmd_eval_polyTime (fst _ _) (snd _ _)) sRangeStep_polyTime

private theorem sRangeStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (n : ℕ) (cs : List SRangeCmd) (vs : List ℕ) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sRangeStep toks)^[steps] (.eval pos n :: cs, vs) = (cs, s.rangeBound n :: vs) := by
  induction s generalizing pos n cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    refine ⟨1, by simp [substToFlat], ?_⟩
    simp [sRangeStep, sub_head hsub, SubstExpr.rangeBound]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) n
      (.eval (pos + 1 + (substToFlat lo).length) n :: .maxOp :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) (sub_right hsub) n
      (.maxOp :: cs) (lo.rangeBound n :: vs)
    refine ⟨1 + (s2 + (s1 + 1)), by simp [substToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, sRangeStep, h0]
    rw [hr1, hr2]
    simp [SubstExpr.rangeBound]
  | bind s t ihS ihT =>
    have h0 := sub_head hsub
    obtain ⟨s1, hs1, hr1⟩ := ihS (pos + 1) (sub_left hsub) n
      (.apply (pos + 1 + (substToFlat s).length) :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihT (pos + 1 + (substToFlat s).length) (sub_right hsub)
      (s.rangeBound n) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [substToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, sRangeStep, h0]
    rw [hr1]
    exact hr2

theorem sRangeRun_eq (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (hlen : (substToFlat s).length ≤ toks.length) (n : ℕ) :
    sRangeRun toks pos n = s.rangeBound n := by
  obtain ⟨steps, hsteps, hrun⟩ := sRangeStep_run toks pos s hsub n [] []
  have hfin := iterate_add_of_fixed (sRangeStep toks) hrun rfl (by omega : steps ≤ 3 * toks.length)
  simp [sRangeRun, hfin]

theorem substExpr_rangeBound_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {n : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (s x).rangeBound (n x)) encIn encNat := by
  have h := sRangeRun_polyTime.comp (((substToFlat_polyTime hs).prod (const 0)).prod hn)
  refine h.of_enc_eq fun x => ?_
  congr 1
  exact (sRangeRun_eq (substToFlat (s x)) 0 (s x) (fun k _ => by simp) le_rfl (n x)).symm

/-! #### `SubstExpr.constSupport` stack evaluator -/

/-- Control command for stack evaluation of `SubstExpr.constSupport`. -/
inductive SConstCmd where
  | eval (pos m : ℕ)
  | shift (c : ℕ)
  | union
  deriving DecidableEq, Inhabited

enc_inductive eSConstCmd : SConstCmd where
  | eval : encUnary, encNat
  | shift : encNat
  | union

attribute [nolint defsWithUnderscore] eSConstCmd_toSum eSConstCmd_elim

/-- One stack-machine step for `SubstExpr.constSupport`. -/
def sConstStep (par : List SubstTok × Bool) :
    List SConstCmd × List (ℕ × ℕ) → List SConstCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.eval pos m :: cs, vs) =>
    match par.1[pos]? with
    | none => (cs, (0, 0) :: vs)
    | some (.inp _) => (cs, (0, 0) :: vs)
    | some (.const b') => (cs, (if b' == par.2 then (0, m) else (0, 0)) :: vs)
    | some (.bit ..) | some (.adv ..) | some (.bitLsb ..)
    | some (.advLsb ..) | some (.bind _) => (cs, (0, m) :: vs)
    | some (.cond R c loSz) =>
      if R = 0 then
        (.eval (pos + 1) (min c m) :: .eval (pos + 1 + loSz) (m - c) ::
          .shift c :: .union :: cs, vs)
      else (cs, (0, m) :: vs)
  | (.shift c :: cs, r :: vs) => (cs, shiftInterval c r :: vs)
  | (.shift _ :: cs, []) => (cs, [])
  | (.union :: cs, r2 :: r1 :: vs) => (cs, intervalUnion r1 r2 :: vs)
  | (.union :: cs, vs) => (cs, vs)

/-- Stack-machine evaluation of `SubstExpr.constSupport`. -/
def sConstRun (toks : List SubstTok) (b : Bool) (pos m : ℕ) : ℕ × ℕ :=
  (((sConstStep (toks, b))^[4 * toks.length] ([.eval pos m], [])).2).headD (0, 0)

private def sConstCmdOk (L P B : ℕ) : SConstCmd → Prop
  | .eval pos m => pos ≤ P ∧ m.size ≤ B
  | .shift c => c.size ≤ L
  | .union => True

private theorem length_eSConstCmd_le {L P B : ℕ} {c : SConstCmd} (hc : sConstCmdOk L P B c) :
    (eSConstCmd c).length ≤ 2 * P + B + L + 4 := by
  cases c <;>
    simp only [sConstCmdOk, eSConstCmd_apply, eSConstCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def sConstStateOk (L C V P B : ℕ) (st : List SConstCmd × List (ℕ × ℕ)) : Prop :=
  StackBounds C V (sConstCmdOk L P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st

private theorem sConstStep_ok (par : List SubstTok × Bool) {C V P B : ℕ}
    {st : List SConstCmd × List (ℕ × ℕ)}
    (h : sConstStateOk ((encList eSubstTok par.1).length + 4) C V P B st) :
    let L := (encList eSubstTok par.1).length + 4
    sConstStateOk L (C + 3) (V + 1) (P + L) (B + (L + 1)) (sConstStep par st) := by
  dsimp only
  set L := (encList eSubstTok par.1).length + 4
  refine StackBounds.step (step := sConstStep par) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1.trans (Nat.le_add_right ..), h.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [sConstCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos m =>
      simp only [sConstCmdOk] at hcmd
      have full := push (0, m) (by simp; omega)
      have empty := push (0, 0) (by simp)
      simp only [sConstStep]
      cases htok : par.1[pos]? with
      | none => exact empty
      | some tok =>
        have htb := substTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | inp _ => exact empty
        | const b' =>
          dsimp only
          split
          · exact full
          · exact empty
        | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ | bind _ => exact full
        | cond R c loSz =>
          simp only [substTokBits] at htb
          dsimp only
          split
          · have := Nat.size_le_size (min_le_right c m)
            have := Nat.size_le_size (Nat.sub_le m c)
            simp only [StackBounds, List.length_cons, List.forall_mem_cons, sConstCmdOk]
            exact ⟨by omega, by omega,
              ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, trivial, hrest⟩, hvs'⟩
          · exact full
    | shift c =>
      simp only [sConstCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons r vs' =>
        rw [List.length_cons] at hV
        have hr := hvs r List.mem_cons_self
        have := size_shiftInterval_le c r
        simp only [sConstStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, (List.forall_mem_cons.mp hvs').2⟩
    | union =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        have := size_intervalUnion_le a b
        simp only [sConstStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, hvs'.2.2⟩

private theorem sConstStep_polyTime :
    ComputableInPolyTime
      (fun q : (List SubstTok × Bool) × (List SConstCmd × List (ℕ × ℕ)) => sConstStep q.1 q.2)
      (encProd (encProd (encList eSubstTok) encBool)
        (encProd (encList eSConstCmd) (encList (encProd encNat encNat))))
      (encProd (encList eSConstCmd) (encList (encProd encNat encNat))) := by
  let encInt := encProd encNat encNat
  let encPar := encProd (encList eSubstTok) encBool
  let encSt := encProd (encList eSConstCmd) (encList encInt)
  let encQ := encProd encPar encSt
  poly_fields ⟨⟨htoks, hb⟩, hcs, hvs⟩ from encQ
  have hhd := (head? eSConstCmd).comp hcs
  have htl := (listTail eSConstCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eSConstCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary encNat)
      poly_fields ⟨hq, hpos, hm⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eSubstTok) (htoks.comp hq) hpos
      have hfull {α : Type} (encX : α ↪ List Bool) :
          ComputableInPolyTime
            (fun p : (((List SubstTok × Bool) × (List SConstCmd × List (ℕ × ℕ))) × (ℕ × ℕ)) × α =>
              (p.1.1.2.1.tail, (0, p.1.2.2) :: p.1.1.2.2))
            (encProd encE encX) encSt :=
        (htl.comp (hq.comp (fst encE encX))).prod
          (cons' ((const (encOut := encNat) 0).prod (hm.comp (fst encE encX)))
            (hvs.comp (hq.comp (fst encE encX))))
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encInt) (0, 0)) (hvs.comp hq)))
        (eSubstTok_elim_polyTime
          (by
            have hp := fst encE eWireExpr
            exact (htl.comp (hq.comp hp)).prod
              (cons' (const (encOut := encInt) (0, 0)) (hvs.comp (hq.comp hp))))
          (by
            poly_fields ⟨hp, hb'⟩ from encProd encE encBool
            have hcond := bool_beq' hb' (hb.comp (hq.comp hp))
            exact (htl.comp (hq.comp hp)).prod
              (cons' (hcond.ite ((const (encOut := encNat) 0).prod (hm.comp hp))
                (const (encOut := encInt) (0, 0))) (hvs.comp (hq.comp hp))))
          (hfull (encProd eWireExpr (encProd encNat eWireExpr)))
          (hfull (encProd encNat (encProd (encList encNat)
            (encProd eWireExpr (encProd encNat eWireExpr)))))
          (hfull (encProd eWireExpr eWireExpr))
          (hfull (encProd encNat (encProd (encList encNat) (encProd eWireExpr eWireExpr))))
          (by
            let encC := encProd encNat (encProd encNat encUnary)
            have hp := fst encE encC
            have hR := (fst _ _).comp (snd encE encC)
            have hc := (fst _ _).comp ((snd _ _).comp (snd encE encC))
            have hlo := (snd _ _).comp ((snd _ _).comp (snd encE encC))
            have hR0 := binary_beq' hR (const 0)
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            exact hR0.ite
              ((cons' (eSConstCmd_eval_polyTime hp1 (binary_min' hc (hm.comp hp)))
                (cons' (eSConstCmd_eval_polyTime hp2 (binary_sub' (hm.comp hp) hc))
                  (cons' (eSConstCmd_shift_polyTime hc)
                    (cons' eSConstCmd_union_polyTime (htl.comp (hq.comp hp)))))).prod
                (hvs.comp (hq.comp hp)))
              ((htl.comp (hq.comp hp)).prod
                (cons' ((const (encOut := encNat) 0).prod (hm.comp hp))
                  (hvs.comp (hq.comp hp)))))
          (hfull encUnary)))
    (by
      have hq := fst encQ encNat
      have hp := fst (encProd encQ encNat) encInt
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (shiftInterval_polyTime (snd' hp) (snd _ _)))
    (by
      have args := snd encQ (encProd encInt encInt)
      exact (binaryStackWithInput htl hvs
        (intervalUnion_polyTime (fst' args) (snd' args))).comp (fst encQ encUnit)))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨⟨toks, b⟩, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos m =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eSConstCmd_elim,
        eSConstCmd_toSum, Sum.elim_inl, sConstStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok =>
        cases tok with
        | cond R c loSz =>
          simp only [Option.elim_some, List.tail_cons, eSubstTok_elim, eSubstTok_toSum,
            Sum.elim_inr, Sum.elim_inl, beq_iff_eq]
        | _ => simp [eSubstTok_elim, eSubstTok_toSum]
    | shift c => cases vs <;> rfl
    | union => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl

theorem sConstRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List SubstTok × Bool) × ℕ) × ℕ => sConstRun q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encList eSubstTok) encBool) encUnary) encNat)
      (encProd encNat encNat) := by
  let encInt := encProd encNat encNat
  let encPar := encProd (encList eSubstTok) encBool
  let encQ := encProd (encProd encPar encUnary) encNat
  poly_fields ⟨⟨hpar, hpos⟩, hm⟩ from encQ
  have htoks := fst' hpar
  have hsteps := unary_mul.comp ((const 4).prod ((length_list eSubstTok).comp htoks))
  have hL := htoks.polyBounded_length.add (.const 4)
  refine boundedStackRun_polyTime sConstStep hpar hsteps (eSConstCmd_eval_polyTime hpos hm)
    sConstStep_polyTime (fun q => sConstCmdOk ((encList eSubstTok q.1.1.1).length + 4))
    (fun B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 3 1
    hpos.polyBounded (polyBounded_natSize hm) hL (hL.add (.const 1)) (hL.add (.const 4))
    (fun _ => ⟨le_rfl, le_rfl⟩) ?_ intervalValueLength (fun q => sConstStep_ok q.1.1)
  intro _ P B c hc
  simpa only [one_mul, Nat.add_assoc] using length_eSConstCmd_le hc

private theorem sConstStep_run (toks : List SubstTok) (b : Bool) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (m : ℕ) (cs : List SConstCmd) (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 4 * (substToFlat s).length,
      (sConstStep (toks, b))^[steps] (.eval pos m :: cs, vs) = (cs, s.constSupport m b :: vs) := by
  induction s generalizing pos m cs vs with
  | const b' =>
    refine ⟨1, by simp [substToFlat], ?_⟩
    have h0 := sub_head hsub
    simp only [Function.iterate_one, sConstStep, h0, SubstExpr.constSupport]
    cases b' <;> cases b <;> rfl
  | inp _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    refine ⟨1, by simp [substToFlat], ?_⟩
    simp [sConstStep, sub_head hsub, SubstExpr.constSupport]
  | bind s t _ _ =>
    refine ⟨1, by simp [substToFlat]; omega, ?_⟩
    simp [sConstStep, sub_head hsub, SubstExpr.constSupport]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    cases R with
    | zero =>
      obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (min c m)
        (.eval (pos + 1 + (substToFlat lo).length) (m - c) :: .shift c :: .union :: cs) vs
      obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) (sub_right hsub) (m - c)
        (.shift c :: .union :: cs) (lo.constSupport (min c m) b :: vs)
      refine ⟨1 + (1 + (s2 + (s1 + 1))), by simp [substToFlat]; omega, ?_⟩
      simp only [Function.iterate_add_apply, Function.iterate_one, sConstStep, h0, ↓reduceIte]
      rw [hr1, hr2]
      simp [SubstExpr.constSupport]
    | succ R =>
      refine ⟨1, by simp [substToFlat]; omega, ?_⟩
      simp [sConstStep, h0, SubstExpr.constSupport]

theorem substExpr_constSupport_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {m : γ → ℕ} {b : γ → Bool}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (s x).constSupport (m x) (b x))
      encIn (encProd encNat encNat) := by
  have h := sConstRun_polyTime.comp
    ((((substToFlat_polyTime hs).prod hb).prod (const 0)).prod hm)
  refine h.of_enc_eq fun x => ?_
  congr 1
  obtain ⟨steps, hsteps, hrun⟩ := sConstStep_run (substToFlat (s x)) (b x) 0 (s x)
    (fun k _ => by simp) (m x) [] []
  have hfin := iterate_add_of_fixed (sConstStep (substToFlat (s x), b x)) hrun rfl hsteps
  simp [sConstRun, hfin]

/-! #### `SubstExpr.inputImage` stack evaluator -/

/-- Control command for stack evaluation of `SubstExpr.inputImage`. -/
inductive SImgCmd where
  | eval (pos m lo hi : ℕ)
  | shift (c : ℕ)
  | union
  | bindLeft (pos m : ℕ)
  deriving DecidableEq, Inhabited

enc_inductive eSImgCmd : SImgCmd where
  | eval : encUnary, encNat, encNat, encNat
  | shift : encNat
  | union
  | bindLeft : encUnary, encNat

attribute [nolint defsWithUnderscore] eSImgCmd_toSum eSImgCmd_elim

/-- One stack-machine step for `SubstExpr.inputImage`. -/
def sImgStep (toks : List SubstTok) :
    List SImgCmd × List (ℕ × ℕ) → List SImgCmd × List (ℕ × ℕ)
  | ([], vs) => ([], vs)
  | (.eval pos m lo hi :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, (0, 0) :: vs)
    | some (.inp f) => (cs, f.inputImage m lo hi :: vs)
    | some (.const _) | some (.bit ..) | some (.adv ..)
    | some (.bitLsb ..) | some (.advLsb ..) => (cs, (0, 0) :: vs)
    | some (.cond R c loSz) =>
      if R = 0 then
        (.eval (pos + 1) (min c m) lo hi :: .eval (pos + 1 + loSz) (m - c) lo hi ::
          .shift c :: .union :: cs, vs)
      else
        (.eval (pos + 1) m lo hi :: .eval (pos + 1 + loSz) m lo hi ::
          .shift c :: .union :: cs, vs)
    | some (.bind sSz) =>
      (.eval (pos + 1 + sSz) (sRangeRun toks (pos + 1) m) lo hi ::
        .bindLeft (pos + 1) m :: cs, vs)
  | (.shift c :: cs, r :: vs) => (cs, shiftInterval c r :: vs)
  | (.shift _ :: cs, []) => (cs, [])
  | (.union :: cs, r2 :: r1 :: vs) => (cs, intervalUnion r1 r2 :: vs)
  | (.union :: cs, vs) => (cs, vs)
  | (.bindLeft pos m :: cs, r :: vs) => (.eval pos m r.1 r.2 :: cs, vs)
  | (.bindLeft _ _ :: cs, []) => (cs, [])

/-- Stack-machine evaluation of `SubstExpr.inputImage`. -/
def sImgRun (toks : List SubstTok) (pos m lo hi : ℕ) : ℕ × ℕ :=
  (((sImgStep toks)^[4 * toks.length] ([.eval pos m lo hi], [])).2).headD (0, 0)

private def sImgCmdOk (L P B : ℕ) : SImgCmd → Prop
  | .eval pos m lo hi => pos ≤ P ∧ m.size ≤ B ∧ lo.size ≤ B ∧ hi.size ≤ B
  | .shift c => c.size ≤ L
  | .union => True
  | .bindLeft pos m => pos ≤ P ∧ m.size ≤ B

private theorem length_eSImgCmd_le {L P B : ℕ} {c : SImgCmd} (hc : sImgCmdOk L P B c) :
    (eSImgCmd c).length ≤ 2 * P + 7 * B + L + 8 := by
  cases c <;>
    simp only [sImgCmdOk, eSImgCmd_apply, eSImgCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def sImgStateOk (L C V P B : ℕ) (st : List SImgCmd × List (ℕ × ℕ)) : Prop :=
  StackBounds C V (sImgCmdOk L P B) (fun r => r.1.size ≤ B ∧ r.2.size ≤ B) st

private theorem sImgStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SImgCmd × List (ℕ × ℕ)}
    (h : sImgStateOk ((encList eSubstTok toks).length + 4) C V P B st) :
    let L := (encList eSubstTok toks).length + 4
    let M := 3 * L * (3 * L * (L + 6) + 6) + L + 6
    sImgStateOk L (C + 3) (V + 1) (P + L) (B + M) (sImgStep toks st) := by
  dsimp only
  set L := (encList eSubstTok toks).length + 4
  set M := 3 * L * (3 * L * (L + 6) + 6) + L + 6
  refine StackBounds.step (step := sImgStep toks) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1.trans (Nat.le_add_right ..), h.2.trans (Nat.le_add_right ..)⟩)
    (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [sImgCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | eval pos m lo hi =>
      simp only [sImgCmdOk] at hcmd
      simp only [sImgStep]
      cases htok : toks[pos]? with
      | none => exact push (0, 0) (by simp)
      | some tok =>
        have htb := substTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | inp f =>
          simp only [substTokBits] at htb
          obtain ⟨h1, h2⟩ := wireInputImage_endpoints_le f m lo hi
          have := Nat.size_le_size h2
          exact push (f.inputImage m lo hi) (by omega)
        | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
          exact push (0, 0) (by simp)
        | cond R c loSz =>
          simp only [substTokBits] at htb
          have := Nat.size_le_size (min_le_right c m)
          have := Nat.size_le_size (Nat.sub_le m c)
          dsimp only
          split_ifs <;>
            simp only [StackBounds, List.length_cons, List.forall_mem_cons, sImgCmdOk] <;>
            exact ⟨by omega, by omega,
              ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩,
                by omega, trivial, hrest⟩, hvs'⟩
        | bind sSz =>
          simp only [substTokBits] at htb
          have hr := sRangeRun_size_le toks (pos + 1) m
          change (sRangeRun toks (pos + 1) m).size ≤
            m.size + 3 * toks.length * (3 * L * (L + 6) + 6) at hr
          have hlen := list_length_le_encList eSubstTok toks
          have hmul : 3 * toks.length * (3 * L * (L + 6) + 6) ≤
              3 * L * (3 * L * (L + 6) + 6) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (by omega))
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sImgCmdOk]
          exact ⟨by omega, by omega,
            ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hrest⟩, hvs'⟩
    | shift c =>
      simp only [sImgCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons r vs' =>
        rw [List.length_cons] at hV
        have hr := hvs r List.mem_cons_self
        have := size_shiftInterval_le c r
        simp only [sImgStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, (List.forall_mem_cons.mp hvs').2⟩
    | union =>
      rcases vs with _ | ⟨b, _ | ⟨a, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        have := size_intervalUnion_le a b
        simp only [sImgStep, StackBounds, List.forall_mem_cons, List.length_cons]
        exact ⟨by omega, by omega, hrest, ⟨by omega, by omega⟩, hvs'.2.2⟩
    | bindLeft pos m =>
      simp only [sImgCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons r vs' =>
        rw [List.length_cons] at hV
        obtain ⟨hr, ht⟩ := List.forall_mem_cons.mp hvs'
        simp only [sImgStep, StackBounds, List.length_cons, List.forall_mem_cons, sImgCmdOk]
        exact ⟨by omega, by omega, ⟨⟨by omega, by omega, hr⟩, hrest⟩, ht⟩

private theorem sImgStep_polyTime :
    ComputableInPolyTime
      (fun q : List SubstTok × (List SImgCmd × List (ℕ × ℕ)) => sImgStep q.1 q.2)
      (encProd (encList eSubstTok) (encProd (encList eSImgCmd) (encList (encProd encNat encNat))))
      (encProd (encList eSImgCmd) (encList (encProd encNat encNat))) := by
  let encInt := encProd encNat encNat
  let encToks := encList eSubstTok
  let encSt := encProd (encList eSImgCmd) (encList encInt)
  let encQ := encProd encToks encSt
  poly_fields ⟨htoks, hcs, hvs⟩ from encQ
  have hhd := (head? eSImgCmd).comp hcs
  have htl := (listTail eSImgCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eSImgCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary (encProd encNat (encProd encNat encNat)))
      poly_fields ⟨hq, hpos, hm, hlo, hhi⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eSubstTok) (htoks.comp hq) hpos
      have hempty {α : Type} (encX : α ↪ List Bool) :
          ComputableInPolyTime
            (fun p : ((List SubstTok × (List SImgCmd × List (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)) × α =>
              (p.1.1.2.1.tail, (0, 0) :: p.1.1.2.2))
            (encProd encE encX) encSt :=
        (htl.comp (hq.comp (fst encE encX))).prod
          (cons' (const (encOut := encInt) (0, 0)) (hvs.comp (hq.comp (fst encE encX))))
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encInt) (0, 0)) (hvs.comp hq)))
        (eSubstTok_elim_polyTime
          (by
            poly_fields ⟨hp, hf⟩ from encProd encE eWireExpr
            exact (htl.comp (hq.comp hp)).prod
              (cons' (wireExpr_inputImage_polyTime hf (hm.comp hp) (hlo.comp hp) (hhi.comp hp))
                (hvs.comp (hq.comp hp))))
          (hempty encBool)
          (hempty (encProd eWireExpr (encProd encNat eWireExpr)))
          (hempty (encProd encNat (encProd (encList encNat)
            (encProd eWireExpr (encProd encNat eWireExpr)))))
          (hempty (encProd eWireExpr eWireExpr))
          (hempty (encProd encNat (encProd (encList encNat) (encProd eWireExpr eWireExpr))))
          (by
            let encC := encProd encNat (encProd encNat encUnary)
            have hp := fst encE encC
            have hR := (fst _ _).comp (snd encE encC)
            have hc := (fst _ _).comp ((snd _ _).comp (snd encE encC))
            have hloSz := (snd _ _).comp ((snd _ _).comp (snd encE encC))
            have hR0 := binary_beq' hR (const 0)
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hloSz
            exact hR0.ite
              ((cons' (eSImgCmd_eval_polyTime hp1 (binary_min' hc (hm.comp hp))
                  (hlo.comp hp) (hhi.comp hp))
                (cons' (eSImgCmd_eval_polyTime hp2 (binary_sub' (hm.comp hp) hc)
                    (hlo.comp hp) (hhi.comp hp))
                  (cons' (eSImgCmd_shift_polyTime hc)
                    (cons' eSImgCmd_union_polyTime (htl.comp (hq.comp hp)))))).prod
                (hvs.comp (hq.comp hp)))
              ((cons' (eSImgCmd_eval_polyTime hp1 (hm.comp hp) (hlo.comp hp) (hhi.comp hp))
                (cons' (eSImgCmd_eval_polyTime hp2 (hm.comp hp) (hlo.comp hp) (hhi.comp hp))
                  (cons' (eSImgCmd_shift_polyTime hc)
                    (cons' eSImgCmd_union_polyTime (htl.comp (hq.comp hp)))))).prod
                (hvs.comp (hq.comp hp))))
          (by
            poly_fields ⟨hp, hsSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hsSz
            have hrb := sRangeRun_polyTime.comp
              (((htoks.comp (hq.comp hp)).prod hp1).prod (hm.comp hp))
            exact (cons' (eSImgCmd_eval_polyTime hp2 hrb (hlo.comp hp) (hhi.comp hp))
              (cons' (eSImgCmd_bindLeft_polyTime hp1 (hm.comp hp))
                (htl.comp (hq.comp hp)))).prod (hvs.comp (hq.comp hp)))))
    (by
      have hq := fst encQ encNat
      have hp := fst (encProd encQ encNat) encInt
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (shiftInterval_polyTime (snd' hp) (snd _ _)))
    (by
      have args := snd encQ (encProd encInt encInt)
      exact (binaryStackWithInput htl hvs
        (intervalUnion_polyTime (fst' args) (snd' args))).comp (fst encQ encUnit))
    (by
      let encBL := encProd encQ (encProd encUnary encNat)
      have hq := fst encQ (encProd encUnary encNat)
      have hpos := (fst encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hm := (snd encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hvh := (head? encInt).comp (hvs.comp hq)
      have hvt := (listTail encInt).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hr⟩ from encProd encBL encInt
        exact (cons' (eSImgCmd_eval_polyTime (hpos.comp hp) (hm.comp hp)
            ((fst encNat encNat).comp hr) ((snd encNat encNat).comp hr))
          (htl.comp (hq.comp hp))).prod (hvt.comp hp))))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨toks, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | eval pos m lo hi =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eSImgCmd_elim,
        eSImgCmd_toSum, Sum.elim_inl, sImgStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok =>
        cases tok with
        | cond R c loSz =>
          simp only [Option.elim_some, List.tail_cons, eSubstTok_elim, eSubstTok_toSum,
            Sum.elim_inr, Sum.elim_inl, beq_iff_eq]
        | _ => simp [eSubstTok_elim, eSubstTok_toSum]
    | shift c => cases vs <;> rfl
    | union => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl
    | bindLeft pos m => cases vs <;> rfl

theorem sImgRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List SubstTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        sImgRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eSubstTok) encUnary) encNat) (encProd encNat encNat))
      (encProd encNat encNat) := by
  let encInt := encProd encNat encNat
  let encQ := encProd (encProd (encProd (encList eSubstTok) encUnary) encNat) encInt
  poly_fields ⟨⟨⟨htoks, hpos⟩, hm⟩, hlo, hhi⟩ from encQ
  have hsteps := unary_mul.comp ((const 4).prod ((length_list eSubstTok).comp htoks))
  have hL := htoks.polyBounded_length.add (.const 4)
  have hM := (((PolyBounded.const 3).mul hL).mul ((substCost_bound 6).comp hL)).add hL
  have hB := ((polyBounded_natSize hm).add (polyBounded_natSize hlo)).add (polyBounded_natSize hhi)
  refine boundedStackRun_polyTime sImgStep htoks hsteps (eSImgCmd_eval_polyTime hpos hm hlo hhi)
    sImgStep_polyTime (fun q => sImgCmdOk ((encList eSubstTok q.1.1.1).length + 4))
    (fun B v => v.1.size ≤ B ∧ v.2.size ≤ B) (0, 0) 3 7
    hpos.polyBounded hB hL (hM.add (.const 6)) (hL.add (.const 8))
    ?_ ?_ intervalValueLength (fun q => sImgStep_ok q.1.1.1)
  · intro q
    simp only [sImgCmdOk]
    omega
  · intro _ P B c hc
    simpa only [Nat.add_assoc] using length_eSImgCmd_le hc

private theorem sImgStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (hlen : (substToFlat s).length ≤ toks.length)
    (m lo hi : ℕ) (cs : List SImgCmd) (vs : List (ℕ × ℕ)) :
    ∃ steps ≤ 4 * (substToFlat s).length,
      (sImgStep toks)^[steps] (.eval pos m lo hi :: cs, vs) = (cs, s.inputImage m lo hi :: vs) := by
  induction s generalizing pos m lo hi cs vs with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    refine ⟨1, by simp [substToFlat], ?_⟩
    simp [sImgStep, sub_head hsub, SubstExpr.inputImage]
  | cond R c loE hiE ihLo ihHi =>
    have h0 := sub_head hsub
    simp only [substToFlat, List.length_cons, List.length_append] at hlen
    let leftWidth := if R = 0 then min c m else m
    let rightWidth := if R = 0 then m - c else m
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (sub_left hsub) (by omega) leftWidth lo hi
      (.eval (pos + 1 + (substToFlat loE).length) rightWidth lo hi :: .shift c :: .union :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat loE).length) (sub_right hsub) (by omega)
      rightWidth lo hi (.shift c :: .union :: cs) (loE.inputImage leftWidth lo hi :: vs)
    refine ⟨1 + (1 + (s2 + (s1 + 1))), by simp [substToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, sImgStep, h0]
    cases R <;>
      simp only [leftWidth, rightWidth, Nat.succ_ne_zero, ↓reduceIte] at hr1 hr2 ⊢ <;>
      rw [hr1, hr2] <;> simp [SubstExpr.inputImage]
  | bind s t ihS ihT =>
    have h0 := sub_head hsub
    simp only [substToFlat, List.length_cons, List.length_append] at hlen
    have hsLen : (substToFlat s).length ≤ toks.length := by omega
    have hrb := sRangeRun_eq toks (pos + 1) s (sub_left hsub) hsLen m
    obtain ⟨s1, hs1, hr1⟩ := ihT (pos + 1 + (substToFlat s).length) (sub_right hsub) (by omega)
      (s.rangeBound m) lo hi (.bindLeft (pos + 1) m :: cs) vs
    set r := t.inputImage (s.rangeBound m) lo hi
    obtain ⟨s2, hs2, hr2⟩ := ihS (pos + 1) (sub_left hsub) hsLen m r.1 r.2 cs vs
    refine ⟨s2 + (1 + (s1 + 1)), by simp [substToFlat]; omega, ?_⟩
    simp only [Function.iterate_add_apply, Function.iterate_one, sImgStep, h0, hrb]
    rw [hr1]
    simpa [sImgStep, SubstExpr.inputImage, r] using hr2

theorem substExpr_inputImage_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {m lo hi : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hm : ComputableInPolyTime m encIn encNat)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun x => (s x).inputImage (m x) (lo x) (hi x))
      encIn (encProd encNat encNat) := by
  have h := sImgRun_polyTime.comp
    ((((substToFlat_polyTime hs).prod (const 0)).prod hm).prod (hlo.prod hhi))
  refine h.of_enc_eq fun x => ?_
  congr 1
  obtain ⟨steps, hsteps, hrun⟩ := sImgStep_run (substToFlat (s x)) 0 (s x)
    (fun k _ => by simp) le_rfl (m x) (lo x) (hi x) [] []
  have hfin := iterate_add_of_fixed (sImgStep (substToFlat (s x))) hrun rfl hsteps
  simp [sImgRun, hfin]

/-- Bound the widths of the returned endpoints separately by the widths of the lower
endpoint and domain, plus the substitution length. At a bind the lower width estimate
is independent of the intermediate range, and the outer substitution bounds the upper one. -/
theorem substInputImage_size_le (s : SubstExpr) (m lo hi : ℕ) :
    (s.inputImage m lo hi).1.size ≤ lo.size + (eSubstExpr s).length ∧
    (s.inputImage m lo hi).2.size ≤ m.size + (eSubstExpr s).length := by
  induction s generalizing m lo hi with
  | inp f =>
    simp only [SubstExpr.inputImage]
    obtain ⟨hlo, hhi⟩ := wireInputImage_endpoints_le f m lo hi
    have hlen := substTokBits_mem_le (t := .inp f) (toks := [.inp f]) List.mem_cons_self
    simp only [substTokBits] at hlen
    exact ⟨hlo.trans (Nat.add_le_add_left (Nat.le_of_add_le_add_right hlen) _),
      (Nat.size_le_size hhi).trans (Nat.le_add_right _ _)⟩
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    simp [SubstExpr.inputImage]
  | cond R c left right ihL ihR =>
    have hlen : c.size + (eSubstExpr left).length + (eSubstExpr right).length + 1 ≤
        (eSubstExpr (.cond R c left right)).length := by
      have hc := substTokBits_le_len (.cond R c (substToFlat left).length)
      simp only [substTokBits] at hc
      simp only [eSubstExpr, Function.Embedding.coeFn_mk, substToFlat, encList_cons,
        encList_append, List.length_append, length_delimit]
      omega
    let ml := if R = 0 then min c m else m
    let mr := if R = 0 then m - c else m
    have hl : ml.size ≤ m.size := Nat.size_le_size (by unfold ml; split <;> omega)
    have hr : mr.size ≤ m.size := Nat.size_le_size (by unfold mr; split <;> omega)
    have ha := ihL ml lo hi
    have hb := ihR mr lo hi
    have hs := size_shiftInterval_le c (right.inputImage mr lo hi)
    have hu := size_intervalUnion_le (left.inputImage ml lo hi)
      (shiftInterval c (right.inputImage mr lo hi))
    have heq : (SubstExpr.cond R c left right).inputImage m lo hi =
        intervalUnion (left.inputImage ml lo hi) (shiftInterval c (right.inputImage mr lo hi)) := by
      cases R <;> rfl
    rw [heq]
    exact ⟨by omega, by omega⟩
  | bind s t ihS ihT =>
    have hlen : (eSubstExpr s).length + (eSubstExpr t).length ≤
        (eSubstExpr (.bind s t)).length := by
      simp only [eSubstExpr, Function.Embedding.coeFn_mk, substToFlat, encList_cons,
        encList_append, List.length_append]
      exact Nat.le_add_left _ _
    simp only [SubstExpr.inputImage]
    have ht := ihT (s.rangeBound m) lo hi
    have hs := ihS m (t.inputImage (s.rangeBound m) lo hi).1
      (t.inputImage (s.rangeBound m) lo hi).2
    exact ⟨by omega, by omega⟩

/-! #### Capped `SubstExpr.cands` and `SubstExpr.preimages` -/

/-- Positive structural fanout bound for `SubstExpr` (always `≥ 1`), bounding both the final
candidate list and every intermediate `.bind` candidate list. -/
def substFanoutPos : SubstExpr → ℕ
  | .inp f => f.fanout
  | .const _ | .bit .. | .adv .. | .bitLsb .. | .advLsb .. => 1
  | .cond _ _ lo hi => substFanoutPos lo + substFanoutPos hi
  | .bind s t => substFanoutPos t * substFanoutPos s

theorem substFanoutPos_pos (s : SubstExpr) : 1 ≤ substFanoutPos s := by
  induction s with
  | inp f => exact wireFanout_pos f
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ => simp [substFanoutPos]
  | cond _ _ _ _ ih1 ih2 => simp only [substFanoutPos]; omega
  | bind _ _ ih1 ih2 =>
    simp only [substFanoutPos]
    exact Nat.mul_pos ih2 ih1

theorem fanout_le_substFanoutPos (s : SubstExpr) : s.fanout ≤ substFanoutPos s := by
  induction s with
  | inp f => exact le_rfl
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    simp [SubstExpr.fanout, substFanoutPos]
  | cond _ _ _ _ ih1 ih2 => simp only [SubstExpr.fanout, substFanoutPos]; omega
  | bind _ _ ih1 ih2 =>
    simp only [SubstExpr.fanout, substFanoutPos]
    exact Nat.mul_le_mul ih2 ih1

/-- Control command for capped `SubstExpr.cands`. -/
inductive SCandCmd where
  | cands (pos y n : ℕ)
  | mapAdd (c : ℕ)
  | append
  | flatMap (pos n : ℕ)
  deriving DecidableEq, Inhabited

enc_inductive eSCandCmd : SCandCmd where
  | cands : encUnary, encNat, encNat
  | mapAdd : encNat
  | append
  | flatMap : encUnary, encNat

attribute [nolint defsWithUnderscore] eSCandCmd_toSum eSCandCmd_elim

/-- One stack-machine step for capped `SubstExpr.cands`. -/
def sCandStep (toks : List SubstTok) (cap : ℕ) :
    List SCandCmd × List (List ℕ) → List SCandCmd × List (List ℕ)
  | ([], vs) => ([], vs)
  | (.cands pos y n :: cs, vs) =>
    match toks[pos]? with
    | none => (cs, [] :: vs)
    | some (.inp f) => (cs, wireCandsBounded f cap y n :: vs)
    | some (.const _) | some (.bit ..) | some (.adv ..)
    | some (.bitLsb ..) | some (.advLsb ..) => (cs, [] :: vs)
    | some (.cond _ c loSz) =>
      (.cands (pos + 1) y n :: .cands (pos + 1 + loSz) y n :: .mapAdd c :: .append :: cs, vs)
    | some (.bind sSz) =>
      (.cands (pos + 1 + sSz) y (sRangeRun toks (pos + 1) n) :: .flatMap (pos + 1) n :: cs, vs)
  | (.mapAdd c :: cs, xs :: vs) => (cs, ((xs.map (· + c)).take cap) :: vs)
  | (.mapAdd _ :: cs, []) => (cs, [])
  | (.append :: cs, r :: l :: vs) => (cs, ((l ++ r).take cap) :: vs)
  | (.append :: cs, vs) => (cs, vs)
  | (.flatMap pos n :: cs, zs :: vs) =>
    let spawned := (zs.take cap).flatMap fun z => [.cands pos z n, .append]
    (spawned ++ cs, [] :: vs)
  | (.flatMap _ _ :: cs, []) => (cs, [])

/-- Capped stack-machine runner for `SubstExpr.cands`. -/
def sCandRun (toks : List SubstTok) (cap pos y n : ℕ) : List ℕ :=
  (((sCandStep toks cap)^[4 * toks.length * (cap + 1)] ([.cands pos y n], [])).2).headD []

/-- Capped candidate preimages of `y` below `n` for a `SubstExpr`. -/
def substCandsBounded (s : SubstExpr) (cap y n : ℕ) : List ℕ :=
  sCandRun (substToFlat s) cap 0 y n

/-- Capped exact preimages of `y` below `n` for a `SubstExpr`. -/
def substPreimagesBounded (s : SubstExpr) (cap y n : ℕ) : List ℕ :=
  ((substCandsBounded s cap y n).filter fun j =>
    decide (j < n) && ((s.eval j).elim (· == y) (fun _ => false))).dedup

private def sCandCmdOk (L P By Bn : ℕ) : SCandCmd → Prop
  | .cands pos y n => pos ≤ P ∧ y.size ≤ By ∧ n.size ≤ Bn
  | .mapAdd c => c.size ≤ L
  | .append => True
  | .flatMap pos n => pos ≤ P ∧ n.size ≤ Bn

private theorem length_eSCandCmd_le {L P By Bn : ℕ} {c : SCandCmd}
    (hc : sCandCmdOk L P By Bn c) :
    (eSCandCmd c).length ≤ 2 * P + 2 * By + Bn + L + 8 := by
  cases c <;>
    simp only [sCandCmdOk, eSCandCmd_apply, eSCandCmd_toSum, encSum_inl, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, length_encProd, encUnary_apply,
      List.length_replicate, length_encNat_eq_size] at hc ⊢ <;>
    omega

private def sCandStateOk (L cap C V P By Bn : ℕ)
    (st : List SCandCmd × List (List ℕ)) : Prop :=
  StackBounds C V (sCandCmdOk L P By Bn) (fun xs => xs.length ≤ cap ∧ ∀ v ∈ xs, v.size ≤ By) st

private theorem sCandStep_ok (toks : List SubstTok) (cap : ℕ) {C V P By Bn : ℕ}
    {st : List SCandCmd × List (List ℕ)}
    (h : sCandStateOk ((encList eSubstTok toks).length + 6) cap C V P By Bn st) :
    let L := (encList eSubstTok toks).length + 6
    let My := 4 * L * (cap + 1) * (L + cap + 10) + L + 2
    let Mn := 3 * L * (3 * L * (L + 6) + 6) + 6
    sCandStateOk L cap (C + (2 * cap + 3)) (V + 1) (P + L) (By + My) (Bn + Mn)
      (sCandStep toks cap st) := by
  dsimp only
  set L := (encList eSubstTok toks).length + 6
  set My := 4 * L * (cap + 1) * (L + cap + 10) + L + 2
  set Mn := 3 * L * (3 * L * (L + 6) + 6) + 6
  refine StackBounds.step (step := sCandStep toks cap) h (Nat.le_add_right ..) ?_
    (fun _ h => ⟨h.1, fun v hv => (h.2 v hv).trans (Nat.le_add_right ..)⟩) (fun _ => rfl) ?_
  · intro c hc
    cases c <;> simp only [sCandCmdOk] at hc ⊢ <;> omega
  · intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
    cases cmd with
    | cands pos y n =>
      simp only [sCandCmdOk] at hcmd
      simp only [sCandStep]
      cases htok : toks[pos]? with
      | none => exact push [] (by simp)
      | some tok =>
        have htb := substTokBits_mem_le (List.mem_of_getElem? htok)
        cases tok with
        | inp f =>
          simp only [substTokBits] at htb
          obtain ⟨hlen, hmem⟩ := wireCandsBounded_ok f cap y n
          refine push _ ⟨hlen, fun v hv => ?_⟩
          have hvf := hmem v hv
          have hfL : (eWireExpr f).length ≤ L := by omega
          have hmul : 4 * (eWireExpr f).length * (cap + 1) *
              ((eWireExpr f).length + 6 + cap + 4) ≤ 4 * L * (cap + 1) * (L + cap + 10) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hfL)) (by omega)
          omega
        | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
          exact push [] (by simp)
        | cond _ c loSz =>
          simp only [substTokBits] at htb
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sCandCmdOk]
          exact ⟨by omega, by omega,
            ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, trivial,
              hrest⟩, hvs'⟩
        | bind sSz =>
          simp only [substTokBits] at htb
          have hr := sRangeRun_size_le toks (pos + 1) n
          dsimp only at hr
          have hlen := list_length_le_encList eSubstTok toks
          set L0 := (encList eSubstTok toks).length + 4
          have hL0 : L0 ≤ L := by omega
          have hmul1 : 3 * L0 * (L0 + 6) + 6 ≤ 3 * L * (L + 6) + 6 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hL0) (by omega)) 6
          have hmul2 : 3 * toks.length * (3 * L0 * (L0 + 6) + 6) ≤
              3 * L * (3 * L * (L + 6) + 6) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hmul1
          simp only [StackBounds, List.length_cons, List.forall_mem_cons, sCandCmdOk]
          exact ⟨by omega, by omega,
            ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, hrest⟩, hvs'⟩
    | mapAdd c =>
      simp only [sCandCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons xs vs' =>
        rw [List.length_cons] at hV
        simp only [sCandStep, StackBounds, List.length_cons, List.forall_mem_cons]
        refine ⟨by omega, by omega, hrest, ⟨by simp, ?_⟩, (List.forall_mem_cons.mp hvs').2⟩
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hv)
        have := (hvs xs List.mem_cons_self).2 u hu
        have := size_add_le_max u c
        omega
    | append =>
      rcases vs with _ | ⟨r, _ | ⟨l, vs⟩⟩
      · exact pop
      · exact pop
      · simp only [List.length_cons] at hV
        simp only [List.forall_mem_cons] at hvs'
        obtain ⟨⟨_, hr⟩, ⟨_, hl⟩, htail⟩ := hvs'
        simp only [sCandStep, StackBounds, List.length_cons, List.forall_mem_cons]
        refine ⟨by omega, by omega, hrest, ⟨by simp, fun v hv => ?_⟩, htail⟩
        exact (List.mem_append.mp (List.mem_of_mem_take hv)).elim (hl v) (hr v)
    | flatMap pos n =>
      simp only [sCandCmdOk] at hcmd
      cases vs with
      | nil => exact pop
      | cons zs vs' =>
        rw [List.length_cons] at hV
        simp only [sCandStep]
        refine ⟨?_, by simp only [List.length_cons]; omega,
          List.forall_mem_append.mpr ⟨?_, hrest⟩,
          List.forall_mem_cons.mpr ⟨by simp, (List.forall_mem_cons.mp hvs').2⟩⟩
        · simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
            List.map_const', List.sum_replicate, smul_eq_mul, List.length_take]
          omega
        · intro cm hcm
          obtain ⟨z, hz, hcm⟩ := List.mem_flatMap.mp hcm
          have := (hvs zs List.mem_cons_self).2 z (List.mem_of_mem_take hz)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl
          · exact ⟨by omega, by omega, by omega⟩
          · trivial

private theorem sCandStep_polyTime :
    ComputableInPolyTime
      (fun q : (List SubstTok × ℕ) × (List SCandCmd × List (List ℕ)) =>
        sCandStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encList eSubstTok) encUnary)
        (encProd (encList eSCandCmd) (encList (encList encNat))))
      (encProd (encList eSCandCmd) (encList (encList encNat))) := by
  let encPar := encProd (encList eSubstTok) encUnary
  let encSt := encProd (encList eSCandCmd) (encList (encList encNat))
  let encQ := encProd encPar encSt
  poly_fields ⟨⟨htoks, hcap⟩, hcs, hvs⟩ from encQ
  have hhd := (head? eSCandCmd).comp hcs
  have htl := (listTail eSCandCmd).comp hcs
  have hcases := optionElimPair hhd ((const []).prod hvs) (eSCandCmd_elim_polyTime
    (by
      let encE := encProd encQ (encProd encUnary (encProd encNat encNat))
      poly_fields ⟨hq, hpos, hy, hn⟩ from encE
      have hget := ComputableInPolyTime.getElem? (encA := eSubstTok) (htoks.comp hq) hpos
      have hnil {α : Type} (encX : α ↪ List Bool) :
          ComputableInPolyTime
            (fun p : (((List SubstTok × ℕ) × (List SCandCmd × List (List ℕ))) × (ℕ × ℕ × ℕ)) × α =>
              (p.1.1.2.1.tail, ([] : List ℕ) :: p.1.1.2.2))
            (encProd encE encX) encSt :=
        (htl.comp (hq.comp (fst encE encX))).prod
          (cons' (const (encOut := encList encNat) []) (hvs.comp (hq.comp (fst encE encX))))
      exact optionElimPair hget
        ((htl.comp hq).prod (cons' (const (encOut := encList encNat) []) (hvs.comp hq)))
        (eSubstTok_elim_polyTime
          (by
            poly_fields ⟨hp, hf⟩ from encProd encE eWireExpr
            exact (htl.comp (hq.comp hp)).prod
              (cons' (wireCandsBounded_polyTime hf (hcap.comp (hq.comp hp))
                (hy.comp hp) (hn.comp hp)) (hvs.comp (hq.comp hp))))
          (hnil encBool)
          (hnil (encProd eWireExpr (encProd encNat eWireExpr)))
          (hnil (encProd encNat (encProd (encList encNat)
            (encProd eWireExpr (encProd encNat eWireExpr)))))
          (hnil (encProd eWireExpr eWireExpr))
          (hnil (encProd encNat (encProd (encList encNat) (encProd eWireExpr eWireExpr))))
          (by
            let encC := encProd encNat (encProd encNat encUnary)
            have hp := fst encE encC
            have hc := (fst _ _).comp ((snd _ _).comp (snd encE encC))
            have hlo := (snd _ _).comp ((snd _ _).comp (snd encE encC))
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hlo
            exact (cons' (eSCandCmd_cands_polyTime hp1 (hy.comp hp) (hn.comp hp))
              (cons' (eSCandCmd_cands_polyTime hp2 (hy.comp hp) (hn.comp hp))
                (cons' (eSCandCmd_mapAdd_polyTime hc)
                  (cons' eSCandCmd_append_polyTime (htl.comp (hq.comp hp)))))).prod
              (hvs.comp (hq.comp hp)))
          (by
            poly_fields ⟨hp, hsSz⟩ from encProd encE encUnary
            have hp1 := unary_add' (hpos.comp hp) (const 1)
            have hp2 := unary_add' hp1 hsSz
            have hrb := sRangeRun_polyTime.comp
              (((htoks.comp (hq.comp hp)).prod hp1).prod (hn.comp hp))
            exact (cons' (eSCandCmd_cands_polyTime hp2 (hy.comp hp) hrb)
              (cons' (eSCandCmd_flatMap_polyTime hp1 (hn.comp hp))
                (htl.comp (hq.comp hp)))).prod (hvs.comp (hq.comp hp)))))
    (by
      have hq := fst encQ encNat
      poly_fields ⟨hp, hxs⟩ from encProd (encProd encQ encNat) (encList encNat)
      have hmap := mapPair hxs (binary_add' (snd _ _) ((snd' hp).comp (fst _ _)))
      exact unaryStackWithInput (htl.comp hq) (hvs.comp hq)
        (listTakeWithInput hmap (hcap.comp (hq.comp hp))))
    (by
      let encLN := encList encNat
      have args := snd encQ (encProd encLN encLN)
      have cap := hcap.comp (fst encQ (encProd encLN encLN))
      exact (binaryStackWithInput htl hvs
        (listTakeWithInput (append' (fst' args) (snd' args)) cap)).comp (fst encQ encUnit))
    (by
      let encFM := encProd encQ (encProd encUnary encNat)
      have hq := fst encQ (encProd encUnary encNat)
      have hpos := (fst encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hn := (snd encUnary encNat).comp (snd encQ (encProd encUnary encNat))
      have hvh := (head? (encList encNat)).comp (hvs.comp hq)
      have hvt := (listTail (encList encNat)).comp (hvs.comp hq)
      exact optionElimPair hvh ((htl.comp hq).prod (const [])) (by
        poly_fields ⟨hp, hzs⟩ from encProd encFM (encList encNat)
        have htake := listTakeWithInput hzs (hcap.comp (hq.comp hp))
        have hspawn := flatMapPair htake (by
          poly_fields ⟨hr, hz⟩ from encProd (encProd encFM (encList encNat)) encNat
          exact cons' (eSCandCmd_cands_polyTime (hpos.comp (hp.comp hr)) hz (hn.comp (hp.comp hr)))
            (cons' eSCandCmd_append_polyTime (const [])))
        exact (append' hspawn (htl.comp (hq.comp hp))).prod
          (cons' (const (encOut := encList encNat) []) (hvt.comp hp)))))
  refine hcases.of_enc_eq fun q => ?_
  congr 1
  rcases q with ⟨⟨toks, cap⟩, ⟨cs, vs⟩⟩
  cases cs with
  | nil => rfl
  | cons cmd rest =>
    cases cmd with
    | cands pos y n =>
      simp only [Function.comp_apply, List.head?_cons, Option.elim_some, eSCandCmd_elim,
        eSCandCmd_toSum, Sum.elim_inl, sCandStep]
      cases h : toks[pos]? with
      | none => rfl
      | some tok => cases tok <;> simp [eSubstTok_elim, eSubstTok_toSum]
    | mapAdd c => cases vs <;> rfl
    | append => cases vs with | nil => rfl | cons _ vs1 => cases vs1 <;> rfl
    | flatMap pos n => cases vs <;> rfl

theorem sCandRun_polyTime :
    ComputableInPolyTime
      (fun q : ((List SubstTok × ℕ) × ℕ) × (ℕ × ℕ) =>
        sCandRun q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd (encList eSubstTok) encUnary) encUnary) (encProd encNat encNat))
      (encList encNat) := by
  let encPar := encProd (encList eSubstTok) encUnary
  let encQ := encProd (encProd encPar encUnary) (encProd encNat encNat)
  poly_fields ⟨⟨hpar, hpos⟩, hy, hn⟩ from encQ
  poly_fields ⟨htoks, hcap⟩ := hpar
  have hlen := (length_list eSubstTok).comp htoks
  have hsteps := unary_mul.comp
    ((unary_mul.comp ((const 4).prod hlen)).prod (unary_add' hcap (const 1)))
  have hL := htoks.polyBounded_length.add (.const 6)
  have hK := hcap.polyBounded
  have hMy := (((((PolyBounded.const 4).mul hL).mul (hK.add (.const 1))).mul
    ((hL.add hK).add (.const 10))).add hL).add (.const 2)
  have hMn := (((PolyBounded.const 3).mul hL).mul ((substCost_bound 6).comp hL)).add (.const 6)
  refine (candidateStack_spec (fun p : List SubstTok × ℕ => sCandStep p.1 p.2)
    hpar hsteps (eSCandCmd_cands_polyTime hpos hy hn) sCandStep_polyTime
    (fun q => sCandCmdOk ((encList eSubstTok q.1.1.1).length + 6))
    hpos.polyBounded (polyBounded_natSize hy) (polyBounded_natSize hn) hK hL hMy hMn
    (((PolyBounded.const 2).mul hK).add (.const 3)) (hL.add (.const 8))
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩) ?_ (fun q => sCandStep_ok q.1.1.1 q.1.1.2)).1
  intro _ P Y N c hc
  simpa only [Nat.add_assoc] using length_eSCandCmd_le hc

private theorem sCandStep_run_list (toks : List SubstTok) (cap pos n : ℕ) (s : SubstExpr)
    (hs : s.Nondeg) (_hcap : substFanoutPos s ≤ cap)
    (_hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (_hlen : (substToFlat s).length ≤ toks.length)
    (ih : ∀ y cs vs, ∃ steps ≤ 4 * (substToFlat s).length * substFanoutPos s,
      (sCandStep toks cap)^[steps] (.cands pos y n :: cs, vs) = (cs, s.cands y n :: vs))
    (zs : List ℕ) (acc : List ℕ) (hacc : acc.length + zs.length * substFanoutPos s ≤ cap)
    (cs : List SCandCmd) (vs : List (List ℕ)) :
    ∃ steps ≤ zs.length * (4 * (substToFlat s).length * substFanoutPos s + 1),
      (sCandStep toks cap)^[steps]
        ((zs.flatMap fun z => [SCandCmd.cands pos z n, .append]) ++ cs, acc :: vs) =
        (cs, (acc ++ zs.flatMap fun z => s.cands z n) :: vs) := by
  induction zs generalizing acc with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons z zs' ihZ =>
    obtain ⟨s1, hs1, hr1⟩ := ih z
      (.append :: ((zs'.flatMap fun z' => [SCandCmd.cands pos z' n, .append]) ++ cs)) (acc :: vs)
    have hlenZ : (s.cands z n).length ≤ substFanoutPos s :=
      (s.length_cands_le hs z n).trans (fanout_le_substFanoutPos s)
    have hacc' : (acc ++ s.cands z n).length + zs'.length * substFanoutPos s ≤ cap := by
      simp only [List.length_append, List.length_cons] at hacc ⊢
      have : (zs'.length + 1) * substFanoutPos s = zs'.length * substFanoutPos s +
          substFanoutPos s := by ring
      omega
    have htake : (acc ++ s.cands z n).take cap = acc ++ s.cands z n :=
      List.take_of_length_le (by omega)
    obtain ⟨s2, hs2, hr2⟩ := ihZ (acc ++ s.cands z n) hacc'
    refine ⟨s2 + (1 + s1), ?_, ?_⟩
    · simp only [List.length_cons]
      have : (zs'.length + 1) * (4 * (substToFlat s).length * substFanoutPos s + 1) =
          zs'.length * (4 * (substToFlat s).length * substFanoutPos s + 1) +
            (4 * (substToFlat s).length * substFanoutPos s + 1) := by ring
      omega
    · simp only [Function.iterate_add_apply, List.flatMap_cons, List.cons_append, List.nil_append]
      rw [hr1]
      simp only [Function.iterate_one, sCandStep, htake]
      rw [hr2, List.append_assoc]

private theorem sCandStep_run (toks : List SubstTok) (cap pos : ℕ) (s : SubstExpr)
    (hs : s.Nondeg) (hcap : substFanoutPos s ≤ cap)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (hlen : (substToFlat s).length ≤ toks.length)
    (y n : ℕ) (cs : List SCandCmd) (vs : List (List ℕ)) :
    ∃ steps ≤ 4 * (substToFlat s).length * substFanoutPos s,
      (sCandStep toks cap)^[steps] (.cands pos y n :: cs, vs) = (cs, s.cands y n :: vs) := by
  induction s generalizing pos y n cs vs with
  | inp f =>
    refine ⟨1, ?_, ?_⟩
    · have hf := wireFanout_pos f
      simp only [substToFlat, List.length_singleton, substFanoutPos]; omega
    · have h0 := sub_head hsub
      simp only [Function.iterate_one, sCandStep, h0, SubstExpr.cands]
      rw [wireCandsBounded_eq hs hcap]
  | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    refine ⟨1, by simp [substToFlat, substFanoutPos], ?_⟩
    simp [sCandStep, sub_head hsub, SubstExpr.cands]
  | cond R c lo hi ihLo ihHi =>
    have h0 := sub_head hsub
    simp only [substToFlat, List.length_cons, List.length_append] at hlen
    simp only [SubstExpr.Nondeg] at hs
    simp only [substFanoutPos] at hcap
    obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) hs.1 (by omega) (sub_left hsub) (by omega) y n
      (.cands (pos + 1 + (substToFlat lo).length) y n :: .mapAdd c :: .append :: cs) vs
    obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length) hs.2 (by omega)
      (sub_right hsub) (by omega) y n (.mapAdd c :: .append :: cs) (lo.cands y n :: vs)
    have hlenLo : (lo.cands y n).length ≤ substFanoutPos lo :=
      (lo.length_cands_le hs.1 y n).trans (fanout_le_substFanoutPos lo)
    have hlenHi : (hi.cands y n).length ≤ substFanoutPos hi :=
      (hi.length_cands_le hs.2 y n).trans (fanout_le_substFanoutPos hi)
    have htk1 : ((hi.cands y n).map (· + c)).take cap = (hi.cands y n).map (· + c) :=
      List.take_of_length_le (by simp; omega)
    have htk2 : (lo.cands y n ++ (hi.cands y n).map (· + c)).take cap =
        lo.cands y n ++ (hi.cands y n).map (· + c) :=
      List.take_of_length_le (by simp; omega)
    refine ⟨1 + (1 + (s2 + (s1 + 1))), ?_, ?_⟩
    · have hfl := substFanoutPos_pos lo
      have hfh := substFanoutPos_pos hi
      simp only [substToFlat, List.length_cons, List.length_append, substFanoutPos]
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, sCandStep, h0]
      rw [hr1, hr2]
      simp [htk1, htk2, SubstExpr.cands]
  | bind s t ihS ihT =>
    have h0 := sub_head hsub
    simp only [substToFlat, List.length_cons, List.length_append] at hlen
    have hsLen : (substToFlat s).length ≤ toks.length := by omega
    simp only [SubstExpr.Nondeg] at hs
    simp only [substFanoutPos] at hcap
    have hfs := substFanoutPos_pos s
    have hft := substFanoutPos_pos t
    have hcapS : substFanoutPos s ≤ cap :=
      le_trans (Nat.le_mul_of_pos_left _ hft) hcap
    have hcapT : substFanoutPos t ≤ cap :=
      le_trans (Nat.le_mul_of_pos_right _ hfs) hcap
    have hrb := sRangeRun_eq toks (pos + 1) s (sub_left hsub) hsLen n
    obtain ⟨s1, hs1, hr1⟩ := ihT (pos + 1 + (substToFlat s).length) hs.2 hcapT
      (sub_right hsub) (by omega) y (s.rangeBound n) (.flatMap (pos + 1) n :: cs) vs
    set zs := t.cands y (s.rangeBound n)
    have hzsLen : zs.length ≤ substFanoutPos t :=
      (t.length_cands_le hs.2 y (s.rangeBound n)).trans (fanout_le_substFanoutPos t)
    have htkZ : zs.take cap = zs := List.take_of_length_le (hzsLen.trans hcapT)
    obtain ⟨s2, hs2, hr2⟩ := sCandStep_run_list toks cap (pos + 1) n s hs.1 hcapS
      (sub_left hsub) hsLen
      (fun y' cs' vs' => ihS (pos + 1) hs.1 hcapS (sub_left hsub) hsLen y' n cs' vs')
      zs [] (by simp only [List.length_nil, Nat.zero_add]; exact
        (Nat.mul_le_mul_right _ hzsLen).trans hcap) cs vs
    refine ⟨s2 + (1 + (s1 + 1)), ?_, ?_⟩
    · simp only [substToFlat, List.length_cons, List.length_append, substFanoutPos]
      have hmul : zs.length * (4 * (substToFlat s).length * substFanoutPos s + 1) ≤
          substFanoutPos t * (4 * (substToFlat s).length * substFanoutPos s + 1) :=
        Nat.mul_le_mul_right _ hzsLen
      nlinarith
    · simp only [Function.iterate_add_apply, Function.iterate_one, sCandStep, h0, hrb]
      rw [hr1]
      simp only [htkZ]
      simpa [SubstExpr.cands, zs] using hr2

theorem substCandsBounded_eq {s : SubstExpr} {cap y n : ℕ}
    (hs : s.Nondeg) (hcap : substFanoutPos s ≤ cap) :
    substCandsBounded s cap y n = s.cands y n := by
  obtain ⟨steps, hsteps, hrun⟩ := sCandStep_run (substToFlat s) cap 0 s hs hcap
    (fun k _ => by simp) le_rfl y n [] []
  have hbound : steps ≤ 4 * (substToFlat s).length * (cap + 1) :=
    hsteps.trans (Nat.mul_le_mul_left _ (by omega))
  have hfin := iterate_add_of_fixed (sCandStep (substToFlat s) cap) hrun rfl hbound
  simp [substCandsBounded, sCandRun, hfin]

theorem substPreimagesBounded_eq {s : SubstExpr} {cap y n : ℕ}
    (hs : s.Nondeg) (hcap : substFanoutPos s ≤ cap) :
    substPreimagesBounded s cap y n = s.preimages y n := by
  unfold substPreimagesBounded SubstExpr.preimages
  rw [substCandsBounded_eq hs hcap]
  congr 1
  refine List.filter_congr fun j _ => ?_
  cases h : s.eval j with
  | inl p => by_cases hj : j < n <;> by_cases hp : p = y <;> simp [hj, hp]
  | inr b => simp

theorem substCandsBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {cap y n : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => substCandsBounded (s x) (cap x) (y x) (n x))
      encIn (encList encNat) :=
  sCandRun_polyTime.comp
    ((((substToFlat_polyTime hs).prod hcap).prod (const 0)).prod (hy.prod hn))

theorem substPreimagesBounded_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → SubstExpr} {cap y n : γ → ℕ}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => substPreimagesBounded (s x) (cap x) (y x) (n x))
      encIn (encList encNat) := by
  unfold substPreimagesBounded
  refine listDedup_polyTime (filterWithInput (substCandsBounded_polyTime hs hcap hy hn) ?_)
  poly_fields ⟨h1, hj⟩ from encProd encIn encNat
  have hlt := binary_lt' hj (hn.comp h1)
  have heq : ComputableInPolyTime
      (fun p : γ × ℕ => ((s p.1).eval p.2).elim (· == y p.1) (fun _ => false))
      (encProd encIn encNat) encBool :=
    sumElimPair (substExpr_eval_polyTime (hs.comp h1) hj)
      (binary_beq' (snd (encProd encIn encNat) encNat) (hy.comp (h1.comp (fst _ _))))
      (const false)
  exact bool_and' hlt heq

/-! ### Section 3: `AugFamily` constructors and polynomial-time evaluators -/

section AugFamilyPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem augFamily_broadcastSources_polyTime {count k width : γ → ℕ}
    (hcount : ComputableInPolyTime count encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hwidth : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => AugFamily.broadcastSources (count x) (k x) (width x))
      encIn eAugFamily :=
  eAugFamily_broadcastSources_polyTime hcount hk hwidth

theorem augFamily_broadcastLinks_polyTime {count k width : γ → ℕ}
    (hcount : ComputableInPolyTime count encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hwidth : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => AugFamily.broadcastLinks (count x) (k x) (width x))
      encIn eAugFamily :=
  eAugFamily_broadcastLinks_polyTime hcount hk hwidth

theorem augFamily_adjacentRow_polyTime {n a w : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => AugFamily.adjacentRow (n x) (a x) (w x))
      encIn eAugFamily :=
  eAugFamily_adjacentRow_polyTime hn ha hw

/-- `EqualityTail.gates` for affine input wire slices `a0 + j` and `b0 + j`. -/
def equalityTailAffine (frontier a0 b0 k : ℕ) : List (Circuits.Boolean.Op × List ℕ) :=
  ((List.range k).flatMap fun j => EqualityTail.head (frontier + 5 * j) (a0 + j) (b0 + j)) ++
    [(.const true, [])] ++
    ((List.range k).map fun j =>
      (.and, [frontier + 5 * (k - 1 - j) + 4, frontier + 5 * k + j]))

theorem equalityTailAffine_eq (frontier a0 b0 k : ℕ) :
    equalityTailAffine frontier a0 b0 k =
      EqualityTail.gates frontier (fun j : Fin k => a0 + j.val) (fun j : Fin k => b0 + j.val) := by
  unfold equalityTailAffine EqualityTail.gates EqualityTail.heads EqualityTail.joins
  congr 2
  · rw [List.flatMap_def, List.map_range_eq_ofFn]
  · rw [List.map_range_eq_ofFn]

theorem equalityTailAffine_polyTime {frontier a0 b0 k : γ → ℕ}
    (hf : ComputableInPolyTime frontier encIn encNat)
    (ha : ComputableInPolyTime a0 encIn encNat)
    (hb : ComputableInPolyTime b0 encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => equalityTailAffine (frontier x) (a0 x) (b0 x) (k x))
      encIn (encList encGate) := by
  have hrng : ComputableInPolyTime (fun x => List.range (k x)) encIn (encList encUnary) := by
    fun_prop
  have hheads := flatMapPair hrng (by
    have h1 := fst encIn encUnary
    have hj := unary_to_binary.comp (snd encIn encUnary)
    have hfr := binary_add' (hf.comp h1) (binary_mul' (const 5) hj)
    have haj := binary_add' (ha.comp h1) hj
    have hbj := binary_add' (hb.comp h1) hj
    exact cons' (gate_mk_polyTime .and (cons' haj (cons' hbj (const []))))
      (cons' (gate_mk_polyTime .not (cons' haj (const [])))
        (cons' (gate_mk_polyTime .not (cons' hbj (const [])))
          (cons' (gate_mk_polyTime .and
              (cons' (binary_add' hfr (const 1)) (cons' (binary_add' hfr (const 2)) (const []))))
            (cons' (gate_mk_polyTime .or
                (cons' hfr (cons' (binary_add' hfr (const 3)) (const [])))) (const []))))))
  have hjoins := mapPair hrng (by
    have h1 := fst encIn encUnary
    have hj := unary_to_binary.comp (snd encIn encUnary)
    have hkB := unary_to_binary.comp (hk.comp h1)
    have hsub := binary_sub' (binary_sub' hkB (const 1)) hj
    have hw1 := binary_add' (binary_add' (hf.comp h1) (binary_mul' (const 5) hsub)) (const 4)
    have hw2 := binary_add' (binary_add' (hf.comp h1) (binary_mul' (const 5) hkB)) hj
    exact gate_mk_polyTime .and (cons' hw1 (cons' hw2 (const []))))
  have hmid : ComputableInPolyTime (fun _ : γ => [(Circuits.Boolean.Op.const true, ([] : List ℕ))])
      encIn (encList encGate) := const _
  exact (append' (append' hheads hmid) hjoins).of_enc_eq fun x => rfl

/-- Explicit binary/unary formula for `(Probe.AdjacentCode.row a w t frontier).gates`. -/
private def adjacentRowCodeAux (a w t frontier : ℕ) : RawCode :=
  let r := (a + (w + w)) + 1
  let here := r * t
  let before := r * (t - 1)
  if t = 0 then
    let firstG := equalityTailAffine frontier (here + a + 1) (here + a + w + 1) w
    let firstOut := frontier + 6 * w
    (firstG ++ [(.or, [here, firstOut])], [frontier + (6 * w + 1)])
  else
    let f1 := frontier
    let same1G := equalityTailAffine f1 (before + 1) (here + 1) a
    let same1Out := f1 + 6 * a
    let f2 := f1 + (6 * a + 1)
    let prevG := equalityTailAffine f2 (here + a + 1) (before + a + 1) w
    let prevOut := f2 + 6 * w
    let f3 := f2 + (6 * w + 1)
    let leftOut := f3
    let f4 := f3 + 1
    let same2G := equalityTailAffine f4 (before + 1) (here + 1) a
    let same2Out := f4 + 6 * a
    let f5 := f4 + (6 * a + 1)
    let negOut := f5
    let f6 := f5 + 1
    let firstG := equalityTailAffine f6 (here + a + 1) (here + a + w + 1) w
    let firstOut := f6 + 6 * w
    let f7 := f6 + (6 * w + 1)
    let rightOut := f7
    let f8 := f7 + 1
    let midOut := f8
    let f9 := f8 + 1
    let gates :=
      same1G ++ prevG ++ [(.and, [same1Out, prevOut])] ++
        (same2G ++ [(.not, [same2Out])] ++ firstG ++ [(.and, [negOut, firstOut])]) ++
        [(.or, [leftOut, rightOut])] ++ [(.or, [here, midOut])]
    (gates, [f9])

private theorem adjacentRowCodeAux_eq (a w t frontier : ℕ) :
    adjacentRowCodeAux a w t frontier =
      ((Probe.AdjacentCode.row a w t frontier).gates,
        [(Probe.AdjacentCode.row a w t frontier).output]) := by
  unfold adjacentRowCodeAux Probe.AdjacentCode.row
  split_ifs with ht
  · simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.input,
      Probe.AdjacentCode.compare, List.nil_append, List.length_nil, Nat.add_zero,
      equalityTailAffine_eq, AugFamily.length_equalityTail_gates]
  · simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
      Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
      List.nil_append, List.length_nil, List.length_append, List.length_singleton,
      equalityTailAffine_eq, AugFamily.length_equalityTail_gates, List.append_assoc, Nat.add_zero,
      Nat.add_assoc]

private theorem adjacentRowCodeAux_polyTime {a w t frontier : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat)
    (hf : ComputableInPolyTime frontier encIn encNat) :
    ComputableInPolyTime (fun x => adjacentRowCodeAux (a x) (w x) (t x) (frontier x))
      encIn encCode := by
  have haB := unary_to_binary.comp ha
  have hwB := unary_to_binary.comp hw
  have hr := binary_add' (binary_add' haB (binary_add' hwB hwB)) (const 1)
  have hhere := binary_mul' hr ht
  have hbefore := binary_mul' hr (binary_sub' ht (const 1))
  have ht0 := binary_beq' ht (const 0)
  have h6a := binary_mul' (const 6) haB
  have h6w := binary_mul' (const 6) hwB
  have hzero : ComputableInPolyTime
      (fun x =>
        let r := (a x + (w x + w x)) + 1
        let here := r * t x
        let firstG := equalityTailAffine (frontier x) (here + a x + 1) (here + a x + w x + 1) (w x)
        (firstG ++ [(.or, [here, frontier x + 6 * w x])], [frontier x + (6 * w x + 1)]))
      encIn encCode := by
    have hfg := equalityTailAffine_polyTime hf
      (binary_add' (binary_add' hhere haB) (const 1))
      (binary_add' (binary_add' (binary_add' hhere haB) hwB) (const 1)) hw
    have hg := append' hfg (cons' (gate_mk_polyTime .or
      (cons' hhere (cons' (binary_add' hf h6w) (const [])))) (const []))
    have ho := cons' (binary_add' hf (binary_add' h6w (const 1))) (const [])
    exact hg.prod ho
  have hnz : ComputableInPolyTime
      (fun x =>
        let r := (a x + (w x + w x)) + 1
        let here := r * t x
        let before := r * (t x - 1)
        let f1 := frontier x
        let same1G := equalityTailAffine f1 (before + 1) (here + 1) (a x)
        let f2 := f1 + (6 * a x + 1)
        let prevG := equalityTailAffine f2 (here + a x + 1) (before + a x + 1) (w x)
        let f3 := f2 + (6 * w x + 1)
        let f4 := f3 + 1
        let same2G := equalityTailAffine f4 (before + 1) (here + 1) (a x)
        let f5 := f4 + (6 * a x + 1)
        let f6 := f5 + 1
        let firstG := equalityTailAffine f6 (here + a x + 1) (here + a x + w x + 1) (w x)
        let f7 := f6 + (6 * w x + 1)
        let f8 := f7 + 1
        let f9 := f8 + 1
        (same1G ++ prevG ++ [(.and, [f1 + 6 * a x, f2 + 6 * w x])] ++
          (same2G ++ [(.not, [f4 + 6 * a x])] ++ firstG ++ [(.and, [f5, f6 + 6 * w x])]) ++
          [(.or, [f3, f7])] ++ [(.or, [here, f8])], [f9]))
      encIn encCode := by
    have hf2 := binary_add' hf (binary_add' h6a (const 1))
    have hf3 := binary_add' hf2 (binary_add' h6w (const 1))
    have hf4 := binary_add' hf3 (const 1)
    have hf5 := binary_add' hf4 (binary_add' h6a (const 1))
    have hf6 := binary_add' hf5 (const 1)
    have hf7 := binary_add' hf6 (binary_add' h6w (const 1))
    have hf8 := binary_add' hf7 (const 1)
    have hf9 := binary_add' hf8 (const 1)
    have hb1 := binary_add' hbefore (const 1)
    have hh1 := binary_add' hhere (const 1)
    have hha1 := binary_add' (binary_add' hhere haB) (const 1)
    have hba1 := binary_add' (binary_add' hbefore haB) (const 1)
    have hhaw1 := binary_add' (binary_add' (binary_add' hhere haB) hwB) (const 1)
    have hs1 := equalityTailAffine_polyTime hf hb1 hh1 ha
    have hp1 := equalityTailAffine_polyTime hf2 hha1 hba1 hw
    have hg1 := cons' (gate_mk_polyTime .and
      (cons' (binary_add' hf h6a) (cons' (binary_add' hf2 h6w) (const [])))) (const [])
    have hs2 := equalityTailAffine_polyTime hf4 hb1 hh1 ha
    have hg2 := cons' (gate_mk_polyTime .not (cons' (binary_add' hf4 h6a) (const []))) (const [])
    have hfg := equalityTailAffine_polyTime hf6 hha1 hhaw1 hw
    have hg3 := cons' (gate_mk_polyTime .and
      (cons' hf5 (cons' (binary_add' hf6 h6w) (const [])))) (const [])
    have hg4 := cons' (gate_mk_polyTime .or (cons' hf3 (cons' hf7 (const [])))) (const [])
    have hg5 := cons' (gate_mk_polyTime .or (cons' hhere (cons' hf8 (const [])))) (const [])
    have hpart2 := append' (append' (append' hs2 hg2) hfg) hg3
    have hall := append' (append' (append' (append' (append' hs1 hp1) hg1) hpart2) hg4) hg5
    exact hall.prod (cons' hf9 (const []))
  have h := ht0.ite hzero hnz
  refine h.of_enc_eq fun x => ?_
  congr 1
  unfold adjacentRowCodeAux
  by_cases htx : t x = 0 <;> simp [htx]

theorem augFamily_memberCode_polyTime {fam : γ → AugFamily} {t : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).memberCode (t x)) encIn encCode := by
  let payload := encProd encNat (encProd encUnary encUnary)
  poly_fields ⟨input, count, a, width⟩ from encProd encIn payload
  have aB := unary_to_binary.comp a
  have widthB := unary_to_binary.comp width
  have broadcast := binary_add' (binary_add' aB (const 1)) widthB
  have adjacent := binary_add' (binary_add' aB (binary_add' widthB widthB)) (const 1)
  have inputs := binary_mul' count broadcast
  have index := ht.comp input
  have bit := binary_div' index count
  have offset := binary_mul' broadcast (binary_mod' index count)
  have tag := binary_add' aB offset
  have value := binary_add' (binary_add' (binary_add' aB (const 1)) bit) offset
  have gates := cons' (gate_mk_polyTime .not (cons' tag (const [])))
    (cons' (gate_mk_polyTime .and (cons' inputs (cons' value (const [])))) (const []))
  have base := (const (encOut := encList encGate)
    [(Circuits.Boolean.Op.const false, [])]).prod (cons' inputs (const []))
  have prev := binary_mul' broadcast (binary_sub' index (const 1))
  have next := binary_mul' broadcast index
  have link := (equalityTailAffine_polyTime inputs prev next a).prod
    (cons' (binary_add' inputs (binary_mul' (const 6) aB)) (const []))
  have hcases := (eAugFamily_elim_polyTime
    (gates.prod (cons' (binary_add' inputs (const 1)) (const [])))
    ((binary_beq' index (const 0)).ite base link)
    (adjacentRowCodeAux_polyTime a width index (binary_mul' count adjacent))).comp
      (id'.prod hfam)
  refine hcases.of_enc_eq fun x => ?_
  congr 1
  cases hf : fam x with
  | broadcastSources count k width =>
    simp [hf, eAugFamily_elim, eAugFamily_toSum, AugFamily.memberCode, BroadcastNative.sourcePair]
  | broadcastLinks count k width =>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inr, Sum.elim_inl,
      Function.comp_apply, AugFamily.memberCode, beq_iff_eq]
    split_ifs with ht0
    · rfl
    · rw [equalityTailAffine_eq]
      congr 2
      · funext j; exact Nat.add_comm _ _
      · funext j; exact Nat.add_comm _ _
  | adjacentRow n a w =>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inr, Function.comp_apply,
      AugFamily.memberCode]
    exact (adjacentRowCodeAux_eq a w (t x) (n * ((a + (w + w)) + 1))).symm

/-- Each family uses the same two unary fields for its size and arity formulas. -/
private theorem augFamily_size_arity_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => ((fam x).sizeSum (m x), (fam x).aritySum (m x)))
      encIn (encProd encNat encNat) := by
  let payload := encProd encNat (encProd encUnary encUnary)
  have count := hm.comp (fst encIn payload)
  have fields := snd' (snd encIn payload)
  have a := unary_to_binary.comp (fst' fields)
  have w := unary_to_binary.comp (snd' fields)
  have empty := binary_beq' count (const 0)
  have rest := binary_sub' count (const 1)
  have row (c : ℕ) := empty.ite (const 0)
    (binary_add' (binary_add' (binary_mul' (const c) w) (const 2))
      (binary_mul' rest
        (binary_add' (binary_add' (binary_mul' (const (2 * c)) a)
          (binary_mul' (const (2 * c)) w)) (const 9))))
  have size := empty.ite (const 0) (binary_add' (const 1)
    (binary_mul' rest (binary_add' (binary_mul' (const 6) a) (const 1))))
  have arity := empty.ite (const 0) (binary_mul' rest (binary_mul' (const 10) a))
  have cases := (eAugFamily_elim_polyTime
    ((binary_mul' (const 2) count).prod (binary_mul' (const 3) count))
    (size.prod arity) ((row 6).prod (row 10))).comp (id'.prod hfam)
  refine cases.of_enc_eq fun x => ?_
  congr 1
  cases hf : fam x <;>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inr, Sum.elim_inl,
      Function.comp_apply, AugFamily.sizeSum, AugFamily.aritySum, beq_iff_eq]

theorem augFamily_sizeSum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).sizeSum (m x)) encIn encNat :=
  fst' (augFamily_size_arity_polyTime hfam hm)

theorem augFamily_outputSum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (_hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).outputSum (m x)) encIn encNat :=
  hm.of_enc_eq fun _ => rfl

theorem augFamily_aritySum_polyTime {fam : γ → AugFamily} {m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun x => (fam x).aritySum (m x)) encIn encNat :=
  snd' (augFamily_size_arity_polyTime hfam hm)

theorem augFamily_outputsAllGates_polyTime {fam : γ → AugFamily} {n m : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => DagCodeFamilyPrev.outputsAllGates (fam x) (n x) (m x))
      encIn encBool := by
  let payload := encProd encNat (encProd encUnary encUnary)
  poly_fields ⟨input, count, a, width⟩ from encProd encIn payload
  have aB := unary_to_binary.comp a
  have widthB := unary_to_binary.comp width
  have broadcast := binary_add' (binary_add' aB (const 1)) widthB
  have adjacent := binary_add' (binary_add' aB (binary_add' widthB widthB)) (const 1)
  have inputs := binary_mul' count broadcast
  have hcases := (eAugFamily_elim_polyTime
    (binary_le' (hn.comp input) (binary_add' inputs (const 1)))
    (binary_le' (hn.comp input) inputs)
    (binary_le' (hn.comp input) (binary_mul' count adjacent))).comp (id'.prod hfam)
  refine hcases.of_enc_eq fun x => ?_
  congr 1
  cases hf : fam x <;>
    simp [hf, eAugFamily_elim, eAugFamily_toSum, DagCodeFamilyPrev.outputsAllGates]

/-- Well-formedness condition guaranteeing that `AugFamily.inputMembers` avoids its exponential
`List.range m` fallback branch. -/
def augFamilyValidBounds : AugFamily → ℕ → ℕ → Prop
  | .broadcastSources count k width, n, m =>
    count ≠ 0 ∧ n ≤ count * (k + 1 + width) ∧ m ≤ width * count
  | .broadcastLinks count k width, n, _ => n ≤ count * (k + 1 + width)
  | .adjacentRow n' a w, n, _ => n ≤ n' * ((a + (w + w)) + 1)

/-- Polynomial-time version of `AugFamily.inputMembers`, returning `[]` on malformed bounds instead
of `List.range m`. -/
def augFamilyInputMembersBounded : AugFamily → ℕ → ℕ → ℕ → List ℕ
  | .broadcastSources count k width, n, m, w =>
    let R := k + 1 + width
    if count = 0 ∨ count * R < n ∨ width * count < m then []
    else
      let r := w / R
      let off := w % R
      if off = k then (List.range width).map fun bit => r + count * bit
      else if k + 1 ≤ off then [r + count * (off - (k + 1))]
      else []
  | .broadcastLinks count k width, n, _, w =>
    let R := k + 1 + width
    if count * R < n then []
    else
      let r := w / R
      let off := w % R
      if off < k then [r, r + 1] else []
  | .adjacentRow n' a w, n, _, wire =>
    let R := (a + (w + w)) + 1
    if n' * R < n then []
    else
      let r := wire / R
      [r, r + 1]

theorem augFamilyInputMembersBounded_eq {fam : AugFamily} {n m w : ℕ}
    (h : augFamilyValidBounds fam n m) :
    augFamilyInputMembersBounded fam n m w = DagCodeFamilyPrev.inputMembers fam n m w := by
  cases fam with
  | broadcastSources count k width =>
    obtain ⟨hc, hn, hm⟩ := h
    have hnbad : ¬ (count = 0 ∨ count * (k + 1 + width) < n ∨ width * count < m) := by omega
    simp [augFamilyInputMembersBounded, DagCodeFamilyPrev.inputMembers, AugFamily.inputMembers,
      hnbad]
  | broadcastLinks count k width =>
    simp only [augFamilyValidBounds] at h
    have hnbad : ¬ count * (k + 1 + width) < n := by omega
    simp [augFamilyInputMembersBounded, DagCodeFamilyPrev.inputMembers, AugFamily.inputMembers,
      hnbad]
  | adjacentRow n' a w =>
    simp only [augFamilyValidBounds] at h
    have hnbad : ¬ n' * ((a + (w + w)) + 1) < n := by omega
    simp [augFamilyInputMembersBounded, DagCodeFamilyPrev.inputMembers, AugFamily.inputMembers,
      hnbad]

theorem augFamily_inputMembersBounded_polyTime {fam : γ → AugFamily} {n m w : γ → ℕ}
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hn : ComputableInPolyTime n encIn encNat)
    (hm : ComputableInPolyTime m encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => augFamilyInputMembersBounded (fam x) (n x) (m x) (w x))
      encIn (encList encNat) := by
  let payload := encProd encNat (encProd encUnary encUnary)
  poly_fields ⟨input, count, a, width⟩ from encProd encIn payload
  have aB := unary_to_binary.comp a
  have widthB := unary_to_binary.comp width
  have broadcast := binary_add' (binary_add' aB (const 1)) widthB
  have adjacent := binary_add' (binary_add' aB (binary_add' widthB widthB)) (const 1)
  have outside := binary_lt' (binary_mul' count broadcast) (hn.comp input)
  have bad := bool_or' (binary_beq' count (const 0))
    (bool_or' outside (binary_lt' (binary_mul' widthB count) (hm.comp input)))
  have row := binary_div' (hw.comp input) broadcast
  have offset := binary_mod' (hw.comp input) broadcast
  have bits : ComputableInPolyTime (fun p : γ × (ℕ × ℕ × ℕ) => List.range p.2.2.2)
      (encProd encIn payload) (encList encUnary) := by fun_prop
  have sources := mapPair bits (by
    have hp := fst (encProd encIn payload) encUnary
    have bit := unary_to_binary.comp (snd (encProd encIn payload) encUnary)
    exact binary_add' (row.comp hp) (binary_mul' (count.comp hp) bit))
  have single := cons' (binary_add' row
    (binary_mul' count (binary_sub' offset (binary_add' aB (const 1))))) (const [])
  have other := binary_div' (hw.comp input) adjacent
  have hcases := (eAugFamily_elim_polyTime
    (bad.ite (const []) ((binary_beq' offset aB).ite sources
      (ite_decide (binary_le' (binary_add' aB (const 1)) offset) single (const []))))
    (ite_decide outside (const []) (ite_decide (binary_lt' offset aB)
      (cons' row (cons' (binary_add' row (const 1)) (const []))) (const [])))
    (ite_decide (binary_lt' (binary_mul' count adjacent) (hn.comp input)) (const [])
      (cons' other (cons' (binary_add' other (const 1)) (const []))))).comp (id'.prod hfam)
  refine hcases.of_enc_eq fun x => ?_
  congr 1
  cases hf : fam x with
  | broadcastSources count k width =>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inl, Function.comp_apply,
      augFamilyInputMembersBounded, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  | broadcastLinks count k width =>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inr, Sum.elim_inl,
      Function.comp_apply, augFamilyInputMembersBounded]
  | adjacentRow n' a w =>
    simp only [hf, eAugFamily_elim, eAugFamily_toSum, Sum.elim_inr, Function.comp_apply,
      augFamilyInputMembersBounded]

end AugFamilyPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

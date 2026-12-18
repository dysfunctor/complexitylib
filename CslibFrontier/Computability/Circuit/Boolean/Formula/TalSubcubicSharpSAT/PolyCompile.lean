/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `MultiTapeTM` polynomial-time and streaming complexity certificates for Tal `#FormulaSAT`

`ComputableInPolyTime` certificates for the canonical `FormulaToken → NnfTok` translator,
small-subformula canonicalizer, macro-tree decomposition, and integer conditional-expectation
chooser, together with native `ComputableInOWithOutput` bounds for `dedupSorted`,
`bruteForceWeighted`,
`shrinkRound`, and `talFinalStage`.

## Main results

* `pt_encDeMorgan_toks`, `pt_formulaTokensToNnf`, `pt_simplifyNnfToks`,
  `pt_talGuardBool`, `pt_buildMinNnfTable_talK`, `pt_leafCountToks`, `pt_talM`: native
  polynomial-time certificates for the front-end token and canonicalizer stages.
* `computableInO_bruteForceWeighted`, `computableInO_shrinkRound`,
  `computableInO_talFinalStage`: native `MultiTapeTM` streaming `ComputableInOWithOutput` bounds for
  the
  shrinking rounds and final stage.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Finset Function
open scoped BigOperators

/-! ### Internal encodings for auxiliary polynomial-time records -/

private enc_structure encSpineState : SpineState where
  done : encBool,
  isBranch : encBool,
  isOr : encBool,
  ctxL : encNnfToks,
  ctxR : encNnfToks,
  cur : encNnfToks,
  u1 : encNnfToks,
  u2 : encNnfToks

private structure TableDec where
  n : ℕ
  table : List MinNnfEntry
  dec : List (ℕ × Bool)

private enc_structure encTableDec : TableDec where
  n : encUnary,
  table : (encList encMinNnfEntry),
  dec : (encList (encProd encNat encBool))

private structure BinomArgs where
  a : ℕ
  n' : ℕ
  c : ℕ
  r : ℕ
  mLo : ℕ

private enc_structure encBinomArgs : BinomArgs where
  a : encUnary,
  n' : encUnary,
  c : encUnary,
  r : encUnary,
  mLo : encUnary

private structure ChoosePar where
  n : ℕ
  table : List MinNnfEntry
  n' : ℕ
  bX : ℕ
  mLo : ℕ
  comps : List (List NnfTok)

private enc_structure encChoosePar : ChoosePar where
  n : encUnary,
  table : (encList encMinNnfEntry),
  n' : encUnary,
  bX : encNat,
  mLo : encUnary,
  comps : (encList encNnfToks)

private enc_structure encChooseFreeState : ChooseFreeState where
  dec : (encList (encProd encNat encBool)),
  freeCount : encUnary,
  rem : encUnary

private structure ChooseIn where
  env : RoundEnv
  bX : ℕ
  mLo : ℕ
  vLight : List ℕ
  comps : List (List NnfTok)

private enc_structure encChooseIn : ChooseIn where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary,
  vLight : (encList encNat),
  comps : (encList encNnfToks)

private structure HeavyPar where
  hCnt : ℕ
  dMax : ℕ

private enc_structure encHeavyPar : HeavyPar where
  hCnt : encUnary,
  dMax : encUnary

private structure DecompPar where
  env : RoundEnv
  bX : ℕ
  mLo : ℕ

private enc_structure encDecompPar : DecompPar where
  env : encRoundEnv,
  bX : encNat,
  mLo : encUnary

attribute [local irreducible] encNnfTok encMinNnfEntry encMacroTok
  encSpineState encTableDec encBinomArgs encChoosePar encChooseFreeState encChooseIn
  encHeavyPar encDecompPar encNat encUnary

/-! ### Front-end `encDeMorganFormula`, parameter schedule, and NNF token engine -/

@[fun_prop]
theorem pt_encDeMorgan_toks :
    ComputableInPolyTime (fun x : Σ n, Formula signature n => x.2.tokens)
      encDeMorganFormula (encList encFormulaToken) :=
  (snd encUnary (encList encFormulaToken)).comp
    (sigmaView encUnary (encList encFormulaToken)
      (fun _ (F : Formula signature _) => F.tokens) fun _ _ => rfl)

@[fun_prop]
private theorem pt_talK : ComputableInPolyTime talK encUnary encUnary := by
  polytime [talK]

@[fun_prop]
private theorem pt_talA : ComputableInPolyTime talA encUnary encUnary := by
  polytime [talA]

@[fun_prop]
theorem pt_talM (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talM q) encUnary encUnary := by
  unfold talM
  have hroot : ComputableInPolyTime (Nat.nthRoot q) encUnary encUnary := by
    have hbin : ComputableInPolyTime (Nat.nthRoot q) encUnary encNat :=
      binary_nthRoot' (const q) unary_to_binary
    refine (binary_min_unary' id' hbin).of_enc_eq fun n => congrArg encUnary ?_
    exact (Nat.min_eq_right (Nat.nthRoot_le_self (by omega) n)).symm
  polytime

@[fun_prop]
private theorem pt_talStop (q : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (talStop q) encUnary encUnary := by
  have := pt_talM q hq
  polytime [talStop]

@[fun_prop]
private theorem pt_negateNnfTok : ComputableInPolyTime negateNnfTok encNnfTok encNnfTok := by
  polytime [negateNnfTok]

@[fun_prop]
private theorem pt_negateNnfToks : ComputableInPolyTime negateNnfToks encNnfToks encNnfToks := by
  polytime [negateNnfToks]

private theorem pt_toNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × FormulaToken => toNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
  have hb : ComputableInPolyTime (fun t => encFormulaToken t) encFormulaToken encBits :=
    of_eq fun _ => rfl
  have bit (k : ℕ) : ComputableInPolyTime (fun t => (encFormulaToken t)[k]?.getD false)
      encFormulaToken encBool :=
    optionGetDWithInput (bitsGetElem? hb (const k)) (const false)
  have hvar : ComputableInPolyTime
      (fun t => match t with | .input i => i | _ => 0) encFormulaToken encNat := by
    have hdrop : ComputableInPolyTime (fun t => (encFormulaToken t).drop 2)
        encFormulaToken encBits := bitsDropWithInput hb (const 2)
    refine ((bool_and' (bool_not.comp (bit 0)) (bit 1)).ite hdrop (const [])).of_enc_eq fun t => by
      cases t with
      | input _ => simp [encFormulaToken, encBits_apply]
      | const b => cases b <;> simp [encFormulaToken, encNat_apply, encBits_apply]
      | not | and | or => simp [encFormulaToken, encNat_apply, encBits_apply]
  have hbin (tag : ℕ) : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else (⟨tag, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    polytime
  have hnot : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    polytime
  have hleaf : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if (encFormulaToken p.2)[1]?.getD false then
          [⟨1, match p.2 with | .input i => i | _ => 0⟩] :: p.1
        else if (encFormulaToken p.2)[2]?.getD false then [⟨3, 0⟩] :: p.1
        else [⟨2, 0⟩] :: p.1)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) := by
    have _ := bit 1; have _ := bit 2
    polytime
  have hgate : ComputableInPolyTime
      (fun p : List (List NnfTok) × FormulaToken =>
        if (encFormulaToken p.2)[1]?.getD false then
          if (encFormulaToken p.2)[2]?.getD false then
            if p.1.isEmpty || p.1.tail.isEmpty then p.1
            else (⟨5, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail
          else
            if p.1.isEmpty || p.1.tail.isEmpty then p.1
            else (⟨4, 0⟩ :: p.1.headD [] ++ p.1.tail.headD []) :: p.1.tail.tail
        else if p.1.isEmpty then p.1 else negateNnfToks (p.1.headD []) :: p.1.tail)
      (encProd (encList encNnfToks) encFormulaToken) (encList encNnfToks) :=
    ((bit 1).comp (snd _ _)).ite (((bit 2).comp (snd _ _)).ite (hbin 5) (hbin 4)) hnot
  refine (((bit 0).comp (snd _ _)).ite hgate hleaf).of_enc_eq fun ⟨stk, tok⟩ =>
    congrArg (encList encNnfToks) ?_
  cases tok with
  | input _ => rfl
  | const b => cases b <;> rfl
  | not => cases stk <;> rfl
  | and | or =>
    cases stk with
    | nil => rfl
    | cons _ r => cases r <;> rfl

private theorem encList_nnfToks_le_of_bound {L : List (List NnfTok)} {M B : ℕ}
    (hsum : (L.map List.length).sum ≤ M) (hlen : L.length ≤ M)
    (htok : ∀ a ∈ L, ∀ t ∈ a, (encNnfTok t).length ≤ B) :
    (encList encNnfToks L).length ≤ M * (2 * (M * (2 * B + 1)) + 1) := by
  refine length_encList_le_mul encNnfToks hlen fun a ha => ?_
  have hal : a.length ≤ M :=
    (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans hsum
  exact length_encList_le_mul encNnfTok hal (htok a ha)

private theorem toNnfStep_bounds (l : List FormulaToken) {B : ℕ}
    (hl : ∀ f ∈ l, (encFormulaToken f).length ≤ B) :
    ∀ (stk : List (List NnfTok)),
      (∀ a ∈ stk, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B) →
      let res := l.foldl toNnfStep stk
      res.length ≤ stk.length + l.length ∧
      (res.map List.length).sum ≤ (stk.map List.length).sum + l.length ∧
      ∀ a ∈ res, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
  induction l with
  | nil => intro stk htok; exact ⟨le_rfl, le_rfl, htok⟩
  | cons f fs ih =>
    intro stk htok
    have hstep : (toNnfStep stk f).length ≤ stk.length + 1 ∧
        ((toNnfStep stk f).map List.length).sum ≤ (stk.map List.length).sum + 1 ∧
        ∀ a ∈ toNnfStep stk f, ∀ t ∈ a, t.tag ≤ 5 ∧ t.varIdx.size ≤ B := by
      have hf := hl f (List.mem_cons_self ..)
      cases f with
      | input v =>
        have hv : v.size ≤ B := by
          simp only [encFormulaToken, Function.Embedding.coeFn_mk, List.length_cons,
            encNat_apply, Nat.size_eq_bits_len] at hf
          omega
        refine ⟨by simp [toNnfStep], by simp [toNnfStep]; omega, fun c hc t ht => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact (List.mem_singleton.1 ht) ▸ ⟨by simp, hv⟩
        · exact htok c hc' t ht
      | const b =>
        cases b <;>
          refine ⟨by simp [toNnfStep], by simp [toNnfStep]; omega, fun c hc t ht => ?_⟩ <;>
          (rcases List.mem_cons.1 hc with rfl | hc'
           · exact (List.mem_singleton.1 ht) ▸ ⟨by decide, by simp⟩
           · exact htok c hc' t ht)
      | not =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a rest =>
          refine ⟨by simp [toNnfStep], by simp [toNnfStep, negateNnfToks], fun c hc t ht => ?_⟩
          rcases List.mem_cons.1 hc with rfl | hc'
          · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
            obtain ⟨_, hv0⟩ := htok a (List.mem_cons_self ..) t₀ ht₀
            unfold negateNnfTok
            split_ifs <;> exact ⟨by simp, by simp [hv0]⟩
          · exact htok c (List.mem_cons_of_mem _ hc') t ht
      | and | or =>
        cases stk with
        | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
        | cons a r =>
          cases r with
          | nil => exact ⟨Nat.le_succ _, Nat.le_succ _, htok⟩
          | cons b r' =>
            refine ⟨by simp [toNnfStep], by simp only [toNnfStep, List.map_cons, List.sum_cons,
              List.length_cons, List.length_append]; omega, fun c hc t ht => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
              rcases ht with rfl | ht | ht
              · exact ⟨by decide, by simp⟩
              · exact htok a (List.mem_cons_self ..) t ht
              · exact htok b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) t ht
            · exact htok c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc')) t ht
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (toNnfStep stk f) hstep.2.2
    exact ⟨by simp only [List.foldl_cons, List.length_cons]; omega,
      by simp only [List.foldl_cons, List.length_cons]; omega, h3⟩

@[fun_prop]
theorem pt_formulaTokensToNnf :
    ComputableInPolyTime formulaTokensToNnf (encList encFormulaToken) encNnfToks := by
  have hfold :
      ComputableInPolyTime (fun toks : List FormulaToken => toks.reverse.foldl toNnfStep [])
        (encList encFormulaToken) (encList encNnfToks) := by
    refine foldl' (listReverse encFormulaToken) (const []) pt_toNnfStep
      (B := fun toks => let L := (encList encFormulaToken toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1))
      (PolyBounded.of_polynomiallyBounded (fun toks => (encList encFormulaToken toks).length)
        (bound := fun L => L * (2 * (L * (2 * (L + 11) + 1)) + 1)) (by fun_prop))
      fun toks i _ => ?_
    set L := (encList encFormulaToken toks).length
    have hlen_le : toks.length ≤ L :=
      SizedListEncoding.length_le (encA := encFormulaToken) (encL := encList encFormulaToken) toks
    have hf_le : ∀ f ∈ toks.reverse.take i, (encFormulaToken f).length ≤ L := fun f hf =>
      SizedListEncoding.length_elem_le (encA := encFormulaToken) (encL := encList encFormulaToken)
        toks f (List.mem_reverse.1 (List.mem_of_mem_take hf))
    obtain ⟨h1, h2, h3⟩ := toNnfStep_bounds (toks.reverse.take i) hf_le [] (fun _ h => by simp at h)
    have hti : (toks.reverse.take i).length ≤ L := by
      simp only [List.length_take, List.length_reverse]; omega
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
    refine encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti)
      fun a ha t ht => ?_
    obtain ⟨ht1, ht2⟩ := h3 a ha t ht
    rw [length_encNnfTok]; omega
  unfold formulaTokensToNnf
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

@[fun_prop]
theorem pt_leafCountToks : ComputableInPolyTime leafCountToks encNnfToks encUnary := by
  polytime [leafCountToks]

@[fun_prop]
theorem pt_talGuardBool (q : ℕ) :
    ComputableInPolyTime (talGuardBool q) encDeMorganFormula encBool := by
  have _ : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1)
      encDeMorganFormula encNat :=
    unary_to_binary.comp (sigmaFst encUnary fun n => encFormula (n := n))
  have _ : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (formulaTokensToNnf x.2.tokens))
      encDeMorganFormula encNat :=
    unary_to_binary.comp (pt_leafCountToks.comp (pt_formulaTokensToNnf.comp pt_encDeMorgan_toks))
  polytime [talGuardBool]

@[fun_prop]
private theorem pt_mkAndNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkAndNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  polytime [mkAndNnfToks]

@[fun_prop]
private theorem pt_mkOrNnfToks :
    ComputableInPolyTime (fun p : List NnfTok × List NnfTok => mkOrNnfToks p.1 p.2)
      (encProd encNnfToks encNnfToks) encNnfToks := by
  polytime [mkOrNnfToks]

private theorem pt_simplifyNnfStep :
    ComputableInPolyTime (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2)
      (encProd (encList encNnfToks) encNnfTok) (encList encNnfToks) := by
  have heq : (fun p : List (List NnfTok) × NnfTok => simplifyNnfStep p.1 p.2) = fun p =>
      if p.2.tag = 4 then
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else mkAndNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
      else if p.2.tag = 5 then
        if p.1.isEmpty || p.1.tail.isEmpty then p.1
        else mkOrNnfToks (p.1.headD []) (p.1.tail.headD []) :: p.1.tail.tail
      else [p.2] :: p.1 := by
    funext ⟨stk, tok⟩
    dsimp only [simplifyNnfStep]
    cases stk with
    | nil => simp
    | cons _ r => cases r <;> simp
  rw [heq]; polytime

@[fun_prop]
theorem pt_simplifyNnfToks :
    ComputableInPolyTime simplifyNnfToks encNnfToks encNnfToks := by
  have hfold :
      ComputableInPolyTime (fun toks : List NnfTok => toks.reverse.foldl simplifyNnfStep [])
        encNnfToks (encList encNnfToks) := by
    refine foldl' (listReverse encNnfTok) (const []) pt_simplifyNnfStep
      (B := fun toks => let L := (encNnfToks toks).length
        L * (2 * (L * (2 * (L + 11) + 1)) + 1))
      (PolyBounded.of_polynomiallyBounded (fun toks => (encNnfToks toks).length)
        (bound := fun L => L * (2 * (L * (2 * (L + 11) + 1)) + 1)) (by fun_prop))
      fun toks i _ => ?_
    set L := (encNnfToks toks).length
    have hlen_le : toks.length ≤ L :=
      SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) toks
    have htok_le : ∀ t ∈ toks.reverse.take i, (encNnfTok t).length ≤ L := fun t ht =>
      SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) toks t
        (List.mem_reverse.1 (List.mem_of_mem_take ht))
    obtain ⟨h1, h2, h3⟩ := simplifyNnfStep_bounds (toks.reverse.take i) htok_le []
      (fun _ h => by simp at h)
    have hti : (toks.reverse.take i).length ≤ L := by
      simp only [List.length_take, List.length_reverse]; omega
    simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at h1 h2
    exact encList_nnfToks_le_of_bound (M := L) (B := L + 11) (h2.trans hti) (h1.trans hti)
      fun a ha t ht => (h3 a ha t ht).trans (by omega)
  unfold simplifyNnfToks
  exact listHeadDWithInput hfold (const ([⟨2, 0⟩] : List NnfTok))

private theorem pt_evalNnfStep :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encBits) encNnfTok) encBits := by
  let encP := encProd (encProd encBits encBits) encNnfTok
  have _ : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × NnfTok =>
        p.1.1.getD (min p.1.1.length p.2.varIdx) false) encP encBool :=
    bitsGetDWithInput (by polytime)
      (binary_min_unary' (by polytime) (by polytime)) false
  have heq : (fun p : (List Bool × List Bool) × NnfTok => evalNnfStep p.1.1 p.1.2 p.2) = fun p =>
      let b := p.1.1.getD (min p.1.1.length p.2.varIdx) false
      if p.2.tag = 0 then (!b) :: p.1.2
      else if p.2.tag = 1 then b :: p.1.2
      else if p.2.tag = 2 then false :: p.1.2
      else if p.2.tag = 3 then true :: p.1.2
      else if p.2.tag = 4 then
        if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
        else (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
      else
        if p.1.2.isEmpty || p.1.2.tail.isEmpty then p.1.2
        else (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail := by
    funext ⟨⟨assign, stk⟩, tok⟩
    have hget : assign.getD (min assign.length tok.varIdx) false =
        assign.getD tok.varIdx false := by
      by_cases h : tok.varIdx < assign.length
      · rw [Nat.min_eq_right h.le]
      · rw [Nat.min_eq_left (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]
    simp only [List.getD_eq_getElem?_getD] at hget
    dsimp only [evalNnfStep]
    cases stk with
    | nil => simp [hget]
    | cons a r => cases r <;> simp [hget]
  rw [heq]
  polytime

@[fun_prop]
private theorem pt_evalNnfToks :
    ComputableInPolyTime (fun p : List Bool × List NnfTok => evalNnfToks p.1 p.2)
      (encProd encBits encNnfToks) encBool := by
  have hfold : ComputableInPolyTime
      (fun p : List Bool × List NnfTok => p.2.reverse.foldl (evalNnfStep p.1) [])
      (encProd encBits encNnfToks) encBits := by
    refine foldlWith_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks)
      (par := fun p : List Bool × List NnfTok => p.1)
      (list := fun p : List Bool × List NnfTok => p.2.reverse) (init := fun _ => [])
      (step := evalNnfStep) (by polytime) (by polytime)
      (by polytime) pt_evalNnfStep (growth := fun _ => 1) (.const 1) fun p stk tok _ => ?_
    simp only [encBits_apply, evalNnfStep]
    split_ifs <;> (cases stk with | nil => simp | cons _ r => cases r <;> simp)
  polytime [evalNnfToks]

@[fun_prop]
private theorem pt_varsOfNnfToks :
    ComputableInPolyTime varsOfNnfToks encNnfToks (encList encNat) := by
  unfold varsOfNnfToks
  refine eraseDupsByWithInput ?_ (decide_eq' (fst _ _).snd' (snd _ _))
  polytime

@[fun_prop]
private theorem pt_substTok :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfTok) encNnfTok := by
  have heq : (fun p : List (ℕ × Bool) × NnfTok => substTok p.1 p.2) = fun p =>
      if p.2.tag = 0 || p.2.tag = 1 then
        (p.1.find? fun q => decide (q.1 = p.2.varIdx)).elim p.2 fun q =>
          if q.2 == decide (p.2.tag = 1) then ⟨3, 0⟩ else ⟨2, 0⟩
      else p.2 := by
    funext ⟨rho, t⟩
    dsimp only [substTok]
    by_cases h1 : (decide (t.tag = 0) || decide (t.tag = 1)) = true
    · simp only [h1, ↓reduceIte]
      cases rho.find? (fun q => decide (q.1 = t.varIdx)) <;> simp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [heq]; polytime

@[fun_prop]
private theorem pt_restrictNnfToks :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × List NnfTok => restrictNnfToks p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNnfToks) encNnfToks := by
  polytime [restrictNnfToks]

@[fun_prop]
private theorem pt_renameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => renameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => renameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold renameTok
    have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.idxOf p.2.varIdx)
        (encProd (encList encNat) encNnfTok) encNat :=
      unary_to_binary.comp (idxOfWithInput (fst _ _) (by polytime))
    polytime
  polytime [renameNnfToks]

@[fun_prop]
private theorem pt_unrenameNnfToks :
    ComputableInPolyTime (fun p : List ℕ × List NnfTok => unrenameNnfToks p.1 p.2)
      (encProd (encList encNat) encNnfToks) encNnfToks := by
  have htok : ComputableInPolyTime (fun p : List ℕ × NnfTok => unrenameTok p.1 p.2)
      (encProd (encList encNat) encNnfTok) encNnfTok := by
    unfold unrenameTok
    have _ : ComputableInPolyTime (fun p : List ℕ × NnfTok => p.1.getD p.2.varIdx 0)
        (encProd (encList encNat) encNnfTok) encNat :=
      listGetD_binary 0 (fst _ _) (encNnfTok_varIdx_polyTime (snd _ _))
    polytime
  polytime [unrenameNnfToks]

/-! ### Small-subformula canonicalizer (`buildMinNnfTable`) -/

@[fun_prop]
private theorem pt_ttAnd :
    ComputableInPolyTime (fun p : List Bool × List Bool => ttAnd p.1 p.2)
      (encProd encBits encBits) encBits :=
  bitsZipWithInput (· && ·) (fst _ _) (snd _ _)

@[fun_prop]
private theorem pt_ttOr :
    ComputableInPolyTime (fun p : List Bool × List Bool => ttOr p.1 p.2)
      (encProd encBits encBits) encBits :=
  bitsZipWithInput (· || ·) (fst _ _) (snd _ _)

@[fun_prop]
private theorem pt_enumList_talK :
    ComputableInPolyTime (fun n : ℕ => BitString.enumList (2 * talK n))
      encUnary (encList encBits) := by
  refine bitsEnumList (by polytime) (size := fun n => (n + 4) * (2 * (n + 4) + 1)) (by fun_prop)
    fun n => ?_
  have h1 := two_pow_two_mul_talK_le n
  have h2 : 2 * talK n ≤ n + 4 := by
    have := @Nat.lt_two_pow_self (2 * talK n); omega
  simp only [encUnary_apply, List.length_replicate]
  exact Nat.mul_le_mul h1 (by omega)

@[fun_prop]
private theorem pt_nnfTruthTable_talK :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => nnfTruthTable (2 * talK p.1) p.2)
      (encProd encUnary encNnfToks) encBits := by
  unfold nnfTruthTable
  have henum : ComputableInPolyTime (fun p : ℕ × List NnfTok => BitString.enumList (2 * talK p.1))
      (encProd encUnary encNnfToks) (encList encBits) :=
    pt_enumList_talK.comp (by polytime)
  exact mapToBitsWithInput henum (by polytime)

@[fun_prop]
private theorem pt_minNnfLevelCandidates :
    ComputableInPolyTime
      (fun p : List MinNnfEntry × ℕ => minNnfLevelCandidates p.1 p.2)
      (encProd (encList encMinNnfEntry) encUnary) (encList encMinNnfEntry) := by
  polytime [minNnfLevelCandidates]

@[fun_prop]
private theorem pt_minNnfStep :
    ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ => minNnfStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) := by
  unfold minNnfStep
  have hfresh : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ =>
        (minNnfLevelCandidates p.1.2 p.2).filter fun e =>
          !(p.1.2.any fun s => decide (s.tt = e.tt)))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) := by
    polytime
  have hdedup : ComputableInPolyTime
      (fun p : (ℕ × List MinNnfEntry) × ℕ =>
        ((minNnfLevelCandidates p.1.2 p.2).filter fun e =>
          !(p.1.2.any fun s => decide (s.tt = e.tt))).eraseDupsBy fun a b => decide (a.tt = b.tt))
      (encProd (encProd encUnary (encList encMinNnfEntry)) encUnary) (encList encMinNnfEntry) :=
    eraseDupsByWithInput hfresh (by polytime)
  exact listTakeWithInput (listAppend' (fst _ _).snd' hdedup) (fst _ _).fst'

private def MinNnfEntryOK (n : ℕ) (e : MinNnfEntry) : Prop :=
  e.tt.length ≤ n + 4 ∧ e.leafSz ≤ n + 4 ∧
  e.toks.length ≤ max 1 (2 * e.leafSz - 1) ∧ ∀ t ∈ e.toks, t.tag ≤ 5 ∧ t.varIdx ≤ n + 4

private theorem minNnfEntryOK_enc_le {n : ℕ} {e : MinNnfEntry} (he : MinNnfEntryOK n e) :
    (encMinNnfEntry e).length ≤ 10 * (n + 4) ^ 2 + 100 * (n + 4) + 100 := by
  obtain ⟨htt, hsz, hlen, htok⟩ := he
  have htl : (encNnfToks e.toks).length ≤ (2 * (n + 4) + 1) * (2 * (n + 15) + 1) := by
    refine length_encList_le_mul encNnfTok (by omega) fun t ht => ?_
    obtain ⟨h1, h2⟩ := htok t ht
    have hvs := Nat.size_le_self t.varIdx
    rw [length_encNnfTok]; omega
  have henc : (encMinNnfEntry e).length =
      2 * e.tt.length + 1 + (2 * e.leafSz + 1 + (encNnfToks e.toks).length) := by
    simp only [encMinNnfEntry_apply, encMinNnfEntryFields, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate]
  nlinarith

private theorem minNnfStep_inv (n ℓ : ℕ) (seen : List MinNnfEntry) (hℓ : ℓ ≤ 2 * talK n)
    (hseen : ∀ e ∈ seen, MinNnfEntryOK n e) :
    (minNnfStep (n + 64) seen ℓ).length ≤ n + 64 ∧
    ∀ e ∈ minNnfStep (n + 64) seen ℓ, MinNnfEntryOK n e := by
  have hk : 2 * talK n ≤ n + 4 := by
    have := two_pow_two_mul_talK_le n; have := @Nat.lt_two_pow_self (2 * talK n); omega
  refine ⟨by unfold minNnfStep; simp, fun e he => ?_⟩
  unfold minNnfStep at he
  rcases List.mem_append.1 (List.mem_of_mem_take he) with hs | hd
  · exact hseen e hs
  · have hcand : e ∈ minNnfLevelCandidates seen ℓ :=
      (List.mem_filter.1 (List.eraseDupsBy_sublist.subset hd)).1
    unfold minNnfLevelCandidates at hcand
    obtain ⟨ℓ₁, hℓ₁r, hcand⟩ := List.mem_flatMap.1 hcand
    have hℓ₁_lt : ℓ₁ < ℓ := List.mem_range.1 hℓ₁r
    split_ifs at hcand with h0
    · simp at hcand
    · obtain ⟨e₁, he₁, hcand⟩ := List.mem_flatMap.1 hcand
      obtain ⟨e₂, he₂, hmem2⟩ := List.mem_flatMap.1 hcand
      have h1s : e₁.leafSz = ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₁).2
      have h2s : e₂.leafSz = ℓ - ℓ₁ := of_decide_eq_true (List.mem_filter.1 he₂).2
      obtain ⟨h1t, _, h1l, h1k⟩ := hseen e₁ (List.mem_filter.1 he₁).1
      obtain ⟨h2t, _, h2l, h2k⟩ := hseen e₂ (List.mem_filter.1 he₂).1
      have hlen_c : e₁.toks.length + e₂.toks.length + 1 ≤ max 1 (2 * ℓ - 1) := by
        rw [h1s] at h1l; rw [h2s] at h2l; omega
      have hcomb (tag : ℕ) (htag : tag ≤ 5) (tt : List Bool) (htt : tt.length ≤ n + 4) :
          MinNnfEntryOK n ⟨tt, ℓ, ⟨tag, 0⟩ :: e₁.toks ++ e₂.toks⟩ := by
        refine ⟨htt, by dsimp only; omega,
          by simp only [List.length_cons, List.length_append]; omega, fun t ht => ?_⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append] at ht
        rcases ht with rfl | ht | ht
        · exact ⟨htag, by simp⟩
        · exact h1k t ht
        · exact h2k t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
      rcases hmem2 with rfl | rfl
      · exact hcomb 4 (by decide) _ (by simp only [ttAnd, List.length_zipWith]; omega)
      · exact hcomb 5 (by decide) _ (by simp only [ttOr, List.length_zipWith]; omega)

@[fun_prop]
theorem pt_buildMinNnfTable_talK :
    ComputableInPolyTime (fun n : ℕ => buildMinNnfTable (2 * talK n) (n + 64))
      encUnary (encList encMinNnfEntry) := by
  have hpow : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talK n)) encUnary encUnary :=
    ((length encBits).comp pt_enumList_talK).of_enc_eq fun n => by simp [BitString.length_enumList]
  let base0Fn : ℕ → List MinNnfEntry := fun n =>
    [⟨List.replicate (2 ^ (2 * talK n)) false, 0, [⟨2, 0⟩]⟩,
     ⟨List.replicate (2 ^ (2 * talK n)) true, 0, [⟨3, 0⟩]⟩]
  let base1Fn : ℕ → List MinNnfEntry := fun n =>
    (List.range (2 * talK n)).flatMap fun j =>
      [⟨nnfTruthTable (2 * talK n) [⟨0, j⟩], 1, [⟨0, j⟩]⟩,
       ⟨nnfTruthTable (2 * talK n) [⟨1, j⟩], 1, [⟨1, j⟩]⟩]
  have hbase0 : ComputableInPolyTime base0Fn encUnary (encList encMinNnfEntry) := by
    have _ : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) false)
        encUnary encBits := (bitsReplicate false).comp hpow
    have _ : ComputableInPolyTime (fun n => List.replicate (2 ^ (2 * talK n)) true)
        encUnary encBits := (bitsReplicate true).comp hpow
    polytime [base0Fn]
  have hbase1 : ComputableInPolyTime base1Fn encUnary (encList encMinNnfEntry) := by
    refine flatMapWithInput (range.comp (by polytime)) ?_
    have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
        (encProd encUnary encUnary) encNat := unary_to_binary.comp (snd _ _)
    have ht0 : ComputableInPolyTime (fun p : ℕ × ℕ => ([⟨0, p.2⟩] : List NnfTok))
        (encProd encUnary encUnary) encNnfToks := by polytime
    have ht1 : ComputableInPolyTime (fun p : ℕ × ℕ => ([⟨1, p.2⟩] : List NnfTok))
        (encProd encUnary encUnary) encNnfToks := by polytime
    have _ := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht0)
    have _ := pt_nnfTruthTable_talK.comp ((fst _ _).prod ht1)
    polytime
  have hinit : ComputableInPolyTime
      (fun n : ℕ => ((base0Fn n ++ base1Fn n).eraseDupsBy fun a b => decide (a.tt = b.tt)).take
        (n + 64)) encUnary (encList encMinNnfEntry) :=
    listTakeWithInput
      (eraseDupsByWithInput (listAppend' hbase0 hbase1) (by polytime)) (by polytime)
  unfold buildMinNnfTable
  refine foldlWith_inv (par := fun n : ℕ => n + 64)
    (list := fun n : ℕ => (List.range (2 * talK n + 1)).drop 2)
    (step := minNnfStep) (by polytime) (by polytime) hinit pt_minNnfStep
    (fun n acc => acc.length ≤ n + 64 ∧ ∀ e ∈ acc, MinNnfEntryOK n e)
    (fun n => ?_)
    (fun n acc ℓ hℓ hacc =>
      minNnfStep_inv n ℓ acc (by
        have := List.mem_range.1 (List.mem_of_mem_drop hℓ)
        omega) hacc.2)
    (size := fun n => (n + 64) * (2 * (10 * (n + 4) ^ 2 + 100 * (n + 4) + 100) + 1))
    ((PolyBounded.of_polynomiallyBounded (fun n : ℕ => (encUnary n).length)
      (bound := fun k => (k + 64) * (2 * (10 * (k + 4) ^ 2 + 100 * (k + 4) + 100) + 1))
      (by fun_prop)).mono fun n => by simp [encUnary_apply])
    fun n acc hacc =>
      length_encList_le_mul encMinNnfEntry hacc.1 fun e he => minNnfEntryOK_enc_le (hacc.2 e he)
  have h2k : 2 * talK n ≤ n + 4 := by
    have := two_pow_two_mul_talK_le n
    have := @Nat.lt_two_pow_self (2 * talK n)
    omega
  refine ⟨by simp, fun e he => ?_⟩
  rcases List.mem_append.1 (List.eraseDupsBy_sublist.subset (List.mem_of_mem_take he)) with h0 | h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl <;>
      exact ⟨by simp [two_pow_two_mul_talK_le], by simp, by simp, fun t ht =>
        (List.mem_singleton.1 ht) ▸ ⟨by decide, by simp⟩⟩
  · obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.1 h1
    have hjlt : j < 2 * talK n := List.mem_range.1 hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
      exact ⟨by
        rw [length_nnfTruthTable]
        exact two_pow_two_mul_talK_le n, by simp, by simp, fun t ht =>
        (List.mem_singleton.1 ht) ▸ ⟨by simp, by
          simp
          omega⟩⟩

private theorem pt_canonFind_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok =>
        p.1.table.find? fun e =>
          decide (e.tt = nnfTruthTable (2 * talK p.1.n) (renameNnfToks (varsOfNnfToks p.2) p.2)))
      (encProd encRoundEnv encNnfToks) (encOption encMinNnfEntry) := by
  have htt : ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok =>
        nnfTruthTable (2 * talK p.1.n) (renameNnfToks (varsOfNnfToks p.2) p.2))
      (encProd encRoundEnv encNnfToks) encBits :=
    pt_nnfTruthTable_talK.comp
      ((encRoundEnv_n_polyTime (fst encRoundEnv encNnfToks)).prod
        (by polytime : ComputableInPolyTime
          (fun p : RoundEnv × List NnfTok => renameNnfToks (varsOfNnfToks p.2) p.2)
          (encProd encRoundEnv encNnfToks) encNnfToks))
  exact findWithInput (encRoundEnv_table_polyTime (fst _ _))
    (decide_eq' (encMinNnfEntry_tt_polyTime (snd _ _)) (htt.comp (fst _ _)))

@[fun_prop]
private theorem pt_canonWithTable_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonWithTable (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encNnfToks := by
  have hbody : ComputableInPolyTime
      (fun r : (RoundEnv × List NnfTok) × MinNnfEntry =>
        unrenameNnfToks (varsOfNnfToks r.1.2) r.2.toks)
      (encProd (encProd encRoundEnv encNnfToks) encMinNnfEntry) encNnfToks := by
    polytime
  exact (optionElimWithInput
    (body := fun (p : RoundEnv × List NnfTok) (e : MinNnfEntry) =>
      unrenameNnfToks (varsOfNnfToks p.2) e.toks)
    pt_canonFind_talK (snd _ _) hbody).of_enc_eq fun ⟨env, toks⟩ => by
    dsimp only [canonWithTable]
    cases env.table.find? _ <;> rfl

@[fun_prop]
private theorem pt_canonLeafSize_talK :
    ComputableInPolyTime
      (fun p : RoundEnv × List NnfTok => canonLeafSize (2 * talK p.1.n) p.1.table p.2)
      (encProd encRoundEnv encNnfToks) encUnary := by
  have hnone : ComputableInPolyTime (fun p : RoundEnv × List NnfTok => leafCountToks p.2)
      (encProd encRoundEnv encNnfToks) encUnary := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (RoundEnv × List NnfTok) × MinNnfEntry => q.2.leafSz)
      (encProd (encProd encRoundEnv encNnfToks) encMinNnfEntry) encUnary := by polytime
  refine (optionElimWithInput (body := fun (_ : RoundEnv × List NnfTok) (e : MinNnfEntry) =>
    e.leafSz) pt_canonFind_talK hnone hbody).of_enc_eq fun ⟨env, toks⟩ => ?_
  dsimp only [canonLeafSize]
  cases env.table.find? _ <;> rfl

/-! ### Macro-tree decomposition and canonicalizing reassembly -/

@[fun_prop]
private theorem pt_prefixSpan :
    ComputableInPolyTime prefixSpan encNnfToks encUnary := by
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × NnfTok => prefixSpanStep p.1 p.2)
      (encProd (encProd encUnary encUnary) encNnfTok) (encProd encUnary encUnary) := by
    polytime [prefixSpanStep]
  have hfold : ComputableInPolyTime (fun toks : List NnfTok => toks.foldl prefixSpanStep (1, 0))
      encNnfToks (encProd encUnary encUnary) := by
    refine foldl_of_bounded_growth (encA := encNnfTok) (encL := encNnfToks) (growth := 3)
      id' (const (1, 0)) hstep fun st tok => ?_
    unfold prefixSpanStep
    split_ifs <;> enc_len
  exact hfold.snd'

private theorem pt_spineWalkStep :
    ComputableInPolyTime (fun p : ℕ × SpineState => spineWalkStep p.1 p.2)
      (encProd encUnary encSpineState) encSpineState := by
  have heq : (fun p : ℕ × SpineState => spineWalkStep p.1 p.2) = fun p =>
      let k := p.1; let st := p.2
      if st.done then st
      else if st.cur.isEmpty then
        ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, [], st.u2⟩
      else
        let op := st.cur.headD ⟨0, 0⟩
        let rest := st.cur.tail
        if op.tag = 4 || op.tag = 5 then
          let sp := prefixSpan rest
          let a := rest.take sp
          let b := rest.drop sp
          let la := leafCountToks a
          let lb := leafCountToks b
          let lc := leafCountToks st.ctxL + leafCountToks st.ctxR
          if k < la && k < lb then
            ⟨true, true, decide (op.tag = 5), st.ctxL, st.ctxR, st.cur, a, b⟩
          else if la ≤ k then
            let ctxL' := st.ctxL ++ (op :: a)
            if lc + la ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', st.ctxR, b, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', st.ctxR, st.cur, b, st.u2⟩
          else
            let ctxL' := st.ctxL ++ [op]
            let ctxR' := b ++ st.ctxR
            if lc + lb ≤ k then
              ⟨st.done, st.isBranch, st.isOr, ctxL', ctxR', a, st.u1, st.u2⟩
            else ⟨true, false, st.isOr, ctxL', ctxR', st.cur, a, st.u2⟩
        else ⟨true, false, st.isOr, st.ctxL, st.ctxR, st.cur, st.cur, st.u2⟩ := by
    funext ⟨k, st⟩
    cases st with
    | mk done isBr isOr ctxL ctxR cur u1 u2 =>
      dsimp only [spineWalkStep]
      cases done
      · cases cur <;> rfl
      · rfl
  rw [heq]; polytime

@[fun_prop]
private theorem pt_heavySpineToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => heavySpineToks p.1 p.2)
      (encProd encUnary encNnfToks) encSpineState := by
  unfold heavySpineToks
  refine iterateWith (par := Prod.fst) (count := fun p => p.2.length)
    (init := fun p => ⟨false, false, false, [], [], p.2, [], []⟩)
    (step := spineWalkStep) (fst _ _) ((length encNnfTok).comp (snd _ _))
    (by polytime) pt_spineWalkStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      20 + 20 * (L * (2 * L + 1)))
    (PolyBounded.of_polynomiallyBounded (fun p => (encProd encUnary encNnfToks p).length)
      (bound := fun L => 20 + 20 * (L * (2 * L + 1))) (by fun_prop))
    fun p i _ => ?_
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hL2 : (encNnfToks p.2).length ≤ L := by rw [hL_def]; enc_len
  have hlen_p2 : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
  have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
    (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
  obtain ⟨_, hLR, hcurLen, hu1, hu2, h1, h2, h3, h4, h5⟩ := spineWalkStep_bounds p.1 p.2 i
  set st := (spineWalkStep p.1)^[i] ⟨false, false, false, [], [], p.2, [], []⟩
  have hb (xs : List NnfTok) (hxl : xs.length ≤ p.2.length) (hxm : ∀ t ∈ xs, t ∈ p.2) :
      (encNnfToks xs).length ≤ L * (2 * L + 1) :=
    length_encList_le_mul encNnfTok (hxl.trans hlen_p2) fun t ht => htok_p2 t (hxm t ht)
  have e1 := hb st.ctxL (by omega) h1
  have e2 := hb st.ctxR (by omega) h2
  have e3 := hb st.cur hcurLen h3
  have e4 := hb st.u1 hu1 h4
  have e5 := hb st.u2 hu2 h5
  enc_len [encSpineState_apply, encSpineStateFields]

private theorem pt_macroDecompStep :
    ComputableInPolyTime
      (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2)
      (encProd encUnary (encProd (encList encMacroTok) (encList encMacroTok)))
      (encProd (encList encMacroTok) (encList encMacroTok)) := by
  have heq : (fun p : ℕ × (List MacroTok × List MacroTok) => macroDecompStep p.1 p.2) = fun p =>
      let k := p.1; let st := p.2
      if st.2.isEmpty then st
      else
        let item := st.2.headD default
        let rest := st.2.tail
        if item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k then (st.1 ++ [item], rest)
        else
          let sp := heavySpineToks k item.comp
          let b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
          let b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
          if sp.isBranch then
            let opTok : MacroTok := if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩
            (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: opTok :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
              ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
          else (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest) := by
    funext ⟨k, out, work⟩; cases work <;> rfl
  rw [heq]; polytime

private theorem macroDecompStep_inv (k : ℕ) (toks : List NnfTok) {B : ℕ}
    (hB : ∀ t ∈ toks, (encNnfTok t).length ≤ B) (i : ℕ) :
    let st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    st.1.length + st.2.length ≤ 1 + 6 * i ∧
    ∀ m ∈ st.1 ++ st.2, m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + i ∧
      ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
  induction i with
  | zero =>
    refine ⟨by simp, fun m hm => ?_⟩
    simp only [Function.iterate_zero, id_eq, List.nil_append, List.mem_singleton] at hm
    subst hm
    exact ⟨by simp, by simp, fun t ht => (hB t ht).trans (by omega)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (macroDecompStep k)^[i] ([], [⟨0, toks⟩])
    obtain ⟨hl, hm⟩ := ih
    dsimp only [macroDecompStep]
    cases hwork : st.2 with
    | nil =>
      exact ⟨by simp [hwork] at hl ⊢; omega, fun m hmem => by
        obtain ⟨h1, h2, h3⟩ := hm m (by simpa [hwork] using hmem)
        exact ⟨h1, by omega, h3⟩⟩
    | cons item rest =>
      rw [hwork] at hl hm
      have hitem := hm item (List.mem_append_right _ (List.mem_cons_self ..))
      have hrest (m : MacroTok) (hmem : m ∈ st.1 ++ rest) :
          m.tag ≤ 2 ∧ m.comp.length ≤ max 1 toks.length + (i + 1) ∧
          ∀ t ∈ m.comp, (encNnfTok t).length ≤ B + 11 := by
        obtain ⟨a, b, c⟩ := hm m (by
          rcases List.mem_append.1 hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        exact ⟨a, by omega, c⟩
      by_cases hleaf : (item.tag ≠ 0 || leafCountToks item.comp ≤ 2 * k) = true
      · simp only [hleaf, ↓reduceIte]
        refine ⟨by simp at hl ⊢; omega, fun m hmem => ?_⟩
        simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hmem
        rcases hmem with h1 | rfl | h2
        · exact hrest m (List.mem_append_left _ h1)
        · exact ⟨hitem.1, by omega, hitem.2.2⟩
        · exact hrest m (List.mem_append_right _ h2)
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨_, hspLR, _, hspu1, hspu2, hspL, hspR, _, hspU1, hspU2⟩ :=
          spineWalkStep_bounds k item.comp item.comp.length
        set sp := heavySpineToks k item.comp
        have hitemLen := hitem.2.1
        have hsp_b (c : NnfTok) (hc : c.tag ≤ 5) (hv : c.varIdx = 0) :
            let b := simplifyNnfToks (sp.ctxL ++ [c] ++ sp.ctxR)
            b.length ≤ max 1 toks.length + (i + 1) ∧
            ∀ t ∈ b, (encNnfTok t).length ≤ B + 11 := by
          have hl1 : (sp.ctxL ++ [c] ++ sp.ctxR).length ≤ item.comp.length + 1 := by
            simp only [List.length_append, List.length_singleton]
            dsimp only [sp, heavySpineToks]; omega
          have ht_in : ∀ t ∈ sp.ctxL ++ [c] ++ sp.ctxR, (encNnfTok t).length ≤ B + 11 := by
            intro t ht
            simp only [List.mem_append, List.mem_singleton] at ht
            rcases ht with (ht | rfl) | ht
            · exact hitem.2.2 t (hspL t ht)
            · rw [length_encNnfTok, hv]; simp only [Nat.size_zero]; omega
            · exact hitem.2.2 t (hspR t ht)
          exact ⟨(length_simplifyNnfToks_le _).trans (by omega),
            fun t ht => (mem_simplifyNnfToks_enc_le _ ht_in t ht).trans (by omega)⟩
        set b0 := simplifyNnfToks (sp.ctxL ++ [⟨2, 0⟩] ++ sp.ctxR)
        set b1 := simplifyNnfToks (sp.ctxL ++ [⟨3, 0⟩] ++ sp.ctxR)
        let added : List MacroTok :=
          if sp.isBranch then
            [⟨2, []⟩, ⟨1, []⟩, if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩,
             ⟨0, sp.u1⟩, ⟨0, sp.u2⟩, ⟨0, b1⟩, ⟨0, b0⟩]
          else [⟨2, []⟩, ⟨1, []⟩, ⟨0, sp.u1⟩, ⟨0, b1⟩, ⟨0, b0⟩]
        have hstep_eq : (if sp.isBranch then (st.1, ⟨2, []⟩ :: ⟨1, []⟩ ::
            (if sp.isOr then ⟨2, []⟩ else ⟨1, []⟩) :: ⟨0, sp.u1⟩ :: ⟨0, sp.u2⟩ ::
              ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)
          else (st.1, ⟨2, []⟩ :: ⟨1, []⟩ :: ⟨0, sp.u1⟩ :: ⟨0, b1⟩ :: ⟨0, b0⟩ :: rest)) =
          (st.1, added ++ rest) := by by_cases hbr : sp.isBranch = true <;> simp [added, hbr]
        rw [hstep_eq]
        refine ⟨by
          have : added.length ≤ 7 := by by_cases hbr : sp.isBranch = true <;> simp [added, hbr]
          simp only [List.length_append, List.length_cons] at hl ⊢; omega, fun m hmem => ?_⟩
        rcases List.mem_append.1 hmem with h1 | h2
        · exact hrest m (List.mem_append_left _ h1)
        · rcases List.mem_append.1 h2 with hadd | h2
          · have hcases : m = ⟨2, []⟩ ∨ m = ⟨1, []⟩ ∨ m = ⟨0, sp.u1⟩ ∨ m = ⟨0, sp.u2⟩ ∨
                m = ⟨0, b1⟩ ∨ m = ⟨0, b0⟩ := by
              by_cases hbr : sp.isBranch = true <;> [by_cases hor : sp.isOr = true; skip] <;>
                (simp only [added, hbr, ↓reduceIte, Bool.false_eq_true, List.mem_cons,
                  List.not_mem_nil, or_false] at hadd
                 try simp only [hor, ↓reduceIte, Bool.false_eq_true] at hadd
                 rcases hadd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by decide, by simp, fun _ h => by simp at h⟩
            · exact ⟨by decide, by simp, fun _ h => by simp at h⟩
            · exact ⟨by simp, by dsimp only [sp, heavySpineToks]; omega,
                fun t ht => hitem.2.2 t (hspU1 t ht)⟩
            · exact ⟨by simp, by dsimp only [sp, heavySpineToks]; omega,
                fun t ht => hitem.2.2 t (hspU2 t ht)⟩
            · exact ⟨by simp, hsp_b ⟨3, 0⟩ (by decide) rfl⟩
            · exact ⟨by simp, hsp_b ⟨2, 0⟩ (by decide) rfl⟩
          · exact hrest m (List.mem_append_right _ h2)

@[fun_prop]
private theorem pt_macroTreeDecompToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => macroTreeDecompToks p.1 p.2)
      (encProd encUnary encNnfToks) (encList encMacroTok) := by
  unfold macroTreeDecompToks
  refine (iterateWith (par := Prod.fst) (count := fun p => 20 * leafCountToks p.2 + 2)
    (init := fun p => ([], [⟨0, p.2⟩])) (step := macroDecompStep)
    (fst _ _) (by polytime) (by polytime) pt_macroDecompStep
    (bound := fun p => let L := (encProd encUnary encNnfToks p).length
      3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
    (PolyBounded.of_polynomiallyBounded
      (fun p : ℕ × List NnfTok => (encProd encUnary encNnfToks p).length)
      (bound := fun L =>
        3 * ((120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1)) + 5)
      (by fun_prop))
    fun p i hi => ?_).fst'
  set L := (encProd encUnary encNnfToks p).length with hL_def
  have hL2 : (encNnfToks p.2).length ≤ L := by rw [hL_def]; enc_len
  have hlen_p2 : p.2.length ≤ L :=
    (SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) p.2).trans hL2
  have hlc_le : leafCountToks p.2 ≤ p.2.length := List.countP_le_length
  have hi_le : i ≤ 20 * L + 2 := by omega
  have htok_p2 : ∀ t ∈ p.2, (encNnfTok t).length ≤ L := fun t ht =>
    (SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks) p.2 t ht).trans hL2
  obtain ⟨hsl, hsm⟩ := macroDecompStep_inv p.1 p.2 htok_p2 i
  set st := (macroDecompStep p.1)^[i] ([], [⟨0, p.2⟩])
  have hb_list (xs : List MacroTok) (hxl : xs.length ≤ 120 * L + 20)
      (hxm : ∀ m ∈ xs, m ∈ st.1 ++ st.2) :
      (encList encMacroTok xs).length ≤
        (120 * L + 20) * (2 * (5 + (21 * L + 10) * (2 * (L + 11) + 1)) + 1) := by
    refine length_encList_le_mul encMacroTok hxl fun m hm => ?_
    obtain ⟨ht, hc, hct⟩ := hsm m (hxm m hm)
    have hcl : (encNnfToks m.comp).length ≤ (21 * L + 10) * (2 * (L + 11) + 1) :=
      length_encList_le_mul encNnfTok (by omega) hct
    enc_len [encMacroTok_apply, encMacroTokFields]
  have e1 := hb_list st.1 (by omega) fun m hm => List.mem_append_left _ hm
  have e2 := hb_list st.2 (by omega) fun m hm => List.mem_append_right _ hm
  enc_len

@[fun_prop]
private theorem pt_macroLeafComps :
    ComputableInPolyTime macroLeafComps (encList encMacroTok) (encList encNnfToks) := by
  polytime [macroLeafComps]

private theorem pt_reassembleMacroTok_talK :
    ComputableInPolyTime
      (fun q : TableDec × MacroTok =>
        reassembleMacroTok (2 * talK q.1.n) q.1.table q.1.dec q.2)
      (encProd encTableDec encMacroTok) encNnfToks := by
  have hrest : ComputableInPolyTime
      (fun q : TableDec × MacroTok => restrictNnfToks q.1.dec q.2.comp)
      (encProd encTableDec encMacroTok) encNnfToks := by polytime
  have hcan : ComputableInPolyTime
      (fun q : TableDec × MacroTok =>
        canonWithTable (2 * talK q.1.n) q.1.table (restrictNnfToks q.1.dec q.2.comp))
      (encProd encTableDec encMacroTok) encNnfToks :=
    (pt_canonWithTable_talK.comp
      ((encRoundEnv_mk_polyTime (encTableDec_n_polyTime (fst _ _))
        (encTableDec_table_polyTime (fst _ _))).prod hrest)).of_enc_eq fun _ => rfl
  have hcond0 : ComputableInPolyTime (fun q : TableDec × MacroTok => decide (q.2.tag = 0))
      (encProd encTableDec encMacroTok) encBool := by polytime
  have hcond1 : ComputableInPolyTime (fun q : TableDec × MacroTok => decide (q.2.tag = 1))
      (encProd encTableDec encMacroTok) encBool := by polytime
  exact (hcond0.ite hcan (hcond1.ite (const [⟨4, 0⟩]) (const [⟨5, 0⟩]))).of_enc_eq fun q =>
    congrArg encNnfToks (by
      simp only [reassembleMacroTok]
      by_cases h0 : q.2.tag = 0
      · simp [h0]
      · by_cases h1 : q.2.tag = 1 <;> simp [h0, h1])

private theorem pt_reassembleMacroTree_talK :
    ComputableInPolyTime
      (fun p : TableDec × List MacroTok =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.1.dec p.2)
      (encProd encTableDec (encList encMacroTok)) encNnfToks := by
  unfold reassembleMacroTree
  have harg : ComputableInPolyTime
      (fun q : (TableDec × List MacroTok) × MacroTok => (q.1.1, q.2))
      (encProd (encProd encTableDec (encList encMacroTok)) encMacroTok)
      (encProd encTableDec encMacroTok) := by polytime
  have htok : ComputableInPolyTime
      (fun q : (TableDec × List MacroTok) × MacroTok =>
        reassembleMacroTok (2 * talK q.1.1.n) q.1.1.table q.1.1.dec q.2)
      (encProd (encProd encTableDec (encList encMacroTok)) encMacroTok) encNnfToks :=
    pt_reassembleMacroTok_talK.comp harg
  exact pt_simplifyNnfToks.comp (flatMapWithInput (by polytime) htok)

/-! ### Conditional-expectation chooser and deterministic free-set selection -/

@[fun_prop]
private theorem pt_ternEnum_talK :
    ComputableInPolyTime (fun p : ℕ × ℕ => ternEnum (min p.1 (2 * talK p.2)))
      (encProd encUnary encUnary) (encList (encList encUnary)) := by
  let step : List (List ℕ) → List (List ℕ) :=
    fun l => l.flatMap fun s => [0 :: s, 1 :: s, 2 :: s]
  have hstep : ComputableInPolyTime step (encList (encList encUnary))
      (encList (encList encUnary)) := by
    polytime [step]
  have hit_eq (r : ℕ) : step^[r] [[]] = ternEnum r := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hlen_bound (r : ℕ) : (encList (encList encUnary) (ternEnum r)).length ≤
      3 ^ r * (2 * (r * 5) + 1) := by
    refine length_encList_le_mul (encList encUnary) (by rw [length_ternEnum]) fun t ht => ?_
    obtain ⟨htl, htc⟩ := mem_ternEnum_iff.1 ht
    exact length_encList_unary_le (b := 2) htl.le fun c hc => by
      rcases htc c hc with rfl | rfl | rfl <;> omega
  have h2k : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * talK p.2)
      (encProd encUnary encUnary) encUnary := by polytime
  have hcnt : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
      (encProd encUnary encUnary) encUnary :=
    unary_min.comp ((fst encUnary encUnary).prod h2k)
  have h := iterate (encIn := encProd encUnary encUnary)
    (count := fun p : ℕ × ℕ => min p.1 (2 * talK p.2))
    (init := fun _ => [[]]) (step := step) hcnt (const [[]]) hstep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1))
    (PolyBounded.of_polynomiallyBounded
      (fun p : ℕ × ℕ => (encProd encUnary encUnary p).length)
      (bound := fun L => (L + 16) * (2 * ((2 * (L + 4)) * 5) + 1)) (by fun_prop))
    fun p i hi => by
      rw [hit_eq]
      have h2k' : i ≤ 2 * talK p.2 := hi.trans (Nat.min_le_right _ _)
      have h3 : 3 ^ i ≤ p.2 + 16 :=
        (Nat.pow_le_pow_right (by decide) h2k').trans (three_pow_two_mul_talK_le p.2)
      have hp2 : p.2 ≤ (encProd encUnary encUnary p).length := by enc_len
      have hik : i ≤ 2 * (p.2 + 4) := h2k'.trans (by have := talK_le p.2; omega)
      exact (hlen_bound i).trans (Nat.mul_le_mul (by omega) (by omega))
  simpa only [hit_eq] using h

@[fun_prop]
private theorem pt_ternToPartial :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => ternToPartial p.1 p.2)
      (encProd (encList encNat) (encList encUnary)) (encList (encProd encNat encBool)) := by
  polytime [ternToPartial]

@[fun_prop]
private theorem pt_coordWeight :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℕ) => coordWeight p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool))) (encProd encNat encUnary))
      encNat := by
  have heq : (fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℕ) => coordWeight p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p =>
        (p.1.2.find? fun q => decide (q.1 = p.2.1)).elim
          (if p.2.2 = 0 then 2 else 2 ^ p.1.1 - 1)
          fun q =>
            if q.2 then (if p.2.2 = 0 then 2 ^ (p.1.1 + 1) else 0)
            else (if p.2.2 = 0 then 0 else 2 ^ p.1.1) := by
    funext ⟨⟨a, dec⟩, ⟨u, c⟩⟩
    dsimp only [coordWeight]
    cases dec.find? (fun q => decide (q.1 = u)) with
    | none => simp
    | some q => rcases q with ⟨_, b⟩; cases b <;> simp
  rw [heq]; polytime

@[fun_prop]
private theorem pt_ternWeight :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) => ternWeight p.1.1 p.2.1 p.1.2 p.2.2)
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd (encList encNat) (encList encUnary)))
      encNat := by
  let encIn := encProd (encProd encUnary (encList (encProd encNat encBool)))
    (encProd (encList encNat) (encList encUnary))
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) => p.2.1.zip p.2.2)
      encIn (encList (encProd encNat encUnary)) := by polytime
  have harg : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ)) × (ℕ × ℕ) => (r.1.1, r.2))
      (encProd encIn (encProd encNat encUnary))
      (encProd (encProd encUnary (encList (encProd encNat encBool)))
        (encProd encNat encUnary)) := by polytime
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × Bool)) × (List ℕ × List ℕ) =>
        (p.2.1.zip p.2.2).map fun q => coordWeight p.1.1 p.1.2 q.1 q.2)
      encIn (encList encNat) :=
    mapWithInput hzip (pt_coordWeight.comp harg)
  exact binary_prod.comp hlist

@[fun_prop]
private theorem pt_compExpScaled_talK :
    ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2)
      (encProd encTableDec encNnfToks) encNat := by
  have heq : (fun p : TableDec × List NnfTok =>
      compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2) = fun p =>
      let us := (varsOfNnfToks p.2).take (2 * talK p.1.n)
      2 ^ ((talA p.1.n + 1) * (2 * talK p.1.n - us.length)) *
        ((ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n))).map fun t =>
          ternWeight (talA p.1.n) us p.1.dec t *
            canonLeafSize (2 * talK p.1.n) p.1.table
              (restrictNnfToks (ternToPartial us t) p.2)).sum := by
    funext ⟨td, toks⟩
    simp only [compExpScaled, List.length_take, Nat.min_comm]
  rw [heq]
  let encP := encProd encTableDec encNnfToks
  let encQ := encProd encP (encList encUnary)
  have htern : ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n)))
      encP (encList (encList encUnary)) :=
    pt_ternEnum_talK.comp
      (((length encNat).comp (pt_varsOfNnfToks.comp (snd _ _))).prod
        (encTableDec_n_polyTime (fst _ _)))
  have hrest : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.2) q.1.2)
      encQ encNnfToks := by polytime
  have hcl : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        canonLeafSize (2 * talK q.1.1.n) q.1.1.table
          (restrictNnfToks (ternToPartial ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.2)
            q.1.2))
      encQ encUnary :=
    (pt_canonLeafSize_talK.comp
      ((encRoundEnv_mk_polyTime (encTableDec_n_polyTime (fst _ _).fst')
        (encTableDec_table_polyTime (fst _ _).fst')).prod hrest)).of_enc_eq fun _ => rfl
  have hus : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        (varsOfNnfToks q.1.2).take (2 * talK q.1.1.n))
      encQ (encList encNat) := by polytime
  have htw : ComputableInPolyTime
      (fun q : (TableDec × List NnfTok) × List ℕ =>
        ternWeight (talA q.1.1.n) ((varsOfNnfToks q.1.2).take (2 * talK q.1.1.n)) q.1.1.dec q.2)
      encQ encNat :=
    pt_ternWeight.comp
      (((pt_talA.comp (encTableDec_n_polyTime (fst _ _).fst')).prod
        (encTableDec_dec_polyTime (fst _ _).fst')).prod (hus.prod (snd _ _)))
  have hterms : ComputableInPolyTime
      (fun p : TableDec × List NnfTok =>
        let us := (varsOfNnfToks p.2).take (2 * talK p.1.n)
        (ternEnum (min (varsOfNnfToks p.2).length (2 * talK p.1.n))).map fun t =>
          ternWeight (talA p.1.n) us p.1.dec t *
            canonLeafSize (2 * talK p.1.n) p.1.table
              (restrictNnfToks (ternToPartial us t) p.2))
      encP (encList encNat) :=
    mapWithInput htern (binary_mul' htw (unary_to_binary.comp hcl))
  exact binary_mul' (by polytime) (binary_sum.comp hterms)

@[fun_prop]
private theorem pt_totalExpScaled_talK :
    ComputableInPolyTime
      (fun p : TableDec × List (List NnfTok) =>
        totalExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec p.2)
      (encProd encTableDec (encList encNnfToks)) encNat := by
  unfold totalExpScaled
  have hsnd : ComputableInPolyTime (fun p : TableDec × List (List NnfTok) => p.2)
      (encProd encTableDec (encList encNnfToks)) (encList encNnfToks) := by polytime
  have harg : ComputableInPolyTime
      (fun q : (TableDec × List (List NnfTok)) × List NnfTok => (q.1.1, q.2))
      (encProd (encProd encTableDec (encList encNnfToks)) encNnfToks)
      (encProd encTableDec encNnfToks) := by polytime
  have hf : ComputableInPolyTime
      (fun q : (TableDec × List (List NnfTok)) × List NnfTok =>
        compExpScaled (2 * talK q.1.1.n) q.1.1.table (talA q.1.1.n) q.1.1.dec q.2)
      (encProd (encProd encTableDec (encList encNnfToks)) encNnfToks) encNat :=
    (pt_compExpScaled_talK.comp harg).of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun p : TableDec × List (List NnfTok) =>
        p.2.map fun t => compExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.1.dec t)
      (encProd encTableDec (encList encNnfToks)) (encList encNat) :=
    mapWithInput hsnd hf
  exact binary_sum.comp hmap

private theorem pt_binomRowStep :
    ComputableInPolyTime (fun p : ℕ × List ℕ => binomRowStep p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  polytime [binomRowStep]

@[fun_prop]
private theorem pt_binomRow :
    ComputableInPolyTime (fun p : ℕ × ℕ => binomRow p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  unfold binomRow
  refine iterateWith (par := Prod.fst) (count := Prod.snd) (init := fun _ => [1])
    (step := binomRowStep) (fst _ _) (snd _ _) (const [1]) pt_binomRowStep
    (bound := fun p => let L := (encProd encUnary encUnary p).length
      (L + 1) * (2 * (L * L + 1) + 1))
    (PolyBounded.of_polynomiallyBounded (fun p => (encProd encUnary encUnary p).length)
      (bound := fun L => (L + 1) * (2 * (L * L + 1) + 1)) (by fun_prop))
    fun p i hi => ?_
  set L := (encProd encUnary encUnary p).length with hL_def
  have ha : p.1 ≤ L := by rw [hL_def]; enc_len
  have hr : p.2 ≤ L := by rw [hL_def]; enc_len
  change (encList encNat (binomRow p.1 i)).length ≤ _
  refine length_encList_le_mul encNat (by rw [length_binomRow]; omega) fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hget : (binomRow p.1 i)[j] = i.choose j * (2 ^ p.1 - 1) ^ (i - j) := by
    have := getD_binomRow p.1 i j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact this
  rw [hget, encNat_apply, Nat.size_eq_bits_len]
  have hsum : ∑ k ∈ Finset.range (i + 1), i.choose k * (2 ^ p.1 - 1) ^ (i - k) = (2 ^ p.1) ^ i := by
    have hbin := add_pow 1 (2 ^ p.1 - 1) i
    rw [show 1 + (2 ^ p.1 - 1) = 2 ^ p.1 by have := Nat.one_le_two_pow (n := p.1); omega] at hbin
    rw [hbin]
    exact Finset.sum_congr rfl fun k _ => by simp [Nat.mul_comm]
  have hle_sum : i.choose j * (2 ^ p.1 - 1) ^ (i - j) ≤ (2 ^ p.1) ^ i := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun k => i.choose k * (2 ^ p.1 - 1) ^ (i - k))
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by rw [length_binomRow] at hj; exact hj))
  exact Nat.size_le.2 (lt_of_le_of_lt hle_sum (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)))

@[fun_prop]
private theorem pt_binomTailScaled :
    ComputableInPolyTime
      (fun p : BinomArgs => binomTailScaled p.a p.n' p.c p.r p.mLo)
      encBinomArgs encNat := by
  unfold binomTailScaled
  exact binary_mul' (by polytime) (binary_sum.comp (by polytime))

@[fun_prop]
private theorem pt_condPot_talK :
    ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        condPot (2 * talK p.1.n) p.1.table (talA p.1.n)
          p.1.n' p.1.bX p.1.mLo p.1.comps p.2.dec p.2.freeCount p.2.rem)
      (encProd encChoosePar encChooseFreeState) encNat := by
  let encP := encProd encChoosePar encChooseFreeState
  have htot : ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        totalExpScaled (2 * talK p.1.n) p.1.table (talA p.1.n) p.2.dec p.1.comps)
      encP encNat :=
    (pt_totalExpScaled_talK.comp
      ((encTableDec_mk_polyTime (encChoosePar_n_polyTime (fst _ _))
        (encChoosePar_table_polyTime (fst _ _))
        (encChooseFreeState_dec_polyTime (snd _ _))).prod
        (encChoosePar_comps_polyTime (fst _ _)))).of_enc_eq fun _ => rfl
  have hbt : ComputableInPolyTime
      (fun p : ChoosePar × ChooseFreeState =>
        binomTailScaled (talA p.1.n) p.1.n' p.2.freeCount p.2.rem p.1.mLo)
      encP encNat :=
    (pt_binomTailScaled.comp
      (encBinomArgs_mk_polyTime (pt_talA.comp (encChoosePar_n_polyTime (fst _ _)))
        (encChoosePar_n'_polyTime (fst _ _))
        (encChooseFreeState_freeCount_polyTime (snd _ _))
        (encChooseFreeState_rem_polyTime (snd _ _))
        (encChoosePar_mLo_polyTime (fst _ _)))).of_enc_eq fun _ => rfl
  unfold condPot
  exact binary_add' (binary_mul' htot (by polytime)) (binary_mul' (by polytime) hbt)

private theorem pt_chooseFreeStep_talK :
    ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        chooseFreeStep (2 * talK p.1.1.n) p.1.1.table (talA p.1.1.n)
          p.1.1.n' p.1.1.bX p.1.1.mLo p.1.1.comps p.1.2 p.2)
      (encProd (encProd encChoosePar encChooseFreeState) encNat) encChooseFreeState := by
  let encP := encProd (encProd encChoosePar encChooseFreeState) encNat
  have hstIn : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, true) :: p.1.2.dec, p.1.2.freeCount + 1, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  have hstOut : ComputableInPolyTime
      (fun p : (ChoosePar × ChooseFreeState) × ℕ =>
        (⟨(p.2, false) :: p.1.2.dec, p.1.2.freeCount, p.1.2.rem - 1⟩ : ChooseFreeState))
      encP encChooseFreeState := by polytime
  have hpIn := pt_condPot_talK.comp
    ((fst (encProd encChoosePar encChooseFreeState) encNat).fst'.prod hstIn)
  have hpOut := pt_condPot_talK.comp
    ((fst (encProd encChoosePar encChooseFreeState) encNat).fst'.prod hstOut)
  exact ((binary_le' hpIn hpOut).ite hstIn hstOut).of_enc_eq fun _ =>
    congrArg encChooseFreeState (by simp [chooseFreeStep])

private theorem pt_chooseFreeSet_talK :
    ComputableInPolyTime
      (fun p : ChooseIn =>
        chooseFreeSet (2 * talK p.env.n) p.env.table (talA p.env.n) p.bX p.mLo p.vLight p.comps)
      encChooseIn (encProd (encList encNat) (encList encNat)) := by
  let parFn : ChooseIn → ChoosePar := fun p =>
    ⟨p.env.n, p.env.table, p.vLight.length, p.bX, p.mLo, p.comps⟩
  let stepFn : ChoosePar → ChooseFreeState → ℕ → ChooseFreeState := fun par st u =>
    chooseFreeStep (2 * talK par.n) par.table (talA par.n)
      par.n' par.bX par.mLo par.comps st u
  have hfold : ComputableInPolyTime
      (fun p : ChooseIn => p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩)
      encChooseIn encChooseFreeState := by
    refine (foldlWith_spec (par := parFn) (list := ChooseIn.vLight)
      (init := fun p => ⟨[], 0, p.vLight.length⟩) (step := stepFn)
      (by polytime [parFn]) (by polytime) (by polytime) pt_chooseFreeStep_talK
      (fun p pre st => st.dec.length ≤ pre.length ∧ (∀ q ∈ st.dec, q.1 ∈ p.vLight) ∧
        st.freeCount ≤ pre.length ∧ st.rem ≤ p.vLight.length)
      (fun _ => ⟨by simp, fun _ h => by simp at h, by simp, le_rfl⟩)
      (fun p pre st u hpre hinv => ?_)
      (size := fun p => let L := (encChooseIn p).length
        3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5)
      (PolyBounded.of_polynomiallyBounded (fun p => (encChooseIn p).length)
        (bound := fun L => 3 * (L * (2 * (2 * L + 2) + 1)) + 3 * L + 5) (by fun_prop))
      fun p pre st hpre hinv => ?_).1
    · obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hu : u ∈ p.vLight := hpre.subset (by simp)
      dsimp only [stepFn, chooseFreeStep]
      split_ifs <;> refine ⟨by simp; omega, fun q hq => ?_, by simp; omega, by simp; omega⟩ <;>
        (rcases List.mem_cons.1 hq with rfl | hq'
         · exact hu
         · exact h2 q hq')
    · set L := (encChooseIn p).length
      have hvL_le : (encList encNat p.vLight).length ≤ L := encChooseIn_vLight_length_le p
      have hvL_len : p.vLight.length ≤ L :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans hvL_le
      have hpre_len : pre.length ≤ p.vLight.length := hpre.length_le
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hdec_len : (encList (encProd encNat encBool) st.dec).length ≤
          L * (2 * (2 * L + 2) + 1) := by
        refine length_encList_le_mul (encProd encNat encBool) (by omega) fun q hq => ?_
        have hq1 : (encNat q.1).length ≤ L :=
          (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.vLight q.1
            (h2 q hq)).trans hvL_le
        enc_len
      enc_len [encChooseFreeState_apply, encChooseFreeStateFields]
  have hrawJ : ComputableInPolyTime
      (fun p : ChooseIn =>
        let res := p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩
        p.vLight.filter fun u =>
          match res.dec.find? fun q => decide (q.1 = u) with
          | some (_, true) => true
          | _ => false)
      encChooseIn (encList encNat) := by
    have htest : ComputableInPolyTime
        (fun q : List (ℕ × Bool) × ℕ =>
          let o := q.1.find? fun r => decide (r.1 = q.2)
          o.isSome && (o.getD (0, false)).2)
        (encProd (encList (encProd encNat encBool)) encNat) encBool := by
      polytime
    exact (filterWith htest (encChooseFreeState_dec_polyTime hfold)
      (encChooseIn_vLight_polyTime id')).of_enc_eq fun p =>
      congrArg (encList encNat) (List.filter_congr fun u _ => by
        cases ((p.vLight.foldl (stepFn (parFn p)) ⟨[], 0, p.vLight.length⟩).dec.find?
          fun q => decide (q.1 = u)) with
        | none => rfl
        | some q => rcases q with ⟨_, b⟩; cases b <;> rfl)
  have hJ := listTakeWithInput hrawJ (encChooseIn_mLo_polyTime id')
  have hfix := filterWith (by polytime : ComputableInPolyTime
    (fun q : List ℕ × ℕ => !(q.1.contains q.2)) (encProd (encList encNat) encNat) encBool)
    hJ (encChooseIn_vLight_polyTime id')
  exact (hJ.prod hfix).of_enc_eq fun _ => rfl

/-! ### Stage step and round-header polynomial-time certificates -/

private theorem pt_branchWeightedStep :
    ComputableInPolyTime branchWeightedStep encWeightedNode (encList encWeightedNode) := by
  have heq : branchWeightedStep = fun p =>
      if p.vars.isEmpty then [p]
      else [⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, false)] p.toks, p.weight⟩,
            ⟨p.vars.tail, restrictNnfToks [(p.vars.headD 0, true)] p.toks, p.weight⟩] := by
    funext ⟨vs, toks, w⟩; cases vs <;> simp [branchWeightedStep]
  rw [heq]; polytime

@[fun_prop]
private theorem pt_varDegToks :
    ComputableInPolyTime (fun p : ℕ × List NnfTok => varDegToks p.1 p.2)
      (encProd encNat encNnfToks) encUnary := by
  polytime [varDegToks]

private theorem pt_splitHeavyNode :
    ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode => splitHeavyNode p.1.hCnt p.1.dMax p.2)
      (encProd encHeavyPar encFormulaNode) encHeavyNode := by
  have hcand : ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode =>
        p.2.vars.filter fun v => decide (p.1.dMax < varDegToks v p.2.toks))
      (encProd encHeavyPar encFormulaNode) (encList encNat) := by
    polytime
  have hheavy : ComputableInPolyTime
      (fun p : HeavyPar × FormulaNode =>
        (((p.2.vars.filter fun v => decide (p.1.dMax < varDegToks v p.2.toks)) ++
          p.2.vars).eraseDupsBy fun a b => decide (a = b)).take p.1.hCnt)
      (encProd encHeavyPar encFormulaNode) (encList encNat) :=
    listTakeWithInput
      (eraseDupsByWithInput (listAppend' hcand (encFormulaNode_vars_polyTime (snd _ _)))
        (by polytime))
      (encHeavyPar_hCnt_polyTime (fst _ _))
  have hvLight := filterWith (by polytime : ComputableInPolyTime
    (fun q : List ℕ × ℕ => !(q.1.contains q.2)) (encProd (encList encNat) encNat) encBool)
    hheavy (encFormulaNode_vars_polyTime (snd _ _))
  exact (encHeavyNode_mk_polyTime hheavy hvLight (encFormulaNode_toks_polyTime (snd _ _))).of_enc_eq
    fun _ => rfl

private theorem pt_heavyBranchStep :
    ComputableInPolyTime heavyBranchStep encHeavyNode (encList encHeavyNode) := by
  have heq : heavyBranchStep = fun p =>
      if p.heavyVars.isEmpty then [p]
      else [⟨p.heavyVars.tail, p.lightVars,
              restrictNnfToks [(p.heavyVars.headD 0, false)] p.toks⟩,
            ⟨p.heavyVars.tail, p.lightVars,
              restrictNnfToks [(p.heavyVars.headD 0, true)] p.toks⟩] := by
    funext ⟨hv, vL, toks⟩; cases hv <;> simp [heavyBranchStep]
  rw [heq]; polytime

private theorem pt_fixBranchStep :
    ComputableInPolyTime fixBranchStep encFixNode (encList encFixNode) := by
  have heq : fixBranchStep = fun p =>
      if p.fixVars.isEmpty then [p]
      else [⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, false) :: p.rho⟩,
            ⟨p.macroToks, p.freeVars, p.fixVars.tail, (p.fixVars.headD 0, true) :: p.rho⟩] := by
    funext ⟨mt, fr, fv, acc⟩; cases fv <;> simp [fixBranchStep]
  rw [heq]; polytime

private theorem pt_decompAndChoose :
    ComputableInPolyTime
      (fun p : DecompPar × FormulaNode =>
        decompAndChoose p.1.env.n p.1.env.table p.1.bX p.1.mLo p.2)
      (encProd encDecompPar encFormulaNode) encFixNode := by
  have hmt : ComputableInPolyTime
      (fun p : DecompPar × FormulaNode => macroTreeDecompToks (talK p.1.env.n) p.2.toks)
      (encProd encDecompPar encFormulaNode) (encList encMacroTok) := by
    polytime
  have hcin : ComputableInPolyTime
      (fun p : DecompPar × FormulaNode =>
        (⟨p.1.env, p.1.bX, p.1.mLo, p.2.vars,
          macroLeafComps (macroTreeDecompToks (talK p.1.env.n) p.2.toks)⟩ : ChooseIn))
      (encProd encDecompPar encFormulaNode) encChooseIn := by
    polytime
  have hjf := pt_chooseFreeSet_talK.comp hcin
  exact (encFixNode_mk_polyTime hmt hjf.fst' hjf.snd' (const [])).of_enc_eq fun _ => rfl

private theorem pt_reassembleFixNode :
    ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        (⟨p.2.freeVars,
          reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks⟩ : FormulaNode))
      (encProd encRoundEnv encFixNode) encFormulaNode := by
  have harg : ComputableInPolyTime
      (fun p : RoundEnv × FixNode => ((⟨p.1.n, p.1.table, p.2.rho⟩ : TableDec), p.2.macroToks))
      (encProd encRoundEnv encFixNode) (encProd encTableDec (encList encMacroTok)) := by polytime
  have _ : ComputableInPolyTime
      (fun p : RoundEnv × FixNode =>
        reassembleMacroTree (2 * talK p.1.n) p.1.table p.2.rho p.2.macroToks)
      (encProd encRoundEnv encFixNode) encNnfToks :=
    (pt_reassembleMacroTree_talK.comp harg).of_enc_eq fun _ => rfl
  polytime

@[fun_prop]
private theorem pt_two_pow_talA_unary :
    ComputableInPolyTime (fun n : ℕ => 2 ^ talA n) encUnary encUnary := by
  have hle (n : ℕ) : 2 ^ talA n ≤ 2 * (n + 4) := by
    have ha : talA n ≤ 2 * talK n + 1 := by
      unfold talA
      have hlog : Nat.log 2 (talK n) ≤ talK n := Nat.log_le_self 2 (talK n)
      omega
    have := two_pow_two_mul_talK_le n
    exact (Nat.pow_le_pow_right (by decide) ha).trans (by rw [pow_succ']; omega)
  exact (binary_min_unary' (by polytime : ComputableInPolyTime (fun n => 2 * (n + 4))
    encUnary encUnary) (binary_two_pow.comp pt_talA)).of_enc_eq
    fun n => congrArg encUnary (Nat.min_eq_right (hle n)).symm

@[fun_prop]
private theorem pt_two_pow_eShrink_unary (q : ℕ) :
    ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encUnary := by
  have hle (n : ℕ) : 2 ^ (2 * talA n - (talA n / (2 * q) + 1)) ≤ 4 * (n + 4) ^ 2 := by
    have ha : talA n ≤ 2 * talK n + 1 := by
      unfold talA
      have hlog : Nat.log 2 (talK n) ≤ talK n := Nat.log_le_self 2 (talK n)
      omega
    have h1 := two_pow_two_mul_talK_le n
    have h2 : 2 ^ (2 * talA n) ≤ (2 * (n + 4)) ^ 2 := by
      rw [show 2 * talA n = talA n * 2 by ring, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) ha).trans
        (by rw [pow_succ']; omega)) 2
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (by linarith [h2])
  have hbin : ComputableInPolyTime (fun n : ℕ => 2 ^ (2 * talA n - (talA n / (2 * q) + 1)))
      encUnary encNat := by
    polytime
  exact (binary_min_unary' (by polytime : ComputableInPolyTime (fun n => 4 * (n + 4) ^ 2)
    encUnary encUnary) hbin).of_enc_eq fun n => congrArg encUnary (Nat.min_eq_right (hle n)).symm

private theorem pt_roundHdrParams (q C_nat : ℕ) (hq : 1 ≤ q) :
    ComputableInPolyTime (roundStopFlag q) encRoundHdr encBool ∧
    ComputableInPolyTime (fun h : RoundHdr => h.nCur / 10) encRoundHdr encUnary ∧
    ComputableInPolyTime (fun h : RoundHdr => 10 * h.lCur / h.nCur) encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr =>
        (⟨h.env, roundBX q C_nat h, (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n),
          (h.nCur - h.nCur / 10) - (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)⟩ : FixParam))
      encRoundHdr encFixParam ∧
    ComputableInPolyTime (fun h : RoundHdr => 2 * roundBX q C_nat h) encRoundHdr encUnary ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n)) encRoundHdr encNat ∧
    ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by
  have pt_n : ComputableInPolyTime (fun h : RoundHdr => h.env.n) encRoundHdr encUnary :=
    encRoundEnv_n_polyTime (encRoundHdr_env_polyTime id')
  have pt_2a : ComputableInPolyTime (fun h : RoundHdr => 2 ^ talA h.env.n) encRoundHdr encUnary :=
    pt_two_pow_talA_unary.comp pt_n
  have pt_tS : ComputableInPolyTime (fun h : RoundHdr => talStop q h.env.n) encRoundHdr encUnary :=
    (pt_talStop q hq).comp pt_n
  have pt_2e : ComputableInPolyTime
      (fun h : RoundHdr => 2 ^ (2 * talA h.env.n - (talA h.env.n / (2 * q) + 1)))
      encRoundHdr encUnary := (pt_two_pow_eShrink_unary q).comp pt_n
  have pt_bX_u : ComputableInPolyTime (roundBX q C_nat) encRoundHdr encUnary := by
    polytime [roundBX]
  have pt_mLo : ComputableInPolyTime
      (fun h : RoundHdr => (h.nCur - h.nCur / 10) / (2 * 2 ^ talA h.env.n))
      encRoundHdr encUnary := by
    polytime
  exact ⟨by polytime [roundStopFlag], by polytime, by polytime,
    encFixParam_mk_polyTime (by polytime) (unary_to_binary.comp pt_bX_u) pt_mLo (by polytime),
    by polytime, unary_to_binary.comp pt_mLo, pt_mLo⟩

private theorem pt_toksKey : ComputableInPolyTime toksKey encNnfToks encBits :=
  bitsAppend (of_eq fun _ => rfl) (const [true])

private theorem pt_weightedToKeyTok :
    ComputableInPolyTime
      (fun q : WeightedNode =>
        (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks))
      encWeightedNode (encProd encBits encNnfToks) := by
  have _ := pt_toksKey
  polytime

/-! ### Streaming `MultiTapeTM` complexity certificates (`ComputableInOWithOutput`) -/

private theorem flatMap_iterate_inv {α : Type*} (step : α → List α) (P : α → Prop)
    (hlen : ∀ q, (step q).length ≤ 2) (hpres : ∀ q, P q → ∀ r ∈ step q, P r)
    {L : List α} (hL : ∀ q ∈ L, P q) (k : ℕ) :
    ((fun l => l.flatMap step)^[k] L).length ≤ L.length * 2 ^ k ∧
    ∀ q ∈ (fun l => l.flatMap step)^[k] L, P q := by
  induction k with
  | zero => exact ⟨by simp, hL⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl, hall⟩ := ih
    have hstep : (((fun l => l.flatMap step)^[k] L).flatMap step).length ≤
        ((fun l => l.flatMap step)^[k] L).length * 2 := by
      rw [List.length_flatMap]
      have hle := List.sum_le_length_nsmul
        (((fun l => l.flatMap step)^[k] L).map fun q => (step q).length) 2 fun x hx => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; exact hlen q
      simp only [List.length_map, smul_eq_mul] at hle; omega
    refine ⟨hstep.trans (by rw [pow_succ]; nlinarith), fun q hq => ?_⟩
    obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.1 hq
    exact hpres r (hall r hr) q hqr

private theorem poly_bound_of_pow {c d c₁ D₁ S a b : ℕ}
    (hf : b ≤ c * (a + 1) ^ d) (ha : a ≤ c₁ * ((S + 1) ^ D₁ + 1)) :
    b ≤ c * (2 * c₁ + 1) ^ d * ((S + 1) ^ (D₁ * d) + 1) := by
  have h1 : 1 ≤ (S + 1) ^ D₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ha' : a + 1 ≤ (2 * c₁ + 1) * (S + 1) ^ D₁ := by nlinarith
  calc b ≤ c * ((2 * c₁ + 1) * (S + 1) ^ D₁) ^ d :=
        hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' d))
    _ = c * (2 * c₁ + 1) ^ d * (S + 1) ^ (D₁ * d) := by rw [Nat.mul_pow, ← pow_mul]; ring
    _ ≤ c * (2 * c₁ + 1) ^ d * ((S + 1) ^ (D₁ * d) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem poly_pow_step {a c x k B d D' : ℕ} (ha : a ≤ c * (x ^ d + 1)) (hx : x ≤ k * B)
    (hB : 1 ≤ B) (hd : d ≤ D') (hk : 1 ≤ k) : a ≤ c * k ^ d * (B ^ D' + 1) := by
  have h1 := (Nat.pow_le_pow_left hx d).trans_eq (Nat.mul_pow k B d)
  have h2 := Nat.mul_le_mul_left (k ^ d) (Nat.pow_le_pow_right hB hd)
  have h3 : 1 ≤ k ^ d := Nat.one_le_pow _ _ hk
  nlinarith

private theorem encWeightedNode_unit_le (r : FormulaNode) :
    (encWeightedNode ⟨r.vars, r.toks, 1⟩).length ≤ 2 * (encFormulaNode r).length + 2 := by
  enc_len [encWeightedNode_apply, encWeightedNodeFields, encFormulaNode_apply,
    encFormulaNodeFields, encNat_apply, Nat.size_eq_bits_len, Nat.size_one]

private theorem linearPolyBox_exp_le {ι : Type*} {E N W : ι → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (fun x => linearPolyBox (E x) (N x) (W x) d₁) ≼
      fun x => linearPolyBox (E x) (N x) (W x) d₂ :=
  BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd

private theorem toBox0 {ι α : Type} {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {N W : ι → ℕ} {f : ι → α}
    (hf :
      ComputableInOWithOutput f encIn encOut (fun x => (encIn x).length)
      (fun x => (encIn x).length)) :
    ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (encIn x).length (N x) (W x) 0)
      (fun x => linearPolyBox (encIn x).length (N x) (W x) 0) :=
  hf.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base

private theorem collapse_pow_box {ι α : Type}
    {encIn : ι ↪ List Bool} {encOut : α ↪ List Bool}
    {E N S : ι → ℕ} {k d : ℕ} {f : ι → α}
    (hf : ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (E x) (N x) ((S x + 1) ^ k) d)
      (fun x => linearPolyBox (E x) (N x) ((S x + 1) ^ k) d)) :
    ComputableInOWithOutput f encIn encOut
      (fun x => linearPolyBox (E x) (N x) (S x) (k * d))
      (fun x => linearPolyBox (E x) (N x) (S x) (k * d)) :=
  let h := BigOLe.linearPolyBox_of_pow_width BigOLe.linearPolyBox_base (BigOLe.refl N)
    (BigOLe.refl _) (le_refl (k * d))
  hf.weaken h h

private theorem computableInO_comp_box {ι α β : Type}
    {encIn : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {E N W : ι → ℕ} {N₂ W₂ : α → ℕ} {d₁ d₂ : ℕ} {g : ι → α} {h : α → β}
    (hg : ComputableInOWithOutput g encIn encA
      (fun x => linearPolyBox (E x) (N x) (W x) d₁)
      (fun x => linearPolyBox (E x) (N x) (W x) d₁))
    (hh : ComputableInOWithOutput h encA encB
      (fun a => linearPolyBox (encA a).length (N₂ a) (W₂ a) d₂)
      (fun a => linearPolyBox (encA a).length (N₂ a) (W₂ a) d₂))
    (hEg : (fun x => (encA (g x)).length) ≼
      fun x => linearPolyBox (E x) (N x) (W x) (max (max d₁ d₂) 1))
    (hN : (fun x => N₂ (g x)) ≼ N) (hW : (fun x => W₂ (g x)) ≼ W) :
    ComputableInOWithOutput (fun x => h (g x)) encIn encB
      (fun x => linearPolyBox (E x) (N x) (W x) (max (max d₁ d₂) 1))
      (fun x => linearPolyBox (E x) (N x) (W x) (max (max d₁ d₂) 1)) :=
  let D := max (max d₁ d₂) 1
  let hstep : (fun x => linearPolyBox (E x) (N x) (W x) d₁ +
      linearPolyBox (encA (g x)).length (N₂ (g x)) (W₂ (g x)) d₂) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
    (linearPolyBox_exp_le (by omega : d₁ ≤ D)).add
      (BigOLe.linearPolyBox_of_pow_width (k := 1) hEg hN
        (hW.trans (BigOLe.of_le fun _ => by rw [pow_one]; exact Nat.le_succ _))
        (by rw [Nat.one_mul]; omega))
  (hh.comp hg).weaken hstep hstep

private theorem restrictNnfToks_single_enc_le (v : ℕ) (b : Bool) (toks : List NnfTok) {B : ℕ}
    (ht : ∀ t ∈ toks, (encNnfTok t).length ≤ B) :
    (restrictNnfToks [(v, b)] toks).length ≤ max 1 toks.length ∧
    ∀ t ∈ restrictNnfToks [(v, b)] toks, (encNnfTok t).length ≤ max 11 B := by
  refine ⟨(length_simplifyNnfToks_le _).trans (by rw [List.length_map]), fun t ht' => ?_⟩
  have hmap : ∀ u ∈ toks.map (substTok [(v, b)]), (encNnfTok u).length ≤ max 11 B := by
    intro u hu
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 hu
    have h0 := ht t₀ ht₀
    unfold substTok
    by_cases htag : (t₀.tag = 0 || t₀.tag = 1) = true
    · simp only [htag, ↓reduceIte]
      cases ([(v, b)].find? fun q => decide (q.1 = t₀.varIdx)) with
      | none => exact h0.trans (le_max_right _ _)
      | some q =>
        by_cases hb : (q.2 == decide (t₀.tag = 1)) = true <;>
          simp only [hb, ↓reduceIte, Bool.false_eq_true, length_encNnfTok, Nat.size_zero] <;> omega
    · simp only [htag, Bool.false_eq_true, ↓reduceIte]
      exact h0.trans (le_max_right _ _)
  exact (mem_simplifyNnfToks_enc_le _ hmap t ht').trans (by omega)

/-! ### Sorted run-length deduplication -/

private theorem dedupNext_inv (L : List KeyTok) (xs : List (Option KeyTok)) (st : DedupSt)
    (hxs : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L)
    (hst : ∀ kt0 c, st = some (kt0, c) → kt0 ∈ L) :
    ∀ kt0 c, xs.foldl (fun s a => dedupNext (s, a)) st = some (kt0, c) →
      kt0 ∈ L ∧ c ≤ (match st with | none => 0 | some (_, c0) => c0) + xs.length := by
  induction xs generalizing st with
  | nil =>
    intro kt0 c hEq
    simp only [List.foldl_nil] at hEq
    subst hEq
    exact ⟨hst kt0 c rfl, by simp⟩
  | cons a xs ih =>
    intro kt0 c hEq
    have hxs' : ∀ o ∈ xs, ∀ kt, o = some kt → kt ∈ L := fun o ho =>
      hxs o (List.mem_cons_of_mem _ ho)
    rw [List.foldl_cons] at hEq
    cases a with
    | none =>
      obtain ⟨h1, h2⟩ := ih none hxs' (fun _ _ h => by cases h) kt0 c hEq
      exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
    | some kt =>
      have hkt : kt ∈ L := hxs (some kt) (List.mem_cons_self ..) kt rfl
      cases st with
      | none =>
        obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs' (fun _ _ h => by cases h; exact hkt) kt0 c hEq
        exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
      | some q =>
        rcases q with ⟨kt1, c1⟩
        have hkt1 := hst kt1 c1 rfl
        dsimp only [dedupNext] at hEq
        split_ifs at hEq
        · obtain ⟨h1, h2⟩ := ih (some (kt1, c1 + 1)) hxs'
            (fun _ _ h => by cases h; exact hkt1) kt0 c hEq
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩
        · obtain ⟨h1, h2⟩ := ih (some (kt, 1)) hxs'
            (fun _ _ h => by cases h; exact hkt) kt0 c hEq
          exact ⟨h1, by simp only [List.length_cons] at h2 ⊢; omega⟩

private theorem pt_dedupNext :
    ComputableInPolyTime dedupNext
      (encProd (encOption (encProd (encProd encBits encNnfToks) encNat))
        (encOption (encProd encBits encNnfToks)))
      (encOption (encProd (encProd encBits encNnfToks) encNat)) := by
  have heq : dedupNext = fun p =>
      p.2.elim none fun kt =>
        p.1.elim (some (kt, 1)) fun q =>
          if kt.1 = q.1.1 then some (q.1, q.2 + 1) else some (kt, 1) := by
    funext ⟨st, o⟩; cases o <;> cases st <;> simp [dedupNext]
  rw [heq]; polytime

private theorem pt_dedupEmit :
    ComputableInPolyTime dedupEmit
      (encProd (encOption (encProd (encProd encBits encNnfToks) encNat))
        (encOption (encProd encBits encNnfToks)))
      (encList (encProd encNnfToks encNat)) := by
  have heq : dedupEmit = fun p =>
      p.2.elim (p.1.elim [] fun q => [(q.1.2, q.2)]) fun kt =>
        p.1.elim [] fun q => if kt.1 = q.1.1 then [] else [(q.1.2, q.2)] := by
    funext ⟨st, o⟩; cases o <;> cases st <;> simp [dedupEmit]
  rw [heq]; polytime

private theorem dedupStream_state_bounds (L : List KeyTok) :
    let encKT := encProd encBits encNnfToks
    let encSt := encOption (encProd encKT encNat)
    let lMax := 4 * (L.length.size + listMax (fun p => (encKT p).length) L) + 10
    (∀ j ≤ (L.map some ++ [none]).length,
      (encSt (streamState none dedupNext (L.map some ++ [none]) j)).length ≤ lMax) ∧
    (∀ (j : ℕ) (hj : j < (L.map some ++ [none]).length),
      (encOption encKT (L.map some ++ [none])[j]).length ≤ lMax) := by
  intro encKT encSt lMax
  refine ⟨fun j _ => ?_, fun j hj => ?_⟩
  · cases hst : streamState none dedupNext (L.map some ++ [none]) j with
    | none => simp [encSt, encOption_none]
    | some q =>
      rcases q with ⟨kt0, c⟩
      unfold streamState at hst
      have htake_mem : ∀ o ∈ (L.map some ++ [none]).take j, ∀ kt, o = some kt → kt ∈ L := by
        intro o ho kt rfl
        rcases List.mem_append.1 (List.mem_of_mem_take ho) with h1 | h2
        · obtain ⟨x, hx, heq⟩ := List.mem_map.1 h1; cases heq; exact hx
        · simp at h2
      obtain ⟨hkt, hc⟩ := dedupNext_inv L ((L.map some ++ [none]).take j) none htake_mem
        (fun _ _ h => by cases h) kt0 c hst
      have hkt_le := le_listMax (f := fun p => (encKT p).length) hkt
      have hc_le : c ≤ L.length + 1 := by
        have htl : ((L.map some ++ [none]).take j).length ≤ L.length + 1 := by
          simp only [List.length_take, List.length_append, List.length_map, List.length_singleton]
          omega
        simp only [Nat.zero_add] at hc; omega
      have hc_bits : (encNat c).length ≤ L.length.size + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_size hc_le).trans
          (Nat.size_le.2 (by have := Nat.lt_size_self L.length; rw [pow_succ]; omega))
      enc_len [encSt, lMax]
  · by_cases hjl : j < L.length
    · rw [List.getElem_append_left (by simp [hjl]), List.getElem_map, encOption_some,
        List.length_cons]
      have := le_listMax (f := fun p => (encKT p).length) (List.getElem_mem hjl)
      dsimp only [lMax]; omega
    · have hj_eq : j = L.length := by simp at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by simp)]
      simp [encOption_none]

private theorem computableInO_dedupSorted :
    ∃ d, ComputableInOWithOutput dedupSorted
      (encList (encProd encBits encNnfToks)) (encList (encProd encNnfToks encNat))
      (fun L => linearPolyBox (encList (encProd encBits encNnfToks) L).length L.length
        (L.length.size + listMax (fun p => (encProd encBits encNnfToks p).length) L) d)
      (fun L => linearPolyBox (encList (encProd encBits encNnfToks) L).length L.length
        (L.length.size + listMax (fun p => (encProd encBits encNnfToks p).length) L) d) := by
  let encKT := encProd encBits encNnfToks
  let W : List KeyTok → ℕ := fun L => L.length.size + listMax (fun p => (encKT p).length) L
  obtain ⟨dm, hmap⟩ := computableInO_streamMap_box
    (toBox0 (N := List.length) (W := W) ComputableInOWithOutput.id') (optionSome encKT)
      (BigOLe.refl _)
    ⟨1, fun L a ha => by
      have := le_listMax (f := fun p => (encKT p).length) ha
      dsimp only [W]; omega⟩
  have hcons := computableInO_append_box hmap
    (computableInO_const_box (encIn := encList encKT) (encA := encList (encOption encKT))
      (N := List.length) (W := W) 0 ([none] : List (Option KeyTok)))
  obtain ⟨d, hded⟩ := computableInO_streamFold_emit_box
    (computableInO_const_box (encIn := encList encKT) (encA := encOption (encProd encKT encNat))
      (N := List.length) (W := W) 0 (none : DedupSt))
    hcons pt_dedupNext pt_dedupEmit (g := dedupSorted)
    (fun L => encList_dedupRun none (L.map some ++ [none]))
    ⟨2, fun L => by simp only [List.length_append, List.length_map, List.length_singleton]; omega⟩
    ⟨10, fun L j hj =>
      ((dedupStream_state_bounds L).1 j hj).trans (by dsimp only [W, encKT]; omega)⟩
    ⟨10, fun L a ha => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
      exact ((dedupStream_state_bounds L).2 j hj).trans (by dsimp only [W, encKT]; omega)⟩
    (BigOLe.of_le fun L => length_dedupSorted_le L)
    ⟨10, fun L u hu => by
      obtain ⟨hm, hc⟩ := dedupSorted_mem_and_cnt L u hu
      obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hm
      have hkt_le := le_listMax (f := fun q => (encKT q).length) hkt
      have htok_le : (encNnfToks u.1).length ≤ (encKT kt).length := by rw [← hu1]; enc_len [encKT]
      have hc_le : (encNat u.2).length ≤ L.length.size := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hc
      dsimp only [W]; enc_len⟩
  exact ⟨d, hded⟩

/-! ### `bruteForceWeighted`, `heavyStage`, and `fixStage` streaming bounds -/

private theorem branchWeightedPass_enc_bound (L : List WeightedNode) (M k : ℕ)
    (hL : ∀ q ∈ L, (encWeightedNode q).length ≤ M) :
    (branchWeightedPass^[k] L).length ≤ L.length * 2 ^ k ∧
    ∀ q ∈ branchWeightedPass^[k] L, (encWeightedNode q).length ≤ 16 * (M + 12) ^ 2 := by
  let P (q : WeightedNode) : Prop :=
    q.vars.length ≤ M ∧ (∀ u ∈ q.vars, (encNat u).length ≤ M) ∧
    q.toks.length ≤ max 1 M ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ max 11 M) ∧
    (encNat q.weight).length ≤ M
  have hinit : ∀ q ∈ L, P q := fun q hq => by
    have hqm := hL q hq
    have h1 := (encWeightedNode_vars_length_le q).trans hqm
    have h2 := (encWeightedNode_toks_length_le q).trans hqm
    exact ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h1,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
        _ u hu).trans h1,
      ((SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h2).trans
        (le_max_right _ _),
      fun t ht => ((SizedListEncoding.length_elem_le (encA := encNnfTok) (encL := encNnfToks)
        _ t ht).trans h2).trans (le_max_right _ _),
      (encWeightedNode_weight_length_le q).trans hqm⟩
  obtain ⟨hl, hall⟩ := flatMap_iterate_inv branchWeightedStep P
    (fun q => by cases h : q.vars <;> simp [branchWeightedStep, h])
    (fun r ⟨h1, h2, h3, h4, h5⟩ q hqr => by
      cases hvs : r.vars with
      | nil =>
        simp only [branchWeightedStep, hvs, List.mem_singleton] at hqr; subst hqr
        exact ⟨h1, h2, h3, h4, h5⟩
      | cons v vs =>
        simp only [branchWeightedStep, hvs, List.mem_cons, List.not_mem_nil, or_false] at hqr
        have hvs_len : vs.length ≤ M := by rw [hvs, List.length_cons] at h1; omega
        have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ M := fun u hu =>
          h2 u (by rw [hvs]; exact List.mem_cons_of_mem _ hu)
        rcases hqr with rfl | rfl <;>
          (obtain ⟨htl, hte⟩ := restrictNnfToks_single_enc_le v _ r.toks h4
           exact ⟨hvs_len, hvs_enc, htl.trans (by omega),
             fun t ht => (hte t ht).trans (by omega), h5⟩))
    hinit k
  refine ⟨hl, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall q hq
  have e1 := length_encList_le_mul encNat h1 h2
  have e2 := length_encList_le_mul encNnfTok (by omega : q.toks.length ≤ M + 1)
    fun t ht => (h4 t ht).trans (by omega : max 11 M ≤ M + 11)
  have hlen_w : (encWeightedNode q).length =
      2 * (encList encNat q.vars).length + 1 +
        (2 * (encNnfToks q.toks).length + 1 + (encNat q.weight).length) := by
    simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
  nlinarith

private theorem computableInO_bruteForceWeighted_box :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => linearPolyBox (encProd encNat (encList encWeightedNode) p).length
        (p.2.length * 2 ^ p.1)
        (p.1 + p.2.length.size + listMax (fun q => (encWeightedNode q).length) p.2) d)
      (fun p => linearPolyBox (encProd encNat (encList encWeightedNode) p).length
        (p.2.length * 2 ^ p.1)
        (p.1 + p.2.length.size + listMax (fun q => (encWeightedNode q).length) p.2) d) := by
  let N (p : ℕ × List WeightedNode) := p.2.length * 2 ^ p.1
  let S (p : ℕ × List WeightedNode) :=
    p.1 + p.2.length.size + listMax (fun q => (encWeightedNode q).length) p.2
  let W (p : ℕ × List WeightedNode) := (S p + 1) ^ 2
  have hinv (p : ℕ × List WeightedNode) (k : ℕ) (hk : k ≤ p.1) :
      (branchWeightedPass^[k] p.2).length ≤ N p ∧
      ∀ q ∈ branchWeightedPass^[k] p.2, (encWeightedNode q).length ≤ 2400 * (W p + 1) := by
    obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound p.2
      (listMax (fun r => (encWeightedNode r).length) p.2) k fun q hq =>
        le_listMax (f := fun r => (encWeightedNode r).length) hq
    refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)),
      fun q hq => (hm q hq).trans ?_⟩
    have h2 : (listMax (fun r => (encWeightedNode r).length) p.2 + 12) ^ 2 ≤ 144 * W p :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega : _ ≤ 12 * (S p + 1)) 2).trans_eq
        (by dsimp only [W]; ring)
    nlinarith
  have hS_W : S ≼ W := BigOLe.of_le fun p => (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
  obtain ⟨d1, hiter⟩ := computableInO_iterFlatMap_box (N := N) (W := W)
    (toBox0 (ComputableInOWithOutput.fst encNat (encList encWeightedNode)))
    (toBox0 (ComputableInOWithOutput.snd encNat (encList encWeightedNode)))
    pt_branchWeightedStep
    ((BigOLe.of_le fun p => by dsimp only [S]; omega).trans hS_W)
    ⟨2400, fun p k hk => ⟨(hinv p k hk).1.trans (by omega), (hinv p k hk).2⟩⟩
  have pt_ev : ComputableInPolyTime
      (fun q : WeightedNode => if evalNnfToks [] q.toks then q.weight else 0)
      encWeightedNode encNat := by polytime
  obtain ⟨d2, hev⟩ := computableInO_streamMap_box hiter pt_ev
    (BigOLe.of_le fun p => (hinv p p.1 le_rfl).1)
    ⟨2400, fun p q hq => (hinv p p.1 le_rfl).2 q hq⟩
  have hsum_sz : (fun p : ℕ × List WeightedNode =>
      (((fun L => L.flatMap branchWeightedStep)^[p.1] p.2).map
        fun q => if evalNnfToks [] q.toks then q.weight else 0).length.size) ≼ W :=
    (BigOLe.size_of_le_mul_two_pow (B := fun p => p.2.length) (k := fun p => p.1)
      (fun p => by rw [List.length_map]; exact (hinv p p.1 le_rfl).1)
      (BigOLe.of_le fun p => by dsimp only [S]; omega)
      (BigOLe.of_le fun p => by dsimp only [S]; omega)).trans hS_W
  obtain ⟨d3, hsum⟩ := computableInO_streamSum_box hev
    (BigOLe.of_le fun p => by rw [List.length_map]; exact (hinv p p.1 le_rfl).1)
    hsum_sz
    ⟨2400, fun p x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (encWeightedNode_weight_length_le q).trans ((hinv p p.1 le_rfl).2 q hq)
      · simp [encNat_apply]⟩
  have hsum' : ComputableInOWithOutput (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => linearPolyBox (encProd encNat (encList encWeightedNode) p).length (N p) (W p) d3)
      (fun p => linearPolyBox (encProd encNat (encList encWeightedNode) p).length (N p) (W p) d3) :=
    hsum.of_enc_eq fun _ => rfl
  exact ⟨_, collapse_pow_box hsum'⟩

theorem computableInO_bruteForceWeighted :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × List WeightedNode => bruteForceWeighted p.1 p.2)
      (encProd encNat (encList encWeightedNode)) encNat
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.1 + 1) * (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encWeightedNode) p).length +
        (p.2.length * 2 ^ p.1 + 1) *
          (p.1 + p.2.length.size +
            listMax (fun q => (encWeightedNode q).length) p.2 + 1) ^ d) := by
  obtain ⟨d, hbox⟩ := computableInO_bruteForceWeighted_box
  refine ⟨d, hbox.weaken (BigOLe.of_le fun p => ?_) (BigOLe.refl _)⟩
  dsimp only [linearPolyBox]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.1))) _

private theorem heavyStage_iter_enc :
    ∃ c d, 1 ≤ d ∧ ∀ (p : HeavyStageIn) (k : ℕ), k ≤ p.hCnt →
      let S := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
      (heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax))).length ≤
        p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyBranchPass^[k] (p.nodes.map (splitHeavyNode p.hCnt p.dMax)),
        (encHeavyNode q).length ≤ c * ((S + 1) ^ d + 1) ∧
        (encFormulaNode ⟨q.lightVars, q.toks⟩).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨csp, dsp, hcsp⟩ := pt_splitHeavyNode.polyBounded_length.exists_le
  let c0 := csp * 11 ^ dsp
  let d := 2 * dsp + 1
  refine ⟨16 * (2 * c0 + 13) ^ 2, d, by omega, fun p k hk => ?_⟩
  intro S
  let M0 := c0 * ((S + 1) ^ dsp + 1)
  have hL0 : ∀ q ∈ p.nodes.map (splitHeavyNode p.hCnt p.dMax), (encHeavyNode q).length ≤ M0 := by
    intro q hq
    obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hq
    have hndm := le_listMax (f := fun r => (encFormulaNode r).length) hnd
    have hin : (encProd encHeavyPar encFormulaNode (⟨p.hCnt, p.dMax⟩, nd)).length ≤
        5 * ((S + 1) ^ 1 + 1) := by
      rw [pow_one]; enc_len [encHeavyPar_apply, encHeavyParFields, S]
    simpa only [Nat.one_mul] using poly_bound_of_pow (hcsp (⟨p.hCnt, p.dMax⟩, nd)) hin
  let P (q : HeavyNode) : Prop :=
    q.heavyVars.length ≤ M0 ∧ (∀ u ∈ q.heavyVars, (encNat u).length ≤ M0) ∧
    q.lightVars.length ≤ M0 ∧ (∀ u ∈ q.lightVars, (encNat u).length ≤ M0) ∧
    q.toks.length ≤ max 1 M0 ∧ (∀ t ∈ q.toks, (encNnfTok t).length ≤ max 11 M0)
  have hinit : ∀ q ∈ p.nodes.map (splitHeavyNode p.hCnt p.dMax), P q := fun q hq => by
    have hqm := hL0 q hq
    have h1 := (encHeavyNode_heavyVars_length_le q).trans hqm
    have h2 := (encHeavyNode_lightVars_length_le q).trans hqm
    have h3 := (encHeavyNode_toks_length_le q).trans hqm
    exact ⟨(SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h1,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h1,
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h2,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h2,
      ((SizedListEncoding.length_le (encA := encNnfTok) (encL := encNnfToks) _).trans h3).trans
        (le_max_right _ _),
      fun t ht => ((SizedListEncoding.length_elem_le (encA := encNnfTok)
        (encL := encNnfToks) _ t ht).trans h3).trans (le_max_right _ _)⟩
  obtain ⟨hl, hall⟩ := flatMap_iterate_inv heavyBranchStep P
    (fun q => by cases h : q.heavyVars <;> simp [heavyBranchStep, h])
    (fun r ⟨h1, h2, h3, h4, h5, h6⟩ q hqr => by
      cases hhv : r.heavyVars with
      | nil =>
        simp only [heavyBranchStep, hhv, List.mem_singleton] at hqr; subst hqr
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      | cons v vs =>
        simp only [heavyBranchStep, hhv, List.mem_cons, List.not_mem_nil, or_false] at hqr
        have hvs_len : vs.length ≤ M0 := by rw [hhv, List.length_cons] at h1; omega
        have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ M0 := fun u hu =>
          h2 u (by rw [hhv]; exact List.mem_cons_of_mem _ hu)
        rcases hqr with rfl | rfl <;>
          (obtain ⟨htl, hte⟩ := restrictNnfToks_single_enc_le v _ r.toks h6
           exact ⟨hvs_len, hvs_enc, h3, h4, htl.trans (by omega),
             fun t ht => (hte t ht).trans (by omega)⟩))
    hinit k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall q hq
  have e1 := length_encList_le_mul encNat h1 h2
  have e2 := length_encList_le_mul encNat h3 h4
  have e3 := length_encList_le_mul encNnfTok (by omega : q.toks.length ≤ M0 + 1)
    fun t ht => (h6 t ht).trans (by omega : max 11 M0 ≤ M0 + 11)
  have hsq : 16 * (M0 + 12) ^ 2 ≤ 16 * (2 * c0 + 13) ^ 2 * ((S + 1) ^ d + 1) := by
    have h1p : 1 ≤ (S + 1) ^ dsp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hm : M0 + 12 ≤ (2 * c0 + 13) * (S + 1) ^ dsp := by dsimp only [M0]; nlinarith
    have hpow : (S + 1) ^ (dsp * 2) ≤ (S + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [d]; omega)
    calc 16 * (M0 + 12) ^ 2 ≤ 16 * ((2 * c0 + 13) * (S + 1) ^ dsp) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
      _ = 16 * (2 * c0 + 13) ^ 2 * (S + 1) ^ (dsp * 2) := by rw [Nat.mul_pow, ← pow_mul]; ring
      _ ≤ 16 * (2 * c0 + 13) ^ 2 * ((S + 1) ^ d + 1) :=
          Nat.mul_le_mul_left _ (hpow.trans (Nat.le_succ _))
  exact ⟨(show (encHeavyNode q).length ≤ 16 * (M0 + 12) ^ 2 by
      simp only [encHeavyNode_apply, encHeavyNodeFields, length_encProd]; nlinarith).trans hsq,
    (show (encFormulaNode ⟨q.lightVars, q.toks⟩).length ≤ 16 * (M0 + 12) ^ 2 by
      simp only [encFormulaNode_apply, encFormulaNodeFields, length_encProd]; nlinarith).trans hsq⟩

private theorem heavyStage_bounds :
    ∃ c d, 1 ≤ d ∧ ∀ p : HeavyStageIn,
      let S := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
      (heavyStage p).length ≤ p.nodes.length * 2 ^ p.hCnt ∧
      ∀ q ∈ heavyStage p, (encFormulaNode q).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨c, d, hd1, h⟩ := heavyStage_iter_enc
  refine ⟨c, d, hd1, fun p => ?_⟩
  obtain ⟨hl, hm⟩ := h p p.hCnt le_rfl
  refine ⟨by unfold heavyStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  exact (hm r hr).2

private theorem computableInO_heavyStage :
    ∃ D, ComputableInOWithOutput heavyStage encHeavyStageIn (encList encFormulaNode)
      (fun p => linearPolyBox (encHeavyStageIn p).length (p.nodes.length * 2 ^ p.hCnt)
        (p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes) D)
      (fun p => linearPolyBox (encHeavyStageIn p).length (p.nodes.length * 2 ^ p.hCnt)
        (p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes) D) := by
  obtain ⟨c, d, hd1, hiter_enc⟩ := heavyStage_iter_enc
  let N (p : HeavyStageIn) := p.nodes.length * 2 ^ p.hCnt
  let S (p : HeavyStageIn) := p.hCnt + p.dMax + listMax (fun r => (encFormulaNode r).length) p.nodes
  let W (p : HeavyStageIn) := (S p + 1) ^ d
  have hS_W : S ≼ W := BigOLe.of_le fun p => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have hpar : ComputableInOWithOutput (fun p : HeavyStageIn => (⟨p.hCnt, p.dMax⟩ : HeavyPar))
      encHeavyStageIn encHeavyPar
      (fun p => linearPolyBox (encHeavyStageIn p).length (N p) (W p) 0)
      (fun p => linearPolyBox (encHeavyStageIn p).length (N p) (W p) 0) :=
    toBox0 ((encHeavyPar_mk_inO encHeavyStageIn_hCnt_inO encHeavyStageIn_dMax_inO).weaken
      ⟨2, fun _ => by dsimp only; omega⟩ ⟨2, fun _ => by dsimp only; omega⟩)
  obtain ⟨d0, hmap0⟩ := computableInO_streamMapWith_box hpar
    (toBox0 (N := N) (W := W) encHeavyStageIn_nodes_inO) pt_splitHeavyNode
    ((BigOLe.of_le_linear 2 2 fun p => by
      dsimp only [S]; enc_len [encHeavyPar_apply, encHeavyParFields, encUnary_apply]).trans hS_W)
    (BigOLe.of_le fun p => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    ⟨1, fun p nd hnd => by
      have h1 := le_listMax (f := fun r => (encFormulaNode r).length) hnd
      have h2 : S p + 1 ≤ W p := Nat.le_self_pow (by omega) _
      dsimp only [S] at h2; omega⟩
  obtain ⟨dc, hcnt⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := W) encHeavyStageIn_hCnt_inO) unary_to_binary
    ((BigOLe.of_le fun p => by dsimp only [S]; enc_len [encUnary_apply]).trans hS_W)
  obtain ⟨di, hiter⟩ := computableInO_iterFlatMap_box hcnt hmap0 pt_heavyBranchStep
    ((BigOLe.of_le fun p => by dsimp only [S]; omega).trans hS_W)
    ⟨c + 1, fun p k hk =>
      ⟨(hiter_enc p k hk).1.trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))),
       fun q hq => ((hiter_enc p k hk).2 q hq).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩⟩
  obtain ⟨dm, hproj⟩ := computableInO_streamMap_box hiter
    (encFormulaNode_mk_polyTime (encHeavyNode_lightVars_polyTime id')
      (encHeavyNode_toks_polyTime id'))
    (BigOLe.of_le fun p => (hiter_enc p p.hCnt le_rfl).1)
    ⟨c, fun p q hq => ((hiter_enc p p.hCnt le_rfl).2 q hq).1⟩
  have hproj' : ComputableInOWithOutput heavyStage encHeavyStageIn (encList encFormulaNode)
      (fun p => linearPolyBox (encHeavyStageIn p).length (N p) (W p) dm)
      (fun p => linearPolyBox (encHeavyStageIn p).length (N p) (W p) dm) :=
    hproj.of_enc_eq fun _ => rfl
  exact ⟨_, collapse_pow_box hproj'⟩

private theorem fixStage_iter_enc :
    ∃ c d, 1 ≤ d ∧ ∀ (p : FixStageIn) (k : ℕ), k ≤ p.param.fCnt →
      let S := (encFixParam p.param).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes
      (fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo))).length ≤
        p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixBranchPass^[k] (p.nodes.map
          (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo)),
        (encFixNode q).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨cdc, ddc, hcdc⟩ := pt_decompAndChoose.polyBounded_length.exists_le
  let c0 := cdc * 11 ^ ddc
  let d := 2 * ddc + 1
  refine ⟨16 * (2 * c0 + 13) ^ 2, d, by omega, fun p k hk => ?_⟩
  intro S
  let M0 := c0 * ((S + 1) ^ ddc + 1)
  have hL0 : ∀ q ∈ p.nodes.map
      (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo),
      (encFixNode q).length ≤ M0 := by
    intro q hq
    obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hq
    have hndm := le_listMax (f := fun r => (encFormulaNode r).length) hnd
    have hfp : (encDecompPar ⟨p.param.env, p.param.bX, p.param.mLo⟩).length ≤
        (encFixParam p.param).length := by
      enc_len [encDecompPar_apply, encDecompParFields, encFixParam_apply, encFixParamFields]
    have hin : (encProd encDecompPar encFormulaNode
        (⟨p.param.env, p.param.bX, p.param.mLo⟩, nd)).length ≤ 5 * ((S + 1) ^ 1 + 1) := by
      rw [pow_one]
      dsimp only [S]
      enc_len
    simpa only [Nat.one_mul] using
      poly_bound_of_pow (hcdc (⟨p.param.env, p.param.bX, p.param.mLo⟩, nd)) hin
  let P (q : FixNode) : Prop :=
    (encList encMacroTok q.macroToks).length ≤ M0 ∧ (encList encNat q.freeVars).length ≤ M0 ∧
    q.fixVars.length + q.rho.length ≤ M0 ∧
    (∀ u ∈ q.fixVars, (encNat u).length ≤ M0) ∧ (∀ a ∈ q.rho, (encNat a.1).length ≤ M0)
  have hinit : ∀ q ∈ p.nodes.map
      (decompAndChoose p.param.env.n p.param.env.table p.param.bX p.param.mLo), P q := by
    intro q hq
    have hqm := hL0 q hq
    have h2 := (encFixNode_fixVars_length_le q).trans hqm
    have hq22 : q.rho = [] := by
      obtain ⟨_, _, heq⟩ := List.mem_map.1 hq
      rw [← heq]
      rfl
    refine ⟨(encFixNode_macroToks_length_le q).trans hqm,
      (encFixNode_freeVars_length_le q).trans hqm, ?_,
      fun u hu => (SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) _ u hu).trans h2,
      fun _ ha => by
        rw [hq22] at ha
        simp at ha⟩
    rw [hq22, List.length_nil, Nat.add_zero]
    exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans h2
  obtain ⟨hl, hall⟩ := flatMap_iterate_inv fixBranchStep P
    (fun q => by cases h : q.fixVars <;> simp [fixBranchStep, h])
    (fun r ⟨h1a, h1b, h2, h3, h4⟩ q hqr => by
      cases hfv : r.fixVars with
      | nil =>
        simp only [fixBranchStep, hfv, List.mem_singleton] at hqr
        subst hqr
        exact ⟨h1a, h1b, h2, h3, h4⟩
      | cons v vs =>
        simp only [fixBranchStep, hfv, List.mem_cons, List.not_mem_nil, or_false] at hqr
        have hv_enc : (encNat v).length ≤ M0 :=
          h3 v (hfv ▸ List.mem_cons_self ..)
        have hvs_enc : ∀ u ∈ vs, (encNat u).length ≤ M0 := fun u hu =>
          h3 u (hfv ▸ List.mem_cons_of_mem _ hu)
        have hsum : vs.length + (r.rho.length + 1) ≤ M0 := by
          rw [hfv, List.length_cons] at h2
          omega
        rcases hqr with rfl | rfl <;>
          (refine ⟨h1a, h1b, by simpa using hsum, hvs_enc, fun a ha => ?_⟩
           rcases List.mem_cons.1 ha with rfl | ha'
           · exact hv_enc
           · exact h4 a ha'))
    hinit k
  rw [List.length_map] at hl
  refine ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), fun q hq => ?_⟩
  obtain ⟨h1a, h1b, h2, h3, h4⟩ := hall q hq
  have e1 := length_encList_le_mul encNat (by omega : q.fixVars.length ≤ M0) h3
  have e2 := length_encList_le_mul (encProd encNat encBool) (by omega : q.rho.length ≤ M0)
    (b := 2 * M0 + 2) fun a ha => by
      have := h4 a ha
      enc_len
  have hlf : (encFixNode q).length ≤ 16 * (M0 + 12) ^ 2 := by
    have : (encFixNode q).length =
        2 * (encList encMacroTok q.macroToks).length + 1 +
          (2 * (encList encNat q.freeVars).length + 1 +
            (2 * (encList encNat q.fixVars).length + 1 +
              (encList (encProd encNat encBool) q.rho).length)) := by
      simp only [encFixNode_apply, encFixNodeFields, length_encProd]
    nlinarith
  have h1p : 1 ≤ (S + 1) ^ ddc := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hm : M0 + 12 ≤ (2 * c0 + 13) * (S + 1) ^ ddc := by
    dsimp only [M0]
    nlinarith
  have hpow : (S + 1) ^ (ddc * 2) ≤ (S + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [d]; omega)
  exact hlf.trans <|
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hm 2)).trans <| by
      rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hpow.trans (Nat.le_succ _))

private theorem fixStage_bounds :
    ∃ c d, 1 ≤ d ∧ ∀ p : FixStageIn,
      let S := (encFixParam p.param).length +
        listMax (fun r => (encFormulaNode r).length) p.nodes
      (fixStage p).length ≤ p.nodes.length * 2 ^ p.param.fCnt ∧
      ∀ q ∈ fixStage p, (encFormulaNode q).length ≤ c * ((S + 1) ^ d + 1) := by
  obtain ⟨c1, d1, hd1, hiter⟩ := fixStage_iter_enc
  obtain ⟨cre, dre, hcre⟩ := pt_reassembleFixNode.polyBounded_length.exists_le
  refine ⟨cre * (2 * (c1 + 3) + 1) ^ dre, d1 * dre + 1, by omega, fun p => ?_⟩
  intro S
  obtain ⟨hl, hall⟩ := hiter p p.param.fCnt le_rfl
  refine ⟨by unfold fixStage; rw [List.length_map]; exact hl, fun q hq => ?_⟩
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.1 hq
  have henv_le : (encRoundEnv p.param.env).length ≤ S :=
    (encFixParam_env_length_le p.param).trans (Nat.le_add_right _ _)
  have hS_d1 : S ≤ (S + 1) ^ d1 := (Nat.le_succ S).trans (Nat.le_self_pow (by omega) _)
  have h1p : 1 ≤ (S + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hfn_le : (encFixNode fn).length ≤ c1 * ((S + 1) ^ d1 + 1) := hall fn hfn
  have hin : (encProd encRoundEnv encFixNode (p.param.env, fn)).length ≤
      (c1 + 3) * ((S + 1) ^ d1 + 1) := by
    have hp := @length_encProd _ _ encRoundEnv encFixNode (p.param.env, fn)
    dsimp only at hp; nlinarith
  exact (poly_bound_of_pow (hcre (p.param.env, fn)) hin).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)) 1))

private theorem liftFixParam {α : Type} {enc : α ↪ List Bool} {f : FixParam → α}
    (hf : ComputableInOWithOutput f encFixParam enc
      (fun q => (encFixParam q).length) (fun q => (encFixParam q).length)) :
    ComputableInOWithOutput (fun p : FixStageIn => f p.param) encFixStageIn enc
      (fun p => (encFixStageIn p).length) (fun p => (encFixStageIn p).length) :=
  (hf.comp encFixStageIn_param_inO).weaken
    ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩
    ⟨2, fun p => by dsimp only; have := encFixStageIn_param_length_le p; omega⟩

private theorem computableInO_fixStage :
    ∃ D, ComputableInOWithOutput fixStage encFixStageIn (encList encFormulaNode)
      (fun p => linearPolyBox (encFixStageIn p).length (p.nodes.length * 2 ^ p.param.fCnt)
        ((encFixParam p.param).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes) D)
      (fun p => linearPolyBox (encFixStageIn p).length (p.nodes.length * 2 ^ p.param.fCnt)
        ((encFixParam p.param).length +
          listMax (fun r => (encFormulaNode r).length) p.nodes) D) := by
  obtain ⟨c, d, hd1, hiter_enc⟩ := fixStage_iter_enc
  let N (p : FixStageIn) := p.nodes.length * 2 ^ p.param.fCnt
  let S (p : FixStageIn) :=
    (encFixParam p.param).length + listMax (fun r => (encFormulaNode r).length) p.nodes
  let W (p : FixStageIn) := (S p + 1) ^ d
  have hS_W : S ≼ W := BigOLe.of_le fun p => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have hdp : ComputableInOWithOutput
      (fun p : FixStageIn => (⟨p.param.env, p.param.bX, p.param.mLo⟩ : DecompPar))
      encFixStageIn encDecompPar
      (fun p => linearPolyBox (encFixStageIn p).length (N p) (W p) 0)
      (fun p => linearPolyBox (encFixStageIn p).length (N p) (W p) 0) :=
    toBox0 ((encDecompPar_mk_inO (liftFixParam encFixParam_env_inO)
      (liftFixParam encFixParam_bX_inO) (liftFixParam encFixParam_mLo_inO)).weaken
      ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩)
  obtain ⟨d0, hfix0⟩ := computableInO_streamMapWith_box hdp
    (toBox0 (N := N) (W := W) encFixStageIn_nodes_inO) pt_decompAndChoose
    ((BigOLe.of_le fun p => by
      have : (encDecompPar ⟨p.param.env, p.param.bX, p.param.mLo⟩).length ≤
          (encFixParam p.param).length := by
        enc_len [encDecompPar_apply, encDecompParFields, encFixParam_apply, encFixParamFields]
      dsimp only [S]; omega).trans hS_W)
    (BigOLe.of_le fun p => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    ⟨1, fun p nd hnd => by
      have h1 := le_listMax (f := fun r => (encFormulaNode r).length) hnd
      have h2 : S p + 1 ≤ W p := Nat.le_self_pow (by omega) _
      dsimp only [S] at h2; omega⟩
  obtain ⟨dc, hcnt⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := W) (liftFixParam encFixParam_fCnt_inO)) unary_to_binary
    ((BigOLe.of_le fun p => by
      have := encFixParam_fCnt_length_le p.param; dsimp only [S]; omega :
      (fun p : FixStageIn => (encUnary p.param.fCnt).length) ≼ S).trans hS_W)
  obtain ⟨di, hiter⟩ := computableInO_iterFlatMap_box hcnt hfix0 pt_fixBranchStep
    ((BigOLe.of_le fun p => by
      have := encFixParam_fCnt_length_le p.param
      simp only [encUnary_apply, List.length_replicate] at this
      dsimp only [S]; omega).trans hS_W)
    ⟨c + 1, fun p k hk =>
      ⟨(hiter_enc p k hk).1.trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))),
       fun q hq => (hiter_enc p k hk).2 q hq |>.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩⟩
  obtain ⟨dr, hreass⟩ := computableInO_streamMapWith_box
    (toBox0 (N := N) (W := W) (liftFixParam encFixParam_env_inO)) hiter pt_reassembleFixNode
    ((BigOLe.of_le fun p => by
      have := encFixParam_env_length_le p.param; dsimp only [S]; omega :
      (fun p : FixStageIn => (encRoundEnv p.param.env).length) ≼ S).trans hS_W)
    (BigOLe.of_le fun p => (hiter_enc p p.param.fCnt le_rfl).1)
    ⟨c, fun p q hq => (hiter_enc p p.param.fCnt le_rfl).2 q hq⟩
  have hreass' : ComputableInOWithOutput fixStage encFixStageIn (encList encFormulaNode)
      (fun p => linearPolyBox (encFixStageIn p).length (N p) (W p) dr)
      (fun p => linearPolyBox (encFixStageIn p).length (N p) (W p) dr) :=
    hreass.of_enc_eq fun _ => rfl
  exact ⟨_, collapse_pow_box hreass'⟩

/-! ### `shrinkRound` streaming bound -/

private def roundElseWork (q C_nat : ℕ) (st : RoundState) : ℕ :=
  let mLo := (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)
  let lNext := 2 * roundBX q C_nat (roundHdr st)
  let badN := (roundReassembled q C_nat st).filter fun p => decide (lNext < leafCountToks p.toks)
  st.good.length * 2 ^ (st.nCur - mLo) + badN.length * 2 ^ mLo

private def roundElseWidth (st : RoundState) : ℕ :=
  (encRoundHdr (roundHdr st)).length + listMax (fun r => (encFormulaNode r).length) st.good +
    st.good.length.size + (encNat st.bad).length

private theorem shrinkRoundElse_size_invs (q C_nat : ℕ) (hq : 1 ≤ q) :
    let H (st : RoundState) := (encRoundHdr (roundHdr st)).length
    let S := roundElseWidth
    let W (st : RoundState) := roundElseWork q C_nat st
    let hCnt (st : RoundState) := st.nCur / 10
    let dMax (st : RoundState) := 10 * st.lCur / st.nCur
    let mLo (st : RoundState) := (st.nCur - hCnt st) / (2 * 2 ^ talA st.env.n)
    let fCnt (st : RoundState) := (st.nCur - hCnt st) - mLo st
    let lNext (st : RoundState) := 2 * roundBX q C_nat (roundHdr st)
    let fpar (st : RoundState) : FixParam :=
      ⟨st.env, roundBX q C_nat (roundHdr st), mLo st, fCnt st⟩
    let light (st : RoundState) := heavyStage ⟨hCnt st, dMax st, st.good⟩
    let reass (st : RoundState) := roundReassembled q C_nat st
    let badN (st : RoundState) :=
      (reass st).filter fun p => decide (lNext st < leafCountToks p.toks)
    let badW (st : RoundState) :=
      (badN st).map fun p => (⟨p.vars, p.toks, 1⟩ : WeightedNode)
    ∃ D : ℕ, 1 ≤ D ∧
      let P (st : RoundState) := (S st + 1) ^ D
      (∀ st, hCnt st ≤ H st ∧ dMax st ≤ 10 * H st ∧ mLo st ≤ H st ∧ fCnt st ≤ H st ∧
        st.good.length * 2 ^ hCnt st ≤ W st ∧ (light st).length ≤ W st ∧
        (light st).length * 2 ^ fCnt st ≤ W st ∧ (reass st).length ≤ W st ∧
        (badN st).length ≤ W st ∧ (badW st).length * 2 ^ mLo st ≤ W st) ∧
      (fun st => (encUnary (lNext st)).length) ≼ P ∧
      (fun st => (encFixParam (fpar st)).length) ≼ P ∧
      (∃ c, ∀ st, ∀ r ∈ light st, (encFormulaNode r).length ≤ c * (P st + 1)) ∧
      (∃ c, ∀ st, ∀ r ∈ reass st, (encFormulaNode r).length ≤ c * (P st + 1)) ∧
      (∃ c, ∀ st, ∀ r ∈ badN st, (encFormulaNode r).length ≤ c * (P st + 1)) ∧
      (∃ c, ∀ st, ∀ u ∈ badW st, (encWeightedNode u).length ≤ c * (P st + 1)) ∧
      (fun st => (badN st).length.size) ≼ S ∧
      (fun st => (encNat (bruteForceWeighted (mLo st) (badW st))).length) ≼ S := by
  intro H S W hCnt dMax mLo fCnt lNext fpar light reass badN badW
  obtain ⟨_, _, _, pt_fixPar, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨cfpar, dfpar, hcfpar⟩ := pt_fixPar.polyBounded_length.exists_le
  obtain ⟨cHS, dHS, hdHS, hHS_b⟩ := heavyStage_bounds
  obtain ⟨cFS, dFS, hdFS, hFS_b⟩ := fixStage_bounds
  let D2 := max dfpar dHS + 1
  let D := D2 * dFS + 1
  let P (st : RoundState) := (S st + 1) ^ D
  have hH_S (st : RoundState) : H st ≤ S st :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hnH (st : RoundState) : st.nCur ≤ H st :=
    by simpa only [H, roundHdr, encUnary_apply, List.length_replicate] using
      encRoundHdr_nCur_length_le (roundHdr st)
  have hlH (st : RoundState) : st.lCur ≤ H st :=
    by simpa only [H, roundHdr, encUnary_apply, List.length_replicate] using
      encRoundHdr_lCur_length_le (roundHdr st)
  have hsum (st : RoundState) : hCnt st + fCnt st = st.nCur - mLo st := by
    have := Nat.div_le_self st.nCur 10
    have := Nat.div_le_self (st.nCur - st.nCur / 10) (2 * 2 ^ talA st.env.n)
    dsimp only [hCnt, fCnt, mLo]
    omega
  have hre_N (st : RoundState) : (reass st).length ≤ st.good.length * 2 ^ (st.nCur - mLo st) :=
    (hFS_b ⟨fpar st, light st⟩).1.trans <|
      (Nat.mul_le_mul_right _ (hHS_b ⟨hCnt st, dMax st, st.good⟩).1).trans_eq
        (by rw [Nat.mul_assoc, ← pow_add, hsum st])
  have hmH (st : RoundState) : mLo st ≤ H st :=
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans (hnH st)
  have hfpar_D2 (st : RoundState) :
      (encFixParam (fpar st)).length ≤ cfpar * ((S st + 1) ^ D2 + 1) :=
    (hcfpar (roundHdr st)).trans (Nat.mul_le_mul_left _
      (((Nat.pow_le_pow_left (Nat.add_le_add_right (hH_S st) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ_of_le (le_max_left _ _)))).trans
        (Nat.le_succ _)))
  have hlight_D2 (st : RoundState) (r : FormulaNode) (hr : r ∈ light st) :
      (encFormulaNode r).length ≤ cHS * 20 ^ dHS * ((S st + 1) ^ D2 + 1) :=
    poly_pow_step ((hHS_b ⟨hCnt st, dMax st, st.good⟩).2 r hr)
      (by
        have h1 : hCnt st ≤ S st := (Nat.div_le_self _ _).trans ((hnH st).trans (hH_S st))
        have h2 : dMax st ≤ 10 * S st :=
          (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 10 ((hlH st).trans (hH_S st)))
        dsimp only [S, roundElseWidth] at h1 h2 ⊢
        omega)
      (Nat.succ_pos _) (Nat.le_succ_of_le (le_max_right _ _)) (by decide)
  let cMid := cfpar + cHS * 20 ^ dHS
  have hreass_P (st : RoundState) (r : FormulaNode) (hr : r ∈ reass st) :
      (encFormulaNode r).length ≤ cFS * (2 * cMid + 1) ^ dFS * (P st + 1) := by
    have hstep := poly_pow_step ((hFS_b ⟨fpar st, light st⟩).2 r hr)
      (by
        dsimp only [cMid]
        nlinarith [hfpar_D2 st, listMax_le (hlight_D2 st),
          Nat.one_le_pow D2 (S st + 1) (Nat.succ_pos _)] :
          _ ≤ (2 * cMid + 1) * (S st + 1) ^ D2)
      (Nat.one_le_pow D2 (S st + 1) (Nat.succ_pos _)) le_rfl (by omega)
    rw [← pow_mul] at hstep
    exact hstep.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)) 1))
  have hbadN_sz : (fun st => (badN st).length.size) ≼ S :=
    BigOLe.size_of_le_mul_two_pow (B := fun st => st.good.length) (k := fun st => st.nCur)
      (fun st => ((List.length_filter_le _ _).trans (hre_N st)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
      (BigOLe.of_le fun st => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      (BigOLe.of_le fun st => (hnH st).trans (hH_S st))
  have hD2_D (st : RoundState) : (S st + 1) ^ D2 + 1 ≤ P st + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.succ_pos _)
      ((Nat.le_mul_of_pos_right D2 (by omega : 0 < dFS)).trans (Nat.le_succ _))) 1
  refine ⟨D, by omega, fun st => ?_,
    ⟨6 * C_nat + 32, fun st => by
      have hb : roundBX q C_nat (roundHdr st) ≤ 3 * C_nat * S st + 16 :=
        Nat.add_le_add_right ((Nat.div_le_self _ _).trans
          (Nat.mul_le_mul_left _ ((hlH st).trans (hH_S st)))) 16
      dsimp only [lNext]
      rw [encUnary_apply, List.length_replicate]
      nlinarith [Nat.le_self_pow (by omega : D ≠ 0) (S st + 1)]⟩,
    ⟨cfpar, fun st => (hfpar_D2 st).trans (Nat.mul_le_mul_left _ (hD2_D st))⟩,
    ⟨cHS * 20 ^ dHS, fun st r hr => (hlight_D2 st r hr).trans (Nat.mul_le_mul_left _ (hD2_D st))⟩,
    ⟨_, hreass_P⟩, ⟨_, fun st r hr => hreass_P st r (List.mem_filter.1 hr).1⟩,
    ⟨3 * (cFS * (2 * cMid + 1) ^ dFS) + 3, fun st u hu => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hu
      have hrm : (encFormulaNode r).length ≤ _ := hreass_P st r (List.mem_filter.1 hr).1
      dsimp only [P] at hrm ⊢
      nlinarith [encWeightedNode_unit_le r, Nat.zero_le ((S st + 1) ^ D)]⟩,
    hbadN_sz,
    (BigOLe.of_le fun st => by rw [encNat_apply, Nat.size_eq_bits_len]).trans <|
      BigOLe.size_of_le_mul_two_pow (B := fun st => (badN st).length) (k := mLo)
        (fun st => by
          simpa [badW, Function.comp_def] using bruteForceWeighted_le_sum (mLo st) (badW st))
        hbadN_sz (BigOLe.of_le fun st => (hmH st).trans (hH_S st))⟩
  have hN_hs : st.good.length * 2 ^ hCnt st ≤ W st :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (hsum st ▸ Nat.le_add_right (hCnt st) (fCnt st)))).trans (Nat.le_add_right _ _)
  exact ⟨(Nat.div_le_self _ _).trans (hnH st),
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 10 (hlH st)), hmH st,
    ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans (hnH st), hN_hs,
    (hHS_b ⟨hCnt st, dMax st, st.good⟩).1.trans hN_hs,
    ((Nat.mul_le_mul_right _ (hHS_b ⟨hCnt st, dMax st, st.good⟩).1).trans_eq
      (by rw [Nat.mul_assoc, ← pow_add, hsum st])).trans (Nat.le_add_right _ _),
    (hre_N st).trans (Nat.le_add_right _ _),
    ((List.length_filter_le _ _).trans (hre_N st)).trans (Nat.le_add_right _ _),
    by simpa only [badW, List.length_map, W, roundElseWork] using Nat.le_add_left _ _⟩

private theorem co_roundHdr :
    ComputableInOWithOutput roundHdr encRoundState encRoundHdr
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length) :=
  (encRoundHdr_mk_inO encRoundState_env_inO encRoundState_nCur_inO
    encRoundState_lCur_inO).weaken
    ⟨3, fun _ => by dsimp only; omega⟩ ⟨3, fun _ => by dsimp only; omega⟩

private theorem computableInO_roundReassembled (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInOWithOutput (roundReassembled q C_nat) encRoundState (encList encFormulaNode)
      (fun st => linearPolyBox (encRoundState st).length (roundElseWork q C_nat st)
        (roundElseWidth st) D)
      (fun st => linearPolyBox (encRoundState st).length (roundElseWork q C_nat st)
        (roundElseWidth st) D) := by
  obtain ⟨_, pt_hCnt, pt_dMax, pt_fixPar, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dHS, io_HS⟩ := computableInO_heavyStage
  obtain ⟨dFS, io_FS⟩ := computableInO_fixStage
  obtain ⟨Dp, hDp, hbas, _, hfpar_P, ⟨cL, hlight_P⟩, _, _, _, _, _⟩ :=
    shrinkRoundElse_size_invs q C_nat hq
  let E (st : RoundState) := (encRoundState st).length
  let N (st : RoundState) := roundElseWork q C_nat st
  let P (st : RoundState) := (roundElseWidth st + 1) ^ Dp
  have hS_P : roundElseWidth ≼ P :=
    BigOLe.of_le fun st => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have hHdr_P : (fun st => (encRoundHdr (roundHdr st)).length) ≼ P :=
    (BigOLe.of_le fun st => by dsimp only [roundElseWidth]; omega).trans hS_P
  obtain ⟨d1, co_hCnt⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_hCnt hHdr_P
  obtain ⟨d2, co_dMax⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_dMax hHdr_P
  obtain ⟨d3, co_fpar⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_fixPar hHdr_P
  let dHIn := max (max d1 d2) 1
  have co_hsIn : ComputableInOWithOutput
      (fun st : RoundState => (⟨st.nCur / 10, 10 * st.lCur / st.nCur, st.good⟩ : HeavyStageIn))
      encRoundState encHeavyStageIn
      (fun st => linearPolyBox (E st) (N st) (P st) dHIn)
      (fun st => linearPolyBox (E st) (N st) (P st) dHIn) :=
    let hw := (linearPolyBox_exp_le (E := E) (N := N) (W := P) (by omega : d1 ≤ dHIn)).add
      ((linearPolyBox_exp_le (by omega : d2 ≤ dHIn)).add (linearPolyBox_exp_le (Nat.zero_le dHIn)))
    (encHeavyStageIn_mk_inO co_hCnt co_dMax
      (toBox0 (N := N) (W := P) encRoundState_good_inO)).weaken hw hw
  have co_light := computableInO_comp_box co_hsIn io_HS
    ((BigOLe.of_le fun st => by
      have hgl := encRoundState_good_length_le st
      have h1 : st.nCur / 10 ≤ (encRoundHdr (roundHdr st)).length := (hbas st).1
      have h2 : 10 * st.lCur / st.nCur ≤ 10 * (encRoundHdr (roundHdr st)).length := (hbas st).2.1
      enc_len [encHeavyStageIn_apply, encHeavyStageInFields, encUnary_apply] :
        (fun st => (encHeavyStageIn _).length) ≼
          fun st => (encRoundState st).length + 22 * (encRoundHdr (roundHdr st)).length + 2).trans
      (BigOLe.linearPolyBox_base.add
        (((BigOLe.width_linearPolyBox hHdr_P (by omega)).const_mul 22).add (BigOLe.const 2 _))))
    (BigOLe.of_le fun st => (hbas st).2.2.2.2.1)
    ((BigOLe.of_le_linear 12 0 fun st => by
      have h1 : st.nCur / 10 ≤ (encRoundHdr (roundHdr st)).length := (hbas st).1
      have h2 : 10 * st.lCur / st.nCur ≤ 10 * (encRoundHdr (roundHdr st)).length := (hbas st).2.1
      dsimp only [roundElseWidth]; omega :
        (fun st => st.nCur / 10 + 10 * st.lCur / st.nCur +
          listMax (fun r => (encFormulaNode r).length) st.good) ≼ roundElseWidth).trans hS_P)
  let dFIn := max (max d3 (max (max dHIn dHS) 1)) 1
  have co_fsIn : ComputableInOWithOutput (fun st : RoundState =>
      (⟨⟨st.env, roundBX q C_nat (roundHdr st),
          (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n),
          (st.nCur - st.nCur / 10) - (st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n)⟩,
        heavyStage ⟨st.nCur / 10, 10 * st.lCur / st.nCur, st.good⟩⟩ : FixStageIn))
      encRoundState encFixStageIn
      (fun st => linearPolyBox (E st) (N st) (P st) dFIn)
      (fun st => linearPolyBox (E st) (N st) (P st) dFIn) :=
    let hw := (linearPolyBox_exp_le (E := E) (N := N) (W := P) (by omega : d3 ≤ dFIn)).add
      (linearPolyBox_exp_le (by omega : max (max dHIn dHS) 1 ≤ dFIn))
    (encFixStageIn_mk_inO co_fpar co_light).weaken hw hw
  have co_reass := computableInO_comp_box co_fsIn io_FS
    ((BigOLe.of_le fun st => by
      enc_len [encFixStageIn_apply, encFixStageInFields] :
        (fun st => (encFixStageIn _).length) ≼
          fun st => 2 * (encFixParam _).length + (encList encFormulaNode _).length + 1).trans
      (((BigOLe.width_linearPolyBox hfpar_P (by omega)).const_mul 2).add
        ((BigOLe.encList_linearPolyBox encFormulaNode
          (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.1) ⟨cL, hlight_P⟩ (by omega)).add
          (BigOLe.const 1 _))))
    (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.2.1)
    (hfpar_P.add (BigOLe.listMax_of_mem_le hlight_P))
  exact ⟨_, collapse_pow_box (co_reass.of_enc_eq fun _ => rfl)⟩

private theorem computableInO_shrinkRoundElse (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInOWithOutput (shrinkRoundElse q C_nat) encRoundState encRoundState
      (fun st => linearPolyBox (encRoundState st).length (roundElseWork q C_nat st)
        (roundElseWidth st) D)
      (fun st => linearPolyBox (encRoundState st).length (roundElseWork q C_nat st)
        (roundElseWidth st) D) := by
  obtain ⟨_, _, _, _, pt_lNext, pt_mLo_b, pt_mLo_u⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dRe, co_reass_raw⟩ := computableInO_roundReassembled q C_nat hq
  obtain ⟨dBF, io_BF⟩ := computableInO_bruteForceWeighted_box
  obtain ⟨Dp, hDp, hbas, hlNext_P, _, _, ⟨cR, hreass_P⟩, ⟨cB, hbadN_P⟩, ⟨cW, hbadW_P⟩,
    hbadN_sz, hbadSat_sz⟩ := shrinkRoundElse_size_invs q C_nat hq
  let E (st : RoundState) := (encRoundState st).length
  let N (st : RoundState) := roundElseWork q C_nat st
  let P (st : RoundState) := (roundElseWidth st + 1) ^ Dp
  have hS_P : roundElseWidth ≼ P :=
    BigOLe.of_le fun st => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have hHdr_P : (fun st => (encRoundHdr (roundHdr st)).length) ≼ P :=
    (BigOLe.of_le fun st => by dsimp only [roundElseWidth]; omega).trans hS_P
  have co_reass :
    ComputableInOWithOutput (roundReassembled q C_nat) encRoundState (encList encFormulaNode)
      (fun st => linearPolyBox (E st) (N st) (P st) dRe)
      (fun st => linearPolyBox (E st) (N st) (P st) dRe) :=
    let h := BigOLe.of_le fun st =>
      linearPolyBox_mono le_rfl le_rfl ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) le_rfl
    co_reass_raw.weaken h h
  obtain ⟨dL, co_lNext⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_lNext hHdr_P
  obtain ⟨dMb, co_mLo⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_mLo_b hHdr_P
  obtain ⟨dMu, co_mLoU⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) co_roundHdr) pt_mLo_u hHdr_P
  have pt_fg : ComputableInPolyTime
      (fun p : ℕ × FormulaNode => decide (leafCountToks p.2.toks ≤ p.1))
      (encProd encUnary encFormulaNode) encBool := by polytime
  have pt_fb : ComputableInPolyTime
      (fun p : ℕ × FormulaNode => decide (p.1 < leafCountToks p.2.toks))
      (encProd encUnary encFormulaNode) encBool := by polytime
  have pt_att : ComputableInPolyTime
      (fun p : FormulaNode => (⟨p.vars, p.toks, 1⟩ : WeightedNode))
      encFormulaNode encWeightedNode := by polytime
  obtain ⟨dG, co_goodN⟩ := computableInO_streamFilterWith_box co_lNext co_reass pt_fg
    hlNext_P (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.2.2.1) ⟨cR, hreass_P⟩
  obtain ⟨dB, co_badN⟩ := computableInO_streamFilterWith_box co_lNext co_reass pt_fb
    hlNext_P (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.2.2.1) ⟨cR, hreass_P⟩
  obtain ⟨dW, co_badW⟩ := computableInO_streamMap_box co_badN pt_att
    (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.2.2.2.1) ⟨cB, hbadN_P⟩
  have hmLo_P : (fun st => (encNat ((st.nCur - st.nCur / 10) / (2 * 2 ^ talA st.env.n))).length) ≼
      P :=
    ((BigOLe.of_le fun st => (length_encNat_le_self _).trans
      ((hbas st).2.2.1.trans (by dsimp only [roundElseWidth]; omega)))).trans hS_P
  have co_bf := computableInO_comp_box (computableInO_prod_box co_mLo co_badW) io_BF
    (by
      refine BigOLe.trans ?_
        (((BigOLe.width_linearPolyBox hmLo_P (by omega)).const_mul 2).add
          ((BigOLe.encList_linearPolyBox encWeightedNode
            (BigOLe.of_le fun st => by rw [List.length_map]; exact (hbas st).2.2.2.2.2.2.2.2.1)
            ⟨cW, hbadW_P⟩ (by omega)).add (BigOLe.const 1 _)))
      exact BigOLe.of_le fun _ => by dsimp only [roundHdr]; enc_len)
    (BigOLe.of_le fun st => (hbas st).2.2.2.2.2.2.2.2.2)
    ((((BigOLe.of_le fun st =>
        (hbas st).2.2.1.trans (by dsimp only [roundElseWidth]; omega)).trans hS_P).add
      ((by simpa only [List.length_map] using hbadN_sz :
          (fun st => ((_ : List FormulaNode).map _).length.size) ≼ roundElseWidth).trans hS_P)).add
      (BigOLe.listMax_of_mem_le hbadW_P))
  obtain ⟨dAdd, co_badTot⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (toBox0 (N := N) (W := P) encRoundState_bad_inO) co_bf) binary_add
    (by
      refine BigOLe.trans ?_
        (((((BigOLe.of_le fun st => by dsimp only [roundElseWidth]; omega :
            (fun st : RoundState => (encNat st.bad).length) ≼ roundElseWidth)).const_mul 2).add
          (hbadSat_sz.add (BigOLe.const 1 roundElseWidth))).trans hS_P)
      exact BigOLe.of_le fun _ => by dsimp only [roundHdr]; enc_len)
  let Dfin := max (max dMu dL) (max dG dAdd)
  have hw := (linearPolyBox_exp_le (E := E) (N := N) (W := P) (Nat.zero_le Dfin)).add
    ((linearPolyBox_exp_le (by omega : dMu ≤ Dfin)).add
      ((linearPolyBox_exp_le (by omega : dL ≤ Dfin)).add
        ((linearPolyBox_exp_le (by omega : dG ≤ Dfin)).add
          (linearPolyBox_exp_le (by omega : dAdd ≤ Dfin)))))
  have co_else := ((encRoundState_mk_inO (toBox0 (N := N) (W := P) encRoundState_env_inO)
    co_mLoU co_lNext co_goodN co_badTot).of_enc_eq fun _ => rfl).weaken hw hw
  exact ⟨_, collapse_pow_box co_else⟩

theorem computableInO_shrinkRound (q C_nat : ℕ) (hq : 1 ≤ q) :
    ∃ D, ComputableInOWithOutput (shrinkRound q C_nat) encRoundState encRoundState
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D)
      (fun st => (encRoundState st).length +
        (roundWork q C_nat st + 1) *
          ((encRoundHdr (roundHdr st)).length +
            listMax (fun r => (encFormulaNode r).length) st.good +
            st.good.length.size + (encNat st.bad).length + 1) ^ D) := by
  obtain ⟨pt_stop, _, _, _, _, _, _⟩ := pt_roundHdrParams q C_nat hq
  obtain ⟨dStop, io_stop⟩ := pt_stop.exists_computableInO_pow
  obtain ⟨dElse, io_else⟩ := computableInO_shrinkRoundElse q C_nat hq
  have co_ite : ComputableInOWithOutput (shrinkRound q C_nat) encRoundState encRoundState _ _ :=
    ((io_stop.comp co_roundHdr).ite (ComputableInOWithOutput.of_eq fun _ => rfl) io_else).of_enc_eq
      fun _ => rfl
  let D := dStop + dElse
  refine ⟨D, co_ite.weaken ⟨4, fun st => ?_⟩ ⟨4, fun st => ?_⟩⟩
  all_goals
    dsimp only [Function.comp_apply, linearPolyBox, roundElseWidth]
    set S := (encRoundHdr (roundHdr st)).length +
      listMax (fun r => (encFormulaNode r).length) st.good +
      st.good.length.size + (encNat st.bad).length
    have hStop : ((encRoundHdr (roundHdr st)).length + 1) ^ dStop ≤
        (roundWork q C_nat st + 1) * (S + 1) ^ D :=
      ((Nat.pow_le_pow_left (by dsimp [S]; omega) dStop).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [D]; omega))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    by_cases hfl : roundStopFlag q (roundHdr st) = true
    · rw [ite_eq_left hfl]; omega
    · rw [ite_eq_right hfl]
      have hfl_f : roundStopFlag q (roundHdr st) = false := Bool.eq_false_iff.2 hfl
      have hW : roundElseWork q C_nat st = roundWork q C_nat st := by
        unfold roundWork roundElseWork roundBadNext
        rw [hfl_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : (S + 1) ^ dElse ≤ (S + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)
      have hmul := Nat.mul_le_mul_left (roundWork q C_nat st + 1) hpow
      rw [hW]; omega

/-! ### `talFinalStage` streaming bound -/

private theorem talFinalStage_leaves_enc (p : FinalIn) (k : ℕ) (hk : k ≤ p.state.nCur - p.m) :
    let M := listMax (fun r => (encFormulaNode r).length) p.state.good
    (branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩)).length ≤
      p.state.good.length * 2 ^ (p.state.nCur - p.m) ∧
    ∀ q ∈ branchWeightedPass^[k] (p.state.good.map fun q => ⟨q.vars, q.toks, 1⟩),
      (encWeightedNode q).length ≤ 16 * (2 * M + 14) ^ 2 := by
  intro M
  obtain ⟨hl, hm⟩ := branchWeightedPass_enc_bound
    (p.state.good.map fun r => (⟨r.vars, r.toks, 1⟩ : WeightedNode)) (2 * M + 2) k fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have hrm := le_listMax (f := fun x => (encFormulaNode x).length) hr
      exact (encWeightedNode_unit_le r).trans (by dsimp only [M]; omega)
  rw [List.length_map] at hl
  exact ⟨hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), hm⟩

private theorem talFinalStage_size_invs :
    let S (p : FinalIn) := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
      listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
    let leaves (p : FinalIn) := branchWeightedPass^[p.state.nCur - p.m]
      (p.state.good.map fun q => (⟨q.vars, q.toks, 1⟩ : WeightedNode))
    let keyed (p : FinalIn) := (leaves p).map fun q =>
      (toksKey (renameNnfToks q.vars q.toks), renameNnfToks q.vars q.toks)
    let sorted (p : FinalIn) := radixSortLSB p.bKey (keyed p)
    let uniq (p : FinalIn) := talFinalUniq p.m p.bKey p.state
    let wU (p : FinalIn) := (uniq p).map fun q => (⟨List.range p.m, q.1, q.2⟩ : WeightedNode)
    ∃ D : ℕ, 2 ≤ D ∧
      let P (p : FinalIn) := (S p + 1) ^ D
      (∃ c, ∀ p k, k ≤ p.state.nCur - p.m →
        ∀ q ∈ branchWeightedPass^[k]
            (p.state.good.map fun r => (⟨r.vars, r.toks, 1⟩ : WeightedNode)),
          (encWeightedNode q).length ≤ c * (P p + 1)) ∧
      (∃ c, ∀ p, ∀ kt ∈ keyed p, (encProd encBits encNnfToks kt).length ≤ c * (P p + 1)) ∧
      (∀ p, (sorted p).length = (leaves p).length ∧ (uniq p).length ≤ (leaves p).length) ∧
      (∃ c, ∀ p, ∀ kt ∈ sorted p, (encProd encBits encNnfToks kt).length ≤ c * (P p + 1)) ∧
      (fun p => (sorted p).length.size) ≼ S ∧
      (fun p => (uniq p).length.size) ≼ S ∧
      (∃ c, ∀ p, ∀ u ∈ uniq p, (encProd encNnfToks encNat u).length ≤ c * (P p + 1)) ∧
      (∃ c, ∀ p, ∀ q ∈ wU p, (encWeightedNode q).length ≤ c * (P p + 1)) ∧
      (fun p => (encNat (bruteForceWeighted p.m (wU p))).length) ≼ S := by
  intro S leaves keyed sorted uniq wU
  obtain ⟨cKey, dKey, hcKey⟩ := pt_weightedToKeyTok.polyBounded_length.exists_le
  let D := 2 * dKey + 2
  let P (p : FinalIn) := (S p + 1) ^ D
  have hBw (p : FinalIn) :
      16 * (2 * listMax (fun r => (encFormulaNode r).length) p.state.good + 14) ^ 2 ≤
        4100 * ((S p + 1) ^ 2 + 1) := by
    have h2 : (2 * listMax (fun r => (encFormulaNode r).length) p.state.good + 14) ^ 2 ≤
        256 * (S p + 1) ^ 2 :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega : _ ≤ 16 * (S p + 1)) 2).trans_eq (by ring)
    nlinarith
  have hS2_P (p : FinalIn) : (S p + 1) ^ 2 ≤ P p :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)
  have hlv_mem : ∀ p k, k ≤ p.state.nCur - p.m →
      ∀ q ∈ branchWeightedPass^[k] (p.state.good.map fun r => (⟨r.vars, r.toks, 1⟩ : WeightedNode)),
        (encWeightedNode q).length ≤ 4100 * (P p + 1) := fun p k hk q hq =>
    ((talFinalStage_leaves_enc p k hk).2 q hq).trans
      ((hBw p).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hS2_P p) 1)))
  let cK := cKey * (2 * 4100 + 1) ^ dKey
  have hkey_el : ∀ p, ∀ kt ∈ keyed p, (encProd encBits encNnfToks kt).length ≤ cK * (P p + 1) := by
    intro p kt hkt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hkt
    have hq_le := ((talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).2 q hq).trans (hBw p)
    exact (poly_bound_of_pow (hcKey q) hq_le).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [D]; omega)) 1))
  have hsort_len (p : FinalIn) : (sorted p).length = (leaves p).length :=
    ((perm_radixSortLSB p.bKey (keyed p)).length_eq).trans (List.length_map ..)
  have hsort_el : ∀ p, ∀ kt ∈ sorted p, (encProd encBits encNnfToks kt).length ≤ cK * (P p + 1) :=
    fun p kt hkt => hkey_el p kt ((perm_radixSortLSB p.bKey (keyed p)).mem_iff.1 hkt)
  have hsort_sz : (fun p => (sorted p).length.size) ≼ S :=
    BigOLe.size_of_le_mul_two_pow (B := fun p => p.state.good.length) (k := fun p => p.state.nCur)
      (fun p => by
        rw [hsort_len p]
        exact (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
      (BigOLe.of_le fun p => by dsimp only [S]; omega)
      (BigOLe.of_le fun p => by dsimp only [S]; omega)
  have huniq_sz : (fun p => (uniq p).length.size) ≼ S :=
    (BigOLe.of_le fun p => Nat.size_le_size (length_dedupSorted_le (sorted p))).trans hsort_sz
  have ⟨cs, hcs⟩ := hsort_sz
  have huniq_el : ∀ p, ∀ u ∈ uniq p,
      (encProd encNnfToks encNat u).length ≤ (2 * cK + cs + 1) * (P p + 1) := fun p u hu => by
    obtain ⟨hmem, hcnt⟩ := dedupSorted_mem_and_cnt (sorted p) u hu
    obtain ⟨kt, hkt, hu1⟩ := List.mem_map.1 hmem
    have hktm := hsort_el p kt hkt
    have htok_le : (encNnfToks u.1).length ≤ (encProd encBits encNnfToks kt).length := by
      rw [← hu1]; enc_len
    have hcnt_le : (encNat u.2).length ≤ cs * (S p + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hcnt).trans (hcs p)
    have hS_P : S p + 1 ≤ P p + 1 :=
      (Nat.le_self_pow (by dsimp only [D]; omega) _).trans (Nat.le_succ _)
    have hp := @length_encProd _ _ encNnfToks encNat u
    nlinarith
  have hwU_el : ∀ p, ∀ q ∈ wU p,
      (encWeightedNode q).length ≤ (2 * cK + cs + 8) * (P p + 1) := fun p q hq => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have hum := huniq_el p u hu
    have hrange : (encList encNat (List.range p.m)).length ≤ 3 * (S p + 1) ^ 2 := by
      have h1 : (encList encNat (List.range p.m)).length ≤ p.m * (2 * p.m + 1) :=
        length_encList_le_mul encNat (by rw [List.length_range]) fun v hv => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le_self _).trans (List.mem_range.1 hv).le
      exact h1.trans ((Nat.mul_le_mul (by dsimp only [S]; omega : p.m ≤ S p + 1)
        (by dsimp only [S]; omega : 2 * p.m + 1 ≤ 3 * (S p + 1))).trans_eq (by ring))
    have h1 : (encWeightedNode ⟨List.range p.m, u.1, u.2⟩).length =
        2 * (encList encNat (List.range p.m)).length + 1 +
          (encProd encNnfToks encNat u).length := by
      simp only [encWeightedNode_apply, encWeightedNodeFields, length_encProd]
    have := hS2_P p; nlinarith
  have hfSat_sz : (fun p => (encNat (bruteForceWeighted p.m (wU p))).length) ≼ S := by
    have hsum_wU (p : FinalIn) : ((wU p).map (·.weight)).sum = (sorted p).length := by
      have hmap : (wU p).map (·.weight) = (uniq p).map fun u => u.2 * 1 := by
        dsimp only [wU]; rw [List.map_map]; congr 1; funext u; simp
      rw [hmap]
      have hkey_inj : ∀ a ∈ sorted p, ∀ b ∈ sorted p, a.1 = b.1 → a.2 = b.2 := by
        intro a ha b hb heq
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB p.bKey (keyed p)).mem_iff.1 ha)
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ((perm_radixSortLSB p.bKey (keyed p)).mem_iff.1 hb)
        exact encNnfToks.injective (List.append_cancel_right heq)
      simpa [uniq, talFinalUniq] using dedupSorted_weighted_sum (fun _ => 1) (sorted p) hkey_inj
    refine (BigOLe.of_le fun p => by rw [encNat_apply, Nat.size_eq_bits_len]).trans <|
      BigOLe.size_of_le_mul_two_pow (B := fun p => (sorted p).length) (k := fun p => p.m)
        (fun p => by simpa only [hsum_wU p] using bruteForceWeighted_le_sum p.m (wU p))
        hsort_sz (BigOLe.of_le fun p => by dsimp only [S]; omega)
  exact ⟨D, by omega, ⟨4100, hlv_mem⟩, ⟨cK, hkey_el⟩,
    fun p => ⟨hsort_len p, (length_dedupSorted_le (sorted p)).trans_eq (hsort_len p)⟩,
    ⟨cK, hsort_el⟩, hsort_sz, huniq_sz, ⟨_, huniq_el⟩, ⟨_, hwU_el⟩, hfSat_sz⟩

private theorem liftFinalState {α : Type} {enc : α ↪ List Bool} {f : RoundState → α}
    (hf : ComputableInOWithOutput f encRoundState enc
      (fun st => (encRoundState st).length) (fun st => (encRoundState st).length)) :
    ComputableInOWithOutput (fun p : FinalIn => f p.state) encFinalIn enc
      (fun p => (encFinalIn p).length) (fun p => (encFinalIn p).length) :=
  (hf.comp encFinalIn_state_inO).weaken
    ⟨2, fun p => by dsimp only; have := encFinalIn_state_length_le p; omega⟩
    ⟨2, fun p => by dsimp only; have := encFinalIn_state_length_le p; omega⟩

private theorem computableInO_talFinalUniq :
    ∃ D, ComputableInOWithOutput (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat))
      (fun p => linearPolyBox (encFinalIn p).length (p.state.good.length * 2 ^ (p.state.nCur - p.m))
        (p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length)
        D)
      (fun p => linearPolyBox (encFinalIn p).length (p.state.good.length * 2 ^ (p.state.nCur - p.m))
        (p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length)
        D) := by
  obtain ⟨Dk, hDk, ⟨cLv, hlv_mem⟩, ⟨cK, hkey_el⟩, hlens, ⟨cS, hsort_el⟩, hsort_sz, _, _, _, _⟩ :=
    talFinalStage_size_invs
  obtain ⟨dDed, io_ded⟩ := computableInO_dedupSorted
  let E (p : FinalIn) := (encFinalIn p).length
  let N (p : FinalIn) := p.state.good.length * 2 ^ (p.state.nCur - p.m)
  let S (p : FinalIn) := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
    listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
  let P (p : FinalIn) := (S p + 1) ^ Dk
  have hS_P : S ≼ P := BigOLe.of_le fun p => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨dSub, co_sub⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (toBox0 (N := N) (W := P) (liftFinalState encRoundState_nCur_inO))
      (toBox0 (N := N) (W := P) encFinalIn_m_inO))
    (unary_to_binary.comp unary_sub)
    ((BigOLe.of_le_linear 4 2 fun p => by dsimp only [S]; enc_len [encUnary_apply] :
      (fun p : FinalIn => (encProd encUnary encUnary (p.state.nCur, p.m)).length) ≼ S).trans hS_P)
  have pt_att1 : ComputableInPolyTime
      (fun q : FormulaNode => (⟨q.vars, q.toks, 1⟩ : WeightedNode))
      encFormulaNode encWeightedNode := by polytime
  obtain ⟨dAtt, co_att1⟩ := computableInO_streamMap_box
    (toBox0 (N := N) (W := P) (liftFinalState encRoundState_good_inO)) pt_att1
    (BigOLe.of_le fun p => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    ⟨1, fun p r hr => by
      have h1 := le_listMax (f := fun x => (encFormulaNode x).length) hr
      have h2 : S p + 1 ≤ P p := Nat.le_self_pow (by omega) _
      dsimp only [S] at h2; omega⟩
  obtain ⟨dLv, co_leaves⟩ := computableInO_iterFlatMap_box co_sub co_att1 pt_branchWeightedStep
    ((BigOLe.of_le fun p => by dsimp only [Function.comp_apply, S]; omega).trans hS_P)
    ⟨cLv + 1, fun p k hk =>
      ⟨(talFinalStage_leaves_enc p k hk).1.trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos cLv))),
       fun q hq => (hlv_mem p k hk q hq).trans (Nat.mul_le_mul_right _ (Nat.le_succ cLv))⟩⟩
  obtain ⟨dKey, co_keyed⟩ := computableInO_streamMap_box co_leaves pt_weightedToKeyTok
    (BigOLe.of_le fun p => (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1)
    ⟨cLv, fun p q hq => hlv_mem p (p.state.nCur - p.m) le_rfl q hq⟩
  obtain ⟨dBin, co_bKey⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) encFinalIn_bKey_inO) unary_to_binary
    ((BigOLe.of_le fun p => by dsimp only [S]; enc_len [encUnary_apply]).trans hS_P)
  obtain ⟨dRS, _, co_sorted⟩ := computableInO_radixSortLSB_box co_bKey
    (co_keyed.of_enc_eq fun _ => rfl) (BigOLe.refl E)
    ((BigOLe.of_le fun p => by dsimp only [S]; omega).trans hS_P)
    (BigOLe.of_le fun p => by
      rw [List.length_map]; exact (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1)
    ⟨cK, hkey_el⟩
  have hsort_N : (fun p : FinalIn => (radixSortLSB p.bKey _).length) ≼ N :=
    BigOLe.of_le fun p => by
      have hl : (radixSortLSB p.bKey _).length = _ := (hlens p).1
      rw [hl]; exact (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1
  have co_uniq := computableInO_comp_box co_sorted io_ded
    (BigOLe.encList_linearPolyBox (encProd encBits encNnfToks) hsort_N ⟨cS, hsort_el⟩ (by omega))
    hsort_N ((hsort_sz.trans hS_P).add (BigOLe.listMax_of_mem_le hsort_el))
  have co_uniq' : ComputableInOWithOutput (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat))
      (fun p => linearPolyBox (E p) (N p) (P p) (max (max dRS dDed) 1))
      (fun p => linearPolyBox (E p) (N p) (P p) (max (max dRS dDed) 1)) :=
    co_uniq.of_enc_eq fun _ => rfl
  exact ⟨_, collapse_pow_box co_uniq'⟩

theorem computableInO_talFinalStage :
    ∃ D,
      ComputableInOWithOutput
      (fun p : FinalIn => talFinalStage p.m p.bKey p.state) encFinalIn encNat
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D)
      (fun p =>
        let L_len := p.state.good.length * 2 ^ (p.state.nCur - p.m)
        let U_len := (talFinalUniq p.m p.bKey p.state).length
        let S := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
          listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
        (encFinalIn p).length + (L_len + U_len * 2 ^ p.m + 1) * (S + 1) ^ D) := by
  obtain ⟨Dk, hDk, _, _, hlens, _, _, huniq_sz, ⟨cU, huniq_el⟩, ⟨cW, hwU_el⟩, hfSat_sz⟩ :=
    talFinalStage_size_invs
  obtain ⟨dU, co_uniq_raw⟩ := computableInO_talFinalUniq
  obtain ⟨dBF, io_bf⟩ := computableInO_bruteForceWeighted_box
  let E (p : FinalIn) := (encFinalIn p).length
  let N (p : FinalIn) :=
    p.state.good.length * 2 ^ (p.state.nCur - p.m) +
      (talFinalUniq p.m p.bKey p.state).length * 2 ^ p.m
  let S (p : FinalIn) := p.m + p.bKey + p.state.nCur + p.state.good.length.size +
    listMax (fun r => (encFormulaNode r).length) p.state.good + (encNat p.state.bad).length
  let P (p : FinalIn) := (S p + 1) ^ Dk
  have hS_P : S ≼ P := BigOLe.of_le fun p => (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have co_uniq : ComputableInOWithOutput (fun p : FinalIn => talFinalUniq p.m p.bKey p.state)
      encFinalIn (encList (encProd encNnfToks encNat))
      (fun p => linearPolyBox (E p) (N p) (P p) dU)
      (fun p => linearPolyBox (E p) (N p) (P p) dU) :=
    let h := BigOLe.of_le fun p => linearPolyBox_mono le_rfl (Nat.le_add_right _ _)
      ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) le_rfl
    co_uniq_raw.weaken h h
  have pt_attM : ComputableInPolyTime
      (fun q : ℕ × (List NnfTok × ℕ) => (⟨List.range q.1, q.2.1, q.2.2⟩ : WeightedNode))
      (encProd encUnary (encProd encNnfToks encNat)) encWeightedNode := by
    have _ : ComputableInPolyTime (fun q : ℕ × (List NnfTok × ℕ) => List.range q.1)
        (encProd encUnary (encProd encNnfToks encNat)) (encList encNat) :=
      (reencodeList range unary_to_binary).comp (fst _ _)
    polytime
  have huniq_N : (fun p => (talFinalUniq p.m p.bKey p.state).length) ≼ N :=
    BigOLe.of_le fun p => ((hlens p).2.trans
      (talFinalStage_leaves_enc p (p.state.nCur - p.m) le_rfl).1).trans (Nat.le_add_right _ _)
  obtain ⟨dW, co_wU⟩ := computableInO_streamMapWith_box
    (toBox0 (N := N) (W := P) encFinalIn_m_inO)
    co_uniq pt_attM ((BigOLe.of_le fun p => by dsimp only [S]; enc_len [encUnary_apply]).trans hS_P)
    huniq_N ⟨cU, huniq_el⟩
  obtain ⟨dBin, co_mBin⟩ := computableInO_comp_polyTime_box
    (toBox0 (N := N) (W := P) encFinalIn_m_inO) unary_to_binary
    ((BigOLe.of_le fun p => by dsimp only [S]; enc_len [encUnary_apply]).trans hS_P)
  have hmBin_P : (fun p : FinalIn => (encNat p.m).length) ≼ P :=
    ((BigOLe.of_le fun p =>
      (length_encNat_le_self p.m).trans (by dsimp only [S]; omega))).trans hS_P
  have co_bf := computableInO_comp_box (computableInO_prod_box co_mBin co_wU) io_bf
    (by
      refine BigOLe.trans ?_
        (((BigOLe.width_linearPolyBox hmBin_P (by omega)).const_mul 2).add
          ((BigOLe.encList_linearPolyBox encWeightedNode
            (by simpa only [List.length_map] using huniq_N) ⟨cW, hwU_el⟩ (by omega)).add
            (BigOLe.const 1 _)))
      exact BigOLe.of_le fun _ => by dsimp only; enc_len)
    (BigOLe.of_le fun p => by rw [List.length_map]; exact Nat.le_add_left _ _)
    ((((BigOLe.of_le fun p => by dsimp only [S]; omega).trans hS_P).add
      ((by simpa only [List.length_map] using huniq_sz :
          (fun p => ((talFinalUniq p.m p.bKey p.state).map _).length.size) ≼ S).trans hS_P)).add
      (BigOLe.listMax_of_mem_le hwU_el))
  obtain ⟨dAdd, co_tot⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (toBox0 (N := N) (W := P) (liftFinalState encRoundState_bad_inO)) co_bf)
    binary_add
    (by
      refine BigOLe.trans ?_
        (((((BigOLe.of_le fun p => by dsimp only [S]; omega :
            (fun p : FinalIn => (encNat p.state.bad).length) ≼ S)).const_mul 2).add
          (hfSat_sz.add (BigOLe.const 1 S))).trans hS_P)
      exact BigOLe.of_le fun _ => by dsimp only; enc_len)
  have co_tot' : ComputableInOWithOutput (fun p : FinalIn => talFinalStage p.m p.bKey p.state)
      encFinalIn encNat
      (fun p => linearPolyBox (E p) (N p) (P p) dAdd)
      (fun p => linearPolyBox (E p) (N p) (P p) dAdd) :=
    co_tot.of_enc_eq fun _ => rfl
  exact ⟨_, collapse_pow_box co_tot'⟩

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT

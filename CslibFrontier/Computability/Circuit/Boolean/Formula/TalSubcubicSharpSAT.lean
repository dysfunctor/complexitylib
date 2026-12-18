/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Nat.NthRoot.Defs

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.PolyCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Subexponential `#FormulaSAT` and `Formula-CAPP` up to `L ≤ n ^ (3 - 16 / q)`

This module proves deterministic subexponential-savings exact `#FormulaSAT`, `FormulaSAT`, and
`Formula-CAPP` algorithms for subcubic-size De Morgan formulas on native multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInOWithOutput`) up to leaf size `L ≤ n ^ (3 - 16 / q)` (`q ≥ 17`).
This is a
clean-room formalization inspired by A. Tal, *#SAT Algorithms from Shrinkage* (ECCC Report
TR15-114, 2015; primary PDF not consulted), proved directly via black-box Håstad shrinkage
(`Cslib.Circuits.Formula.Hastad.expected_formulaSize_restrict_le`) and McDiarmid's inequality
(`BitString.card_filter_expect_add_le_le`):

1. **Canonical prefix-token encoding (`Cslib.Circuits.Boolean.encDeMorganFormula`)**: operates
   directly on the canonical arity-prefixed Polish-prefix encoding from
   `CslibFrontier/Computability/Complexity/Problems/FormulaValue.lean`, translating `FormulaToken`
   to `NnfTok` in polynomial time without introducing a parallel formula encoding.
2. **Exact small-subformula canonicalizer (`buildMinNnfTable`)**: dynamic programming by leaf size
   `ℓ = 0, …, 2 k` for `k = Θ(log n / log log n)` precomputes a leaf-minimal equivalent NNF formula
   for every achievable truth table on `2 k` local variables in deterministic `poly(n)` time.
3. **Computable macro-tree decomposition (`macroTreeDecomp`)**: splits any constant-free NNF
   formula into `K ≤ 3 L / k + 1` components of leaf size `≤ 2 k`, with every variable occurring at
   most `2 * deg(v)` times across components.
4. **Heavy-variable conditioning, integer conditional expectations, and McDiarmid tail**: in each
   shrinkage round, conditioning on the `≤ n_cur / 10` heavy variables bounds light-variable
   multiplicity by `10 L_cur / n_cur`; greedy conditional expectations on an exact integer
   martingale selects `J'` of exact size `n_next = n' / (2 * 2 ^ a)` matching Håstad's
   `Γ = 2 - 1 / (2 q)` expectation; McDiarmid's inequality bounds the bad-assignment fraction by
   `2 ^ (-2 m)`.
5. **Streaming `MultiTapeTM` execution & radix-sort deduplication**: iterating
   `Nat.log 2 (n + 4)` rounds via `ComputableInOWithOutput.iterate` reduces every surviving good
   branch to
   leaf size `≤ M = ⌊n ^ (1 - 10 / q)⌋` on `m = (Nat.nthRoot q n) ^ 2` renamed variables; LSB radix
   sort and run-length deduplication collapse the `≤ 2 ^ (n - m)` leaves to at most
   `(2 m + 5) ^ (2 M + 1)` distinct formulas, each counted once on `{0, 1} ^ m` in total time and
   space `O(2 ^ (n - Nat.nthRoot q n) * (|enc| + 1) ^ e)`.

## Main definitions

* `Cslib.Circuits.Boolean.subcubicFormulaGuard`, `Cslib.Circuits.Boolean.SubcubicFormulaSAT`:
  subcubic leaf-size promise `17 ≤ q ∧ F.leafSize ^ q ≤ n ^ (3 * q - 16)` and guarded `FormulaSAT`
  language over canonical `Cslib.Circuits.Boolean.encDeMorganFormula`.

## Main results

* `Cslib.Circuits.Boolean.exists_subcubic_formulaSharpSAT_native`: native `MultiTapeTM`
  subexponential-savings exact `#FormulaSAT` for `q ≥ 17` and `F.leafSize ^ q ≤ n ^ (3 * q - 16)`.
* `Cslib.Circuits.Boolean.decidableInTimeO_subcubicFormulaSAT`: `DecidableInTimeO` corollary for
  `SubcubicFormulaSAT q`.
* `Cslib.Circuits.Boolean.exists_subcubic_formulaCAPP_native`: exact deterministic rational
  `Formula-CAPP` corollary on `encRat`.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Cslib.Complexity Turing.MultiTapeTM Finset Function
open scoped BigOperators

open Cslib.Circuits.Boolean.TalSubcubicSharpSAT

/-! ### Subcubic Leaf-Size Guard and Satisfiability Language -/

/-- Subcubic leaf-size promise `17 ≤ q ∧ F.leafSize ^ q ≤ n ^ (3 * q - 16)`
(`L ≤ n ^ (3 - 16 / q)`). The `17 ≤ q` guard ensures `3 * q - 16` never underflows in `ℕ` at small
`q`. -/
@[expose] def subcubicFormulaGuard (q : ℕ) (x : Σ n, Formula signature n) : Prop :=
  17 ≤ q ∧ x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)

/-- Guarded satisfiability language for subcubic De Morgan formulas
(`17 ≤ q ∧ L ^ q ≤ n ^ (3 * q - 16)`). -/
@[expose] def SubcubicFormulaSAT (q : ℕ) : Set (Σ n, Formula signature n) :=
  {x | subcubicFormulaGuard q x ∧ ∃ a : BitString x.1, x.2.eval interpretation a = true}

/-! #### Boundary and non-vacuity checks -/

private example : ¬ subcubicFormulaGuard 0 ⟨1, .input 0⟩ := by
  simp [subcubicFormulaGuard]

private example : ¬ subcubicFormulaGuard 16 ⟨1, .input 0⟩ := by
  simp [subcubicFormulaGuard]

private example : subcubicFormulaGuard 17 ⟨1, .input 0⟩ := by
  simp [subcubicFormulaGuard, Formula.leafSize]

private example : ⟨1, .input 0⟩ ∈ SubcubicFormulaSAT 17 := by
  refine ⟨by simp [subcubicFormulaGuard, Formula.leafSize], fun _ => true, rfl⟩

private theorem talGuardBool_eq (q : ℕ) (x : Σ n, Formula signature n) :
    talGuardBool q x = true ↔ subcubicFormulaGuard q x :=
  talGuardBool_eq_leafSize q x

/-! ### Native `MultiTapeTM` Runtime Composition -/

section FacadeRuntime

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private local instance : Inhabited RoundState := ⟨⟨⟨0, []⟩, 0, 0, [], 0⟩⟩

/-- Front-end `ComputableInPolyTime` certificates for the preprocessing pieces of `talSharpSAT`
directly on canonical `encDeMorganFormula`. -/
private theorem pt_talSharpSAT_frontEnd (q N₀ : ℕ) (hq : 17 ≤ q) :
    let encX := encDeMorganFormula
    let initToks := fun x : Σ n, Formula signature n =>
      simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    ComputableInPolyTime (fun x => !(talGuardBool q x)) encX encBool ∧
    ComputableInPolyTime (fun x : Σ n, Formula signature n => decide (x.1 < N₀)) encX encBool ∧
    ComputableInPolyTime
      (fun x : Σ n, Formula signature n => (x.1, [⟨List.range x.1, initToks x, 1⟩]))
      encX (encProd encNat (encList encWeightedNode)) ∧
    ComputableInPolyTime talInitState encX encRoundState ∧
    ComputableInPolyTime (fun x : Σ n, Formula signature n => Nat.log 2 (x.1 + 4)) encX encNat ∧
    ComputableInPolyTime (fun x : Σ n, Formula signature n => talM q x.1) encX encUnary ∧
    ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        (2 * (leafCountToks (initToks x) + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2)
      encX encUnary := by
  intro encX initToks
  have pt_n : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1) encX encUnary :=
    sigmaFst encUnary fun n => encFormula (n := n)
  have pt_initToks : ComputableInPolyTime initToks encX encNnfToks := by polytime [initToks]
  have pt_range : ComputableInPolyTime (fun x : Σ n, Formula signature n => List.range x.1)
      encX (encList encNat) :=
    (reencodeList range unary_to_binary).comp pt_n
  have pt_table : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => buildMinNnfTable (2 * talK x.1) (x.1 + 64))
      encX (encList encMinNnfEntry) :=
    (pt_buildMinNnfTable_talK.comp pt_n).of_enc_eq fun _ => rfl
  have pt_l0 : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => leafCountToks (initToks x)) encX encUnary := by polytime
  have pt_m : ComputableInPolyTime (fun x : Σ n, Formula signature n => talM q x.1)
      encX encUnary :=
    ((pt_talM q (by omega)).comp pt_n).of_enc_eq fun _ => rfl
  have pt_sz : ComputableInPolyTime (fun x : Σ n, Formula signature n => x.1.size) encX encUnary :=
    binary_size.comp (unary_to_binary.comp pt_n)
  have pt_smallIn : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => (x.1, [⟨List.range x.1, initToks x, 1⟩]))
      encX (encProd encNat (encList encWeightedNode)) := by polytime
  have pt_st0 : ComputableInPolyTime talInitState encX encRoundState :=
    encRoundState_mk_polyTime (encRoundEnv_mk_polyTime pt_n pt_table)
      pt_n pt_l0
      ((encFormulaNode_mk_polyTime pt_range pt_initToks).cons' (const [])) (const 0)
  have pt_Tmax : ComputableInPolyTime
      (fun x : Σ n, Formula signature n => Nat.log 2 (x.1 + 4)) encX encNat :=
    unary_to_binary.comp (unary_log_two.comp (unary_add.comp (pt_n.prod (const 4))))
  have pt_bKey : ComputableInPolyTime
      (fun x : Σ n, Formula signature n =>
        (2 * (leafCountToks (initToks x) + 64) + 1) * (2 * (x.1.size + 11) + 1) + 2)
      encX encUnary := by
    polytime
  exact ⟨bool_not.comp (pt_talGuardBool q), by polytime, pt_smallIn, pt_st0, pt_Tmax, pt_m, pt_bKey⟩

/-- Native `MultiTapeTM` subexponential-savings time & space certificate for `talSharpSAT` directly
on canonical `encDeMorganFormula`. -/
private theorem computableInO_talSharpSAT {q C_nat N₀ : ℕ} (hq : 17 ≤ q)
    (hC : ∀ {n : ℕ} (G : DMFormula n),
      ∑ ρ : PartialAssignment (Fin n),
          rpWeight (1 / (2 ^ talA n : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA n : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : ∀ n ≥ N₀, TalParamsOK q C_nat n) :
    ∃ e : ℕ, ComputableInOWithOutput (talSharpSAT q C_nat N₀) encDeMorganFormula encNat
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  let encX := encDeMorganFormula
  obtain ⟨pt_notGuard, pt_isSmall, pt_smallIn, pt_st0, pt_Tmax, pt_m, pt_bKey⟩ :=
    pt_talSharpSAT_frontEnd q N₀ hq
  obtain ⟨dG, io_notGuard⟩ := pt_notGuard.exists_computableInO_pow
  obtain ⟨dSm, io_isSmall⟩ := pt_isSmall.exists_computableInO_pow
  obtain ⟨dSmIn, io_smallIn⟩ := pt_smallIn.exists_computableInO_pow
  obtain ⟨dBF, io_bf⟩ := computableInO_bruteForceWeighted
  have co_small := io_bf.comp io_smallIn
  obtain ⟨dTmax, io_Tmax⟩ := pt_Tmax.exists_computableInO_pow
  obtain ⟨dSt0, io_st0⟩ := pt_st0.exists_computableInO_pow
  obtain ⟨dSR, io_sr⟩ := computableInO_shrinkRound q C_nat (by omega)
  let Riter : (Σ n, Formula signature n) → ℕ := fun x =>
    listMax (fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
      (List.range (Nat.log 2 (x.1 + 4) + 1))
  let Biter : (Σ n, Formula signature n) → ℕ := fun x =>
    listMax (fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
      (List.range (Nat.log 2 (x.1 + 4) + 1))
  have co_stT : ComputableInOWithOutput
      (fun x => (shrinkRound q C_nat)^[Nat.log 2 (x.1 + 4)] (talInitState x))
      encX encRoundState _ _ :=
    (ComputableInOWithOutput.iterate io_Tmax io_st0 io_sr (R := Riter) (Q := Riter) (B := Biter)
      (fun x _ hk => le_listMax
        (f := fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
        (List.mem_range.2 (Nat.lt_succ_of_le hk)))
      (fun x _ hk => le_listMax
        (f := fun k => talSrCost q C_nat dSR ((shrinkRound q C_nat)^[k] (talInitState x)))
        (List.mem_range.2 (Nat.lt_succ_of_le hk)))
      (fun x _ hk => le_listMax
        (f := fun k => (encRoundState ((shrinkRound q C_nat)^[k] (talInitState x))).length)
        (List.mem_range.2 (Nat.lt_succ_of_le hk))))
      |>.of_enc_eq fun _ => rfl
  obtain ⟨dM, io_m_raw⟩ := pt_m.exists_computableInO_pow
  obtain ⟨dBK, io_bKey_raw⟩ := pt_bKey.exists_computableInO_pow
  let dFP := max dM dBK
  have liftFP {f : (Σ n, Formula signature n) → ℕ} {d : ℕ} (hd : d ≤ dFP)
      (hf : ComputableInOWithOutput f encX encUnary (fun x => ((encX x).length + 1) ^ d)
        (fun x => ((encX x).length + 1) ^ d)) :
      ComputableInOWithOutput f encX encUnary (fun x => ((encX x).length + 1) ^ dFP)
        (fun x => ((encX x).length + 1) ^ dFP) :=
    have hle : ∀ x, ((encX x).length + 1) ^ d ≤ 1 * (((encX x).length + 1) ^ dFP + 1) := fun x =>
      (Nat.pow_le_pow_right (show 0 < (encX x).length + 1 by omega) hd).trans (by omega)
    hf.weaken ⟨1, hle⟩ ⟨1, hle⟩
  have io_m := liftFP (le_max_left dM dBK) io_m_raw
  have io_bKey := liftFP (le_max_right dM dBK) io_bKey_raw
  obtain ⟨dFin, io_fin⟩ := computableInO_talFinalStage
  have co_main := io_fin.comp (encFinalIn_mk_inO io_m io_bKey co_stT)
  have co_all : ComputableInOWithOutput (talSharpSAT q C_nat N₀) encX encNat _ _ :=
    (io_notGuard.ite (ComputableInOWithOutput.constZero 0)
      (io_isSmall.ite co_small co_main)).of_enc_eq fun x => congrArg encNat (by
        unfold talSharpSAT talInitState; dsimp only [Function.comp_apply]
        simp only [decide_eq_true_eq])
  let E := dG + dSm + dSmIn + dBF + dTmax + dSt0 + dSR + dFP + dFin + 4
  let e := 3 * E + 3
  let K := 30000000 ^ E * 2 ^ N₀ + 100
  refine ⟨e, co_all.weaken ⟨200 * K, fun x => ?_⟩ ⟨200 * K, fun x => ?_⟩⟩
  all_goals
    rw [Nat.mul_add (200 * K), Nat.mul_one, Nat.mul_assoc]
    dsimp only [Function.comp_apply, encX, K, E, e]
    obtain ⟨hG, hL, hSm, hsmall, hbig⟩ :=
      talSharpSAT_branch_bounds hq x (fun G => hC G) (fun h => hN₀ x.1 h)
        (dG := dG) (dSm := dSm) (dSmIn := dSmIn) (dBF := dBF) (dTmax := dTmax)
        (dSt0 := dSt0) (dSR := dSR) (dFP := dFP) (dFin := dFin)
    by_cases hng : (!(talGuardBool q x)) = true
    · rw [ite_eq_left hng]; omega
    · rw [ite_eq_right hng]
      have hgb : talGuardBool q x = true := Bool.eq_true_of_not_eq_false fun hf =>
        hng (by simp [hf])
      have hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16) := ((talGuardBool_eq q x).1 hgb).2
      by_cases hlt : decide (x.1 < N₀) = true
      · rw [ite_eq_left hlt]
        obtain ⟨s1, s2, s3⟩ := hsmall (of_decide_eq_true hlt)
        have s3' := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos x.1))).trans s3
        simp only [List.length_singleton]; omega
      · rw [ite_eq_right hlt]
        obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbig hguard (by
          have : ¬(x.1 < N₀) := fun h => hlt (decide_eq_true h); omega)
        have b4' : Riter x + Biter x + (encNat (Nat.log 2 (x.1 + 4))).length ≤
            60 * (K * (2 ^ (x.1 - Nat.nthRoot q x.1) *
              ((encDeMorganFormula x).length + 1) ^ e)) := by
          have h1 := Nat.le_mul_of_pos_left
            (Riter x + Biter x + ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2)
            (show 0 < Nat.log 2 (x.1 + 4) + 1 by omega)
          have h2 : (encNat (Nat.log 2 (x.1 + 4))).length ≤
              ((encNat (Nat.log 2 (x.1 + 4))).length + 1) ^ 2 :=
            (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
          dsimp only [Riter, Biter, K, E, e] at b4 h1 ⊢; omega
        dsimp only [Riter, Biter, K, E, e] at b4 b4' ⊢; omega

end FacadeRuntime

private theorem length_encNat_le_encDeMorgan_succ {x : Σ n, Formula signature n} {v : ℕ}
    (hv : v ≤ 2 ^ x.1) : (encNat v).length ≤ (encDeMorganFormula x).length + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  have hsz : v.size ≤ x.1 + 1 :=
    Nat.size_le.2 (hv.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have := (le_length_encDeMorganFormula x).1; omega

private theorem scaled_pow_le_exp_poly {a c d E q n L : ℕ} (hd : d ≤ E)
    (ha : a ≤ c * (L + 1)) :
    a ^ d ≤ c ^ d * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ E) := by
  calc a ^ d ≤ (c * (L + 1)) ^ d := Nat.pow_le_pow_left ha d
    _ = c ^ d * (L + 1) ^ d := Nat.mul_pow _ _ _
    _ ≤ c ^ d * (2 ^ (n - Nat.nthRoot q n) * (L + 1) ^ E) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))

/-- Shared Håstad-shrinkage, asymptotic-threshold, and native-runtime setup for
`talSharpSAT q C_nat N₀` on `Boolean.encDeMorganFormula`. -/
private theorem exists_talSharpSAT_instance {q : ℕ} (hq : 17 ≤ q) :
    ∃ C_nat N₀ e : ℕ,
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        talSharpSAT q C_nat N₀ x =
          #{a : BitString x.1 | x.2.eval interpretation a = true}) ∧
      (∀ x : Σ n, Formula signature n, talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1) ∧
      ComputableInOWithOutput (talSharpSAT q C_nat N₀) encDeMorganFormula encNat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, _, hC⟩ := exists_tal_hastad_shrinkage_const (q := q) (by omega)
  obtain ⟨N₀, hN₀⟩ := exists_talParamsOK (C_nat := C_nat) hq
  obtain ⟨e, hio⟩ := computableInO_talSharpSAT hq hC hN₀
  exact ⟨C_nat, N₀, e,
    fun x hg => talSharpSAT_eq_satCount hq x (fun G => hC G) (fun h => hN₀ x.1 h) hg.2,
    fun x => talSharpSAT_le_two_pow x (fun G => hC G) (fun h => hN₀ x.1 h), hio⟩

/-! ### Main Subexponential `#FormulaSAT`, `FormulaSAT`, and `Formula-CAPP` Theorems -/

/-- **Deterministic subexponential-savings exact `#FormulaSAT` for subcubic De Morgan formulas on
native multi-tape Turing machines**: for every integer `q ≥ 17`, there exist an algorithm
`f : (Σ n, Formula signature n) → ℕ` and a polynomial degree `e : ℕ` such that:

1. on every De Morgan formula `x = ⟨n, F⟩` satisfying `subcubicFormulaGuard q x`
   (`17 ≤ q ∧ F.leafSize ^ q ≤ n ^ (3 * q - 16)`), `f x` equals the exact number of satisfying
   assignments `#{a : BitString x.1 | x.2.eval interpretation a = true}`;
2. `f` is computable in native `Turing.MultiTapeTM.ComputableInOWithOutput` time and space
   `O(2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)`. -/
theorem exists_subcubic_formulaSharpSAT_native {q : ℕ} (hq : 17 ≤ q) :
    ∃ (f : (Σ n, Formula signature n) → ℕ) (e : ℕ),
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        f x = #{a : BitString x.1 | x.2.eval interpretation a = true}) ∧
      ComputableInOWithOutput f encDeMorganFormula encNat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, _, hio⟩ := exists_talSharpSAT_instance hq
  exact ⟨talSharpSAT q C_nat N₀, e, heq, hio⟩

/-- **Subexponential-savings `DecidableInTimeO` for subcubic De Morgan `FormulaSAT`**: for every
`q ≥ 17`, `SubcubicFormulaSAT q` is decidable on native multi-tape Turing machines in time
`O(2 ^ ((x.1 : ℝ) - (Nat.nthRoot q x.1 : ℝ)) * ((encDeMorganFormula x).length + 1 : ℝ) ^ e)`. -/
theorem decidableInTimeO_subcubicFormulaSAT {q : ℕ} (hq : 17 ≤ q) :
    ∃ e : ℕ, DecidableInTimeO (SubcubicFormulaSAT q) encDeMorganFormula
      (fun x => (2 : ℝ) ^ ((x.1 : ℝ) - (Nat.nthRoot q x.1 : ℝ)) *
        ((encDeMorganFormula x).length + 1 : ℝ) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, hle_pow, hio⟩ := exists_talSharpSAT_instance hq
  obtain ⟨dG, io_guard⟩ := (pt_talGuardBool q).exists_computableInO_pow
  obtain ⟨dP, io_pos⟩ := ComputableInPolyTime.binary_pos.exists_computableInO_pow
  obtain ⟨dAnd, io_and⟩ := ComputableInPolyTime.bool_and.exists_computableInO_pow
  let g : (Σ n, Formula signature n) → Bool := fun x =>
    talGuardBool q x && decide (0 < talSharpSAT q C_nat N₀ x)
  have hdec : ComputableInOWithOutput g encDeMorganFormula encBool
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e + dG + dP + dAnd + 2))
      (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) *
        ((encDeMorganFormula x).length + 1) ^ (e + dG + dP + dAnd + 2)) := by
    have hcomp := io_and.comp (io_guard.prod (io_pos.comp hio))
    let E' := e + dG + dP + dAnd + 2
    refine (hcomp.of_enc_eq fun _ => rfl).weaken ⟨20 * (2 ^ dP + 10 ^ dAnd), fun x => ?_⟩
      ⟨20 * (2 ^ dP + 10 ^ dAnd), fun x => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      set L := (encDeMorganFormula x).length
      have h1 := length_encNat_le_encDeMorgan_succ (hle_pow x)
      have hP1 : (L + 1) ^ dG ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [E']; omega)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have hP2 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e ≤
          2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [E']; omega))
      have hP3 : ((encNat (talSharpSAT q C_nat N₀ x)).length + 1) ^ dP ≤
          2 ^ dP * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        scaled_pow_le_exp_poly (c := 2) (by dsimp only [E']; omega) (by omega)
      have hP4 : ((encProd encBool encBool
          (talGuardBool q x, decide (0 < talSharpSAT q C_nat N₀ x))).length + 1) ^ dAnd ≤
          10 ^ dAnd :=
        Nat.pow_le_pow_left (by enc_len) dAnd
      have ho1 : 1 ≤ 2 ^ dP := Nat.one_le_two_pow
      have hm1 : 1 ≤ 10 ^ dAnd := Nat.one_le_pow _ _ (by decide)
      have hQ_le : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' ≤
          (2 ^ dP + 10 ^ dAnd) * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hP3' := hP3.trans (Nat.mul_le_mul_right _ (Nat.le_add_right (2 ^ dP) (10 ^ dAnd)))
      dsimp only [E'] at hP1 hP2 hP3' hQ_le
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
  refine ⟨e + dG + dP + dAnd + 2,
    DecidableInTimeO.of_computableInO hdec (fun x => ?_) (fun x => ?_)⟩
  · simp only [SubcubicFormulaSAT, Set.mem_ofPred_eq, g, Bool.and_eq_true, talGuardBool_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hg, a, ha⟩
      refine ⟨hg, ?_⟩
      rw [heq x hg]
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    · rintro ⟨hg, hpos⟩
      rw [heq x hg, Finset.card_pos] at hpos
      obtain ⟨a, ha⟩ := hpos
      exact ⟨hg, a, (Finset.mem_filter.1 ha).2⟩
  · have hle : Nat.nthRoot q x.1 ≤ x.1 := Nat.nthRoot_le_self (by omega) x.1
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (x.1 - Nat.nthRoot q x.1), Nat.cast_sub hle]

/-- **Exact deterministic `Formula-CAPP` for subcubic De Morgan formulas on native multi-tape
Turing machines**: for every integer `q ≥ 17`, there exist an algorithm
`g : (Σ n, Formula signature n) → ℚ` and a polynomial degree `e : ℕ` such that:

1. on every De Morgan formula `x = ⟨n, F⟩` satisfying `subcubicFormulaGuard q x`, `g x` equals the
   exact rational acceptance probability
   `(#{a : BitString x.1 | x.2.eval interpretation a = true} : ℚ) / (2 ^ x.1 : ℚ)`;
2. `g` is computable in native `Turing.MultiTapeTM.ComputableInOWithOutput` time and space
   `O(2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)` on `encRat`. -/
theorem exists_subcubic_formulaCAPP_native {q : ℕ} (hq : 17 ≤ q) :
    ∃ (g : (Σ n, Formula signature n) → ℚ) (e : ℕ),
      (∀ x : Σ n, Formula signature n, subcubicFormulaGuard q x →
        g x = (#{a : BitString x.1 | x.2.eval interpretation a = true} : ℚ) / (2 ^ x.1 : ℚ)) ∧
      ComputableInOWithOutput g encDeMorganFormula encRat
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e)
        (fun x => 2 ^ (x.1 - Nat.nthRoot q x.1) * ((encDeMorganFormula x).length + 1) ^ e) := by
  obtain ⟨C_nat, N₀, e, heq, hle_pow, hio⟩ := exists_talSharpSAT_instance hq
  obtain ⟨dPow, io_pow⟩ :=
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.sigmaFst encUnary fun n =>
        encFormula (n := n))).exists_computableInO_pow
  have pt_div : ComputableInPolyTime
      (fun p : ℕ × ℕ => Rat.divInt (p.1 : ℤ) (p.2 : ℤ))
      (encProd encNat encNat) encRat := by polytime
  obtain ⟨dDiv, io_div⟩ := pt_div.exists_computableInO_pow
  let g : (Σ n, Formula signature n) → ℚ := fun x =>
    Rat.divInt (talSharpSAT q C_nat N₀ x : ℤ) ((2 ^ x.1 : ℕ) : ℤ)
  refine ⟨g, e + dPow + dDiv + 2, fun x hg => ?_, ?_⟩
  · dsimp only [g]
    rw [heq x hg, Rat.divInt_eq_div]
    push_cast; rfl
  · have hcomp := io_div.comp (hio.prod io_pow)
    let E' := e + dPow + dDiv + 2
    refine (hcomp.of_enc_eq fun _ => rfl).weaken ⟨10 * 6 ^ dDiv, fun x => ?_⟩
      ⟨10 * 6 ^ dDiv, fun x => ?_⟩
    all_goals
      dsimp only [Function.comp_apply]
      set L := (encDeMorganFormula x).length
      have hnum_le := length_encNat_le_encDeMorgan_succ (hle_pow x)
      have hden_le := length_encNat_le_encDeMorgan_succ (x := x) (le_refl (2 ^ x.1))
      have hpair_le : (encProd encNat encNat (talSharpSAT q C_nat N₀ x, 2 ^ x.1)).length + 1 ≤
          6 * (L + 1) := by enc_len
      have hP1 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ e ≤
          2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [E']; omega))
      have hP2 : (L + 1) ^ dPow ≤ 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' :=
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [E']; omega)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have hP3 : ((encProd encNat encNat (talSharpSAT q C_nat N₀ x, 2 ^ x.1)).length + 1) ^ dDiv ≤
          6 ^ dDiv * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        scaled_pow_le_exp_poly (c := 6) (by dsimp only [E']; omega) hpair_le
      have h1_6 : 2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E' ≤
          6 ^ dDiv * (2 ^ (x.1 - Nat.nthRoot q x.1) * (L + 1) ^ E') :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
      dsimp only [E'] at hP1 hP2 hP3 h1_6
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega

end Cslib.Circuits.Boolean

/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Beigel–Tarui parity-amplifier coefficients in polynomial time

Lemma 5.1 and Appendix B.1 of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
expand `p_ℓ(Y) = (1 - Y)^ℓ ∑_{j < ℓ} C(ℓ + j - 1, j) Y^j` in powers of `h(Y) = Y (Y - 1)` with
linear remainders `a_{ℓ, s} + b_{ℓ, s} Y`. Building on the univariate polynomial primitives in
`CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate`, this module defines
`Cslib.parityPolyCoeffs`, `Cslib.parityLinearCoeffs`, and `Cslib.evalParityAmplifier`, bridges
them to `Polynomial.parityAmplifier` and `Polynomial.parityBaseDigit`, proves the `2 ^ (7 * ℓ ^ 2)`
magnitude and bit-length bounds, and certifies `ComputableInPolyTime`.

## Main definitions

* `Cslib.parityPolyCoeffs`: coefficient list of the Beigel–Tarui parity amplifier `p_ℓ(Y)`.
* `Cslib.parityLinearCoeffs`: linear remainder table `[(a_0, b_0), ..., (a_{ℓ-1}, b_{ℓ-1})]`
  expanding `p_ℓ(Y)` in powers of `Y (Y - 1)`.
* `Cslib.evalParityAmplifier`: integer evaluation of the `(a_s, b_s)` expansion.

## Main results

* `Cslib.ofCoeffList_parityPolyCoeffs_eq_parityAmplifier`,
  `Cslib.getD_parityLinearCoeffs_eq_parityBaseDigit`, `Cslib.evalParityAmplifier_modEq`:
  polynomial, base-`h` digit, and mod-`2^ℓ` parity amplification specifications.
* `Cslib.natAbs_mem_parityLinearCoeffs_le`, `Cslib.length_encIntBin_mem_parityLinearCoeffs_le`:
  Appendix B.1 magnitude (`2 ^ (7 * ℓ ^ 2)`) and bit-length bounds.
* `Cslib.computableInPolyTime_parityPolyCoeffs`, `Cslib.computableInPolyTime_parityLinearCoeffs`,
  `Cslib.parityLinearCoeffs_polytime`: plain polynomial-time certificates.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma 5.1 and Appendix B.1.
-/

public section

namespace Cslib

open Polynomial Turing.MultiTapeTM

/-! ### Beigel–Tarui parity-amplifier coefficients (`parityLinearCoeffs`) -/

/-- Prefix-sum step mapping `v` to `(∑_{i ≤ j} v_i)_{j < |v|}`. -/
@[expose] def ParityFactorEval.prefixSumPoly (v : List ℤ) : List ℤ :=
  (List.range v.length).map fun j => (v.take (j + 1)).sum

/-- Degree-`< ℓ` Taylor inverse of `(1 - Y)^ℓ` modulo `Y^ℓ`. -/
@[expose] def ParityFactorEval.taylorInvOneSubPow (ℓ : ℕ) : List ℤ :=
  ParityFactorEval.prefixSumPoly^[ℓ - 1] (List.replicate ℓ 1)

/-- Coefficient list of `(1 - Y)^ℓ`. -/
@[expose] def ParityFactorEval.oneSubPow (ℓ : ℕ) : List ℤ := (polyMul [1, -1])^[ℓ] [1]

/-- Coefficient list of `p_ℓ(Y) = (1 - Y)^ℓ ∑_{j < ℓ} C(ℓ + j - 1, j) Y^j`. -/
@[expose] def parityPolyCoeffs (ℓ : ℕ) : List ℤ :=
  if ℓ = 0 then []
  else polyMul (ParityFactorEval.oneSubPow ℓ) (ParityFactorEval.taylorInvOneSubPow ℓ)

/-- Single outer division step appending the linear remainder of `divModByH`. -/
@[expose] def ParityFactorEval.parityDivStep (state : List ℤ × List (ℤ × ℤ)) :
    List ℤ × List (ℤ × ℤ) :=
  let dm := divModByH state.1
  (dm.quot, state.2 ++ [(dm.remConst, dm.remLin)])

/-- Executable Beigel–Tarui linear remainder table `[(a_0, b_0), ..., (a_{ℓ-1}, b_{ℓ-1})]`
expanding `p_ℓ(Y) = ∑_{s < ℓ} (a_s + b_s Y) (Y (Y - 1))^s`. -/
@[expose] def parityLinearCoeffs (ℓ : ℕ) : List (ℤ × ℤ) :=
  (ParityFactorEval.parityDivStep^[ℓ] (parityPolyCoeffs ℓ, [])).2

/-- Integer evaluation of the Beigel–Tarui `(a_s, b_s)` expansion in powers of `y (y - 1)`. -/
@[expose] def evalParityAmplifier (ℓ : ℕ) (y : ℤ) : ℤ :=
  ((List.range ℓ).map fun s =>
    let ab := (parityLinearCoeffs ℓ).getD s (0, 0)
    (ab.1 + ab.2 * y) * (y * (y - 1)) ^ s).sum

private lemma prefixSumPoly_iterate_eq (ℓ m : ℕ) :
    ParityFactorEval.prefixSumPoly^[m] (List.replicate ℓ (1 : ℤ)) =
      (List.range ℓ).map fun j => ((m + j).choose j : ℤ) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add, Nat.choose_self, Nat.cast_one]
    exact List.ext_getElem
      (by simp only [List.length_replicate, List.length_map, List.length_range])
      fun j _ _ => by simp only [List.getElem_replicate, List.getElem_map]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold ParityFactorEval.prefixSumPoly
    apply List.ext_getElem (by simp only [List.length_map, List.length_range])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]
    rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega : j + 1 ≤ ℓ),
      List.sum_map_range_eq_sum_range]
    have h1 : ∑ i ∈ Finset.range (j + 1), (m + i).choose i =
        ∑ i ∈ Finset.range (j + 1), (i + m).choose m :=
      Finset.sum_congr rfl fun i _ => by rw [← Nat.choose_symm_add, add_comm]
    have hsum : ∑ i ∈ Finset.range (j + 1), (m + i).choose i = (m + 1 + j).choose j := by
      rw [h1, Nat.sum_range_add_choose, show j + m + 1 = m + 1 + j by omega, Nat.choose_symm_add]
    exact mod_cast hsum

private lemma ofCoeffList_map_range {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) :
    ofCoeffList ((List.range n).map f) = ∑ j ∈ Finset.range n, C (f j) * X ^ j := by
  ext k
  rw [coeff_ofCoeffList, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_boole, Finset.sum_ite_eq (Finset.range n) k f,
    Finset.mem_range]
  by_cases hk : k < n
  · rw [List.getD_map_range _ 0 hk, ite_eq_left hk]
  · rw [List.getD_eq_default _ _ (by simp only [List.length_map, List.length_range]; omega),
      ite_eq_right hk]

private lemma ofCoeffList_oneSubPow (i : ℕ) :
    ofCoeffList (ParityFactorEval.oneSubPow i) = (1 - X : ℤ[X]) ^ i := by
  induction i with
  | zero => simp only [ParityFactorEval.oneSubPow, Function.iterate_zero, id_eq, ofCoeffList_cons,
      ofCoeffList_nil, mul_zero, add_zero, map_one, pow_zero]
  | succ i ih =>
    have hbase : ofCoeffList ([1, -1] : List ℤ) = 1 - X := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one, map_neg]
      ring
    simp only [ParityFactorEval.oneSubPow, Function.iterate_succ_apply',
      ofCoeffList_polyMul] at ih ⊢
    rw [hbase, ih, pow_succ']

private lemma length_oneSubPow (i : ℕ) : (ParityFactorEval.oneSubPow i).length = 2 * i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [ParityFactorEval.oneSubPow, Function.iterate_succ_apply'] at ih ⊢
    rw [polyMul, length_mulZJet, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private lemma polyNorm1_oneSubPow_le (i : ℕ) :
    polyNorm1 (ParityFactorEval.oneSubPow i) ≤ 2 ^ i := by
  induction i with
  | zero => simp only [ParityFactorEval.oneSubPow, Function.iterate_zero, id_eq, polyNorm1_cons,
      polyNorm1_nil, Int.natAbs_one, add_zero, pow_zero, le_rfl]
  | succ i ih =>
    simp only [ParityFactorEval.oneSubPow, Function.iterate_succ_apply'] at ih ⊢
    have hnorm : polyNorm1 ([1, -1] : List ℤ) = 2 := by decide
    refine (polyNorm1_polyMul_le _ _).trans ?_
    rw [hnorm, pow_succ']
    exact Nat.mul_le_mul_left 2 ih

/-- `parityPolyCoeffs ℓ` represents `Polynomial.parityAmplifier ℓ` under
`Polynomial.ofCoeffList`. -/
theorem ofCoeffList_parityPolyCoeffs_eq_parityAmplifier (ℓ : ℕ) :
    ofCoeffList (parityPolyCoeffs ℓ) = parityAmplifier ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp only [parityPolyCoeffs, ↓reduceIte, ofCoeffList_nil, parityAmplifier_zero]
  · rw [parityPolyCoeffs, ite_eq_right h0, ofCoeffList_polyMul, ofCoeffList_oneSubPow,
      ParityFactorEval.taylorInvOneSubPow, prefixSumPoly_iterate_eq, ofCoeffList_map_range,
      parityAmplifier, parityKernel, paritySeriesAux]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [eq_intCast, Int.cast_natCast]

/-- Polynomial specification of `parityPolyCoeffs` for `1 ≤ ℓ`. -/
theorem ofCoeffList_parityPolyCoeffs {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ofCoeffList (parityPolyCoeffs ℓ) =
      (1 - X) ^ ℓ * ∑ j ∈ Finset.range ℓ, C (((ℓ + j - 1).choose j : ℕ) : ℤ) * X ^ j := by
  rw [ofCoeffList_parityPolyCoeffs_eq_parityAmplifier, parityAmplifier, parityKernel,
    paritySeriesAux]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [show ℓ - 1 + j = ℓ + j - 1 by omega]
  simp only [eq_intCast, Int.cast_natCast]

private lemma parityDivStep_iterate_spec (p : List ℤ) (s : ℕ) :
    let st := ParityFactorEval.parityDivStep^[s] (p, [])
    st.1.length = p.length ∧ st.2.length = s ∧
      ofCoeffList st.1 = iterDivByH (ofCoeffList p) s ∧
      ∀ j < s, st.2.getD j (0, 0) =
        ((baseDigitByH (ofCoeffList p) j).coeff 0, (baseDigitByH (ofCoeffList p) j).coeff 1) := by
  induction s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.length_nil, iterDivByH, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_self]
  | succ s ih =>
    set st := ParityFactorEval.parityDivStep^[s] (p, [])
    set dm := divModByH st.1
    rcases ih with ⟨hlen1, hlen2, hiter, hdigits⟩
    obtain ⟨hdiv, hmod⟩ := divByMonic_and_modByMonic_hPoly_ofCoeffList st.1
    rw [show ParityFactorEval.parityDivStep^[s + 1] (p, []) =
        (dm.quot, st.2 ++ [(dm.remConst, dm.remLin)]) from
      Function.iterate_succ_apply' ParityFactorEval.parityDivStep s (p, [])]
    refine ⟨(length_divModByH_quot st.1).trans hlen1,
      by simp only [List.length_append, List.length_singleton, hlen2], ?_, fun j hj => ?_⟩
    · rw [iterDivByH, ← hiter, hdiv]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjeq
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hdigits j hlt
      · rw [hjeq, List.getD_append_right _ _ _ _ (by omega), hlen2, Nat.sub_self,
          List.getD_cons_zero]
        have hrem : baseDigitByH (ofCoeffList p) s = C dm.remConst + C dm.remLin * X := by
          rw [baseDigitByH, ← hiter, hmod]
        rw [hrem]
        exact Prod.ext
          (by simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero])
          (by simp only [coeff_add, coeff_C_succ, coeff_C_mul, coeff_X_one, mul_one, zero_add])

/-- `parityLinearCoeffs ℓ` has length `ℓ`. -/
@[simp] theorem length_parityLinearCoeffs (ℓ : ℕ) : (parityLinearCoeffs ℓ).length = ℓ :=
  (parityDivStep_iterate_spec (parityPolyCoeffs ℓ) ℓ).2.1

/-- Entry `s` of `parityLinearCoeffs ℓ` equals the `(coeff 0, coeff 1)` pair of
`Polynomial.parityBaseDigit ℓ s`. -/
theorem getD_parityLinearCoeffs_eq_parityBaseDigit (ℓ s : ℕ) :
    (parityLinearCoeffs ℓ).getD s (0, 0) =
      ((parityBaseDigit ℓ s).coeff 0, (parityBaseDigit ℓ s).coeff 1) := by
  by_cases hs : s < ℓ
  · simpa only [parityLinearCoeffs, parityBaseDigit,
      ofCoeffList_parityPolyCoeffs_eq_parityAmplifier] using
      (parityDivStep_iterate_spec (parityPolyCoeffs ℓ) ℓ).2.2.2 s hs
  · rw [List.getD_eq_default _ _ (by rw [length_parityLinearCoeffs]; omega)]
    have hzero : iterDivByH (parityAmplifier ℓ) s = 0 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hs)
      clear hs
      induction d with
      | zero => simpa only [add_zero] using iterDivByH_parityAmplifier_self ℓ
      | succ d ih => rw [← add_assoc, iterDivByH, ih, zero_divByMonic]
    simp only [parityBaseDigit, baseDigitByH, hzero, zero_modByMonic, coeff_zero]

/-- Exact `ℤ[X]` identity expanding `p_ℓ(X)` in powers of `X^2 - X`. -/
theorem ofCoeffList_parityPolyCoeffs_eq_sum (ℓ : ℕ) :
    ofCoeffList (parityPolyCoeffs ℓ) =
      ∑ s ∈ Finset.range ℓ,
        (C ((parityLinearCoeffs ℓ).getD s (0, 0)).1 +
          C ((parityLinearCoeffs ℓ).getD s (0, 0)).2 * X) * (X ^ 2 - X) ^ s := by
  rw [ofCoeffList_parityPolyCoeffs_eq_parityAmplifier, parityAmplifier_eq_sum_baseDigit]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [getD_parityLinearCoeffs_eq_parityBaseDigit, ← parityBaseDigit_eq_C_add_C_mul_X, hPoly]

/-- `evalParityAmplifier ℓ y` agrees with `(Polynomial.parityAmplifier ℓ).eval y`. -/
theorem evalParityAmplifier_eq_eval_parityAmplifier (ℓ : ℕ) (y : ℤ) :
    evalParityAmplifier ℓ y = (parityAmplifier ℓ).eval y := by
  rw [← ofCoeffList_parityPolyCoeffs_eq_parityAmplifier, ofCoeffList_parityPolyCoeffs_eq_sum,
    eval_finsetSum, evalParityAmplifier, List.sum_map_range_eq_sum_range]
  exact Finset.sum_congr rfl fun s _ => by
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_sub]
    ring

/-- For `1 ≤ ℓ` and every integer `y`, the `(a_{ℓ, s}, b_{ℓ, s})` expansion evaluates to
`p_ℓ(y) = (1 - y)^ℓ ∑_{j < ℓ} C(ℓ + j - 1, j) y^j`. -/
theorem evalParityAmplifier_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℤ) :
    evalParityAmplifier ℓ y =
      (1 - y) ^ ℓ * ∑ j ∈ Finset.range ℓ, (((ℓ + j - 1).choose j : ℕ) : ℤ) * y ^ j := by
  rw [evalParityAmplifier_eq_eval_parityAmplifier,
    ← ofCoeffList_parityPolyCoeffs_eq_parityAmplifier, ofCoeffList_parityPolyCoeffs hℓ, eval_mul,
    eval_pow, eval_sub, eval_one, eval_X, eval_finsetSum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- **Beigel–Tarui parity amplification** ([OpenAI2026ETH], Lemma 5.1): for `1 ≤ ℓ` and every
`y ∈ ℤ`, `p_ℓ(y) ≡ [2 ∣ y] [ZMOD 2 ^ ℓ]`. -/
theorem evalParityAmplifier_modEq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : ℤ) :
    evalParityAmplifier ℓ y ≡ (if 2 ∣ y then 1 else 0) [ZMOD 2 ^ ℓ] := by
  rw [evalParityAmplifier_eq_eval_parityAmplifier]
  split_ifs with heven
  · exact parityAmplifier_eval_modEq_one_of_even hℓ (even_iff_two_dvd.mpr heven)
  · exact parityAmplifier_eval_modEq_zero_of_odd ℓ
      (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp heven))

/-! ### Magnitude and bit-length bounds for `parityLinearCoeffs` (Lemma B.1) -/

private lemma length_and_norm_taylorIterate (ℓ i : ℕ) (hi : i ≤ ℓ - 1) :
    (ParityFactorEval.prefixSumPoly^[i] (List.replicate ℓ (1 : ℤ))).length = ℓ ∧
      (∀ z ∈ ParityFactorEval.prefixSumPoly^[i] (List.replicate ℓ (1 : ℤ)),
        z.natAbs ≤ 2 ^ (2 * ℓ)) ∧
      polyNorm1 (ParityFactorEval.prefixSumPoly^[i] (List.replicate ℓ (1 : ℤ))) ≤
        2 ^ (3 * ℓ) := by
  rw [prefixSumPoly_iterate_eq]
  have hmem : ∀ z ∈ (List.range ℓ).map (fun j => (((i + j).choose j : ℕ) : ℤ)),
      z.natAbs ≤ 2 ^ (2 * ℓ) := fun _ hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hj
    rw [Int.natAbs_natCast]
    have hch : (i + j).choose j ≤ 2 ^ (i + j) := by
      rw [← Nat.sum_range_choose (i + j)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact hch.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨by simp only [List.length_map, List.length_range], hmem, ?_⟩
  calc polyNorm1 ((List.range ℓ).map fun j => (((i + j).choose j : ℕ) : ℤ))
      ≤ ℓ * 2 ^ (2 * ℓ) := by
        simpa only [List.length_map, List.length_range] using polyNorm1_le_length_mul hmem
    _ ≤ 2 ^ ℓ * 2 ^ (2 * ℓ) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (3 * ℓ) := by
      rw [← pow_add]
      congr 1
      omega

private lemma length_parityPolyCoeffs_le (ℓ : ℕ) : (parityPolyCoeffs ℓ).length ≤ 4 * ℓ := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp only [parityPolyCoeffs, ↓reduceIte, List.length_nil, Nat.mul_zero, le_rfl]
  · rw [parityPolyCoeffs, ite_eq_right h0, polyMul, length_mulZJet, length_oneSubPow,
      ParityFactorEval.taylorInvOneSubPow, (length_and_norm_taylorIterate ℓ (ℓ - 1) le_rfl).1]
    omega

private lemma polyNorm1_parityPolyCoeffs_le (ℓ : ℕ) :
    polyNorm1 (parityPolyCoeffs ℓ) ≤ 2 ^ (4 * ℓ) := by
  by_cases h0 : ℓ = 0
  · subst h0
    simp only [parityPolyCoeffs, ↓reduceIte, polyNorm1_nil, Nat.mul_zero, pow_zero, zero_le]
  · rw [parityPolyCoeffs, ite_eq_right h0]
    exact (polyNorm1_polyMul_le _ _).trans
      ((Nat.mul_le_mul (polyNorm1_oneSubPow_le ℓ)
        (length_and_norm_taylorIterate ℓ (ℓ - 1) le_rfl).2.2).trans_eq
        (by rw [← pow_add]; congr 1; omega))

private lemma pow_four_mul_le_seven_sq {ℓ r : ℕ} (hr : r ≤ ℓ) :
    (4 * ℓ) ^ r * 2 ^ (4 * ℓ) ≤ 2 ^ (7 * ℓ ^ 2) := by
  rcases eq_or_ne ℓ 0 with rfl | h0
  · obtain rfl : r = 0 := by omega
    norm_num
  · have h4 : 4 * ℓ ≤ 2 ^ (3 * ℓ) :=
      (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le).trans
        ((pow_add 2 2 ℓ).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hexp : 3 * ℓ * ℓ + 4 * ℓ ≤ 7 * ℓ ^ 2 :=
      (Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left ℓ (by omega : 0 < ℓ))) _).trans_eq (by ring)
    calc (4 * ℓ) ^ r * 2 ^ (4 * ℓ)
        ≤ (2 ^ (3 * ℓ)) ^ ℓ * 2 ^ (4 * ℓ) := Nat.mul_le_mul_right _
            ((Nat.pow_le_pow_left h4 r).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hr))
      _ = 2 ^ (3 * ℓ * ℓ + 4 * ℓ) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (7 * ℓ ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp

private lemma parityDivStep_iterate_bounds (ℓ s : ℕ) (hs : s ≤ ℓ) :
    let st := ParityFactorEval.parityDivStep^[s] (parityPolyCoeffs ℓ, [])
    st.1.length ≤ 4 * ℓ ∧ st.2.length = s ∧ polyNorm1 st.1 ≤ (4 * ℓ) ^ s * 2 ^ (4 * ℓ) ∧
      ∀ ab ∈ st.2, ab.1.natAbs ≤ 2 ^ (7 * ℓ ^ 2) ∧ ab.2.natAbs ≤ 2 ^ (7 * ℓ ^ 2) := by
  induction s with
  | zero =>
    refine ⟨length_parityPolyCoeffs_le ℓ, rfl, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
    simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using
      polyNorm1_parityPolyCoeffs_le ℓ
  | succ s ih =>
    set st := ParityFactorEval.parityDivStep^[s] (parityPolyCoeffs ℓ, [])
    rcases ih (by omega) with ⟨hlen1, hlen2, hnorm, hmem⟩
    rw [show ParityFactorEval.parityDivStep^[s + 1] (parityPolyCoeffs ℓ, []) =
        ((divModByH st.1).quot, st.2 ++ [((divModByH st.1).remConst, (divModByH st.1).remLin)]) from
      Function.iterate_succ_apply' ParityFactorEval.parityDivStep s _]
    refine ⟨(length_divModByH_quot st.1).trans_le hlen1,
      by simp only [List.length_append, List.length_singleton, hlen2],
      (polyNorm1_divModByH_quot_le st.1).trans
        ((Nat.mul_le_mul hlen1 hnorm).trans_eq (by rw [pow_succ']; ring)), fun ab hab => ?_⟩
    rcases List.mem_append.mp hab with hprev | hnew
    · exact hmem ab hprev
    · rw [List.mem_singleton] at hnew
      subst hnew
      have hdm := natAbs_divModByH_rem_le st.1
      have hcap := hnorm.trans (pow_four_mul_le_seven_sq (by omega : s ≤ ℓ))
      exact ⟨hdm.1.trans hcap, hdm.2.trans hcap⟩

/-- **Coefficient magnitude bound** ([OpenAI2026ETH], Lemma B.1): every pair `(a_s, b_s)` in
`parityLinearCoeffs ℓ` has `|a_s|, |b_s| ≤ 2 ^ (7 * ℓ ^ 2)`. -/
theorem natAbs_mem_parityLinearCoeffs_le {ℓ : ℕ} {ab : ℤ × ℤ}
    (hab : ab ∈ parityLinearCoeffs ℓ) :
    ab.1.natAbs ≤ 2 ^ (7 * ℓ ^ 2) ∧ ab.2.natAbs ≤ 2 ^ (7 * ℓ ^ 2) :=
  (parityDivStep_iterate_bounds ℓ ℓ le_rfl).2.2.2 ab hab

/-- Indexed coefficient magnitude bound for `(parityLinearCoeffs ℓ).getD s (0, 0)`. -/
theorem natAbs_getD_parityLinearCoeffs_le (ℓ s : ℕ) :
    ((parityLinearCoeffs ℓ).getD s (0, 0)).1.natAbs ≤ 2 ^ (7 * ℓ ^ 2) ∧
      ((parityLinearCoeffs ℓ).getD s (0, 0)).2.natAbs ≤ 2 ^ (7 * ℓ ^ 2) := by
  by_cases hs : s < (parityLinearCoeffs ℓ).length
  · rw [List.getD_eq_getElem _ (0, 0) hs]
    exact natAbs_mem_parityLinearCoeffs_le (List.getElem_mem hs)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- **Coefficient bit-length bound** ([OpenAI2026ETH], Lemma B.1): every coefficient in
`parityLinearCoeffs ℓ` uses at most `7 * ℓ ^ 2 + 2` bits under `encIntBin`. -/
theorem length_encIntBin_mem_parityLinearCoeffs_le {ℓ : ℕ} {ab : ℤ × ℤ}
    (hab : ab ∈ parityLinearCoeffs ℓ) :
    (encIntBin ab.1).length ≤ 7 * ℓ ^ 2 + 2 ∧ (encIntBin ab.2).length ≤ 7 * ℓ ^ 2 + 2 := by
  obtain ⟨h1, h2⟩ := natAbs_mem_parityLinearCoeffs_le hab
  exact ⟨length_encIntBin_le_of_natAbs_le h1, length_encIntBin_le_of_natAbs_le h2⟩

/-! ### Plain polynomial-time certificates for `parityPolyCoeffs` and `parityLinearCoeffs` -/

section PolyTime

open Turing MultiTapeTM MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encIntBin encNat encUnary

variable {α : Type} {encIn : α ↪ List Bool}

private theorem taylorInvOneSubPow_polytime {ℓ : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime
      (fun x => ParityFactorEval.taylorInvOneSubPow (ℓ x)) encIn (encList encIntBin) := by
  have hcnt := unary_sub.comp' (hℓ.prod (const 1))
  have hinit : ComputableInPolyTime (fun x => List.replicate (ℓ x) (1 : ℤ))
      encIn (encList encIntBin) := replicate hℓ (const 1)
  have hstep : ComputableInPolyTime ParityFactorEval.prefixSumPoly
      (encList encIntBin) (encList encIntBin) := by
    fun_prop [ParityFactorEval.prefixSumPoly]
  let bound (k : ℕ) : ℕ := k * (4 * k + 5)
  have hpoly : PolyBounded (fun x => (encIn x).length) (fun x => bound (ℓ x)) := by growth_poly
  refine (iterate hcnt hinit hstep hpoly fun x i hi => ?_).of_enc_eq fun _ => rfl
  obtain ⟨hlen, hmem, -⟩ := length_and_norm_taylorIterate (ℓ x) i hi
  exact (length_encList_encIntBin_le_of_natAbs_le hmem).trans_eq
    (by rw [hlen]; dsimp only [bound]; ring)

private theorem oneSubPow_polytime {ℓ : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime
      (fun x => ParityFactorEval.oneSubPow (ℓ x)) encIn (encList encIntBin) := by
  have hstep := computableInPolyTime_polyMul (const [1, -1]) id'
  let bound (k : ℕ) : ℕ := (2 * k + 1) * (2 * k + 5)
  have hpoly : PolyBounded (fun x => (encIn x).length) (fun x => bound (ℓ x)) := by growth_poly
  refine (iterate hℓ (const [1]) hstep hpoly fun x i hi => ?_).of_enc_eq fun _ => rfl
  change (encList encIntBin (ParityFactorEval.oneSubPow i)).length ≤ bound (ℓ x)
  refine (length_encList_encIntBin_le_of_polyNorm1_le
    ((polyNorm1_oneSubPow_le i).trans (Nat.pow_le_pow_right (by norm_num) hi))).trans ?_
  rw [length_oneSubPow]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Polynomial-time certificate for `parityPolyCoeffs`. -/
@[fun_prop] theorem computableInPolyTime_parityPolyCoeffs {ℓ : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun x => parityPolyCoeffs (ℓ x)) encIn (encList encIntBin) :=
  ((decide_eq' hℓ (const 0)).ite' (const [])
    (computableInPolyTime_polyMul (oneSubPow_polytime hℓ)
      (taylorInvOneSubPow_polytime hℓ))).of_enc_eq fun x =>
    congrArg (encList encIntBin) (by simp only [parityPolyCoeffs, decide_eq_true_eq])

/-- Compositional plain polynomial-time certificate for `parityLinearCoeffs`. -/
@[fun_prop] theorem computableInPolyTime_parityLinearCoeffs {ℓ : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun x => parityLinearCoeffs (ℓ x))
      encIn (encList (encProd encIntBin encIntBin)) := by
  have hpoly_coeffs := computableInPolyTime_parityPolyCoeffs hℓ
  have hstep : ComputableInPolyTime ParityFactorEval.parityDivStep
      (encProd (encList encIntBin) (encList (encProd encIntBin encIntBin)))
      (encProd (encList encIntBin) (encList (encProd encIntBin encIntBin))) := by
    fun_prop [ParityFactorEval.parityDivStep]
  let bElem (k : ℕ) : ℕ := 7 * (k * k) + 2
  let bound (k : ℕ) : ℕ :=
    2 * (4 * k * (2 * bElem k + 1)) + 1 + k * (2 * (3 * bElem k + 1) + 1)
  have hpb_bound : PolyBounded (fun x => (encIn x).length) (fun x => bound (ℓ x)) := by growth_poly
  refine ((iterate hℓ (hpoly_coeffs.prod (const [])) hstep hpb_bound fun x s hs =>
    ?_).snd').of_enc_eq fun _ => rfl
  set k := ℓ x
  set st := ParityFactorEval.parityDivStep^[s] (parityPolyCoeffs k, [])
  obtain ⟨hlen1, hlen2, hnorm1, hmem2⟩ := parityDivStep_iterate_bounds k s hs
  have hsq : 7 * k ^ 2 + 2 = bElem k := by
    dsimp only [bElem]
    ring
  have hcap : polyNorm1 st.1 ≤ 2 ^ (7 * k ^ 2) := hnorm1.trans (pow_four_mul_le_seven_sq hs)
  have hst1_enc : (encList encIntBin st.1).length ≤ 4 * k * (2 * bElem k + 1) :=
    (hsq ▸ length_encList_encIntBin_le_of_polyNorm1_le hcap).trans
      (Nat.mul_le_mul_right _ hlen1)
  have hst2_enc :
      (encList (encProd encIntBin encIntBin) st.2).length ≤ k * (2 * (3 * bElem k + 1) + 1) := by
    refine (length_encList_le _ st.2 fun ab hab => ?_).trans
      (Nat.mul_le_mul_right _ (hlen2.trans_le hs))
    obtain ⟨ha, hb⟩ := hmem2 ab hab
    have ha' : (encIntBin ab.1).length ≤ bElem k := hsq ▸ length_encIntBin_le_of_natAbs_le ha
    have hb' : (encIntBin ab.2).length ≤ bElem k := hsq ▸ length_encIntBin_le_of_natAbs_le hb
    rw [length_encProd]
    omega
  rw [length_encProd]
  dsimp only [bound]
  omega

/-- Standalone plain polynomial-time certificate for `parityLinearCoeffs` on unary `ℓ`. -/
theorem parityLinearCoeffs_polytime :
    ComputableInPolyTime parityLinearCoeffs encUnary (encList (encProd encIntBin encIntBin)) :=
  computableInPolyTime_parityLinearCoeffs id'

end PolyTime

end Cslib

/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Computability.PolyTime.ParityFactorEval.Univariate
public import CslibFrontier.Foundations.Data.MvPolynomial.AffineTaylor
public import Mathlib.Algebra.Polynomial.Taylor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Node-`t` Taylor shift and affine-Taylor variable `z`-jet evaluation

Sections 3.4 and Appendix B.2 of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
shift univariate integer polynomials around a node `t ∈ ℤ` modulo `z^J` and assemble each factor
variable's homogenized affine-Taylor input `z`-jet.

## Main definitions

* `Cslib.SparseMonomialJet.hornerShiftStep`, `Cslib.taylorShiftZJet`: Horner Taylor shift around
  `t ∈ ℤ` truncated modulo `z^J`.
* `Cslib.combineAffineInputZJet`, `Cslib.evalBaselineAt`, `Cslib.evalTaylorCorrectionZJet`,
  `Cslib.evalAffineInputZJet`, `Cslib.evalAffineInputZJetTable`: homogenized affine-Taylor variable
  `z`-jets and row tables.

## Main results

* `Cslib.getD_taylorShiftZJet_of_lt`, `Cslib.taylorShiftZJet_eq_coeffsBelow`,
  `Cslib.polyNorm1_taylorShiftZJet_le`, `Cslib.length_encIntBin_mem_taylorShiftZJet_le`: exact
  polynomial specification and Horner `ℓ₁`-norm/bit-length bounds for `taylorShiftZJet`.
* `Cslib.getD_evalAffineInputZJet_eq_coeff_affineInput_fin`,
  `Cslib.rowEntry_evalAffineInputZJetTable_eq_coeff_affineInput`,
  `Cslib.polyNorm1_evalAffineInputZJet_le`: refinement to `Cslib.AffineTaylor.affineInput` and
  Appendix B.2 `ℓ₁`-norm bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §3.4 and Appendix B.2.
-/

public section

namespace Cslib

open Polynomial Turing.MultiTapeTM
open Cslib.BitString (bitVal)

/-! ### 1. Univariate integer polynomial Taylor shift modulo `z^J` (`taylorShiftZJet`) -/

/-- Single Horner Taylor-shift step mapping `acc` to `(c + (t + z) * acc) mod z^J`. -/
@[expose] def SparseMonomialJet.hornerShiftStep (J : ℕ) (t : ℤ) (acc : List ℤ) (c : ℤ) : List ℤ :=
  truncZJet J (polyAdd [c] (mulZJet J [t, 1] acc))

/-- Executable univariate integer Taylor shift at node `t ∈ ℤ` truncated modulo `z^J`
([OpenAI2026ETH], §3.4 and Appendix B.2), computing the low-`J` coefficients of
`Polynomial.taylor t (Polynomial.ofCoeffList coeffs)`. -/
@[expose] def taylorShiftZJet (J : ℕ) (t : ℤ) (coeffs : List ℤ) : List ℤ :=
  coeffs.reverse.foldl (SparseMonomialJet.hornerShiftStep J t) (truncZJet J [])

private lemma polyNorm1_hornerShiftStep_le (J : ℕ) (t : ℤ) (acc : List ℤ) (c : ℤ) :
    polyNorm1 (SparseMonomialJet.hornerShiftStep J t acc c) ≤
      c.natAbs + (t.natAbs + 1) * polyNorm1 acc := by
  unfold SparseMonomialJet.hornerShiftStep
  rw [polyNorm1_truncZJet]
  have hlin : polyNorm1 ([t, 1].take J) ≤ t.natAbs + 1 := (polyNorm1_take_le [t, 1] J).trans
    (by simp only [polyNorm1_cons, polyNorm1_nil, Int.natAbs_one, add_zero, le_rfl])
  have hmul : polyNorm1 (mulZJet J [t, 1] acc) ≤ (t.natAbs + 1) * polyNorm1 acc :=
    (polyNorm1_mulZJet_le J [t, 1] acc).trans (Nat.mul_le_mul hlin (polyNorm1_take_le acc J))
  exact (polyNorm1_take_le _ J).trans ((polyNorm1_polyAdd_le [c] _).trans
    (by simp only [polyNorm1_cons, polyNorm1_nil, add_zero]; exact Nat.add_le_add_left hmul _))

/-- Length and `ℓ₁`-norm invariant for folding `SparseMonomialJet.hornerShiftStep`. -/
theorem foldl_hornerShiftStep_bounds (J : ℕ) (t : ℤ) (w : List ℤ) :
    let out := w.foldl (SparseMonomialJet.hornerShiftStep J t) (truncZJet J [])
    out.length = J ∧ polyNorm1 out ≤ polyNorm1 w * (t.natAbs + 1) ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, length_truncZJet, polyNorm1_truncZJet, List.take_nil,
      polyNorm1_nil, List.length_nil, pow_zero, mul_one, le_rfl, and_self]
  | append_singleton u c ih =>
    rcases ih with ⟨_, hnorm⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, polyNorm1_append, polyNorm1_cons, polyNorm1_nil, add_zero]
    refine ⟨by simp only [SparseMonomialJet.hornerShiftStep, length_truncZJet], ?_⟩
    set acc := u.foldl (SparseMonomialJet.hornerShiftStep J t) (truncZJet J [])
    have hc_le : c.natAbs ≤ c.natAbs * (t.natAbs + 1) ^ (u.length + 1) :=
      Nat.le_mul_of_pos_right c.natAbs (Nat.one_le_pow _ _ (by omega))
    have hacc_le : (t.natAbs + 1) * polyNorm1 acc ≤ polyNorm1 u * (t.natAbs + 1) ^ (u.length + 1) :=
      (Nat.mul_le_mul_left _ hnorm).trans_eq (by rw [pow_succ']; ring)
    exact (polyNorm1_hornerShiftStep_le J t acc c).trans
      ((Nat.add_le_add hc_le hacc_le).trans_eq (by ring))

/-- `taylorShiftZJet J t coeffs` has exact length `J`. -/
@[simp] theorem length_taylorShiftZJet (J : ℕ) (t : ℤ) (coeffs : List ℤ) :
    (taylorShiftZJet J t coeffs).length = J :=
  (foldl_hornerShiftStep_bounds J t coeffs.reverse).1

/-- Entry `j < J` of `taylorShiftZJet J t coeffs` equals
`(Polynomial.taylor t (Polynomial.ofCoeffList coeffs)).coeff j`. -/
theorem getD_taylorShiftZJet_of_lt {J j : ℕ} (hj : j < J) (t : ℤ) (coeffs : List ℤ) :
    (taylorShiftZJet J t coeffs).getD j 0 =
      (Polynomial.taylor t (ofCoeffList coeffs)).coeff j := by
  induction coeffs generalizing j with
  | nil =>
    simp only [taylorShiftZJet, List.reverse_nil, List.foldl_nil, getD_truncZJet_of_lt hj,
      List.getD_nil, ofCoeffList_nil, map_zero, coeff_zero]
  | cons c rest ih =>
    have hcons : taylorShiftZJet J t (c :: rest) =
        SparseMonomialJet.hornerShiftStep J t (taylorShiftZJet J t rest) c := by
      simp only [taylorShiftZJet, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
    rw [hcons, SparseMonomialJet.hornerShiftStep, getD_truncZJet_of_lt hj, getD_polyAdd,
      ← coeff_ofCoeffList (mulZJet J [t, 1] (taylorShiftZJet J t rest)),
      coeff_ofCoeffList_mulZJet hj]
    have hc : ([c] : List ℤ).getD j 0 = (C c : ℤ[X]).coeff j := by
      simpa only [coeff_ofCoeffList, ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero] using
        (coeff_ofCoeffList [c] j).symm
    have hlin : ofCoeffList ([t, 1] : List ℤ) = X + C t := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one, mul_one]
      ring
    have hmul : (ofCoeffList [t, 1] * ofCoeffList (taylorShiftZJet J t rest)).coeff j =
        ((X + C t) * Polynomial.taylor t (ofCoeffList rest)).coeff j := by
      rw [hlin]
      exact coeff_eq_below_mul (fun _ _ => rfl)
        (fun i hi => by rw [coeff_ofCoeffList, ih hi]) j hj
    rw [hc, hmul, ← coeff_add, ofCoeffList_cons, map_add, taylor_C, taylor_mul, taylor_X]

/-- `taylorShiftZJet` agrees with `Polynomial.coeffsBelow J` of `Polynomial.taylor t`. -/
theorem taylorShiftZJet_eq_coeffsBelow (J : ℕ) (t : ℤ) (coeffs : List ℤ) :
    taylorShiftZJet J t coeffs = (Polynomial.taylor t (ofCoeffList coeffs)).coeffsBelow J := by
  unfold coeffsBelow
  refine List.ext_getElem (by simp only [length_taylorShiftZJet, List.length_map,
      List.length_range]) fun j hj _ => ?_
  have hjlt : j < J := by simpa only [length_taylorShiftZJet] using hj
  rw [← List.getD_eq_getElem _ 0 hj, getD_taylorShiftZJet_of_lt hjlt,
    List.getElem_map, List.getElem_range]

/-- The polynomial represented by `taylorShiftZJet J t coeffs` has degree at most `J - 1`. -/
theorem natDegree_ofCoeffList_taylorShiftZJet_le (J : ℕ) (t : ℤ) (coeffs : List ℤ) :
    (ofCoeffList (taylorShiftZJet J t coeffs)).natDegree ≤ J - 1 := by
  simpa only [length_taylorShiftZJet] using natDegree_ofCoeffList_le (taylorShiftZJet J t coeffs)

/-- Congruence of `ofCoeffList (taylorShiftZJet J t coeffs)` modulo `X^J`. -/
theorem X_pow_dvd_taylor_sub_ofCoeffList_taylorShiftZJet (J : ℕ) (t : ℤ) (coeffs : List ℤ) :
    X ^ J ∣ Polynomial.taylor t (ofCoeffList coeffs) -
      ofCoeffList (taylorShiftZJet J t coeffs) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub, coeff_ofCoeffList, getD_taylorShiftZJet_of_lt hj, sub_self]

/-- Exact recovery of `Polynomial.taylor t` when `(ofCoeffList coeffs).natDegree < J`. -/
theorem ofCoeffList_taylorShiftZJet_eq_taylor {J : ℕ} (t : ℤ) {coeffs : List ℤ}
    (hdeg : (ofCoeffList coeffs).natDegree < J) :
    ofCoeffList (taylorShiftZJet J t coeffs) = Polynomial.taylor t (ofCoeffList coeffs) := by
  rw [taylorShiftZJet_eq_coeffsBelow]
  exact ofCoeffList_coeffsBelow (by rwa [natDegree_taylor])

/-- Horner `ℓ₁`-norm bound for `taylorShiftZJet`. -/
theorem polyNorm1_taylorShiftZJet_le (J : ℕ) (t : ℤ) (coeffs : List ℤ) :
    polyNorm1 (taylorShiftZJet J t coeffs) ≤
      polyNorm1 coeffs * (t.natAbs + 1) ^ coeffs.length := by
  simpa only [taylorShiftZJet, polyNorm1_reverse, List.length_reverse] using
    (foldl_hornerShiftStep_bounds J t coeffs.reverse).2

/-- Entry bit-length bound for `taylorShiftZJet` under `encIntBin`. -/
theorem length_encIntBin_mem_taylorShiftZJet_le {J : ℕ} {t : ℤ} {coeffs : List ℤ} {z : ℤ}
    (hz : z ∈ taylorShiftZJet J t coeffs) :
    (encIntBin z).length ≤ (polyNorm1 coeffs).size + coeffs.length * (t.natAbs + 1).size + 2 := by
  refine length_encIntBin_le_of_natAbs_le ?_
  have := (natAbs_mem_le_polyNorm1 hz).trans (polyNorm1_taylorShiftZJet_le J t coeffs)
  nat_log

/-! ### 2. Affine-Taylor variable `z`-jet evaluation (`evalAffineInputZJet`) -/

/-- Assembles a length-`J` 1D `z`-jet from `base` (`j = 0`) and `corrJet` (`1 ≤ j < J`). -/
@[expose] def combineAffineInputZJet (J : ℕ) (base : ℤ) (corrJet : List ℤ) : List ℤ :=
  if J = 0 then [] else base :: (truncZJet J corrJet).drop 1

/-- Evaluates the scalar baseline `⟨d_den P⃗_{f,v}(t), x⟩` at `t`
([OpenAI2026ETH], §3.4 eq. (3.7) and Appendix B.2; missing `x` bits default to `false`). -/
@[expose] def evalBaselineAt (t : ℤ) (rowCoeffs : List (List ℤ)) (x : List Bool) : ℤ :=
  ((List.range rowCoeffs.length).map fun u =>
    if x.getD u false then (taylorShiftZJet 1 t (rowCoeffs.getD u [])).getD 0 0 else 0).sum

/-- Evaluates the length-`J` zero-constant Taylor-correction `z`-jet
`⟨d_den (P⃗_{f,v}(t + z) - P⃗_{f,v}(t)), 1_U⟩ mod z^J`
([OpenAI2026ETH], §3.4 eq. (3.7) and Appendix B.2; missing `U` bits default to `false`). -/
@[expose] def evalTaylorCorrectionZJet (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ)) (U : List Bool) :
    List ℤ :=
  let uJets := (List.range rowCoeffs.length).map fun u =>
    if U.getD u false then combineAffineInputZJet J 0 (taylorShiftZJet J t (rowCoeffs.getD u []))
    else truncZJet J []
  (List.range J).map fun j => (uJets.map fun q => q.getD j 0).sum

/-- Evaluates the length-`J` homogenized affine-Taylor input `z`-jet `d_den θ_{f,v}`
([OpenAI2026ETH], §3.4 eq. (3.7) and Appendix B.2). -/
@[expose] def evalAffineInputZJet (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    List ℤ :=
  combineAffineInputZJet J (evalBaselineAt t rowCoeffs x) (evalTaylorCorrectionZJet J t rowCoeffs U)

/-- Materialized `rowsCoeffs.length × J` table of homogenized affine-Taylor variable `z`-jets. -/
@[expose] def evalAffineInputZJetTable (J : ℕ) (t : ℤ) (rowsCoeffs : List (List (List ℤ)))
    (U x : List Bool) : List (List ℤ) :=
  rowsCoeffs.map fun rowCoeffs => evalAffineInputZJet J t rowCoeffs U x

/-- `combineAffineInputZJet J base corrJet` has exact length `J`. -/
@[simp] theorem length_combineAffineInputZJet (J : ℕ) (base : ℤ) (corrJet : List ℤ) :
    (combineAffineInputZJet J base corrJet).length = J := by
  unfold combineAffineInputZJet
  split_ifs with hJ
  · simp only [List.length_nil, hJ]
  · simp only [List.length_cons, List.length_drop, length_truncZJet]
    omega

/-- Entry `j < J` of `combineAffineInputZJet` is `base` at `0` and `corrJet.getD j 0` for `j > 0`.
-/
theorem getD_combineAffineInputZJet_of_lt {J j : ℕ} (hj : j < J) (base : ℤ) (corrJet : List ℤ) :
    (combineAffineInputZJet J base corrJet).getD j 0 =
      if j = 0 then base else corrJet.getD j 0 := by
  have hJ : J ≠ 0 := by omega
  cases j with
  | zero => simp only [combineAffineInputZJet, hJ, ↓reduceIte, List.getD_cons_zero]
  | succ k =>
    simp only [combineAffineInputZJet, hJ, ↓reduceIte, List.getD_cons_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [List.getD_eq_getElem?_getD (l := (truncZJet J corrJet).drop 1), List.getElem?_drop,
      Nat.add_comm 1 k, ← List.getD_eq_getElem?_getD, getD_truncZJet_of_lt hj]

/-- `evalBaselineAt t rowCoeffs x` equals the polynomial baseline sum at `t`. -/
theorem evalBaselineAt_eq_sum (t : ℤ) (rowCoeffs : List (List ℤ)) (x : List Bool) :
    evalBaselineAt t rowCoeffs x =
      ∑ i : Fin rowCoeffs.length,
        (ofCoeffList (rowCoeffs.getD i [])).eval t * bitVal ℤ (x.getD i false) := by
  unfold evalBaselineAt
  rw [List.sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_taylorShiftZJet_of_lt Nat.zero_lt_one, Polynomial.taylor_coeff_zero]
  cases x.getD i false <;> simp [Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true]

/-- At `t = 0`, `evalBaselineAt 0 rowCoeffs x` sums the constant entries selected by `x`. -/
theorem evalBaselineAt_zero (rowCoeffs : List (List ℤ)) (x : List Bool) :
    evalBaselineAt 0 rowCoeffs x =
      ∑ i : Fin rowCoeffs.length, rowEntry rowCoeffs i 0 * bitVal ℤ (x.getD i false) := by
  rw [evalBaselineAt_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_ofCoeffList, rowEntry]

/-- `evalTaylorCorrectionZJet` has exact length `J`. -/
@[simp] theorem length_evalTaylorCorrectionZJet (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ))
    (U : List Bool) : (evalTaylorCorrectionZJet J t rowCoeffs U).length = J := by
  simp only [evalTaylorCorrectionZJet, List.length_map, List.length_range]

/-- Entrywise specification of `evalTaylorCorrectionZJet` for `j < J`. -/
theorem getD_evalTaylorCorrectionZJet_of_lt {J j : ℕ} (hj : j < J) (t : ℤ)
    (rowCoeffs : List (List ℤ)) (U : List Bool) :
    (evalTaylorCorrectionZJet J t rowCoeffs U).getD j 0 =
      if j = 0 then 0
      else ∑ i : Fin rowCoeffs.length,
        bitVal ℤ (U.getD i false) *
          (Polynomial.taylor t (ofCoeffList (rowCoeffs.getD i []))).coeff j := by
  unfold evalTaylorCorrectionZJet
  rw [List.getD_map_range _ 0 hj, List.map_map, List.sum_map_range]
  split_ifs with hj0
  · subst hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [Function.comp_apply]
    cases U.getD i false <;>
      simp only [Bool.false_eq_true, ↓reduceIte,
        getD_truncZJet_of_lt hj, List.getD_nil, getD_combineAffineInputZJet_of_lt hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    cases U.getD i false <;>
      simp only [Bool.false_eq_true, ↓reduceIte,
        getD_truncZJet_of_lt hj, List.getD_nil, getD_combineAffineInputZJet_of_lt hj, hj0,
        getD_taylorShiftZJet_of_lt hj, Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true,
        zero_mul, one_mul]

/-- `evalAffineInputZJet` returns a `z`-jet of exact length `J`. -/
@[simp] theorem length_evalAffineInputZJet (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ))
    (U x : List Bool) :
    (evalAffineInputZJet J t rowCoeffs U x).length = J :=
  length_combineAffineInputZJet J _ _

/-- `evalAffineInputZJetTable` has length `rowsCoeffs.length`. -/
@[simp] theorem length_evalAffineInputZJetTable (J : ℕ) (t : ℤ)
    (rowsCoeffs : List (List (List ℤ))) (U x : List Bool) :
    (evalAffineInputZJetTable J t rowsCoeffs U x).length = rowsCoeffs.length := by
  simp only [evalAffineInputZJetTable, List.length_map]

/-- `evalAffineInputZJetTable` has rectangular shape `rowsCoeffs.length × J`. -/
theorem isTableShape_evalAffineInputZJetTable (J : ℕ) (t : ℤ)
    (rowsCoeffs : List (List (List ℤ))) (U x : List Bool) :
    IsTableShape rowsCoeffs.length J (evalAffineInputZJetTable J t rowsCoeffs U x) := by
  refine ⟨length_evalAffineInputZJetTable J t rowsCoeffs U x, fun q hq => ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact length_evalAffineInputZJet J t r U x

private lemma evalAffineInputZJet_nil (J : ℕ) (t : ℤ) (U x : List Bool) :
    evalAffineInputZJet J t [] U x = truncZJet J [] := by
  refine List.ext_getElem (by simp) fun j hj hj2 => ?_
  have hjlt : j < J := by simpa using hj
  rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hj2,
    getD_truncZJet_of_lt hjlt, List.getD_nil, evalAffineInputZJet,
    getD_combineAffineInputZJet_of_lt hjlt]
  split_ifs with hj0
  · simp [evalBaselineAt]
  · rw [getD_evalTaylorCorrectionZJet_of_lt hjlt]
    simp [hj0]

/-- Truncating row `v` of `evalAffineInputZJetTable` to length `J` agrees with
`evalAffineInputZJet J t (rowsCoeffs.getD v []) U x` at every `v : ℕ`. -/
theorem truncZJet_getD_evalAffineInputZJetTable (J : ℕ) (t : ℤ)
    (rowsCoeffs : List (List (List ℤ))) (U x : List Bool) (v : ℕ) :
    truncZJet J ((evalAffineInputZJetTable J t rowsCoeffs U x).getD v []) =
      evalAffineInputZJet J t (rowsCoeffs.getD v []) U x := by
  by_cases hv : v < rowsCoeffs.length
  · have hv' : v < (evalAffineInputZJetTable J t rowsCoeffs U x).length := by
      simpa only [length_evalAffineInputZJetTable] using hv
    rw [List.getD_eq_getElem _ [] hv', List.getD_eq_getElem _ [] hv]
    simp only [evalAffineInputZJetTable, List.getElem_map]
    refine List.ext_getElem (by simp only [length_truncZJet, length_evalAffineInputZJet])
      fun j hj hj2 => ?_
    have hjlt : j < J := by simpa only [length_truncZJet] using hj
    rw [← List.getD_eq_getElem _ 0 hj, getD_truncZJet_of_lt hjlt, List.getD_eq_getElem _ 0 hj2]
  · rw [List.getD_eq_default _ _ (by rw [length_evalAffineInputZJetTable]; omega),
      List.getD_eq_default rowsCoeffs [] (by omega), evalAffineInputZJet_nil]

/-- Entry `(v, j)` (`j < J`) of `evalAffineInputZJetTable` agrees with `evalAffineInputZJet`. -/
theorem rowEntry_evalAffineInputZJetTable_of_lt {J j : ℕ} (hj : j < J) (t : ℤ)
    (rowsCoeffs : List (List (List ℤ))) (U x : List Bool) (v : ℕ) :
    rowEntry (evalAffineInputZJetTable J t rowsCoeffs U x) v j =
      (evalAffineInputZJet J t (rowsCoeffs.getD v []) U x).getD j 0 := by
  rw [rowEntry, ← getD_truncZJet_of_lt hj, truncZJet_getD_evalAffineInputZJetTable]

/-- `evalAffineInputZJetTable` agrees with `Cslib.tabulateTable` on `rowsCoeffs.length × J`. -/
theorem evalAffineInputZJetTable_eq_tabulateTable (J : ℕ) (t : ℤ)
    (rowsCoeffs : List (List (List ℤ))) (U x : List Bool) :
    evalAffineInputZJetTable J t rowsCoeffs U x =
      tabulateTable rowsCoeffs.length J
        (fun v j => (evalAffineInputZJet J t (rowsCoeffs.getD v []) U x).getD j 0) :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_evalAffineInputZJetTable J t rowsCoeffs U x)
    (isTableShape_tabulateTable _ J _) fun v hv j hj => by
      rw [rowEntry_evalAffineInputZJetTable_of_lt hj, rowEntry_tabulateTable_of_lt _ hv hj]

/-- **Refinement of `evalAffineInputZJet` to `Cslib.AffineTaylor.affineInput` over `Fin n`**
([OpenAI2026ETH], §3.4 eq. (3.7) and Appendix B.2) for `rowCoeffs.length ≤ n` and `j < J`. -/
theorem getD_evalAffineInputZJet_eq_coeff_affineInput_fin {J n j : ℕ} (hj : j < J) (t : ℤ)
    {rowCoeffs : List (List ℤ)} (hlen : rowCoeffs.length ≤ n) (U x : List Bool) :
    (evalAffineInputZJet J t rowCoeffs U x).getD j 0 =
      ((Cslib.AffineTaylor.affineInput
          (fun i : Fin n => ofCoeffList (rowCoeffs.getD i []))
          t (fun i : Fin n => x.getD i false)).map
        (MvPolynomial.eval fun i : Fin n => bitVal ℤ (U.getD i false))).coeff j := by
  let P (u : ℕ) : ℤ[X] := ofCoeffList (rowCoeffs.getD u [])
  let term (u : ℕ) : ℤ[X] :=
    C (bitVal ℤ (U.getD u false)) * (Polynomial.taylor t (P u) - C ((P u).eval t))
  rw [Cslib.AffineTaylor.map_eval_affineInput, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, evalAffineInputZJet, getD_combineAffineInputZJet_of_lt hj]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, Polynomial.coeff_C_zero]
    have hcorr : ∑ i : Fin n, (term i).coeff 0 = 0 := Finset.sum_eq_zero fun i _ => by
      simp only [term, Polynomial.coeff_C_mul, Cslib.AffineTaylor.coeff_zero_taylor_sub_C_eval,
        mul_zero]
    let b (u : ℕ) : ℤ := (P u).eval t * bitVal ℤ (x.getD u false)
    rw [hcorr, add_zero, evalBaselineAt_eq_sum, Fin.sum_univ_eq_sum_range b _,
      Fin.sum_univ_eq_sum_range b n]
    refine Finset.sum_subset (Finset.range_mono hlen) fun u _ hu => ?_
    have hge : rowCoeffs.length ≤ u := by simpa only [Finset.mem_range, not_lt] using hu
    simp only [b, P, List.getD_eq_default rowCoeffs [] hge, ofCoeffList_nil, eval_zero, zero_mul]
  · simp only [hj0, ↓reduceIte, Polynomial.coeff_C_of_ne_zero hj0, zero_add,
      getD_evalTaylorCorrectionZJet_of_lt hj]
    let c (u : ℕ) : ℤ := bitVal ℤ (U.getD u false) * (Polynomial.taylor t (P u)).coeff j
    rw [Fin.sum_univ_eq_sum_range c rowCoeffs.length,
      Fin.sum_univ_eq_sum_range (fun u => (term u).coeff j) n,
      Finset.sum_congr rfl fun u (_ : u ∈ Finset.range rowCoeffs.length) =>
        show c u = (term u).coeff j by
          simp only [c, term, Polynomial.coeff_C_mul, coeff_sub,
            Polynomial.coeff_C_of_ne_zero hj0, sub_zero]]
    refine Finset.sum_subset (Finset.range_mono hlen) fun u _ hu => ?_
    have hge : rowCoeffs.length ≤ u := by simpa only [Finset.mem_range, not_lt] using hu
    simp only [term, P, List.getD_eq_default rowCoeffs [] hge, ofCoeffList_nil, eval_zero,
      map_zero, sub_self, mul_zero, coeff_zero]

/-- **Entrywise specification of `evalAffineInputZJet` against `Cslib.AffineTaylor.affineInput`**
over `Fin rowCoeffs.length` for `j < J`. -/
theorem getD_evalAffineInputZJet_eq_coeff_affineInput {J j : ℕ} (hj : j < J) (t : ℤ)
    (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    (evalAffineInputZJet J t rowCoeffs U x).getD j 0 =
      ((Cslib.AffineTaylor.affineInput
          (fun i : Fin rowCoeffs.length => ofCoeffList (rowCoeffs.getD i []))
          t (fun i : Fin rowCoeffs.length => x.getD i false)).map
        (MvPolynomial.eval fun i : Fin rowCoeffs.length => bitVal ℤ (U.getD i false))).coeff j :=
  getD_evalAffineInputZJet_eq_coeff_affineInput_fin hj t le_rfl U x

/-- **Table entry specification of `evalAffineInputZJetTable` against
`Cslib.AffineTaylor.affineInput`** over `Fin n` (`∀ r ∈ rowsCoeffs, r.length ≤ n`) for `j < J`. -/
theorem rowEntry_evalAffineInputZJetTable_eq_coeff_affineInput {J n j : ℕ} (hj : j < J) (t : ℤ)
    {rowsCoeffs : List (List (List ℤ))} (hrows : ∀ r ∈ rowsCoeffs, r.length ≤ n)
    (U x : List Bool) (v : ℕ) :
    rowEntry (evalAffineInputZJetTable J t rowsCoeffs U x) v j =
      ((Cslib.AffineTaylor.affineInput
          (fun i : Fin n => ofCoeffList ((rowsCoeffs.getD v []).getD i []))
          t (fun i : Fin n => x.getD i false)).map
        (MvPolynomial.eval fun i : Fin n => bitVal ℤ (U.getD i false))).coeff j := by
  have hlen : (rowsCoeffs.getD v []).length ≤ n := by grind
  rw [rowEntry_evalAffineInputZJetTable_of_lt hj]
  exact getD_evalAffineInputZJet_eq_coeff_affineInput_fin hj t hlen U x

/-- At `j = 0` (`1 ≤ J`), `evalAffineInputZJet` evaluates to `evalBaselineAt t rowCoeffs x`. -/
theorem getD_zero_evalAffineInputZJet {J : ℕ} (hJ : 1 ≤ J) (t : ℤ)
    (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    (evalAffineInputZJet J t rowCoeffs U x).getD 0 0 = evalBaselineAt t rowCoeffs x := by
  simpa only [evalAffineInputZJet, ↓reduceIte] using
    getD_combineAffineInputZJet_of_lt (by omega : 0 < J) (evalBaselineAt t rowCoeffs x)
      (evalTaylorCorrectionZJet J t rowCoeffs U)

/-- At `t = 0` and `j = 0` (`1 ≤ J`), `evalAffineInputZJet J 0 rowCoeffs U x` sums the constant
entries selected by `x`. -/
theorem getD_zero_evalAffineInputZJet_zero {J : ℕ} (hJ : 1 ≤ J)
    (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    (evalAffineInputZJet J 0 rowCoeffs U x).getD 0 0 =
      ∑ i : Fin rowCoeffs.length, rowEntry rowCoeffs i 0 * bitVal ℤ (x.getD i false) :=
  (getD_zero_evalAffineInputZJet hJ 0 rowCoeffs U x).trans (evalBaselineAt_zero rowCoeffs x)

/-- At `t = 0, j = 0` (`1 ≤ J`), a unit row restoring coordinate `w` at scale `dDen` evaluates to
`dDen * bitVal ℤ (x.getD w false)` regardless of `U`. -/
theorem getD_zero_evalAffineInputZJet_of_unit_row {J w : ℕ} (hJ : 1 ≤ J) (dDen : ℤ)
    {rowCoeffs : List (List ℤ)} (hw : w < rowCoeffs.length)
    (hunit : ∀ u < rowCoeffs.length, rowEntry rowCoeffs u 0 = if u = w then dDen else 0)
    (U x : List Bool) :
    (evalAffineInputZJet J 0 rowCoeffs U x).getD 0 0 = dDen * bitVal ℤ (x.getD w false) := by
  let f (u : ℕ) : ℤ := rowEntry rowCoeffs u 0 * bitVal ℤ (x.getD u false)
  rw [getD_zero_evalAffineInputZJet_zero hJ, Fin.sum_univ_eq_sum_range f rowCoeffs.length,
    Finset.sum_congr rfl fun u hu =>
      show f u = if u = w then dDen * bitVal ℤ (x.getD w false) else 0 by
        dsimp only [f]
        rw [hunit u (Finset.mem_range.mp hu)]
        split_ifs with huw
        · subst huw
          rfl
        · exact zero_mul _,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hw)]

private lemma polyNorm1_eq_sum_range_getD (l : List ℤ) :
    polyNorm1 l = ∑ j ∈ Finset.range l.length, (l.getD j 0).natAbs :=
  (List.sum_range_getD_eq_sum_map l 0 Int.natAbs).symm

private lemma natAbs_getD_evalAffineInputZJet_le {J j : ℕ} (hj : j < J) (t : ℤ)
    (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    ((evalAffineInputZJet J t rowCoeffs U x).getD j 0).natAbs ≤
      ∑ i : Fin rowCoeffs.length,
        ((taylorShiftZJet J t (rowCoeffs.getD i [])).getD j 0).natAbs := by
  rw [evalAffineInputZJet, getD_combineAffineInputZJet_of_lt hj]
  split_ifs with hj0
  · subst hj0
    rw [evalBaselineAt_eq_sum]
    refine (Finset.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← Polynomial.taylor_coeff_zero, ← getD_taylorShiftZJet_of_lt hj]
    cases x.getD i false <;> simp [Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true]
  · rw [getD_evalTaylorCorrectionZJet_of_lt hj, ite_eq_right hj0]
    refine (Finset.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← getD_taylorShiftZJet_of_lt hj]
    cases U.getD i false <;> simp [Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true]

/-- Coordinatewise shifted-norm bound for `evalAffineInputZJet`. -/
theorem polyNorm1_evalAffineInputZJet_le_sum_taylorShiftZJet (J : ℕ) (t : ℤ)
    (rowCoeffs : List (List ℤ)) (U x : List Bool) :
    polyNorm1 (evalAffineInputZJet J t rowCoeffs U x) ≤
      (rowCoeffs.map fun c => polyNorm1 (taylorShiftZJet J t c)).sum := by
  rw [polyNorm1_eq_sum_range_getD, length_evalAffineInputZJet]
  refine (Finset.sum_le_sum fun j hj =>
    natAbs_getD_evalAffineInputZJet_le (Finset.mem_range.mp hj) t rowCoeffs U x).trans_eq ?_
  rw [Finset.sum_comm, ← List.sum_range_getD_eq_sum_map rowCoeffs [],
    ← Fin.sum_univ_eq_sum_range (fun i => polyNorm1 (taylorShiftZJet J t (rowCoeffs.getD i [])))]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [polyNorm1_eq_sum_range_getD (taylorShiftZJet J t _),
      length_taylorShiftZJet]

/-- **Appendix B.2 `B_0`-style `ℓ₁`-norm bound for `evalAffineInputZJet`** ([OpenAI2026ETH],
Appendix B.2, p. 48) via `polyNorm1_taylorShiftZJet_le`. -/
theorem polyNorm1_evalAffineInputZJet_le (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ))
    (U x : List Bool) :
    polyNorm1 (evalAffineInputZJet J t rowCoeffs U x) ≤
      (rowCoeffs.map fun c => polyNorm1 c * (t.natAbs + 1) ^ c.length).sum :=
  (polyNorm1_evalAffineInputZJet_le_sum_taylorShiftZJet J t rowCoeffs U x).trans
    (List.sum_le_sum fun c _ => polyNorm1_taylorShiftZJet_le J t c)

/-- **Appendix B.2 `ℓ₁`-norm bound for `evalTaylorCorrectionZJet`**. -/
theorem polyNorm1_evalTaylorCorrectionZJet_le (J : ℕ) (t : ℤ) (rowCoeffs : List (List ℤ))
    (U : List Bool) :
    polyNorm1 (evalTaylorCorrectionZJet J t rowCoeffs U) ≤
      (rowCoeffs.map fun c => polyNorm1 c * (t.natAbs + 1) ^ c.length).sum := by
  have heq : evalTaylorCorrectionZJet J t rowCoeffs U = evalAffineInputZJet J t rowCoeffs U [] :=
    List.ext_getElem (by simp)
      fun j hj hj2 => by
      have hjlt : j < J := by simpa using hj
      rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hj2, evalAffineInputZJet,
        getD_combineAffineInputZJet_of_lt hjlt]
      split_ifs with hj0
      · subst hj0
        rw [getD_evalTaylorCorrectionZJet_of_lt hjlt]
        simp [evalBaselineAt_eq_sum, Cslib.BitString.bitVal_false]
      · rfl
  simpa only [heq] using polyNorm1_evalAffineInputZJet_le J t rowCoeffs U []

/-- Every row `q ∈ evalAffineInputZJetTable J t rowsCoeffs U x` satisfies
`polyNorm1 (truncZJet J q) ≤ B₀` and `polyNorm1 q ≤ B₀` under rowwise Horner bound `B₀`. -/
theorem polyNorm1_truncZJet_mem_evalAffineInputZJetTable_le {J B₀ : ℕ} {t : ℤ}
    {rowsCoeffs : List (List (List ℤ))}
    (hrows : ∀ rowCoeffs ∈ rowsCoeffs,
      (rowCoeffs.map fun c => polyNorm1 c * (t.natAbs + 1) ^ c.length).sum ≤ B₀)
    (U x : List Bool) {q : List ℤ} (hq : q ∈ evalAffineInputZJetTable J t rowsCoeffs U x) :
    polyNorm1 (truncZJet J q) ≤ B₀ ∧ polyNorm1 q ≤ B₀ := by
  obtain ⟨rowCoeffs, hr, rfl⟩ := List.mem_map.mp hq
  have h1 := (polyNorm1_evalAffineInputZJet_le J t rowCoeffs U x).trans (hrows rowCoeffs hr)
  exact ⟨(polyNorm1_truncZJet J _).trans_le ((polyNorm1_take_le _ J).trans h1), h1⟩

end Cslib

/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Centered Lifts, Reduction Kernel, and Nearest-Integer Scaling

Coefficientwise facts about reduction `castPoly : Negacyclic ℤ d →+* Negacyclic (ZMod q) d` and
rational polynomial scaling shared by the RLWE schemes (BFV, CKKS, and their evaluators):

1. **Centered lift** (`centerLiftPoly`, `castPoly_centerLiftPoly`, `abs_centerLiftPoly_le`,
   `two_mul_abs_centerLiftPoly_le`, `centerLiftPoly_castPoly_eq`,
   `CKKS.centerLiftPoly_castPoly_eq_of_real`): the coefficientwise `ZMod.valMinAbs` lift (mapping
   into `(-q/2, q/2]` when `q ≠ 0`, and equal to the identity when `q = 0`), which reduces back to
   its argument, has coefficients of magnitude at most `q / 2` (for `[NeZero q]`), and inverts
   `castPoly` on integer polynomials with `2 * |v_i| < q` (or `|v_i| < q / 2` over `ℝ`).
2. **Kernel of `castPoly`** (`exists_quot_of_castPoly_eq`, `quot_coeff_eq`): two integer polynomials
   with the same reduction modulo `m` differ by `m` times an integer polynomial, and `quot_coeff_eq`
   extracts the coefficientwise difference equation.
3. **Nearest-integer rational scaling** (`roundScalePoly`, `coeffs_roundScalePoly`,
   `two_mul_abs_roundScalePoly_error_le`, `abs_scale_real_le`, `abs_roundScalePoly_sub_le`,
   `abs_int_le_ediv_of_real_bound`, `abs_roundScalePoly_le`): coefficientwise
   `round ((t : ℚ) / q * _)` on `Negacyclic ℤ d`, its `q / 2` scaled rounding-error bound, and
   derived real/integer coefficient bounds.

## Scope

Deterministic coefficient arithmetic only; no sampling or security statements. No primary-source
theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.centerLiftPoly`: centered integer lift of a polynomial over `ZMod q`.
* `Cslib.Crypto.RLWE.roundScalePoly`: coefficientwise nearest-integer scaling
  `p ↦ round ((t : ℚ) / q * p)` on `Negacyclic ℤ d`.

## Main results

* `Cslib.Crypto.RLWE.castPoly_centerLiftPoly`, `Cslib.Crypto.RLWE.abs_centerLiftPoly_le`,
  `Cslib.Crypto.RLWE.two_mul_abs_centerLiftPoly_le`,
  `Cslib.Crypto.RLWE.centerLiftPoly_castPoly_eq`,
  `Cslib.Crypto.RLWE.CKKS.centerLiftPoly_castPoly_eq_of_real`: round trip, coefficient bounds,
  and no-wrap inverse of the centered lift.
* `Cslib.Crypto.RLWE.exists_quot_of_castPoly_eq`, `Cslib.Crypto.RLWE.quot_coeff_eq`: equal
  reductions differ by a multiple of the modulus, with coefficientwise difference equation.
* `Cslib.Crypto.RLWE.coeffs_roundScalePoly`,
  `Cslib.Crypto.RLWE.two_mul_abs_roundScalePoly_error_le`,
  `Cslib.Crypto.RLWE.abs_roundScalePoly_sub_le`, `Cslib.Crypto.RLWE.abs_roundScalePoly_le`:
  coefficient specification, scaled rounding-error bound, and real/integer bounds for
  `roundScalePoly`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-- Coefficientwise centered integer lift of a polynomial in `Negacyclic (ZMod q) d` (mapping into
`(-q/2, q/2]` when `q ≠ 0`, and equal to the identity when `q = 0`). -/
@[expose] def centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (p.coeffs i).valMinAbs

@[simp] theorem coeffs_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) (i : Fin d) :
    (centerLiftPoly p).coeffs i = (p.coeffs i).valMinAbs := rfl

/-- Reducing `centerLiftPoly p` modulo `q` recovers `p`. -/
@[simp] theorem castPoly_centerLiftPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    castPoly (q := q) (centerLiftPoly p) = p := by
  ext i
  simp [centerLiftPoly]

/-- Every coefficient of `centerLiftPoly p` has magnitude at most `q / 2`. -/
theorem abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) (i : Fin d) :
    |(centerLiftPoly p).coeffs i| ≤ (q / 2 : ℕ) := by
  rw [coeffs_centerLiftPoly, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (p.coeffs i))

/-- Doubled coefficient bound for `centerLiftPoly`: `2 * |(centerLiftPoly p).coeffs i| ≤ q`. -/
theorem two_mul_abs_centerLiftPoly_le {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d)
    (i : Fin d) : 2 * |(centerLiftPoly p).coeffs i| ≤ (q : ℤ) :=
  (mul_le_mul_of_nonneg_left (abs_centerLiftPoly_le p i) zero_le_two).trans
    (by exact_mod_cast Nat.mul_div_le q 2)

/-- No-wrap recovery of an integer polynomial from its reduction modulo `q`: if every coefficient
satisfies `2 * |v.coeffs i| < q`, then `centerLiftPoly (castPoly v) = v`. -/
theorem centerLiftPoly_castPoly_eq {d q : ℕ} {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, 2 * |v.coeffs i| < (q : ℤ)) :
    centerLiftPoly (castPoly (q := q) v) = v := by
  ext i
  simp only [coeffs_centerLiftPoly, coeffs_mapPoly, eq_intCast]
  exact Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (hv i)

/-- Real-guard form of `centerLiftPoly_castPoly_eq`: if `∀ i, |(v.coeffs i : ℝ)| < q / 2`,
then `centerLiftPoly (castPoly v) = v`. -/
theorem CKKS.centerLiftPoly_castPoly_eq_of_real {d q : ℕ} {v : Negacyclic ℤ d}
    (hv : ∀ i : Fin d, |(v.coeffs i : ℝ)| < (q : ℝ) / 2) :
    centerLiftPoly (castPoly (q := q) v) = v :=
  centerLiftPoly_castPoly_eq fun i => by
    exact_mod_cast (show (2 : ℝ) * |(v.coeffs i : ℝ)| < q by linarith [hv i])

/-- Two integer polynomials with equal reductions modulo `m` differ by a multiple of `m`. -/
theorem exists_quot_of_castPoly_eq {d : ℕ} (m : ℕ) (p₁ p₂ : Negacyclic ℤ d)
    (h : castPoly (q := m) p₁ = castPoly (q := m) p₂) :
    ∃ K : Negacyclic ℤ d, p₁ = p₂ + (m : ℤ) • K := by
  have hdvd : ∀ i : Fin d, (m : ℤ) ∣ (p₁ - p₂).coeffs i := fun i => by
    have hi := congrArg (fun p : Negacyclic (ZMod m) d => p.coeffs i) (sub_eq_zero.mpr h)
    rw [← map_sub] at hi
    simp only [coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_zero, Pi.zero_apply] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hi
  refine ⟨Negacyclic.ofCoeffs fun i => (p₁ - p₂).coeffs i / (m : ℤ), ?_⟩
  ext i
  have hmul := Int.mul_ediv_cancel' (hdvd i)
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  linarith

/-- Coefficient equation extracted from `p₁ = p₂ + (m : ℤ) • K`:
`(m : ℤ) * K.coeffs i = p₁.coeffs i - p₂.coeffs i`. -/
theorem quot_coeff_eq {d : ℕ} {m : ℕ} {p₁ p₂ K : Negacyclic ℤ d}
    (h : p₁ = p₂ + (m : ℤ) • K) (i : Fin d) :
    (m : ℤ) * K.coeffs i = p₁.coeffs i - p₂.coeffs i := by
  have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) h
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi
  linarith

/-- Coefficientwise nearest-integer scaling `p ↦ round ((t : ℚ) / q * p)` on `Negacyclic ℤ d`. -/
@[expose] def roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ))

@[simp] theorem coeffs_roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (roundScalePoly t q p).coeffs i = round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ)) := rfl

/-- Coefficientwise rounding error of `roundScalePoly`:
`2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ q`. -/
theorem two_mul_abs_roundScalePoly_error_le {d q : ℕ} (hq : 0 < q) (t : ℕ)
    (C : Negacyclic ℤ d) (i : Fin d) :
    2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ (q : ℤ) := by
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_roundScalePoly,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have h1 := mul_le_mul_of_nonneg_left (abs_sub_round ((t : ℚ) / q * (C.coeffs i : ℚ)))
    (by positivity : (0 : ℚ) ≤ 2 * q)
  have h2 : (q : ℚ) * |(t : ℚ) / q * (C.coeffs i : ℚ) -
      round ((t : ℚ) / q * (C.coeffs i : ℚ))| =
      |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) - (t : ℤ) * C.coeffs i : ℚ)| := by
    rw [abs_sub_comm, ← abs_of_pos hq_pos, ← abs_mul]
    congr 1
    rw [abs_of_pos hq_pos, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
    push_cast
    ring
  exact_mod_cast (show 2 * |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) -
      (t : ℤ) * C.coeffs i : ℚ)| ≤ q by linarith)

/-- Real scaling preserves integer magnitude bounds: if `|z| ≤ M`, then
`|(q' / q) * z| ≤ (q' / q) * M`. -/
theorem abs_scale_real_le {q q' M : ℕ} {z : ℤ} (hz : |z| ≤ (M : ℤ)) :
    |((q' : ℝ) / (q : ℝ)) * (z : ℝ)| ≤ ((q' : ℝ) / (q : ℝ)) * (M : ℝ) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (by positivity)

/-- Real coefficientwise rounding error of `roundScalePoly`: each coefficient of
`roundScalePoly q' q p` lies within `1 / 2` of `(q' / q) * p`. -/
theorem abs_roundScalePoly_sub_le {d q : ℕ} (hq : 0 < q) (q' : ℕ) (p : Negacyclic ℤ d)
    (i : Fin d) :
    |((roundScalePoly q' q p).coeffs i : ℝ) -
      ((q' : ℝ) / (q : ℝ)) * (p.coeffs i : ℝ)| ≤ 1 / 2 := by
  have herr : 2 * |(q : ℤ) * (roundScalePoly q' q p).coeffs i - (q' : ℤ) * p.coeffs i| ≤
      (q : ℤ) := by
    simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] using two_mul_abs_roundScalePoly_error_le hq q' p i
  have herrR : 2 * |(q : ℝ) * ((roundScalePoly q' q p).coeffs i : ℝ) -
      (q' : ℝ) * (p.coeffs i : ℝ)| ≤ (q : ℝ) := by exact_mod_cast herr
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [show (q : ℝ) * ((roundScalePoly q' q p).coeffs i : ℝ) - (q' : ℝ) * (p.coeffs i : ℝ) =
      (q : ℝ) * (((roundScalePoly q' q p).coeffs i : ℝ) -
        ((q' : ℝ) / (q : ℝ)) * (p.coeffs i : ℝ)) by field_simp,
    abs_mul, abs_of_pos hqR] at herrR
  nlinarith

/-- Convert a real upper bound `|z| ≤ num / (2 * q)` into the integer floor bound
`|z| ≤ num / (2 * q)`. -/
theorem abs_int_le_ediv_of_real_bound {q num : ℕ} {z : ℤ} (hq : 0 < q)
    (h : |(z : ℝ)| ≤ (num : ℝ) / (2 * (q : ℝ))) :
    |z| ≤ ((num / (2 * q) : ℕ) : ℤ) := by
  have hmulR : (2 * (q : ℝ)) * |(z : ℝ)| ≤ (num : ℝ) :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hmulZ : |z| * (2 * (q : ℤ)) ≤ (num : ℤ) := by
    rw [mul_comm]
    exact_mod_cast hmulR
  exact ((Int.le_ediv_iff_mul_le (by omega)).mpr hmulZ).trans_eq (Int.natCast_ediv _ _).symm

/-- Coefficientwise magnitude bound for `roundScalePoly`: if `|p_i| ≤ M`, then
`|(roundScalePoly q' q p)_i| ≤ (2 * q' * M + q) / (2 * q)`. -/
theorem abs_roundScalePoly_le {d q' q M : ℕ} (hq : 0 < q) {p : Negacyclic ℤ d} (i : Fin d)
    (hp : |p.coeffs i| ≤ (M : ℤ)) :
    |(roundScalePoly q' q p).coeffs i| ≤ (((2 * q' * M + q) / (2 * q) : ℕ) : ℤ) := by
  have herr := two_mul_abs_roundScalePoly_error_le hq q' p i
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at herr
  have htri := abs_sub_abs_le_abs_sub ((q : ℤ) * (roundScalePoly q' q p).coeffs i)
    ((q' : ℤ) * p.coeffs i)
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq), abs_mul,
    abs_of_nonneg (Int.natCast_nonneg q')] at htri
  have hz : (q' : ℤ) * |p.coeffs i| ≤ (q' : ℤ) * (M : ℤ) :=
    mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg q')
  have hmul : |(roundScalePoly q' q p).coeffs i| * ((2 * q : ℕ) : ℤ) ≤
      ((2 * q' * M + q : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact ((Int.le_ediv_iff_mul_le (by omega)).mpr hmul).trans_eq (Int.natCast_ediv _ _).symm

end Cslib.Crypto.RLWE

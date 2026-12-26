/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.JetArray
public import CslibFrontier.Computability.PolyTime.ParityFactorEval.Amplifier
public import Mathlib.Algebra.Field.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Foundations.Data.Int.Order
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Beigel–Tarui parity-amplifier coefficients and staged factor jet evaluation

Lemma 5.1 and Appendix B.1–B.2 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] expand
`p_ℓ(Y) = (1 - Y)^ℓ ∑_{j < ℓ} C(ℓ + j - 1, j) Y^j` in powers of `h(Y) = Y (Y - 1)` with linear
remainders `a_{ℓ, s} + b_{ℓ, s} Y`, and evaluate a single parity-amplifier factor on a
fixed-denominator `z`-jet cleared by `Γ = Δ ^ (2 * ℓ - 1)`.

Re-exporting the univariate primitives (`ParityFactorEval.Univariate`) and parity-amplifier
expansion (`ParityFactorEval.Amplifier`), this module defines and certifies
`Cslib.evalParityFactorJet`:
* `Cslib.evalParityFactorJet`: `Γ`-cleared `J × ℓ` factor table built with `Cslib.tabulateTable`
  and `Cslib.rowEntry`, bridged to `Cslib.IsTableShape`, `Cslib.jetL1Norm`, and
  `Cslib.BitString.parityFactorCleared`, with `ℤ[X]` / `ℚ[X]` (`Δ ≠ 0`) / `j = 0` identities,
  Appendix B.2 norm/bit bounds, and `ComputableInPolyTime`.

## Main definitions

* `Cslib.evalParityFactorJet`: `Γ`-cleared `J × ℓ` parity-factor jet table.

## Main results

* `Cslib.evalParityFactorJet_entry_eq_coeff`,
  `Cslib.evalParityFactorJet_entry_eq_parityFactorCleared`,
  `Cslib.evalParityFactorJet_entry_cast_rat`, `Cslib.evalParityFactorJet_row_sum_cast_rat`,
  `Cslib.evalParityFactorJet_row_zero_entry`, `Cslib.evalParityFactorJet_row_zero_sum`: exact
  polynomial, rational homogenization, and `j = 0` evaluations.
* `Cslib.jetL1Norm_evalParityFactorJet_le`, `Cslib.natAbs_row_take_sum_evalParityFactorJet_le`,
  `Cslib.length_encIntBin_evalParityFactorJet_le`: Appendix B.2 norm and bit-length bounds.
* `Cslib.computableInPolyTime_evalParityFactorJet`, `Cslib.evalParityFactorJet_polytime`:
  compositional and standalone polynomial-time certificates.
-/

public section

namespace Cslib

open Polynomial Turing.MultiTapeTM

/-- `Cslib.jetL1Norm` equals the sum of `Cslib.polyNorm1` across rows. -/
theorem jetL1Norm_eq_sum_map_polyNorm1 (rows : List (List ℤ)) :
    jetL1Norm rows = (rows.map polyNorm1).sum := rfl

/-! ### Staged fixed-denominator factor jet evaluation (`evalParityFactorJet`) -/

/-- Column-`s` cleared `z`-jet `Δ ^ (2 * (ℓ - 1 - s)) * (Δ * a_s + b_s * Y) * (Y * (Y - Δ)) ^ s`
of length `J`. -/
@[expose] def ParityFactorEval.colJet (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) (coeffs : List (ℤ × ℤ))
    (hJet : List ℤ) (s : ℕ) : List ℤ :=
  let ab := coeffs.getD s (0, 0)
  let linJet := polyAdd [Δ * ab.1] (polyMul [ab.2] (truncZJet J yJet))
  mulZJet J [Δ ^ (2 * (ℓ - 1 - s))] (mulZJet J linJet (powZJet J hJet s))

/-- Column list `(colJet ... s)_{s < ℓ}` for `evalParityFactorJet`. -/
@[expose] def ParityFactorEval.cols (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) : List (List ℤ) :=
  let coeffs := parityLinearCoeffs ℓ
  let yTrunc := truncZJet J yJet
  let hJet := mulZJet J yTrunc (polyAdd yTrunc [-Δ])
  (List.range ℓ).map fun s => ParityFactorEval.colJet J ℓ Δ yJet coeffs hJet s

/-- Staged fixed-denominator parity-factor jet evaluation ([OpenAI2026ETH], Appendix B.2): returns
a `J × ℓ` integer table (`J` rows of length `ℓ`) whose entry `(j, s)` (`j < J`, `s < ℓ`) is
unconditionally (including when `Δ = 0`) the `z^j` coefficient of the homogenized integer
polynomial `Δ^(2(ℓ - 1 - s)) (Δ a_s + b_s Ỹ(z)) (Ỹ(z) (Ỹ(z) - Δ))^s mod z^J` for
`Ỹ(z) = ∑_{r < J} yJet[r] z^r`. When `Δ ≠ 0`, this equals the `z^j` coefficient of
`Γ · (a_s + b_s Y(z)) (Y(z) (Y(z) - 1))^s mod z^J` for `Y(z) = Δ⁻¹ Ỹ(z)` and `Γ = Δ^(2ℓ - 1)` (see
`evalParityFactorJet_entry_cast_rat`; for `Δ = 0`, e.g. `evalParityFactorJet 1 1 0 [1] = [[-1]]`,
whereas the rational expression has `Γ = 0`). -/
@[expose] def evalParityFactorJet (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) : List (List ℤ) :=
  let cols := ParityFactorEval.cols J ℓ Δ yJet
  tabulateTable J ℓ fun j s => rowEntry cols s j

/-- `evalParityFactorJet J ℓ Δ yJet` has rectangular shape `J × ℓ`. -/
theorem isTableShape_evalParityFactorJet (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) :
    IsTableShape J ℓ (evalParityFactorJet J ℓ Δ yJet) :=
  isTableShape_tabulateTable J ℓ _

private lemma rowEntry_evalParityFactorJet_eq {J ℓ j s : ℕ} (hj : j < J) (hs : s < ℓ)
    (Δ : ℤ) (yJet : List ℤ) :
    rowEntry (evalParityFactorJet J ℓ Δ yJet) j s =
      (ParityFactorEval.colJet J ℓ Δ yJet (parityLinearCoeffs ℓ)
        (mulZJet J (truncZJet J yJet) (polyAdd (truncZJet J yJet) [-Δ])) s).getD j 0 := by
  rw [evalParityFactorJet, rowEntry_tabulateTable_of_lt _ hj hs, rowEntry, ParityFactorEval.cols,
    List.getD_map_range _ [] hs]

private lemma row_sum_evalParityFactorJet {J ℓ j : ℕ} (hj : j < J) (Δ : ℤ) (yJet : List ℤ) :
    ((evalParityFactorJet J ℓ Δ yJet).getD j []).sum =
      ∑ s ∈ Finset.range ℓ, rowEntry (evalParityFactorJet J ℓ Δ yJet) j s := by
  have hshape := isTableShape_evalParityFactorJet J ℓ Δ yJet
  have hjlen : j < (evalParityFactorJet J ℓ Δ yJet).length := hshape.1.symm ▸ hj
  have hrow_len : ((evalParityFactorJet J ℓ Δ yJet).getD j []).length = ℓ := by
    rw [List.getD_eq_getElem _ [] hjlen]
    exact hshape.2 _ (List.getElem_mem hjlen)
  simpa only [List.map_id, id_eq, rowEntry, hrow_len] using
    (List.sum_range_getD_eq_sum_map ((evalParityFactorJet J ℓ Δ yJet).getD j []) 0 id).symm

/-- **Polynomial-in-`z` specification of `evalParityFactorJet`** modulo `z^J`. -/
theorem evalParityFactorJet_entry_eq_coeff {J ℓ j s : ℕ} (hj : j < J) (hs : s < ℓ)
    (Δ : ℤ) (yJet : List ℤ) :
    rowEntry (evalParityFactorJet J ℓ Δ yJet) j s =
      let ab := (parityLinearCoeffs ℓ).getD s (0, 0)
      let Y := ofCoeffList (yJet.take J)
      (C (Δ ^ (2 * (ℓ - 1 - s))) *
        ((C (Δ * ab.1) + C ab.2 * Y) * (Y * (Y - C Δ)) ^ s)).coeff j := by
  rw [rowEntry_evalParityFactorJet_eq hj hs Δ yJet]
  dsimp only [ParityFactorEval.colJet]
  set ab := (parityLinearCoeffs ℓ).getD s (0, 0)
  set Y := ofCoeffList (yJet.take J)
  set hJet := mulZJet J (truncZJet J yJet) (polyAdd (truncZJet J yJet) [-Δ])
  have hc (z : ℤ) : ofCoeffList [z] = C z := by
    simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero]
  have hlin : ofCoeffList (polyAdd [Δ * ab.1] (polyMul [ab.2] (truncZJet J yJet))) =
      C (Δ * ab.1) + C ab.2 * Y := by
    rw [ofCoeffList_polyAdd, ofCoeffList_polyMul, ofCoeffList_truncZJet, hc, hc]
  have hh (i : ℕ) (hi : i < J) : (ofCoeffList hJet).coeff i = (Y * (Y - C Δ)).coeff i := by
    rw [coeff_ofCoeffList_mulZJet hi, ofCoeffList_polyAdd, ofCoeffList_truncZJet, hc, map_neg,
      sub_eq_add_neg]
  have hpow : ∀ r, ∀ i < J, (ofCoeffList (hJet.take J) ^ r).coeff i =
      ((Y * (Y - C Δ)) ^ r).coeff i := by
    intro r
    rw [List.take_of_length_le (l := hJet) (by rw [length_mulZJet])]
    induction r with
    | zero =>
      intro _ _
      simp only [pow_zero]
    | succ r ihr =>
      intro i hi
      rw [pow_succ', pow_succ']
      exact coeff_eq_below_mul hh ihr i hi
  rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet hj, hc]
  refine coeff_eq_below_mul (fun _ _ => rfl) (fun i hi => ?_) j hj
  rw [coeff_ofCoeffList_mulZJet hi, hlin]
  exact coeff_eq_below_mul (fun _ _ => rfl)
    (fun k hk => by rw [coeff_ofCoeffList, getD_powZJet_of_lt hk, hpow s k hk]) i hi

/-- **Stage-2 to Stage-3 bridge** ([OpenAI2026ETH], §5.4 and Appendix B.2): for every `j < J` and
all `ℓ, s ∈ ℕ`, entry `(j, s)` of `evalParityFactorJet J ℓ Δ yJet` equals the `z^j` coefficient of
the `V^s` coefficient of `Cslib.BitString.parityFactorCleared`. -/
theorem evalParityFactorJet_entry_eq_parityFactorCleared {J j : ℕ} (hj : j < J) (ℓ s : ℕ)
    (Δ : ℤ) (yJet : List ℤ) :
    rowEntry (evalParityFactorJet J ℓ Δ yJet) j s =
      ((Cslib.BitString.parityFactorCleared ℓ (C Δ) (ofCoeffList (yJet.take J))).coeff s).coeff
        j := by
  by_cases hs : s < ℓ
  · rw [evalParityFactorJet_entry_eq_coeff hj hs Δ yJet, Cslib.BitString.coeff_parityFactorCleared,
      ite_eq_left hs]
    dsimp only
    rw [getD_parityLinearCoeffs_eq_parityBaseDigit, Cslib.BitString.parityBaseDigitCleared,
      Cslib.BitString.hPolyCleared]
    dsimp only
    refine congrArg (fun P : ℤ[X] => P.coeff j) ?_
    have hcast (c : ℤ) : (c : ℤ[X]) = C c := (eq_intCast C c).symm
    rw [hcast, hcast, ← C_pow, C_mul]
    ring
  · rw [rowEntry_eq_zero_of_isTableShape (isTableShape_evalParityFactorJet J ℓ Δ yJet) (by omega),
      Cslib.BitString.coeff_parityFactorCleared, ite_eq_right hs, coeff_zero]

private lemma map_intCast_C (z : ℤ) : (C z : ℤ[X]).map (Int.castRingHom ℚ) = C (z : ℚ) := by
  simpa only [eq_intCast] using Polynomial.map_C (Int.castRingHom ℚ) (a := z)

/-- **Rational `z`-jet homogenization identity** ([OpenAI2026ETH], Appendix B.2) for `Δ ≠ 0`
and `Y_ℚ(z) = Δ⁻¹ Ỹ(z) ∈ ℚ[X]`. -/
theorem evalParityFactorJet_entry_cast_rat {J ℓ j s : ℕ} (hℓ : 1 ≤ ℓ) (hj : j < J) (hs : s < ℓ)
    {Δ : ℤ} (hΔ : Δ ≠ 0) (yJet : List ℤ) :
    let ab := (parityLinearCoeffs ℓ).getD s (0, 0)
    let YQ : ℚ[X] := C (Δ : ℚ)⁻¹ * (ofCoeffList (yJet.take J)).map (Int.castRingHom ℚ)
    ((rowEntry (evalParityFactorJet J ℓ Δ yJet) j s : ℤ) : ℚ) =
      (C ((Δ : ℚ) ^ (2 * ℓ - 1)) *
        ((C (ab.1 : ℚ) + C (ab.2 : ℚ) * YQ) * (YQ * (YQ - 1)) ^ s)).coeff j := by
  dsimp only
  rw [evalParityFactorJet_entry_eq_coeff hj hs Δ yJet]
  dsimp only
  set ab := (parityLinearCoeffs ℓ).getD s (0, 0)
  set Y := ofCoeffList (yJet.take J)
  set Y' : ℚ[X] := Y.map (Int.castRingHom ℚ)
  set δ : ℚ := (Δ : ℚ)
  set YQ : ℚ[X] := C δ⁻¹ * Y'
  have hδ : δ ≠ 0 := Int.cast_ne_zero.mpr hΔ
  have hY' : Y' = C δ * YQ := by
    dsimp only [YQ]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hδ, map_one, one_mul]
  let P : ℤ[X] := C (Δ ^ (2 * (ℓ - 1 - s))) * ((C (Δ * ab.1) + C ab.2 * Y) * (Y * (Y - C Δ)) ^ s)
  have hcast : ((P.coeff j : ℤ) : ℚ) = (P.map (Int.castRingHom ℚ)).coeff j := by
    simp only [Polynomial.coeff_map, eq_intCast]
  change ((P.coeff j : ℤ) : ℚ) = _
  rw [hcast]
  congr 2
  have hPmap : P.map (Int.castRingHom ℚ) =
      C (δ ^ (2 * (ℓ - 1 - s))) * ((C (δ * ab.1) + C (ab.2 : ℚ) * Y') * (Y' * (Y' - C δ)) ^ s) := by
    dsimp only [P]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, map_intCast_C, Int.cast_pow, Int.cast_mul]
    rfl
  have hhq : C δ * YQ * (C δ * YQ - C δ) = C (δ ^ 2) * (YQ * (YQ - 1)) := by
    rw [pow_two, C_mul]
    ring
  rw [hPmap, hY', show C (δ * ab.1) + C (ab.2 : ℚ) * (C δ * YQ) =
      C δ * (C (ab.1 : ℚ) + C (ab.2 : ℚ) * YQ) by rw [C_mul]; ring,
    show (C δ * YQ * (C δ * YQ - C δ)) ^ s = C (δ ^ (2 * s)) * (YQ * (YQ - 1)) ^ s by
      rw [hhq, mul_pow, ← C_pow, ← pow_mul]]
  have hC : C (δ ^ (2 * (ℓ - 1 - s))) * (C δ * C (δ ^ (2 * s))) = C (δ ^ (2 * ℓ - 1)) := by
    rw [← C_mul, ← C_mul, ← pow_succ', ← pow_add,
      show 2 * (ℓ - 1 - s) + (2 * s + 1) = 2 * ℓ - 1 by omega]
  rw [← hC]
  simp only [mul_assoc, mul_left_comm (C (δ ^ (2 * s)))]

/-- Summing row `j < J` of `evalParityFactorJet` (`V = 1`) gives the `z^j` coefficient of
`Δ^(2ℓ - 1) p_ℓ(Y_ℚ(z))` over `ℚ[X]`. -/
theorem evalParityFactorJet_row_sum_cast_rat {J ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hj : j < J)
    {Δ : ℤ} (hΔ : Δ ≠ 0) (yJet : List ℤ) :
    let YQ : ℚ[X] := C (Δ : ℚ)⁻¹ * (ofCoeffList (yJet.take J)).map (Int.castRingHom ℚ)
    ((((evalParityFactorJet J ℓ Δ yJet).getD j []).sum : ℤ) : ℚ) =
      (C ((Δ : ℚ) ^ (2 * ℓ - 1)) *
        ((ofCoeffList (parityPolyCoeffs ℓ)).map (Int.castRingHom ℚ)).comp YQ).coeff j := by
  dsimp only
  set YQ : ℚ[X] := C (Δ : ℚ)⁻¹ * (ofCoeffList (yJet.take J)).map (Int.castRingHom ℚ)
  rw [row_sum_evalParityFactorJet hj Δ yJet, Int.cast_sum]
  have hterms :
      ∑ s ∈ Finset.range ℓ, ((rowEntry (evalParityFactorJet J ℓ Δ yJet) j s : ℤ) : ℚ) =
        ∑ s ∈ Finset.range ℓ,
          (C ((Δ : ℚ) ^ (2 * ℓ - 1)) *
            ((C (((parityLinearCoeffs ℓ).getD s (0, 0)).1 : ℚ) +
              C (((parityLinearCoeffs ℓ).getD s (0, 0)).2 : ℚ) * YQ) *
                (YQ * (YQ - 1)) ^ s)).coeff j :=
    Finset.sum_congr rfl fun s hs =>
      evalParityFactorJet_entry_cast_rat hℓ hj (Finset.mem_range.mp hs) hΔ yJet
  rw [hterms, ← finsetSum_coeff, ← Finset.mul_sum]
  congr 3
  rw [ofCoeffList_parityPolyCoeffs_eq_sum ℓ, Polynomial.map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    map_intCast_C, Polynomial.map_X, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  congr 2
  ring

/-- **Constant-in-`z` (`j = 0`) integer specialization** when `yJet[0] = Δ * y`. -/
theorem evalParityFactorJet_row_zero_entry {J ℓ s : ℕ} (hJ : 1 ≤ J) (hs : s < ℓ)
    (Δ y : ℤ) {yJet : List ℤ} (hy0 : yJet.getD 0 0 = Δ * y) :
    let ab := (parityLinearCoeffs ℓ).getD s (0, 0)
    rowEntry (evalParityFactorJet J ℓ Δ yJet) 0 s =
      Δ ^ (2 * ℓ - 1) * ((ab.1 + ab.2 * y) * (y * (y - 1)) ^ s) := by
  dsimp only
  rw [evalParityFactorJet_entry_eq_coeff (by omega : 0 < J) hs Δ yJet]
  dsimp only
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have htake : (yJet.take J).getD 0 0 = yJet.getD 0 0 := by
    simpa only [List.drop_zero, zero_add] using List.getD_take_drop yJet 0 (by omega : 0 < J) 0
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_ofCoeffList, htake, hy0]
  set ab := (parityLinearCoeffs ℓ).getD s (0, 0)
  rw [show Δ * ab.1 + ab.2 * (Δ * y) = Δ * (ab.1 + ab.2 * y) by ring,
    show (Δ * y * (Δ * y - Δ)) ^ s = Δ ^ (2 * s) * (y * (y - 1)) ^ s by
      rw [show Δ * y * (Δ * y - Δ) = Δ ^ 2 * (y * (y - 1)) by ring, mul_pow, ← pow_mul]]
  calc Δ ^ (2 * (ℓ - 1 - s)) * (Δ * (ab.1 + ab.2 * y) * (Δ ^ (2 * s) * (y * (y - 1)) ^ s))
      = (Δ ^ (2 * (ℓ - 1 - s)) * Δ * Δ ^ (2 * s)) * ((ab.1 + ab.2 * y) * (y * (y - 1)) ^ s) := by
        ring
    _ = Δ ^ (2 * ℓ - 1) * ((ab.1 + ab.2 * y) * (y * (y - 1)) ^ s) := by
        rw [← pow_succ, ← pow_add, show 2 * (ℓ - 1 - s) + 1 + 2 * s = 2 * ℓ - 1 by omega]

/-- Summing row `0` when `yJet[0] = Δ * y` gives `Δ^(2ℓ - 1) p_ℓ(y)`. -/
theorem evalParityFactorJet_row_zero_sum {J ℓ : ℕ} (hJ : 1 ≤ J) (Δ y : ℤ)
    {yJet : List ℤ} (hy0 : yJet.getD 0 0 = Δ * y) :
    ((evalParityFactorJet J ℓ Δ yJet).getD 0 []).sum =
      Δ ^ (2 * ℓ - 1) * evalParityAmplifier ℓ y := by
  rw [row_sum_evalParityFactorJet (by omega : 0 < J) Δ yJet, evalParityAmplifier,
    List.sum_map_range_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs =>
    evalParityFactorJet_row_zero_entry hJ (Finset.mem_range.mp hs) Δ y hy0

/-! ### Prefix `ℓ₁`-norm and bit-length bounds for `evalParityFactorJet` (Appendix B.2) -/

private lemma polyNorm1_parityFactorColJet_le {J ℓ s : ℕ} (hs : s < ℓ) (Δ : ℤ) (yJet : List ℤ) :
    polyNorm1 (ParityFactorEval.colJet J ℓ Δ yJet (parityLinearCoeffs ℓ)
      (mulZJet J (truncZJet J yJet) (polyAdd (truncZJet J yJet) [-Δ])) s) ≤
        2 ^ (7 * ℓ ^ 2) * (polyNorm1 (yJet.take J) + Δ.natAbs + 2) ^ (2 * ℓ - 1) := by
  set yT := truncZJet J yJet
  set B := polyNorm1 (yJet.take J)
  set M := B + Δ.natAbs + 2
  set ab := (parityLinearCoeffs ℓ).getD s (0, 0)
  set hJet := mulZJet J yT (polyAdd yT [-Δ])
  have hyT : polyNorm1 yT = B := polyNorm1_truncZJet J yJet
  have hc (z : ℤ) : polyNorm1 [z] = z.natAbs := by simp
  have hab := natAbs_getD_parityLinearCoeffs_le ℓ s
  have hlin : polyNorm1 (polyAdd [Δ * ab.1] (polyMul [ab.2] yT)) ≤ 2 ^ (7 * ℓ ^ 2) * M := by
    calc polyNorm1 (polyAdd [Δ * ab.1] (polyMul [ab.2] yT))
        ≤ (Δ * ab.1).natAbs + polyNorm1 [ab.2] * polyNorm1 yT :=
          (polyNorm1_polyAdd_le _ _).trans (Nat.add_le_add (by rw [hc]) (polyNorm1_polyMul_le _ _))
      _ = Δ.natAbs * ab.1.natAbs + ab.2.natAbs * B := by rw [Int.natAbs_mul, hc, hyT]
      _ ≤ Δ.natAbs * 2 ^ (7 * ℓ ^ 2) + 2 ^ (7 * ℓ ^ 2) * B :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hab.1) (Nat.mul_le_mul_right _ hab.2)
      _ ≤ 2 ^ (7 * ℓ ^ 2) * M := by
          rw [Nat.mul_comm Δ.natAbs, ← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by omega)
  have hh : polyNorm1 hJet ≤ M ^ 2 := by
    have hsub : polyNorm1 (polyAdd yT [-Δ]) ≤ B + Δ.natAbs :=
      (polyNorm1_polyAdd_le _ _).trans_eq (by rw [hyT, hc, Int.natAbs_neg])
    exact (polyNorm1_mulZJet_le _ _ _).trans
      ((Nat.mul_le_mul ((polyNorm1_take_le _ J).trans_eq hyT)
        ((polyNorm1_take_le _ J).trans hsub)).trans
        ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (pow_two M).symm))
  have hpow : polyNorm1 (powZJet J hJet s) ≤ M ^ (2 * s) :=
    (polyNorm1_powZJet_le _ _ _).trans
      ((Nat.pow_le_pow_left ((polyNorm1_take_le _ J).trans hh) s).trans_eq (pow_mul M 2 s).symm)
  have hmul : polyNorm1 (mulZJet J (polyAdd [Δ * ab.1] (polyMul [ab.2] yT)) (powZJet J hJet s)) ≤
      2 ^ (7 * ℓ ^ 2) * M ^ (2 * s + 1) :=
    (polyNorm1_mulZJet_le _ _ _).trans
      ((Nat.mul_le_mul ((polyNorm1_take_le _ J).trans hlin)
        ((polyNorm1_take_le _ J).trans hpow)).trans_eq (by rw [mul_assoc, ← pow_succ']))
  have hscale : polyNorm1 ([Δ ^ (2 * (ℓ - 1 - s))].take J) ≤ M ^ (2 * (ℓ - 1 - s)) :=
    (polyNorm1_take_le _ J).trans ((hc _).trans_le (Int.natAbs_pow_le (by omega) (by omega) le_rfl))
  dsimp only [ParityFactorEval.colJet]
  refine (polyNorm1_mulZJet_le _ _ _).trans
    ((Nat.mul_le_mul hscale ((polyNorm1_take_le _ J).trans hmul)).trans_eq ?_)
  rw [Nat.mul_left_comm, ← pow_add, show 2 * (ℓ - 1 - s) + (2 * s + 1) = 2 * ℓ - 1 by omega]

/-- **Total factor-table `ℓ₁`-norm bound** ([OpenAI2026ETH], Appendix B.2, bound `B_1`). -/
theorem jetL1Norm_evalParityFactorJet_le (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) :
    jetL1Norm (evalParityFactorJet J ℓ Δ yJet) ≤
      ℓ * 2 ^ (7 * ℓ ^ 2) * (polyNorm1 (yJet.take J) + Δ.natAbs + 2) ^ (2 * ℓ - 1) := by
  set hJet := mulZJet J (truncZJet J yJet) (polyAdd (truncZJet J yJet) [-Δ])
  have hswap : jetL1Norm (evalParityFactorJet J ℓ Δ yJet) =
      ∑ s ∈ Finset.range ℓ,
        polyNorm1 (ParityFactorEval.colJet J ℓ Δ yJet (parityLinearCoeffs ℓ) hJet s) := by
    rw [evalParityFactorJet, jetL1Norm_tabulateTable, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hslt : s < ℓ := Finset.mem_range.mp hs
    set col := ParityFactorEval.colJet J ℓ Δ yJet (parityLinearCoeffs ℓ) hJet s
    have hcol_eq : (ParityFactorEval.cols J ℓ Δ yJet).getD s [] = col := by
      rw [ParityFactorEval.cols, List.getD_map_range _ [] hslt]
    have hlen : col.length = J := by simp only [col, ParityFactorEval.colJet, length_mulZJet]
    unfold polyNorm1 rowEntry
    rw [hcol_eq, ← List.sum_range_getD_eq_sum_map col 0 Int.natAbs, hlen]
  rw [hswap]
  refine (Finset.sum_le_sum fun s hs =>
    polyNorm1_parityFactorColJet_le (Finset.mem_range.mp hs) Δ yJet).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma polyNorm1_mem_le_jetL1Norm {rows : List (List ℤ)} {r : List ℤ} (hr : r ∈ rows) :
    polyNorm1 r ≤ jetL1Norm rows := by
  rw [jetL1Norm_eq_sum_map_polyNorm1]
  exact List.le_sum_of_mem (List.mem_map_of_mem hr)

/-- Prefix-sum magnitude bound for every row of `evalParityFactorJet` ([OpenAI2026ETH],
Appendix B.2). -/
theorem natAbs_row_take_sum_evalParityFactorJet_le {J ℓ : ℕ} {Δ : ℤ} {yJet r : List ℤ}
    (hr : r ∈ evalParityFactorJet J ℓ Δ yJet) (m : ℕ) :
    (r.take m).sum.natAbs ≤
      ℓ * 2 ^ (7 * ℓ ^ 2) * (polyNorm1 (yJet.take J) + Δ.natAbs + 2) ^ (2 * ℓ - 1) :=
  (natAbs_sum_le_polyNorm1 (r.take m)).trans
    ((polyNorm1_take_le r m).trans
      ((polyNorm1_mem_le_jetL1Norm hr).trans (jetL1Norm_evalParityFactorJet_le J ℓ Δ yJet)))

private lemma factorJet_cap_le_two_pow (J ℓ : ℕ) (Δ : ℤ) (yJet : List ℤ) :
    ℓ * 2 ^ (7 * ℓ ^ 2) * (polyNorm1 (yJet.take J) + Δ.natAbs + 2) ^ (2 * ℓ - 1) ≤
      2 ^ (8 * ℓ ^ 2 + 2 * ℓ * (polyNorm1 (yJet.take J) + Δ.natAbs + 2).size) := by
  set M := polyNorm1 (yJet.take J) + Δ.natAbs + 2
  have hMpow : M ^ (2 * ℓ - 1) ≤ 2 ^ (2 * ℓ * M.size) :=
    (Nat.pow_le_pow_left (Nat.lt_size_self M).le _).trans
      ((Nat.pow_le_pow_right Nat.one_le_two_pow (by omega : 2 * ℓ - 1 ≤ 2 * ℓ)).trans_eq
        (by rw [← pow_mul]; congr 1; ring))
  have hexp : ℓ + 7 * ℓ ^ 2 ≤ 8 * ℓ ^ 2 := by
    rcases eq_or_ne ℓ 0 with rfl | h0
    · norm_num
    · exact (Nat.add_le_add_right
        (Nat.le_mul_of_pos_left ℓ (by omega : 0 < ℓ)) _).trans_eq (by ring)
  calc ℓ * 2 ^ (7 * ℓ ^ 2) * M ^ (2 * ℓ - 1)
      ≤ 2 ^ ℓ * 2 ^ (7 * ℓ ^ 2) * 2 ^ (2 * ℓ * M.size) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) hMpow
    _ = 2 ^ (ℓ + 7 * ℓ ^ 2 + 2 * ℓ * M.size) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (8 * ℓ ^ 2 + 2 * ℓ * M.size) := by gcongr

/-- **Entry and row-prefix bit-length bound** ([OpenAI2026ETH], Appendix B.2): every entry and row
prefix sum uses `O(ℓ^2 + ℓ log(‖ỹ‖₁ + |Δ| + 2))` bits under `encIntBin`. -/
theorem length_encIntBin_evalParityFactorJet_le {J ℓ : ℕ} {Δ : ℤ} {yJet r : List ℤ}
    (hr : r ∈ evalParityFactorJet J ℓ Δ yJet) (m : ℕ) :
    (encIntBin (r.take m).sum).length ≤
        8 * ℓ ^ 2 + 2 * ℓ * (polyNorm1 (yJet.take J) + Δ.natAbs + 2).size + 2 ∧
      ∀ z ∈ r, (encIntBin z).length ≤
        8 * ℓ ^ 2 + 2 * ℓ * (polyNorm1 (yJet.take J) + Δ.natAbs + 2).size + 2 := by
  have hcap := factorJet_cap_le_two_pow J ℓ Δ yJet
  refine ⟨length_encIntBin_le_of_natAbs_le
    ((natAbs_row_take_sum_evalParityFactorJet_le hr m).trans hcap), fun z hz => ?_⟩
  exact length_encIntBin_le_of_natAbs_le
    (((natAbs_le_jetL1Norm_of_mem hr hz).trans
      (jetL1Norm_evalParityFactorJet_le J ℓ Δ yJet)).trans hcap)

/-! ### Plain polynomial-time certificates for `evalParityFactorJet` -/

section PolyTime

open Turing MultiTapeTM MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encIntBin encNat encUnary

variable {α : Type} {encIn : α ↪ List Bool}

private theorem parityFactorColJet_polytime {J ℓ s : α → ℕ} {Δ : α → ℤ}
    {yJet hJet : α → List ℤ} {coeffs : α → List (ℤ × ℤ)}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encIntBin)
    (hyJet : ComputableInPolyTime yJet encIn (encList encIntBin))
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList (encProd encIntBin encIntBin)))
    (hhJet : ComputableInPolyTime hJet encIn (encList encIntBin))
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime
      (fun x => ParityFactorEval.colJet (J x) (ℓ x) (Δ x) (yJet x) (coeffs x) (hJet x) (s x))
      encIn (encList encIntBin) := by
  have hab : ComputableInPolyTime (fun x => (coeffs x).getD (s x) (0, 0))
      encIn (encProd encIntBin encIntBin) :=
    listGetDWithInput hcoeffs hs (0, 0)
  have hexp : ComputableInPolyTime (fun x => 2 * (ℓ x - 1 - s x)) encIn encUnary :=
    unary_mul' (const 2) (unary_sub.comp' ((unary_sub.comp' (hℓ.prod (const 1))).prod hs))
  have hscale := singleton_intBin_polytime (intBin_pow' hΔ hexp)
  have hlin := computableInPolyTime_polyAdd
    (singleton_intBin_polytime (intBin_mul' hΔ hab.fst'))
    (computableInPolyTime_polyMul (singleton_intBin_polytime hab.snd')
      (computableInPolyTime_truncZJet hJ hyJet))
  exact computableInPolyTime_mulZJet hJ hscale
    (computableInPolyTime_mulZJet hJ hlin (computableInPolyTime_powZJet hJ hhJet hs))

private theorem parityFactorCols_polytime {J ℓ : α → ℕ} {Δ : α → ℤ} {yJet : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encIntBin)
    (hyJet : ComputableInPolyTime yJet encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => ParityFactorEval.cols (J x) (ℓ x) (Δ x) (yJet x))
      encIn (encList (encList encIntBin)) := by
  have hcoeffs := computableInPolyTime_parityLinearCoeffs hℓ
  have hyT := computableInPolyTime_truncZJet hJ hyJet
  have hhJet := computableInPolyTime_mulZJet hJ hyT
    (computableInPolyTime_polyAdd hyT (q := fun x => [-Δ x]) (by fun_prop))
  have hp1 : ComputableInPolyTime (Prod.fst (α := α) (β := ℕ))
      (encProd encIn encUnary) encIn := fst _ _
  have hstep := parityFactorColJet_polytime
    (hJ.comp' hp1) (hℓ.comp' hp1) (hΔ.comp' hp1) (hyJet.comp' hp1)
    (hcoeffs.comp' hp1) (hhJet.comp' hp1) (snd _ _)
  exact mapWithInput (range.comp' hℓ) hstep

/-- **Compositional plain polynomial-time certificate for `evalParityFactorJet`**
([OpenAI2026ETH], Appendix B.2) on unary `(J, ℓ)` and binary `(Δ, yJet)`. -/
@[fun_prop] theorem computableInPolyTime_evalParityFactorJet {J ℓ : α → ℕ} {Δ : α → ℤ}
    {yJet : α → List ℤ}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encIntBin)
    (hyJet : ComputableInPolyTime yJet encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => evalParityFactorJet (J x) (ℓ x) (Δ x) (yJet x))
      encIn (encList (encList encIntBin)) := by
  have hcols := parityFactorCols_polytime hJ hℓ hΔ hyJet
  exact computableInPolyTime_tabulateTable hJ hℓ
    (computableInPolyTime_rowEntry (hcols.comp' (encTableIndex_ctx_polyTime encIn .id'))
      (encTableIndex_col_polyTime encIn .id') (encTableIndex_row_polyTime encIn .id'))

/-- **Standalone plain polynomial-time certificate for `evalParityFactorJet`** on unary `(J, ℓ)`
and binary `(Δ, yJet)`. -/
theorem evalParityFactorJet_polytime :
    ComputableInPolyTime
      (fun (((J, ℓ), (Δ, yJet)) : (ℕ × ℕ) × (ℤ × List ℤ)) => evalParityFactorJet J ℓ Δ yJet)
      (encProd (encProd encUnary encUnary) (encProd encIntBin (encList encIntBin)))
      (encList (encList encIntBin)) := by
  have h1 := fst (encProd encUnary encUnary) (encProd encIntBin (encList encIntBin))
  have h2 := snd (encProd encUnary encUnary) (encProd encIntBin (encList encIntBin))
  exact (computableInPolyTime_evalParityFactorJet
    h1.fst' h1.snd' h2.fst' h2.snd').of_enc_eq fun ⟨⟨_, _⟩, _, _⟩ => rfl

end PolyTime

end Cslib

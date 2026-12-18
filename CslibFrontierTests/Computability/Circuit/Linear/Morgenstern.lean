/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.Morgenstern
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Morgenstern's `Ω(N log N)` Linear-Circuit Bound and FWHT Synthesis

Client-level concrete witnesses using ordinary `import` (not `import all`) for
`CslibFrontier.Computability.Circuit.Linear.Morgenstern`:

* Concrete radix-2 FWHT synthesis over `ℝ` and `ZMod 2` at `k = 2` (`N = 4`), paired with
  Morgenstern's arbitrary-depth lower bound `4 ≤ c.multiarySize`.
* Concrete 4-point complex DFT (`ω = Complex.I`) Hadamard and Morgenstern bounds (`innerSize` and
  `multiarySize`), plus a 2-point real DFT (`ω = -1 : ℝ`) boundary witness at `M = 1 / 2`.
* Concrete integer-ring (`ℤ`) instantiation of Morgenstern's determinant bound.
* Concrete instantiation of `sylvesterHadamard_morgenstern_vs_valiant_rigidity` pairing `ℝ` with
  `ZMod 2`.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.Morgenstern

open Filter Matrix
open Cslib.Circuits Cslib.Circuits.Linear

/-! ### Section 1: Concrete FWHT Synthesis and Morgenstern Tightness on `H_2` (`N = 4`) -/

/-- Concrete radix-2 FWHT synthesis over `ℝ` and `ZMod 2` at `k = 2` (`N = 4`), paired with
Morgenstern's arbitrary-depth lower bound `4 ≤ c.multiarySize` for every fan-in-2 unit-weight
circuit computing `(sylvesterHadamard ℝ 2) *ᵥ ·`. -/
example :
    let cR := sylvesterHadamardCircuit ℝ 2
    let cF2 := sylvesterHadamardCircuit (ZMod 2) 2
    cR.size = 8 ∧ cR.multiarySize = 8 ∧ cR.depth ≤ 2 ∧ cF2.size = 8 ∧
      cR.Computes (affineInterpretation ℝ) ((Matrix.sylvesterHadamard ℝ 2) *ᵥ ·) ∧
      cF2.Computes (affineInterpretation (ZMod 2))
        ((Matrix.sylvesterHadamard (ZMod 2) 2) *ᵥ ·) ∧
      (∀ c : Circuit (affineSignature ℝ) 4 4,
        c.Computes (affineInterpretation ℝ) ((Matrix.sylvesterHadamard ℝ 2) *ᵥ ·) →
        c.FanInAtMost 2 →
        (∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) →
        4 ≤ c.multiarySize) := by
  refine ⟨by simp, by simp, depth_sylvesterHadamardCircuit_le ℝ 2, by simp,
    computes_sylvesterHadamardCircuit ℝ 2, computes_sylvesterHadamardCircuit (ZMod 2) 2, ?_⟩
  intro c hc hfan hw
  have hbound : 2 * 2 ^ 2 ≤ 2 * c.multiarySize :=
    hc.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one (k := 2) hfan hw
  omega

/-! ### Section 2: Concrete 4-Point Complex DFT and 2-Point Real DFT Boundary Witnesses -/

/-- Concrete verification that `Complex.I` is a primitive `4`-th root of unity, the `4 × 4`
Vandermonde DFT matrix has `IsHadamard` and `‖det‖ ^ 2 = 256`, and every arbitrary-depth fan-in-2
`{‖w‖ ≤ 1}` linear circuit computing `Cslib.dft Complex.I` uses at least `4` multiary gates
(and every `{‖w‖ ≤ 2}` circuit uses at least `2` inner gates). -/
example :
    IsPrimitiveRoot Complex.I 4 ∧
      (Matrix.vandermonde fun j : Fin 4 => Complex.I ^ (j : ℕ)).IsHadamard ∧
      ‖(Matrix.vandermonde fun j : Fin 4 => Complex.I ^ (j : ℕ)).det‖ ^ 2 = 256 ∧
      (∀ c : Circuit (affineSignature ℂ) 4 4,
        c.Computes (affineInterpretation ℂ) (Cslib.dft Complex.I) →
        c.FanInAtMost 2 →
        (∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) →
        4 ≤ c.multiarySize) ∧
      (∀ c : Circuit (affineSignature ℂ) 4 4,
        c.Computes (affineInterpretation ℂ) (Cslib.dft Complex.I) →
        c.FanInAtMost 2 →
        (∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 2) →
        2 ≤ c.innerSize) := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  have hI : IsPrimitiveRoot Complex.I 4 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hI4, fun l hl => ?_⟩
    have hmod : Complex.I ^ (l % 4) = 1 := by
      have hdiv := Nat.div_add_mod l 4
      rw [← hdiv, pow_add, pow_mul, hI4, one_pow, one_mul] at hl
      exact hl
    have hlt : l % 4 < 4 := Nat.mod_lt l (by decide)
    obtain h0 | h1 | h2 | h3 : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1, pow_one] at hmod
      have him := congrArg Complex.im hmod
      norm_num at him
    · rw [h2, Complex.I_sq] at hmod
      have hre := congrArg Complex.re hmod
      norm_num at hre
    · rw [h3, show (3 : ℕ) = 2 + 1 from rfl, pow_add, Complex.I_sq] at hmod
      have him := congrArg Complex.im hmod
      norm_num at him
  have hHad := Matrix.isHadamard_vandermonde_of_isPrimitiveRoot hI
  have hdet : ‖(Matrix.vandermonde fun j : Fin 4 => Complex.I ^ (j : ℕ)).det‖ ^ 2 = 256 := by
    rw [hHad.norm_det_sq, Fintype.card_fin]
    norm_num
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨hI, hHad, hdet, fun c hc hfan hw => ?_, fun c hc hfan hw => ?_⟩
  · have hlb := hc.mul_logb_le_multiarySize_dft_of_norm_le_one hI hfan hw
    rw [Nat.cast_ofNat, hlog4] at hlb
    have hR : (4 : ℝ) ≤ (c.multiarySize : ℝ) := by linarith
    exact_mod_cast hR
  · have hlb := hc.mul_logb_le_innerSize_dft_of_norm_le hI hfan (M := 2) (by norm_num) hw
    rw [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num, hlog4] at hlb
    have hR : (2 : ℝ) ≤ (c.innerSize : ℝ) := by linarith
    exact_mod_cast hR

/-- Sharp `M = 1 / 2` boundary witness over `ℝ` (`ω = -1`): no fan-in-2 affine circuit with gate
weights `‖a_i‖ ≤ 1 / 2` can compute the 2-point real DFT `Cslib.dft (-1 : ℝ)`. -/
example (c : Circuit (affineSignature ℝ) 2 2)
    (hc : c.Computes (affineInterpretation ℝ) (Cslib.dft (-1 : ℝ)))
    (hfan : c.FanInAtMost 2)
    (hw : ∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ (1 / 2 : ℝ)) : False := by
  have hneg1 : IsPrimitiveRoot (-1 : ℝ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl => ?_⟩
    rcases Nat.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, by omega⟩
    · rw [hm, pow_add, pow_mul] at hl
      norm_num at hl
  have hlb := hc.mul_logb_le_innerSize_dft_of_norm_le hneg1 hfan le_rfl hw
  norm_num [Real.logb_self_eq_one one_lt_two] at hlb

/-! ### Section 3: Normed Commutative Ring (`ℤ`) Determinant Bound and Rigidity Dichotomy -/

/-- Over `ℤ` (a normed commutative ring that is not a field), `sylvesterHadamardCircuit ℤ 1`
computes `(sylvesterHadamard ℤ 1) *ᵥ ·` and every unit-weight fan-in-2 integer circuit computing
it satisfies `2 ≤ 2 ^ c.multiarySize`. -/
example (c : Circuit (affineSignature ℤ) 2 2)
    (hc : c.Computes (affineInterpretation ℤ) ((Matrix.sylvesterHadamard ℤ 1) *ᵥ ·))
    (hfan : c.FanInAtMost 2)
    (hw : ∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) :
    (2 : ℝ) ≤ (2 : ℝ) ^ c.multiarySize := by
  have hdet := hc.norm_det_le_two_pow_multiarySize_of_norm_le_one hfan hw
  rw [Matrix.sylvesterHadamard_one ℤ, Matrix.det_fin_two_of] at hdet
  simpa [Int.norm_eq_abs] using hdet

/-- Concrete instantiation of `sylvesterHadamard_morgenstern_vs_valiant_rigidity` pairing `ℝ`
(Morgenstern `Ω(N log N)`) with `ZMod 2` (Alman–Williams failure of Valiant rigidity). -/
example :
    ∃ k : ℕ,
      (Matrix.sylvesterHadamard (ZMod 2) k).rigidity (2 ^ k / 2) <
        2 ^ k * 2 ^ (Nat.log 2 (2 ^ k) / 2) ∧
      ∀ c : Circuit (affineSignature ℝ) (2 ^ k) (2 ^ k),
        c.Computes (affineInterpretation ℝ) ((Matrix.sylvesterHadamard ℝ k) *ᵥ ·) →
        c.FanInAtMost 2 →
        (∀ gIdx a, ‖(c.program.lines gIdx).op.coeffs a‖ ≤ 1) →
        k * 2 ^ k ≤ 2 * c.multiarySize := by
  obtain ⟨hmorg, -, hvalF2⟩ :=
    sylvesterHadamard_morgenstern_vs_valiant_rigidity ℝ (ZMod 2) (k₀ := 2) (e₀ := 2)
      (by decide) (by decide)
  obtain ⟨kF2, hkF2⟩ := hvalF2.exists
  exact ⟨kF2, hkF2, fun c hc hfan hw => hmorg kF2 c hc hfan hw⟩

end CslibFrontierTests.Computability.Circuit.Linear.Morgenstern

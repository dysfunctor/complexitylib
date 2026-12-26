/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.ZMod
import CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian

/-!
# Parseval's theorem for the discrete Fourier transform

Mathlib's `ZMod.dft` is a sum without a factor, so the transform multiplies the sum of the squared
norms by `N`. This is Parseval's theorem of the finite group `ZMod N`, for its characters
`ZMod.stdAddChar`.

## Main results

* `Cslib.ForMathlib.ZMod.sum_norm_sq_dft`: Parseval's theorem for `ZMod.dft`.
-/

public section

namespace Cslib.ForMathlib.ZMod

open Finset Cslib.Fourier
open _root_.ZMod

variable {N : ℕ} [NeZero N]

private theorem dft_eq_fourierCoeff (Φ : ZMod N → ℂ) (k : ZMod N) :
    dft Φ k = N * fourierCoeff Φ (AddChar.zmodAddEquiv k) := by
  rw [fourierCoeff_eq_inv_mul_sum, ZMod.card, mul_inv_cancel_left₀ (NeZero.ne _), dft_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm, AddChar.map_neg_eq_conj, mul_comm j]
  rfl

/-- **Parseval's theorem** for the discrete Fourier transform. -/
theorem sum_norm_sq_dft (Φ : ZMod N → ℂ) : ∑ k, ‖dft Φ k‖ ^ 2 = N * ∑ j, ‖Φ j‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  simp_rw [dft_eq_fourierCoeff, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [Fintype.sum_equiv AddChar.zmodAddEquiv.toEquiv
    (fun k => ‖fourierCoeff Φ (AddChar.zmodAddEquiv k)‖ ^ 2) (fun χ => ‖fourierCoeff Φ χ‖ ^ 2)
    fun _ => rfl, sum_norm_sq_fourierCoeff, Fintype.expect_eq_sum_div_card, ZMod.card, sq,
    mul_assoc, mul_div_cancel₀ _ hN]

end Cslib.ForMathlib.ZMod

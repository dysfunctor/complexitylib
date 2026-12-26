/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Normed/Lp/PiLp.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity

/-!
# Comparing exponents in finite products

## Main results

* `Cslib.ForMathlib.PiLp.norm_toLp_le_of_exponent_le` compares counting-measure norms
  of the same vector, including infinity and the quasi-norm range.
-/

public section

open Finset
open scoped ENNReal

namespace Cslib.ForMathlib.PiLp

/-- On a finite set with counting measure the `ℓᵖ` norm decreases with the exponent, including
the quasi-norm range and infinity. -/
theorem norm_toLp_le_of_exponent_le {α : Type*} [Fintype α]
    {E : α → Type*} [∀ i, SeminormedAddCommGroup (E i)] {p q : ℝ≥0∞}
    (hp : 0 < p) (hpq : p ≤ q) (x : ∀ i, E i) :
    ‖WithLp.toLp q x‖ ≤ ‖WithLp.toLp p x‖ := by
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hp' := ENNReal.toReal_pos hp.ne' (hlt.trans_le le_top).ne
  have hn (i : α) : 0 ≤ ‖x i‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
  rw [PiLp.norm_eq_sum hp']
  by_cases hq : q = ∞
  · subst q
    rw [PiLp.norm_eq_ciSup, one_div]
    rcases isEmpty_or_nonempty α with h | h
    · rw [Real.iSup_of_isEmpty]
      exact Real.rpow_nonneg (sum_nonneg fun i _ => hn i) _
    refine ciSup_le fun i => ?_
    exact (Real.rpow_rpow_inv (norm_nonneg (x i)) hp'.ne').symm.le.trans
      (Real.rpow_le_rpow (hn i) (single_le_sum (fun j _ => hn j) (mem_univ i))
        (inv_nonneg.mpr hp'.le))
  have hq' := ENNReal.toReal_pos (hp.trans hlt).ne' hq
  have he := (one_le_div hp').mpr (ENNReal.toReal_mono hq hpq)
  have h := Real.sum_rpow_le_rpow_sum univ (fun i _ => hn i) he
  simp only [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp'.ne'] at h
  rw [PiLp.norm_eq_sum hq']
  refine (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    h (by positivity : 0 ≤ 1 / q.toReal)).trans_eq ?_
  rw [← Real.rpow_mul (sum_nonneg fun i _ => hn i), div_mul_div_comm,
    mul_comm p.toReal, mul_div_mul_left _ _ hq'.ne']

end Cslib.ForMathlib.PiLp

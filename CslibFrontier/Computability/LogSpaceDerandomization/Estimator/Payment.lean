/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineError
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Payment of the errors of the children

The allowance of a task decreases with its budget and increases with its rates and its rank. A child
of smaller rank, read at a smaller budget, pays for the change of the scale and of the source.

## Main definitions

* `allowance`: the allowed error of a task, up to a constant.
* `payUnit`: the unit for paying errors of smaller-rank tasks.

## Main results

* `pays_allowance`, `pays_child`: the payment by a child.
* `one_le_allowance`: a task whose precision is not positive may have any bounded error.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  (7.8)–(7.10) (preprint, not peer reviewed), there with eighth powers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.LogSpaceEstimation

/-- The allowance of a task of rank `r`, terminal exponent `a` and source exponent `u`, at budget
`M`. -/
@[expose] noncomputable def allowance (A M r a u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-precision 16 A M r (rate a) (rate u))

theorem allowance_pos (A M r a u : ℕ) : 0 < allowance A M r a u := by
  unfold allowance; positivity

/-- The unit for paying the errors of smaller-rank tasks. -/
@[expose] noncomputable def payUnit (A : ℕ) (Cb : ℝ) (M r a u : ℕ) : ℝ :=
  Cb * (((2 : ℝ) ^ A)⁻¹ * allowance A M r a u)

theorem payUnit_nonneg {A M r a u : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb) :
    0 ≤ payUnit A Cb M r a u := by
  have := allowance_pos A M r a u
  unfold payUnit
  positivity

/-- A multiple of the payment unit is covered by the task's scaled allowance. -/
theorem mul_payUnit_le {A M r a u : ℕ} {Cb c : ℝ} (hCb : 0 ≤ Cb) (hc : c ≤ (2 : ℝ) ^ A) :
    c * payUnit A Cb M r a u ≤ Cb * allowance A M r a u := by
  have hal := allowance_pos A M r a u
  calc c * payUnit A Cb M r a u = (c * ((2 : ℝ) ^ A)⁻¹) * (Cb * allowance A M r a u) := by
        unfold payUnit
        ring
    _ ≤ 1 * (Cb * allowance A M r a u) := by
        rw [← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hc (by positivity)) (by positivity)
    _ = _ := one_mul _

private theorem precision_rate (A M r a u : ℕ) :
    precision 16 A M r (rate a) (rate u) = M / 16 - 2 * a - 2 * u - A * r := by
  rw [precision, logb_rate, logb_rate]
  ring

theorem allowance_eq (A M r a u : ℕ) :
    allowance A M r a u = (2 : ℝ) ^ (2 * (a : ℝ) + 2 * u + A * r - M / 16) := by
  rw [allowance, precision_rate]
  congr 1
  ring

/-- A task is open if its precision is positive. -/
@[expose] def Open (A M r a u : ℕ) : Prop := 16 * (2 * a + 2 * u + A * r) < M

instance (A M r a u : ℕ) : Decidable (Open A M r a u) :=
  inferInstanceAs (Decidable (_ < _))

/-- A closed task may have a constant error. -/
theorem one_le_allowance {A M r a u : ℕ} (h : ¬Open A M r a u) : 1 ≤ allowance A M r a u := by
  rw [allowance_eq]
  refine Real.one_le_rpow (by norm_num) ?_
  cast_linarith [not_lt.1 h]

/-- The cost of a smaller source exponent, as the fourth power of its cost in norms. -/
theorem rate_div_eq_pow (u u' : ℕ) : rate u' / rate u = ((2 : ℝ) ^ ((u : ℝ) - u')) ^ 4 := by
  rw [rate_div_eq]
  simp only [lineOffset]
  real_log

/-- **The payment by a child.** The child has a smaller rank, a source that is not narrower and a
terminal that is narrower than the scale by at most `pad`. Its error includes the cost of the change
of the source. -/
theorem pays_allowance {A M r r' a a' k u u' pad : ℕ} (hr : r' + 1 ≤ r) (hu : u' ≤ u)
    (ha : a' ≤ k + pad) : Pays M (lineOffset a k) (4 ^ pad * (2 ^ A)⁻¹ * allowance A M r a u)
      fun m => (2 : ℝ) ^ ((u : ℝ) - u') * allowance A m r' a' u' := by
  intro m _
  have ha0 := rate_pos a
  have hu0 := rate_pos u
  have hpad : rate (k + pad) = rate pad * rate k := by
    rw [rate, rate, rate, pow_add, mul_inv, mul_pow, mul_comm]
  have hoff : Real.logb 2 (rate k / rate a) = ((lineOffset a k : ℤ) : ℝ) := by
    rw [rate_div_eq, Real.logb_rpow (by norm_num) (by norm_num)]
  have h := child_cost_mul_accuracy_le_of_rate_le (s := 4) (K := 16) (A := A) (by norm_num)
    (Nat.cast_nonneg A) M m r r' hr ha0 (rate_pos k) (rate_pos pad) (hpad ▸ rate_antitone ha) hu0
    (rate_antitone hu)
  rw [hoff, scaleMargin_four, logb_rate] at h
  have hcost : (2 : ℝ) ^ (Real.logb 2 (rate u' / rate u) / 4) = (2 : ℝ) ^ ((u : ℝ) - u') := by
    rw [Real.logb_div (rate_pos _).ne' hu0.ne', logb_rate, logb_rate]
    real_log
  rw [hcost] at h
  dsimp only
  rw [← mul_assoc, allowance, allowance]
  exact h.trans_eq (by real_log)

/-- The scaled payment by a child. -/
theorem pays_child {A M r r' a a' k u u' pad : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hr : r' + 1 ≤ r) (hu : u' ≤ u) (ha : a' ≤ k + pad) :
    Pays M (lineOffset a k) (4 ^ pad * payUnit A Cb M r a u) fun m =>
      (2 : ℝ) ^ ((u : ℝ) - u') * (Cb * allowance A m r' a' u') := by
  have h := (pays_allowance (A := A) (M := M) (a := a) hr hu ha).mul hCb
  intro m hm
  have h' := h m hm
  dsimp only at h' ⊢
  calc _ = binNormCost 4 ((lineOffset a k : ℤ) : ℝ) *
        (Cb * ((2 : ℝ) ^ ((u : ℝ) - u') * allowance A m r' a' u')) := by ring
    _ ≤ _ := h'
    _ = _ := by unfold payUnit; ring

/-- The scaled payment by a child of the same or a coarser scale, at zero offset. -/
theorem pays_child_zero {A M r r' a a' u u' : ℕ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hr : r' + 1 ≤ r) (hu : u' ≤ u) (ha : a' ≤ a) :
    Pays M 0 (payUnit A Cb M r a u) fun m =>
      (2 : ℝ) ^ ((u : ℝ) - u') * (Cb * allowance A m r' a' u') := by
  simpa only [lineOffset, sub_self, mul_zero, pow_zero, one_mul] using
    pays_child (A := A) (M := M) (a := a) (k := a) (pad := 0) hCb hr hu
      (ha.trans (Nat.le_add_right a 0))

/-- The allowance of a child of the same scale, for an error that is not scheduled. -/
theorem allowance_le {A M r r' a a' u u' pad : ℕ} (hr : r' + 1 ≤ r) (hu : u' ≤ u)
    (ha : a' ≤ a + pad) (m : ℕ) (hm : M ≤ m + 16) : (2 : ℝ) ^ ((u : ℝ) - u') *
      allowance A m r' a' u' ≤ 2 * (4 ^ pad * (2 ^ A)⁻¹ * allowance A M r a u) := by
  have hcast : ((r' : ℝ) + 1 ≤ r) ∧ ((u' : ℝ) ≤ u) ∧ ((a' : ℝ) ≤ a + pad) ∧ ((M : ℝ) ≤ m + 16) :=
    ⟨by exact_mod_cast hr, by exact_mod_cast hu, by exact_mod_cast ha, by exact_mod_cast hm⟩
  rw [allowance_eq, allowance_eq]
  real_log

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

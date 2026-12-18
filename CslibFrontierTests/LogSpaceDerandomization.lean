/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.EstimatorSchedule
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NarrowTruth
import CslibFrontier.Computability.LogSpaceDerandomization.FineOmission
import CslibFrontier.Computability.LogSpaceDerandomization.FineProductMean
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.LogSpaceDerandomization.EstimatorPrecision
import CslibFrontier.Computability.LogSpaceDerandomization.FactorialTruncation

/-!
# Log-space derandomization estimator and truncation tests

Consolidated tests for estimator schedules, narrow truth, fine product mean,
precision payment, and factorial truncation of cutoff corrections.
-/

set_option linter.privateModule false

/-! ## Regression examples for the slack schedule -/
namespace Section_EstimatorSchedule
namespace CslibFrontierTests.EstimatorSchedule

open Cslib Cslib.LogSpaceEstimation Finset
open scoped BigOperators

example : scaleCutoff 2 3 = 8 ∧ scaleCutoff 2 (-3) = 8 := by decide

example : lastBudget 20 4 2 1 = 16 ∧ lastBudget 20 8 2 1 = 12 := by decide

example : lastBudget 8 1 2 (-3) = 0 ∧ lastBudget 0 1 2 0 = 0 := by decide

example : slackGroup 20 4 2 1 = Ico 12 16 := by decide

-- An included layer at a negative scale has both child budgets strictly below its parent.
example {m : ℕ} (hm : m ∈ range (lastBudget 20 4 2 (-1))) : m + 1 < 20 ∧ m < 20 := by
  have hlast := lastBudget_lt (M := 20) (d := 4) (c := 2) (h := -1) (by decide) (by decide)
  have hmem := mem_range.mp hm
  omega

-- A nonzero budget-zero value remains as a boundary term.
example : (∑ m ∈ range (lastBudget 20 4 2 1),
    (((m + 1 : ℕ) : ℝ) ^ 2 + 7 - ((m : ℝ) ^ 2 + 7))) = 256 := by
  rw [sum_lastBudget_differences (fun m => (m : ℝ) ^ 2 + 7)]
  norm_num [lastBudget, scaleCutoff]

private abbrev source (_ : Bool) (x : Bool) : Prop := x = false
private abbrev endpoint (σ y : Bool) : Prop := y = false ∨ σ = true

private def sample (m : ℕ) (σ : Bool) (_ : Bool) (y : Bool) : ℝ :=
  (m : ℝ) ^ 2 + (if σ then (m : ℝ) else 0) * (if y then 2 else 1)

-- On the singleton slice, the nonconstant sample takes its true branch.
example : (∑ m ∈ range (lastBudget 20 4 2 1), rowSliceMean source endpoint
    (fun σ x y => sample (m + 1) σ x y - sample m σ x y) false true) = 288 := by
  rw [sum_rowSliceMean_differences]
  norm_num [rowSliceMean, sample, source, endpoint, lastBudget, scaleCutoff,
    expect_eq_sum_div_card, Finset.filter_insert, Finset.filter_empty, Finset.filter_singleton]

-- On the full slice the same sample is averaged, giving a different answer.
example : (∑ m ∈ range (lastBudget 20 4 2 1), rowSliceMean source endpoint
    (fun σ x y => sample (m + 1) σ x y - sample m σ x y) false false) = 264 := by
  rw [sum_rowSliceMean_differences]
  norm_num [rowSliceMean, sample, source, endpoint, lastBudget, scaleCutoff,
    expect_eq_sum_div_card, Finset.filter_insert, Finset.filter_empty, Finset.filter_singleton]

-- A wholly empty source slice stays zero, with the same schedule and sample.
example : (∑ m ∈ range (lastBudget 20 4 2 1), rowSliceMean source endpoint
    (fun σ x y => sample (m + 1) σ x y - sample m σ x y) true false) = 0 := by
  rw [sum_rowSliceMean_differences]
  norm_num [rowSliceMean, source]

-- Cutoff equality leaves an empty prefix, even though later sample values are nonzero.
example : (∑ m ∈ range (lastBudget 8 1 2 (-3)), rowSliceMean source endpoint
    (fun σ x y => sample (m + 1) σ x y - sample m σ x y) false false) = 0 := by
  norm_num [lastBudget, scaleCutoff]

-- An active coarse-scale task has a nonempty full (slack-one) schedule.
example : scaleCutoff 2 2 < 200 := by
  apply coarse_scale_available (A := 1) (a := (2 : ℝ) ^ (-4 : ℝ))
    (a' := (2 : ℝ) ^ (-2 : ℝ)) (u := (2 : ℝ) ^ (-2 : ℝ)) 200 2 1 2
      (by decide) (by norm_num) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · norm_num
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_two_pow]
    norm_num
  · rw [precision_dyadic_rates]
    norm_num

-- A finite set containing coarse, zero-offset and fine scales uses one convergent majorant.
example : ∑ h ∈ ({-4, 0, 3} : Finset ℤ), scaleMajorant h ≤ ∑' h, scaleMajorant h :=
  summable_scaleMajorant.sum_le_tsum _ (fun h _ => scaleMajorant_nonneg h)

-- A scheduled coarse child loses ten budget units and one dependency rank.
example : binNormCost 4 4 * (2 : ℝ) ^ (-(79 / 16 : ℝ)) ≤
    (2 : ℝ) ^ (-(49 / 16 : ℝ)) * scaleMajorant 4 := by
  have h := scheduled_child_cost_le (A := 1) (a := (2 : ℝ) ^ (-4 : ℝ))
    (a' := 1) (u := 1) (u' := 1) (by norm_num) 200 4 2 2 1 (by decide) 4
    (by decide) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by
      rw [one_div, Real.logb_inv,
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      norm_num)
  simp only [precision, Real.logb_one,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
  norm_num [lastBudget, scaleCutoff] at h
  exact h

-- The mirrored fine child has lower precision and smaller scale cost, with the same bound.
example : binNormCost 4 (-4) * (2 : ℝ) ^ (-(15 / 16 : ℝ)) ≤
    (2 : ℝ) ^ (-(49 / 16 : ℝ)) * scaleMajorant (-4) := by
  have h := scheduled_child_cost_le (A := 1) (a := (2 : ℝ) ^ (-4 : ℝ))
    (a' := (2 : ℝ) ^ (-8 : ℝ)) (u := 1) (u' := 1) (by norm_num)
    200 4 2 2 1 (by decide) (-4) (by decide)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by
      rw [Real.logb_div (by positivity) (by positivity),
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num),
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      norm_num)
  simp only [precision, Real.logb_one,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
  norm_num [lastBudget, scaleCutoff] at h
  exact h

end CslibFrontierTests.EstimatorSchedule
end Section_EstimatorSchedule

/-! ## Boundary examples for the exact estimator tables -/
namespace Section_EstimatorTruth
namespace CslibFrontierTests.EstimatorTruth

open Finset Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment Cslib.Probability

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

-- A positive budget reads the base reward even when the precision guard is closed.
example (σ : Environment 3 3) (x : ZMod 3) :
    let v : VecTask 3 := ⟨0, 0, [], 0, .reward⟩
    ¬ Open 1 1 (v.rank HP.k) v.stage v.u ∧
      vecEst ⟨1, 0, 0, 1, 0, 0⟩ (fun _ => 1)
        (fun _ => (⟨0, 0⟩ : Estimates 3 HP)) 1 v σ x = 1 := by
  constructor
  · change ¬ Open 1 1 1 0 0
    decide
  · rfl

/-- The only transition is from vertex zero to the last represented vertex. -/
private noncomputable def base : HierarchyBase HP where
  n := 2
  matrix i j := if i.val = 0 ∧ j.val = 1 then 1 else 0
  upper := by
    intro i j h
    change (if i.val = 0 ∧ j.val = 1 then (1 : ℝ) else 0) = 0
    split_ifs with hij
    · exact (h (show i.val < j.val by omega)).elim
    · rfl
  nonneg i j := by split_ifs <;> norm_num
  row := by
    intro i
    let j : Fin (2 * (HP.m + 1) ^ 0) := ⟨1, by simp⟩
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [Fintype.sum_eq_single j]
    · split_ifs <;> norm_num
    · intro k hk
      have hval : k.val ≠ 1 := fun hv => hk (Fin.ext hv)
      simp [hval]

private def horizon : Horizon 3 := ⟨0, 1, by decide, by decide⟩

private theorem fits : (base HP).Fits horizon 0 := ⟨by simp [base, HierarchyBase.size], le_rfl⟩

example : (base HP).stage 3 0 0 1 = 1 ∧ (base HP).stage 3 0 0 2 = 0 := by
  have h := (fits HP).size_le
  constructor
  · have he := congrFun (congrFun (HierarchyBase.stage_eq h)
        ((base HP).embed 3 0 h ⟨0, by simp [base, HierarchyBase.size]⟩))
        ((base HP).embed 3 0 h ⟨1, by simp [base, HierarchyBase.size]⟩)
    rw [extendBlock_apply_apply ((base HP).embed 3 0 h).injective
      ((base HP).embed 3 0 h).injective] at he
    rw [HierarchyBase.exact, Cslib.LogSpaceDerandomization.hierarchy_zero] at he
    change (base HP).stage 3 0 ((0 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) =
      (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then 1 else 0) at he
    simpa using he
  · apply HierarchyBase.stage_zero_right
    change 2 * (HP.m + 1) ^ 0 ≤ (2 : ZMod 3).val
    rw [pow_zero, mul_one]
    decide

private def frame : RowFrame 3 2 where
  source := 0
  terminal := 1
  ne := by decide
  u := 0
  a := 0
  t := 0
  usage_le := le_rfl
  ss := []
  st := []

example :
    NarrowLaw frame 4 4 (fun _ _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 0) 0 0 where
  φh _ _ := rfl
  ρ0 _ := zero_le_one
  ρ1 _ := le_rfl
  τ0 _ := zero_le_one
  τ1 _ := le_rfl
  gate := ⟨1, zero_lt_one, fun _ _ => rfl, by norm_num⟩
  column := ⟨0, 0, 0, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ h => (h rfl).elim, by norm_num⟩
  nonneg _ _ := le_rfl
  mass _ := by simp

end CslibFrontierTests.EstimatorTruth
end Section_EstimatorTruth

/-! ## Tests for fine-bin product means -/
namespace Section_FineProductMean
namespace CslibFrontierTests.FineProductMean

open Finset Cslib
open scoped BigOperators

private abbrev source (_ : Bool) (_ : Fin 3) : Prop := True
private abbrev broad (τ : Fin 4) (_ : Fin 3) : Prop := τ.val < 2
private abbrev fine (τ : Fin 4) (_ : Fin 3) : Prop := τ = 0
private abbrev middle (_ : Bool × Fin 4) (_ : Fin 3) : Prop := True
private abbrev X (σ : Bool × Fin 4) (x : Fin 3) : Prop := source σ.1 x
private abbrev Ya (σ : Bool × Fin 4) (y : Fin 3) : Prop := broad σ.2 y
private abbrev Yb (σ : Bool × Fin 4) (y : Fin 3) : Prop := fine σ.2 y

private def F (_ : Bool × Fin 4) (x z : Fin 3) : ℝ := if x = 0 ∧ z = 1 then 1 else 0
private def F' (σ : Bool × Fin 4) (x z : Fin 3) : ℝ :=
  if σ.1 = true ∧ x = 0 ∧ z = 1 then 1 else 0
private def B (σ : Bool × Fin 4) (z y : Fin 3) : ℝ :=
  if fine σ.2 y ∧ z = 1 ∧ y = 2 then 1 else 0
private def B' (σ : Bool × Fin 4) (z y : Fin 3) : ℝ :=
  if σ.1 = false ∧ fine σ.2 y ∧ z = 1 ∧ y = 2 then 1 else 0

private noncomputable def E (σ : Bool × Fin 4) (x y : Fin 3) : ℝ :=
  (∑ z, F σ x z * B σ z y) - ∑ z, F' σ x z * B' σ z y

private theorem broad_set (y : Fin 3) : ({τ | broad τ y} : Finset (Fin 4)) = {0, 1} := by
  change ({τ : Fin 4 | τ.val < 2} : Finset (Fin 4)) = {0, 1}
  decide

private theorem fine_set (y : Fin 3) : ({τ | fine τ y} : Finset (Fin 4)) = {0} := by
  change ({τ : Fin 4 | τ = 0} : Finset (Fin 4)) = {0}
  decide

private theorem broad_density (y : Fin 3) : (dens {τ | broad τ y} : ℝ) = 1 / 2 := by
  rw [broad_set, dens_eq_card_div_card]
  norm_num

private theorem fine_density (y : Fin 3) : (dens {τ | fine τ y} : ℝ) = 1 / 4 := by
  rw [fine_set, dens_eq_card_div_card]
  norm_num

private theorem fine_sub (τ : Fin 4) (y : Fin 3) (hτ : fine τ y) : broad τ y := by
  rcases hτ with rfl
  norm_num [broad]

private theorem estimated_product_zero (σ : Bool × Fin 4) (x y : Fin 3) :
    ∑ z, F' σ x z * B' σ z y = 0 := by
  rcases σ with ⟨γ, τ⟩
  cases γ <;> simp [F', B']

private theorem E_eq (σ : Bool × Fin 4) (x y : Fin 3) :
    E σ x y = if fine σ.2 y ∧ x = 0 ∧ y = 2 then 1 else 0 := by
  rw [E, estimated_product_zero, sub_zero]
  by_cases hx : x = 0 <;> by_cases hy : y = 2 <;> by_cases ht : fine σ.2 y <;>
    simp [F, B, hx, hy, ht]

private theorem E_support (σ : Bool × Fin 4) (x y : Fin 3) (hy : ¬ fine σ.2 y) :
    E σ x y = 0 := by simp [E_eq, hy]

private theorem mean_eq (x y : Fin 3) :
    conditionalTableMean X Ya E x y = if x = 0 ∧ y = 2 then 1 / 2 else 0 := by
  have hset : ({σ | X σ x ∧ Ya σ y} : Finset (Bool × Fin 4)) = univ ×ˢ {0, 1} := by
    ext ⟨γ, τ⟩
    fin_cases τ <;> simp [X, Ya, source, broad]
  rw [conditionalTableMean, hset, expect_product]
  by_cases hx : x = 0 <;> by_cases hy : y = 2 <;>
    norm_num [E_eq, fine, hx, hy, expect_eq_sum_div_card, Fintype.sum_bool]

private noncomputable def meanError : ℝ :=
  rowNormPow 4 3 1 X Ya (fun _ x y => conditionalTableMean X Ya E x y)

example : conditionalTableMean X Ya E 0 2 =
    conditionalTableMean X Ya (fun σ x y => ∑ z, F σ x z * B σ z y) 0 2 -
      conditionalTableMean X Ya (fun σ x y => ∑ z, F' σ x z * B' σ z y) 0 2 := by
  delta E
  simpa only [one_mul] using conditionalTableMean_mul_sub X Ya 1
    (fun σ x y => ∑ z, F σ x z * B σ z y) (fun σ x y => ∑ z, F' σ x z * B' σ z y) 0 2

private theorem meanError_eq : meanError = 1 / 96 := by
  norm_num [meanError, rowNormPow, mean_eq, X, Ya, source, broad, expect_eq_sum_div_card,
    sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three]

private theorem fineError_eq : rowNormPow 4 3 1 X Yb E = 1 / 12 := by
  norm_num [rowNormPow, E_eq, X, Yb, source, fine, expect_eq_sum_div_card, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three]

-- Changing the conditioning is necessary before taking the fourth power.
example : meanError ≤ (1 / 8) * rowNormPow 4 3 1 X Yb E := by
  have h := rowNormPow_fineMean_le source broad fine (s := 4) (N := 3) (u := 1)
    (c := 1 / 2) (πa := 1 / 2) (πb := 1 / 4) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) broad_density fine_density fine_sub E E_support
  norm_num at h
  exact h

-- The inverse-density factor is sharp here; deleting it makes the asserted estimate false.
example : meanError = (1 / 8) * rowNormPow 4 3 1 X Yb E ∧
    ¬ meanError ≤ (1 / 16) * rowNormPow 4 3 1 X Yb E := by
  rw [meanError_eq, fineError_eq]
  norm_num

example : ((1 / 4 : ℝ) / (1 / 2)) ^ 4 *
      ((dens {τ | broad τ 0} : ℝ) / dens {τ | fine τ 0}) =
    ((1 / 4 : ℝ) / (1 / 2)) ^ (4 - 1 : ℕ) := by
  rw [broad_density, fine_density]
  norm_num

private theorem cap (T : Finset (Fin 3)) (a : Fin 3) {v : Fin 3 → ℝ}
    (hv : ∀ z, z ≠ a → v z = 0) : #{z ∈ T | v z ≠ 0} ≤ 1 := by
  refine card_le_one.2 fun z hz z' hz' => ?_
  have hza : z = a := by
    by_contra h
    exact (mem_filter.mp hz).2 (hv z h)
  have hz'a : z' = a := by
    by_contra h
    exact (mem_filter.mp hz').2 (hv z' h)
  exact hza.trans hz'a.symm

-- The full fine-product theorem consumes all four factors, both left row caps and actual
-- marginal densities. No product bound, mean identity or estimator error is postulated.
example : meanError ≤ 524288 * (rootDistPow 4 3 1 X middle F F' +
    rootDistPow 4 3 1 middle Yb B B') := by
  have h := rowNormPow_fineProductMean_le source broad fine middle
    (s := 4) (N := 3) (u := 1) (a := 1 / 2) (b := 1 / 4) (f := 1)
    (πa := 1 / 2) (πb := 1 / 4) (πf := 1) (Ca := 1) (cb := 1)
    (CF := 1) (CB := 1) (Kf := 1) (Kr := 1) (Kc := 1)
    (F := F) (F' := F') (B := B) (B' := B')
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) broad_density fine_density fine_sub
    (by norm_num) (by norm_num)
    (fun _ _ _ => by unfold F; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B'; split_ifs <;> norm_num)
    (fun _ _ _ => cap _ 1 fun z hz => by simp [F, hz])
    (fun _ _ _ => cap _ 1 fun z hz => by simp [F', hz])
    (fun _ _ _ => cap _ 2 fun y hy => by simp [B, hy])
    (fun _ _ _ => cap _ 0 fun x hx => by simp [F', hx])
    (fun _ _ _ h => by simp [B, h]) (fun _ _ _ h => by simp [B', h])
  dsimp only [meanError, X, Ya, Yb, source, broad, E, middle] at h ⊢
  norm_num [← mul_assoc] at h ⊢
  exact h

-- Positive terminal densities do not require the source slice to be nonempty.
example (x y : Fin 3) : conditionalTableMean (fun (_ : Bool × Fin 4) _ => False) Ya E x y = 0 := by
  simp [conditionalTableMean]


open LogSpaceEstimation

private theorem child_left : rootDistPow 4 3 1 X middle F F' ≤ 1 := by
  norm_num [rootDistPow, rowNormPow, F, F', X, middle, source, expect_eq_sum_div_card,
    sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three]
private theorem child_right : rootDistPow 4 3 1 middle Yb B B' ≤ 1 := by
  norm_num [rootDistPow, rowNormPow, B, B', middle, Yb, fine, expect_eq_sum_div_card,
    sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three]

-- The nominal rates are half the actual hit densities, and both estimated factors share
-- the same seed. The zero last budget is legal for the comparison (inactive bounds).
example : meanError ≤ 8388608 *
    ((2 : ℝ) ^ (-precision 16 0 0 1 (1 / 4) 1 + 1 / 16) * scaleMajorant (-1)) ^ 4 := by
  have scale : Real.logb 2 ((1 / 8 : ℝ) / (1 / 4)) = ((-1 : ℤ) : ℝ) := by
    norm_num [Real.logb_div]
  have child (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      1 ≤ ((1 : ℝ) * 2 ^ (-precision 16 0 (lastBudget 0 0 1 (-1)) 0 r 1)) ^ 4 := by
    have hp := precision_zero_nonpos (K := 16) (A := 0) (by norm_num) hr hr1
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1) 0
    have he : (1 : ℝ) ≤ 2 ^ (-precision 16 0 0 0 r 1) := by
      calc
        1 = (2 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonneg.mpr hp)
    simpa only [lastBudget, Nat.zero_sub, one_mul, one_pow] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) he 4
  have h := LogSpaceEstimation.scheduled_fineProductMean_le source broad fine middle
    (N := 3) (u := 1) (a := 1 / 4) (b := 1 / 8) (f := 1)
    (πa := 1 / 2) (πb := 1 / 4) (πf := 1) (Ca := 2) (cb := 2)
    (CF := 1) (CB := 1) (Kf := 1) (Kr := 1) (Kc := 1)
    (F := F) (F' := F') (B := B) (B' := B')
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) broad_density fine_density fine_sub
    (by norm_num) (by norm_num)
    (fun _ _ _ => by unfold F; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold F'; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B; split_ifs <;> norm_num)
    (fun _ _ _ => by unfold B'; split_ifs <;> norm_num)
    (fun _ _ _ => cap _ 1 fun z hz => by simp [F, hz])
    (fun _ _ _ => cap _ 1 fun z hz => by simp [F', hz])
    (fun _ _ _ => cap _ 2 fun y hy => by simp [B, hy])
    (fun _ _ _ => cap _ 0 fun x hx => by simp [F', hx])
    (fun _ _ _ h => by simp [B, h]) (fun _ _ _ h => by simp [B', h])
    (A := 0) (C := 1) (c₁ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 0 1 1 0 0 (by decide) (-1) (by decide)
    (by decide) (by decide) scale (by simpa only [Nat.cast_one, mul_one] using
      (child_left.trans (child (1 : ℝ) (by norm_num) (by norm_num))))
    (by simpa only [Nat.cast_one, mul_one] using
      (child_right.trans (child (1 / 8 : ℝ) (by norm_num) (by norm_num))))
  norm_num [meanError, X, Ya, Yb, source, broad, E, middle, ← mul_assoc] at h ⊢
  convert h using 1
  · simp [rowNormPow, conditionalTableMean, X, Ya, E, source, broad]
  · ring

-- True mass is nonconstant in both endpoints; source slices may also be empty.
example : rowNormPow 4 3 1 X Ya
    (fun _ x y => (if x = 0 ∧ y = 2 then (1 / 8 : ℝ) else 0) / (1 / 4)) ≤ 1 / 32 := by
  have h := rowNormPow_fine_omission_le source broad
    (N := 3) (u := 1) (a := 1 / 4) (b := 1 / 8)
    (Cu := 1) (Ca := 2) (Cb := 1) (R := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num [source, dens_eq_card_div_card])
    (fun y => by rw [broad_density]; norm_num)
    (fun x y => if x = 0 ∧ y = 2 then (1 / 8 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => by split_ifs <;> norm_num)
    (fun x => by by_cases hx : x = 0 <;> norm_num [hx, Fin.sum_univ_three])
  simpa only [X, Ya, source] using (show _ ≤ (1 / 32 : ℝ) by norm_num at h ⊢; exact h)

-- The exact mass is smaller than the uniform all-row bound above.
example : rowNormPow 4 3 1 X Ya
    (fun _ x y => (if x = 0 ∧ y = 2 then (1 / 8 : ℝ) else 0) / (1 / 4)) = 1 / 96 := by
  norm_num [rowNormPow, X, Ya, source, broad, expect_eq_sum_div_card, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_three]

example : binNormCost 4 ((-1 : ℤ) : ℝ) ≤
    (2 : ℝ) ^ (1 / 2 - (2 : ℝ) / (2 * 1)) * scaleMajorant (-1) := by
  simpa using omitted_fine_cost_le 2 1 (by decide) (-1) (by decide) (by decide)

example : lastBudget 2 1 1 (-1) = 0 ∧ scaleCutoff 1 (-1) = 2 := by decide

example : (∑ h ∈ (∅ : Finset ℤ), binNormCost 4 (h : ℝ)) ≤
    (2 : ℝ) ^ (1 / 2 - (0 : ℝ) / (2 * 1)) *
      (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 8)) - 1) :=
  by simpa using sum_omitted_fine_cost_le 0 1 (by decide) ∅ (by simp) (by simp)

-- A nonempty omission family supplies the actual true tables, not a norm hypothesis.
example :
    (∑ _h ∈ ({-1} : Finset ℤ), (rowNormPow 4 1 1
      (fun (_ : Unit × Unit) (_ : Fin 1) => True) (fun _ _ => True)
      (fun _ _ _ => (1 / 2 : ℝ) / 1)) ^ (4⁻¹ : ℝ)) ≤
    (2 : ℝ) ^ (1 / 2 - (2 : ℝ) / (2 * 1)) *
      (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 8)) - 1) := by
  have h := sum_fine_omission_norm_le
    (fun (_ : Unit) (_ : Fin 1) => True) (fun (_ : Unit) (_ : Fin 1) => True)
    (N := 1) (u := 1) (a := 1) (Cu := 1) (Ca := 1) (Cb := 1) (R := 1) (K := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num [dens_eq_card_div_card])
    (fun _ => by norm_num [dens_eq_card_div_card])
    2 1 (by decide) {-1} (fun _ => 1 / 2) (fun _ _ _ => 1 / 2)
    (by simp) (by simp) (by intro h hh; simp only [mem_singleton] at hh; subst h; decide)
    (by intro h hh; simp only [mem_singleton] at hh; subst h; norm_num [Real.logb_div])
    (by simp) (by simp) (by norm_num)
  simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using h

example : (2 : ℝ) ^ (1 / 2 - (64 : ℝ) / 2) ≤
    (2 : ℝ) ^ (-precision 16 1 64 1 1 1 - 1) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one] using
    omission_tail_le_parent (A := 1) (a := 1) (u := 1) 64 1 1
      (by decide) (by norm_num) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [precision])

end CslibFrontierTests.FineProductMean
end Section_FineProductMean

/-! ## Tests for the estimator's precision payment -/
namespace Section_EstimatorPrecision
namespace CslibFrontierTests.EstimatorPrecision

open Cslib.LogSpaceEstimation

private theorem logb_dyadic_div (x y : ℝ) :
    Real.logb 2 ((2 : ℝ) ^ x / (2 : ℝ) ^ y) = x - y := by
  rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num) x).ne'
    (Real.rpow_pos_of_pos (by norm_num) y).ne',
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow (by norm_num) (by norm_num)]

-- The parent has budget 80, rank 5, endpoint rate 1/16 and source rate 1/4.
example : precision 8 1 80 5 ((2 : ℝ) ^ (-4 : ℝ)) ((2 : ℝ) ^ (-2 : ℝ)) = 2 := by
  rw [precision_dyadic_rates]
  norm_num

-- The child loses eight budget units, drops one rank, and broadens both rates.
example : precision 8 1 72 4 ((2 : ℝ) ^ (-2 : ℝ)) ((2 : ℝ) ^ (-1 : ℝ)) = 7 / 2 := by
  rw [precision_dyadic_rates]
  norm_num

-- The zero-budget task is inactive even when the rank is zero and both rates are one.
example : precision 8 1 0 0 1 1 ≤ 0 :=
  precision_zero_nonpos (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl 0

-- An actual positive rank makes the same inactive precision strictly negative.
example : precision 8 1 0 3 1 1 = -3 := by norm_num [precision]

-- Coarse scales: raw norm cost 2, accuracy factor 1/4, geometric margin 1/2.
example : binNormCost 4 4 * (2 : ℝ) ^ (-(4 : ℝ) / 2) = 1 / 2 := by
  rw [binNormCost_mul_accuracy (by norm_num)]
  norm_num

-- Fine scales: raw norm cost 1/8, accuracy factor 4, the same geometric margin 1/2.
example : binNormCost 4 (-4) * (2 : ℝ) ^ (-(-4 : ℝ) / 2) = 1 / 2 := by
  rw [binNormCost_mul_accuracy (by norm_num)]
  norm_num

-- The second moment has no geometric margin; the two supported routes have positive margins.
example : scaleMargin 2 = 0 ∧ scaleMargin 4 = 1 / 4 ∧ scaleMargin 8 = 3 / 8 := by
  norm_num [scaleMargin]

-- For the actual parent and child above, the theorem leaves a factor 2^(-1/2) for the bin,
-- while the broader source can only improve the bound.
example : binNormCost 4 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-7 / 2 : ℝ) ≤
    (2 : ℝ) ^ (-5 / 2 : ℝ) := by
  have h := child_cost_mul_accuracy_le (s := 4) (K := 8) (A := 1)
    (a := (2 : ℝ) ^ (-4 : ℝ)) (a' := (2 : ℝ) ^ (-2 : ℝ))
    (u := (2 : ℝ) ^ (-2 : ℝ)) (u' := (2 : ℝ) ^ (-1 : ℝ))
    (by norm_num) (by norm_num) 80 72 5 4 (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  rw [logb_dyadic_div, logb_dyadic_div, precision_dyadic_rates, precision_dyadic_rates] at h
  norm_num at h
  calc
    _ ≤ 1 / 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by simpa only [neg_div] using h
    _ = (2 : ℝ) ^ (-5 / 2 : ℝ) := by
      rw [show (-5 / 2 : ℝ) = -2 + -(1 / 2) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

-- A correction child at rate 1/16 is four times narrower than the bin rate 1/4.
-- The rate-comparison theorem supplies the necessary factor 2.
example : binNormCost 4 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-5 / 2 : ℝ) ≤
    (2 : ℝ) ^ (-3 / 2 : ℝ) := by
  have hrate : (2 : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h := child_cost_mul_accuracy_le_of_rate_le (s := 4) (K := 8) (A := 1)
    (a := (2 : ℝ) ^ (-4 : ℝ)) (a' := (2 : ℝ) ^ (-4 : ℝ))
    (b := (2 : ℝ) ^ (-2 : ℝ)) (c := (2 : ℝ) ^ (-2 : ℝ))
    (u := (2 : ℝ) ^ (-2 : ℝ)) (u' := (2 : ℝ) ^ (-1 : ℝ))
    (by norm_num) (by norm_num) 80 72 5 4 (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _) hrate
    (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  rw [logb_dyadic_div, logb_dyadic_div,
    Real.logb_rpow (by norm_num) (by norm_num), precision_dyadic_rates,
    precision_dyadic_rates] at h
  norm_num at h
  calc
    _ ≤ 2 * (1 / 4 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by simpa only [neg_div] using h
    _ = 1 / 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = -1 + -(1 / 2) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end CslibFrontierTests.EstimatorPrecision
end Section_EstimatorPrecision

/-! ## Tests for factorial truncation of cutoff corrections -/
namespace Section_FactorialTruncation
namespace CslibFrontierTests.FactorialTruncation

open Matrix Cslib.LogSpaceDerandomization

/-- A walk on three time layers: from `0` to `1` and from `1` to `2`, each with probability
`1 / 2`. Its entries are at most `f = 1 / 2`. -/
private noncomputable def C : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 0; 0, 0, 1 / 2; 0, 0, 0]

/-- The hard cutoff `t ↦ max (t - θ f) 0` with `θ = 1 / 4`, `f = 1 / 2`: it leaves exactly `1 / 8`
behind. It is monotone and `1`-Lipschitz. -/
private noncomputable def φ : Fin 3 → ℝ → ℝ := fun _ t => max (t - 1 / 8) 0

private theorem hC : C.IsStrictUpperTriangular := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [C]

private theorem hC0 : ∀ x y, 0 ≤ C x y := by
  intro x y; fin_cases x <;> fin_cases y <;> norm_num [C]

private theorem hCf : ∀ x y, C x y ≤ 1 / 2 := by
  intro x y; fin_cases x <;> fin_cases y <;> norm_num [C]

private theorem hC1 : C *ᵥ 1 ≤ 1 := by
  intro x; fin_cases x <;> norm_num [C, mulVec, dotProduct, Fin.sum_univ_three]

private theorem hφ0 : ∀ y t, 0 ≤ φ y t := fun _ _ => le_max_right _ _

private theorem hφθ : ∀ y t, φ y t ≤ max (t - 1 / 4 * (1 / 2)) 0 := fun _ t => by
  norm_num [φ]

private theorem hφm : ∀ y, Monotone (φ y) := fun _ _ _ h => max_le_max (by linarith) le_rfl

private theorem hφL : ∀ y s t, s ≤ t → φ y t - φ y s ≤ 1 * (t - s) := fun _ s t _ => by
  simp only [φ, one_mul]
  have := le_max_left (s - 1 / 8) 0
  have := le_max_right (s - 1 / 8) 0
  have : max (t - 1 / 8) 0 ≤ max (s - 1 / 8) 0 + (t - s) := max_le (by linarith) (by linarith)
  linarith

/-- The cutoff correction of `C`, computed by hand: `φ (1 / 2) = 3 / 8` on both transitions,
and `φ (3 / 8 * 1 / 2) = 1 / 16` on the corrected two-step entry. -/
private noncomputable def Estar : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 3 / 8, 1 / 16; 0, 0, 3 / 8; 0, 0, 0]

-- `Estar` solves the recursion, so it is the cutoff correction.
private theorem Estar_eq : Estar = cutoffCorrectionFix φ C := by
  refine eq_cutoffCorrectionFix hC ?_
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [cutoffCorrection, φ, C, Estar, Matrix.mul_apply, Fin.sum_univ_three]

-- One iteration from zero misses the two-step entry entirely.
example : cutoffCorrectionIter φ C 1 0 2 = 0 := by
  norm_num [cutoffCorrectionIter, cutoffCorrection, φ, C]

-- The truncation error after one iteration, `1 / 16`, is within the factorial bound.
example : cutoffCorrectionFix φ C 0 2 - cutoffCorrectionIter φ C 1 0 2 ≤
    1 / 2 * Real.exp (1 / (1 / 4)) * (1 / (1 / 4)) ^ 1 / (Nat.factorial 1) :=
  cutoffCorrectionFix_sub_iter_le hC hC0 hCf hC1 hφ0 hφθ hφm hφL (by norm_num) (by norm_num)
    (by norm_num) 1 0 2

-- After two iterations the iterate has reached the fixed point at `(0, 2)`.
example : cutoffCorrectionIter φ C 2 0 2 = cutoffCorrectionFix φ C 0 2 := by
  rw [← Estar_eq]
  norm_num [cutoffCorrectionIter, cutoffCorrection, φ, C, Estar, Matrix.mul_apply,
    Fin.sum_univ_three]

-- The corrected matrix of every iterate is nonnegative, and the hard cutoff leaves at most
-- `θ f = 1 / 8` behind in every column.
example (k : ℕ) (x y : Fin 3) :
    0 ≤ (C - cutoffCorrectionIter φ C k + cutoffCorrectionIter φ C k * C) x y :=
  cutoffCorrection_residual_nonneg hC0 hφ0 hφθ hφm (by norm_num) k x y

example (k : ℕ) (x y : Fin 3) :
    (C - cutoffCorrectionIter φ C k + cutoffCorrectionIter φ C k * C) x y ≤
      1 / 4 * (1 / 2) + 1 / 2 * Real.exp (1 / (1 / 4)) * (1 / (1 / 4)) ^ k / k.factorial :=
  cutoffCorrection_residual_le hC hC0 hCf hC1 hφ0 hφθ hφm hφL (by norm_num) (by norm_num)
    (by norm_num) (fun t => by norm_num [φ]) k x

-- A fixed number of iterations gets within `1 / 100` of the factorial bound's limit.
example : ∃ k : ℕ, Real.exp (1 / (1 / 4)) * (1 / (1 / 4)) ^ k / k.factorial ≤ 1 / 100 :=
  exists_factorial_bound_le _ _ (by norm_num)

end CslibFrontierTests.FactorialTruncation
end Section_FactorialTruncation

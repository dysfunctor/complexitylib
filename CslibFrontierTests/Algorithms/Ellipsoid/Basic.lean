/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.Algorithms.Ellipsoid.Rounded
public import CslibFrontier.Algorithms.Ellipsoid.Khachiyan
public import CslibFrontier.Algorithms.Ellipsoid.Khachiyan.FixedPoint
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.Khachiyan
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Tests for ellipsoids and the central-cut ellipsoid method

The unit ellipsoid is the unit ball, contains its center and misses `(2, 0)`. Ellipsoids with
positive definite shape have positive finite volume, so the volume bounds are not vacuous. In
dimension one a central cut of `[-1, 1]` is bisection: shape `1 / 4`, center `-1 / 2`. The ball
`{x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2}` has a strong separation oracle cutting with normal `x - z`; it
answers `none` at the center and cuts at a point outside (from `[-1, 1]` towards `3` the new center
is `1 / 2`), and the ball sandwich theorem with it
finds a point of any unit disk `B(z, 1)` with `z ⬝ᵥ z ≤ 1` within `9` steps from the disk of radius
`2` about the origin.

With rounding: in the plane, the enlarged cut of the unit disk with normal `(1, 0)` has shape
`diag (11 / 24, 11 / 8)` and center `(-1 / 3, 0)`. Taking exactly these values is a rounded step
with `δ = 0`, so a one-step run from the unit disk meets the hypotheses of the run theorems and
they are not vacuous. The new ellipsoid contains the left half of the disk and has at most
`exp (-1 / 10)` times its volume.

Khachiyan's algorithm accepts a system with no inequalities and rejects `0 ≤ -1` in no variables,
which exercise the two added columns. It rejects the
infeasible system `x ≤ 0, -x ≤ -1`, and accepts `x ≤ 0, -x ≤ 0`, whose solutions have volume zero,
and the system `x₀ + x₁ ≤ 3, -x₀ ≤ -2, -x₁ ≤ -1`, whose only solution is `(2, 1)`.
-/

@[expose] public section

namespace Cslib.Algorithms.EllipsoidTests

open Matrix Cslib.Algorithms.Ellipsoid MeasureTheory

/-! ### The geometric step -/

/-- The center lies in its ellipsoid. -/
example : (0 : Fin 2 → ℝ) ∈ ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 :=
  center_mem_ellipsoid _ _

/-- The unit ellipsoid is the closed unit ball. -/
example : ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = {x | x ⬝ᵥ x ≤ 1} := by
  simpa using ellipsoid_sq_smul_one (ι := Fin 2) one_ne_zero 0

/-- A point outside the unit ball is not in the unit ellipsoid. -/
example : (![2, 0] : Fin 2 → ℝ) ∉ ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  rw [mem_ellipsoid]
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

/-- Ellipsoids with positive definite shape have positive finite volume, so the volume bounds are
not vacuous. -/
example : 0 < volume (ellipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) ∧
    volume (ellipsoid (1 : Matrix (Fin 3) (Fin 3) ℝ) 0) < ⊤ :=
  ⟨volume_ellipsoid_pos PosDef.one 0, volume_ellipsoid_lt_top PosDef.one 0⟩

/-- In dimension one a central cut halves the interval: the shape is divided by `4`. -/
example : centralCutShape (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] = (1 / 4 : ℝ) • 1 :=
  centralCutShape_of_card_eq_one 1 ![1] rfl

/-- In dimension one the guarded definition avoids `1 / 0` even at `a = 0`:
`centralCutShape 1 0` is `(1 / 4) • 1`, not `0`. -/
example : centralCutShape (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = (1 / 4 : ℝ) • 1 :=
  centralCutShape_of_card_eq_one 1 0 rfl

/-- In dimension one the updated determinant is `det A / 4`. -/
example : (centralCutShape (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1]).det = 1 / 4 := by
  rw [det_centralCutShape_of_card_eq_one 1 ![1] rfl, det_one, mul_one]

/-- In dimension two the updated determinant for `A = 1`, `a = (1, 0)` is `16 / 27`. -/
example : (centralCutShape (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0]).det = 16 / 27 := by
  rw [det_centralCutShape PosDef.one (by simp) (by decide), det_one]
  norm_num

/-- The volume shrinks under a central cut in dimension one. -/
example : volume (ellipsoid (centralCutShape (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1])
      (centralCutCenter 1 0 ![1])) <
    ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card (Fin 1) : ℝ) + 1)))) *
      volume (ellipsoid (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) :=
  volume_ellipsoid_centralCut_lt PosDef.one (by simp) 0

/-- In dimension one, cutting `[-1, 1]` with normal `1` keeps `[-1, 0]`, centered at `-1 / 2`. -/
example : centralCutCenter (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ![1] = ![-1 / 2] := by
  ext i
  fin_cases i
  simp [centralCutCenter, centralCutDir, dotProduct]
  norm_num

/-- The volume shrinks under a central cut in the plane. -/
example : volume (ellipsoid (centralCutShape (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0])
      (centralCutCenter 1 0 ![1, 0])) <
    ENNReal.ofReal (Real.exp (-1 / (2 * ((Fintype.card (Fin 2) : ℝ) + 1)))) *
      volume (ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) :=
  volume_ellipsoid_centralCut_lt PosDef.one (by simp) 0

/-! ### A strong separation oracle for a ball -/

/-- The separation oracle for the ball `{x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2}`: cut with normal
`x - z` at points outside. -/
noncomputable def ballSep {ι : Type*} [Fintype ι] (z : ι → ℝ) (r : ℝ) (x : ι → ℝ) :
    Option (ι → ℝ) :=
  open Classical in if (x - z) ⬝ᵥ (x - z) ≤ r ^ 2 then none else some (x - z)

theorem isStrongSeparationOracle_ballSep {ι : Type*} [Fintype ι] (z : ι → ℝ) (r : ℝ) :
    IsStrongSeparationOracle {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} (ballSep z r) where
  mem_of_eq_none {x} h := by
    unfold ballSep at h
    split_ifs at h with hx
    exact hx
  ne_zero_of_eq_some {x a} h := by
    unfold ballSep at h
    split_ifs at h with hx
    cases h
    intro h0
    rw [h0, zero_dotProduct] at hx
    exact hx (sq_nonneg r)
  separates {x a} h y hy := by
    unfold ballSep at h
    split_ifs at h with hx
    cases h
    rw [Set.mem_ofPred_eq] at hy
    have key (u w : ι → ℝ) (h : w ⬝ᵥ w < u ⬝ᵥ u) : u ⬝ᵥ w < u ⬝ᵥ u := by
      have hnn := dotProduct_star_self_nonneg (u - w)
      simp only [star_trivial, sub_dotProduct, dotProduct_sub, dotProduct_comm w u] at hnn
      linarith
    have := key (x - z) (y - z) (by linarith [not_le.mp hx])
    have hyx : (x - z) ⬝ᵥ y = (x - z) ⬝ᵥ (y - z) + (x - z) ⬝ᵥ z := by
      rw [dotProduct_sub]; ring
    have hxx : (x - z) ⬝ᵥ x = (x - z) ⬝ᵥ (x - z) + (x - z) ⬝ᵥ z := by
      rw [dotProduct_sub]; ring
    rw [hyx, hxx]
    linarith

/-- The oracle answers `none` at the center of the ball. -/
example : ballSep (0 : Fin 2 → ℝ) 1 0 = none := by
  simp [ballSep]

/-- At a point outside the ball the oracle cuts, and the method moves the center. -/
example : run (ballSep (![3] : Fin 1 → ℝ) 1) 1 0 1 =
    ⟨centralCutShape 1 (0 - ![3]), centralCutCenter 1 0 (0 - ![3])⟩ := by
  rw [run_succ, run_zero, step_of_eq_some]
  simp [ballSep, dotProduct]
  norm_num

/-- Cutting `[-1, 1]` towards the point `3` keeps `[0, 1]`: the new center is `1 / 2`. -/
example : (run (ballSep (![3] : Fin 1 → ℝ) 1) 1 0 1).center = ![1 / 2] := by
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [run_succ, run_zero, step_of_eq_some (a := 0 - ![3]) (by simp [ballSep, dotProduct]; norm_num)]
  ext i
  fin_cases i
  simp [centralCutCenter, centralCutDir, dotProduct]
  norm_num [h9]

/-- The iteration bound is not vacuous: started from the ball of radius `2` about the origin, the
method finds a point of any unit ball `B(z, 1)` with `z ⬝ᵥ z ≤ 1` in the plane within `9` steps,
since `2 · 2 · 3 · ln 2 < 9`. -/
example (z : Fin 2 → ℝ) (hz : z ⬝ᵥ z ≤ 1) :
    (run (ballSep z 1) ((2 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 9).center ∈
      {x | (x - z) ⬝ᵥ (x - z) ≤ 1 ^ 2} := by
  refine center_mem_of_ball_subset (isStrongSeparationOracle_ballSep z 1) one_pos two_pos
    subset_rfl (fun x hx => ?_) ?_
  · rw [Set.mem_ofPred_eq] at hx ⊢
    have hnn := dotProduct_star_self_nonneg ((x - z) - z)
    simp only [star_trivial, sub_dotProduct, dotProduct_sub, sub_zero] at hnn hx ⊢
    rw [dotProduct_comm z x] at hnn hx
    nlinarith
  · simp only [Fintype.card_fin, div_one]
    have := Real.log_two_lt_d9
    push_cast
    linarith

/-! ### The method with rounding -/

private lemma dir_eq : centralCutDir (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = ![1, 0] := by
  ext i
  fin_cases i <;> simp [centralCutDir, dotProduct, Fin.sum_univ_two]

/-- The enlarged shape after cutting the unit disk with normal `(1, 0)`. -/
theorem enlargedCutShape_eq :
    enlargedCutShape (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = !![11 / 24, 0; 0, 11 / 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [enlargedCutShape, dir_eq] <;> norm_num

/-- The new center after cutting the unit disk with normal `(1, 0)`. -/
example : centralCutCenter (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 0] = ![-1 / 3, 0] := by
  ext i
  fin_cases i <;> norm_num [centralCutCenter, dir_eq]

/-- The exact enlarged step is a rounded step with `δ = 0`. -/
theorem isRoundedCut_exact : IsRoundedCut 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ![1, 0]
    (enlargedCutShape 1 ![1, 0]) (centralCutCenter 1 0 ![1, 0]) where
  ne_zero := by simp
  isSymm := by
    rw [enlargedCutShape_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  abs_shape_sub_le := by simp
  abs_center_sub_le := by simp

/-- The shapes of a one-step run from the unit disk. -/
noncomputable def runShape : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | _ + 1 => enlargedCutShape 1 ![1, 0]

/-- The centers of a one-step run from the unit disk. -/
noncomputable def runCenter : ℕ → Fin 2 → ℝ
  | 0 => 0
  | _ + 1 => centralCutCenter 1 0 ![1, 0]

theorem isRoundedRun : IsRoundedRun 1 0 1 runShape runCenter fun _ => ![1, 0] where
  shape_zero := by simp [runShape]
  step k hk := by
    obtain rfl : k = 0 := by omega
    exact isRoundedCut_exact

/-- The new ellipsoid contains the left half of the unit disk. -/
example : ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ∩ {y | ![1, 0] ⬝ᵥ y ≤ 0} ⊆
    ellipsoid (runShape 1) (runCenter 1) :=
  isRoundedRun.subset_ellipsoid (by decide) one_pos (by norm_num) (by norm_num)
    (fun y hy => by simpa [runShape, runCenter] using hy.1)
    (fun k hk y hy => by
      obtain rfl : k = 0 := by omega
      simpa [runCenter] using hy.2) le_rfl

/-- The new ellipsoid has at most `exp (-1 / 10)` times the volume of the unit disk. -/
example : volume (ellipsoid (runShape 1) (runCenter 1)) ≤
    ENNReal.ofReal (Real.exp (-1 / 10)) * volume (ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0) := by
  have := isRoundedRun.volume_le (by decide) one_pos (by norm_num) (k := 1) le_rfl
  norm_num [runShape, runCenter] at this ⊢
  exact this

/-! ### Khachiyan's algorithm -/

/-- The run on `x₀ ≥ 1` in two variables, from the ball of radius `4` at precision `10`, cuts
at the first center `0` and finds a solution at the second center: the search succeeds within
three steps but not within one. -/
example : Khachiyan.search 10 3 (m := 1) (k := 2) !![-1, 0] ![-1] 4 = true := by
  decide +kernel

example : Khachiyan.search 10 1 (m := 1) (k := 2) !![-1, 0] ![-1] 4 = false := by
  decide +kernel

/-- With no inequalities, the system is feasible. -/
example : Khachiyan.isFeasible (m := 0) (n := 1) (Matrix.of fun i _ => i.elim0) ![] = true :=
  (Khachiyan.isFeasible_iff _ _).2 ⟨0, fun i => i.elim0⟩

/-- With no variables, the system `0 ≤ -1` is infeasible. -/
example : Khachiyan.isFeasible (m := 1) (n := 0) (Matrix.of fun _ j => j.elim0) ![-1] = false := by
  rw [Bool.eq_false_iff, ne_eq, Khachiyan.isFeasible_iff]
  rintro ⟨x, hx⟩
  have := hx 0
  norm_num [mulVec, dotProduct] at this

/-- The infeasible system `x ≤ 0, -x ≤ -1` is rejected. -/
example : Khachiyan.isFeasible (m := 2) (n := 1) !![1; -1] ![0, -1] = false := by
  rw [Bool.eq_false_iff, ne_eq, Khachiyan.isFeasible_iff]
  rintro ⟨x, hx⟩
  have h0 := hx 0
  have h1 := hx 1
  simp [mulVec, dotProduct] at h0 h1
  linarith

/-- The system `x ≤ 0, -x ≤ 0`, whose solutions have volume zero, is accepted. -/
example : Khachiyan.isFeasible (m := 2) (n := 1) !![1; -1] ![0, 0] = true :=
  (Khachiyan.isFeasible_iff _ _).2 ⟨0, fun i => by fin_cases i <;> simp⟩

/-- The system `x₀ + x₁ ≤ 3, -x₀ ≤ -2, -x₁ ≤ -1`, whose only solution is `(2, 1)`, is accepted. -/
example : Khachiyan.isFeasible (m := 3) (n := 2) !![1, 1; -1, 0; 0, -1] ![3, -2, -1] = true :=
  (Khachiyan.isFeasible_iff _ _).2
    ⟨![2, 1], fun i => by fin_cases i <;> norm_num [mulVec, dotProduct]⟩

/-! ### Khachiyan's algorithm in fixed point -/

/-- The fixed-point run on `x₀ ≥ 1`, written `-x₀ ≤ -1 / 1`, from the ball of radius `4` at
precision `10`: as in the rational run, the first center is cut and the second solves the system. -/
example : Khachiyan.intSearch 10 3 (m := 1) (k := 2) !![-1, 0] ![-1] 1 4 = true := by
  decide +kernel

example : Khachiyan.intSearch 10 1 (m := 1) (k := 2) !![-1, 0] ![-1] 1 4 = false := by
  decide +kernel

/-- The inequality `0 ≤ -1`, whose cuts are zero, is rejected. -/
example : Khachiyan.isFeasibleFixed (m := 1) (n := 0) (Matrix.of fun _ j => j.elim0) ![-1] =
    false := by
  rw [Bool.eq_false_iff, ne_eq, Khachiyan.isFeasibleFixed_iff]
  rintro ⟨x, hx⟩
  have := hx 0
  norm_num [mulVec, dotProduct] at this

/-- The infeasible system `x ≤ 0, -x ≤ -1` is rejected. -/
example : Khachiyan.isFeasibleFixed (m := 2) (n := 1) !![1; -1] ![0, -1] = false := by
  rw [Bool.eq_false_iff, ne_eq, Khachiyan.isFeasibleFixed_iff]
  rintro ⟨x, hx⟩
  have h0 := hx 0
  have h1 := hx 1
  simp [mulVec, dotProduct] at h0 h1
  linarith

/-- The system `x ≤ 0, -x ≤ 0`, whose solutions have volume zero, is accepted. -/
example : Khachiyan.isFeasibleFixed (m := 2) (n := 1) !![1; -1] ![0, 0] = true :=
  (Khachiyan.isFeasibleFixed_iff _ _).2 ⟨0, fun i => by fin_cases i <;> simp⟩

/-! ### The stored run -/

/-- The stored run on `x₀ ≥ 1` with the row `[-1]`, padded to dimension `2`, at precision `20`:
the parameters pass `runOk`, so it answers as `intSearch`, which accepts after three steps. The
kernel cannot unfold `ListMatrix.dotProduct` from a module, so the run is evaluated through
`runL_eq`. -/
example : Khachiyan.runL ⟨20, 3, 4, 1, 2, [⟨[-1], -1⟩]⟩ = true := by
  rw [Khachiyan.runL_eq (by decide +kernel)]
  decide +kernel

example : Khachiyan.runL ⟨20, 1, 4, 1, 2, [⟨[-1], -1⟩]⟩ = false := by
  rw [Khachiyan.runL_eq (by decide +kernel)]
  decide +kernel

/-- At precision `10` the parameters fail `108 d³ 4ᴺ ≤ R² 2ᵖ`, and the stored run takes no step. -/
example : Khachiyan.runL ⟨10, 3, 4, 1, 2, [⟨[-1], -1⟩]⟩ = false :=
  Khachiyan.runL_of_runOk_eq_false (by decide +kernel)

/-- In dimension `2` the row `[0, 0, 7]` is zero, so `0 ≤ -1` is never satisfied. -/
example : Khachiyan.runL ⟨20, 3, 4, 1, 2, [⟨[0, 0, 7], -1⟩]⟩ = false := by
  rw [Khachiyan.runL_eq (by decide +kernel)]
  decide +kernel

end Cslib.Algorithms.EllipsoidTests

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.Geometry.CAT0.Tables

/-! A concrete Hadamard class and a tangent cone of the real line in that class. -/

public section

namespace CslibFrontierTests.CAT0TangentCone

open Cslib Cslib.CAT0 Filter

/-- The Hadamard class of all complete CAT(0) spaces. -/
def completeCAT0 : HadamardClass where
  Mem Y := CompleteCAT0Space Y
  cat0 _ _ hY := hY
  rescale Y _ _ _ hY := by
    have : CompleteCAT0Space Y := hY
    infer_instance
  convex Y _ S hY hS hmid := by
    have : CompleteCAT0Space Y := hY
    exact
      { toCompleteSpace := hS.isComplete.completeSpace_coe
        exists_mid := fun x y => by
          obtain ⟨m, hm, h⟩ := hmid x x.property y y.property
          exact ⟨⟨m, hm⟩, fun z => h z⟩ }
  ultralimit X _ o hX := by
    have (k : ℕ) : CompleteCAT0Space (X k) := hX k
    infer_instance

-- The logarithm of a point one unit from the origin has norm one.
example :
    ∃ T : TangentCone ℝ 0, completeCAT0.Mem T.C ∧ dist T.cone.tip (T.log 1) = 1 := by
  obtain ⟨T, hT⟩ := completeCAT0.exists_tangentCone (inferInstance : CompleteCAT0Space ℝ) 0
  refine ⟨T, hT, ?_⟩
  norm_num [T.dist_tip_log, Real.dist_eq]

end CslibFrontierTests.CAT0TangentCone

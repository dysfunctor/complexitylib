/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.AffinePartition
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.CircuitLearning

/-!
# Query learning from affine subspace partitions

## Main definitions

* `BitString.AffinePartition` witnesses the partition of the input cube.
* `runKM` is the distribution of the decoded circuit on the membership oracle.

## Main results

* `kmCode_learns_affinePartition` uses the spectral one-norm bound for the partition.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.26(c).
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString PACLearning

/-- **Exercise 3.26(c)** [ODonnell2014]. A partition into at most `s` affine cells
gives a polynomial-time query learner with no restriction on codimension.
The partition and its labels are not supplied to the machine. -/
theorem kmCode_learns_affinePartition {n d m s : ℕ} {α : Type*} [Fintype α]
    {f : BooleanFunction n} (P : AffinePartition f α) (hs : Fintype.card α ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hd : 2 / ε + 32 * (s : ℝ) ^ 2 / ε ^ 2 ≤ d)
    (hm : 44 * d ^ 2 * (n + 2) ≤ m) :
    (runKM f d m).toOuterMeasure {g | ε < uniformError f g} ≤ ENNReal.ofReal (1 / 10) := by
  apply kmCode_learns_spectralNorm (L := s) _ hε hd hm
  exact (P.sum_abs_fourierCoeff_le signVal (B := 1) (by simp)).trans
    (by rw [one_mul]; exact_mod_cast hs)

end Cslib.MachineLearning.UniformLearning

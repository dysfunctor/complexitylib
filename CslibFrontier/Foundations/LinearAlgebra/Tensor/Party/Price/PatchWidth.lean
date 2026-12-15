/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.TriangleWidth
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local increments of mean width on a convex patch

Around each vertex, magnify the directions from that vertex to every point of the
configuration. After adjoining the vertex vector itself, the sum of the resulting width
increments tends to the width of the original configuration. A Gaussian direction almost
surely has a unique maximizing vertex, whose projected length supplies the surviving term.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma
  2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Topology

namespace Cslib.DiagonalRate

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- The finite set of directions from `v` to a configuration, magnified by `r`. -/
@[expose] noncomputable def vertexDirections (V : Finset E) (v : E) (r : ℝ) : Finset E :=
  V.image (fun x => r • (x - v))

private theorem support_vertexDirections {V : Finset E} (hV : V.Nonempty) (v g : E)
    {r : ℝ} (hr : 0 ≤ r) :
    polytopeSupport (hV.image (fun x => r • (x - v))) g =
      r * (polytopeSupport hV g - ⟪v, g⟫) := by
  unfold polytopeSupport
  rw [sup'_image]
  simp only [Function.comp_def, real_inner_smul_left, inner_sub_left, ← mul₀_sup' hr]
  congr 1
  exact (map_finset_sup' (OrderIso.subRight _) hV (fun x => ⟪x, g⟫)).symm

private theorem ae_injective_inner (V : Finset E) :
    ∀ᵐ g ∂stdGaussian E, Set.InjOn (fun v => ⟪v, g⟫) V := by
  have hp (v w : V) : ∀ᵐ g ∂stdGaussian E, ⟪(v : E), g⟫ = ⟪(w : E), g⟫ → v = w := by
    by_cases h : v = w
    · exact ae_of_all _ fun _ _ => h
    · have hn : (v : E) - (w : E) ≠ 0 := sub_ne_zero.mpr (fun he => h (Subtype.ext he))
      have hnull := stdGaussian_inner_mem_le hn (measurableSet_singleton (0 : ℝ))
      rw [measure_singleton, mul_zero, nonpos_iff_eq_zero] at hnull
      have hae : ∀ᵐ g ∂stdGaussian E, ⟪(v : E) - w, g⟫ ≠ 0 := by simpa [ae_iff] using hnull
      filter_upwards [hae] with g hg
      rw [inner_sub_left, sub_ne_zero] at hg
      exact fun h' => (hg h').elim
  filter_upwards [ae_all_iff.mpr fun v => ae_all_iff.mpr (hp v)] with g hg
  intro v hv w hw hh
  exact congrArg Subtype.val (hg ⟨v, hv⟩ ⟨w, hw⟩ hh)

/-- Summing the limiting Gaussian marginal contributions over vertices gives exactly the
mean width. Including the origin in the vertex set ensures the support is nonnegative. -/
theorem tendsto_sum_meanWidth_vertexDirections {V : Finset E} (h0 : 0 ∈ V) :
    Tendsto (fun n : ℕ => ∑ v ∈ V, (meanWidth (insert v (vertexDirections V v n)) -
      meanWidth (vertexDirections V v n))) atTop (𝓝 (meanWidth V)) := by
  classical
  have hV : V.Nonempty := ⟨0, h0⟩
  let s (g : E) := polytopeSupport hV g
  let gap (n : ℕ) (v g : E) := max 0 (⟪v, g⟫ - n * (s g - ⟪v, g⟫))
  let winner (v g : E) := if s g = ⟪v, g⟫ then max 0 ⟪v, g⟫ else 0
  have hle (v : E) (hv : v ∈ V) (g : E) : ⟪v, g⟫ ≤ s g :=
    le_sup' (fun x => ⟪x, g⟫) hv
  have hconv (v : E) (hv : v ∈ V) :
      Tendsto (fun n => ∫ g, gap n v g ∂stdGaussian E) atTop
        (𝓝 (∫ g, winner v g ∂stdGaussian E)) := by
    have hs : Continuous s := Continuous.finset_sup'_apply hV fun _ _ => by fun_prop
    apply tendsto_integral_of_dominated_convergence (fun g : E => |⟪v, g⟫|)
    · intro n
      dsimp [gap]
      fun_prop
    · exact (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)).abs
    · intro n
      filter_upwards with g
      have hh := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (sub_nonneg.mpr (hle v hv g))
      change |max 0 _| ≤ _
      grind
    · filter_upwards with g
      by_cases hh : s g = ⟪v, g⟫
      · simp [gap, winner, hh]
      · have hpos : 0 < s g - ⟪v, g⟫ := sub_pos.mpr ((hle v hv g).lt_of_ne (Ne.symm hh))
        have ht : Tendsto (fun n : ℕ => (n : ℝ) * (s g - ⟪v, g⟫)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hpos
        apply tendsto_const_nhds.congr'
        filter_upwards [ht.eventually_ge_atTop ⟪v, g⟫] with n hn
        simp [gap, winner, hh, max_eq_left (sub_nonpos.mpr hn)]
  have hinc (v : E) (n : ℕ) :
      meanWidth (insert v (vertexDirections V v n)) - meanWidth (vertexDirections V v n) =
        √(2 * π) * ∫ g, gap n v g ∂stdGaussian E := by
    let B := vertexDirections V v n
    have hB : B.Nonempty := hV.image _
    rw [meanWidth, dite_eq_left (insert_nonempty ..), meanWidth, dite_eq_left hB, ← mul_sub,
      ← integral_sub (integrable_support (insert_nonempty ..)) (integrable_support hB)]
    congr 1
    apply integral_congr_ae
    filter_upwards with g
    rw [sup'_insert hB]
    have hh := support_vertexDirections hV v g (Nat.cast_nonneg n)
    change max ⟪v, g⟫ (polytopeSupport hB g) - polytopeSupport hB g = _
    rw [show polytopeSupport hB g = _ from hh]
    dsimp [gap, s]
    grind
  have hi (v : E) : Integrable (winner v) (stdGaussian E) := by
    have hs : Continuous s := Continuous.finset_sup'_apply hV fun _ _ => by fun_prop
    let A := {g : E | s g = ⟪v, g⟫}
    have hm : MeasurableSet A := (isClosed_eq hs (by fun_prop)).measurableSet
    have hf := (integrable_const (μ := stdGaussian E) (0 : ℝ)).sup
      (IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v))
    exact hf.indicator hm
  have hsum : (∑ v ∈ V, ∫ g, winner v g ∂stdGaussian E) = ∫ g, s g ∂stdGaussian E := by
    rw [← integral_finsetSum _ fun v _ => hi v]
    apply integral_congr_ae
    filter_upwards [ae_injective_inner V] with g hg
    obtain ⟨v, hv, hw⟩ := exists_mem_eq_sup' hV (fun v => ⟪v, g⟫)
    have hvw : s g = ⟪v, g⟫ := hw
    have hn : 0 ≤ s g := by simpa using hle 0 h0 g
    rw [sum_eq_single_of_mem v hv]
    · simp [winner, hvw, max_eq_right (hvw ▸ hn)]
    · intro w hw' hne
      have : s g ≠ ⟪w, g⟫ := fun h => hne (hg hw' hv (h.symm.trans hvw))
      simp [winner, this]
  simp_rw [hinc, ← mul_sum]
  rw [meanWidth, dite_eq_left hV]
  change Tendsto _ _ (𝓝 (√(2 * π) * ∫ g, s g ∂stdGaussian E))
  rw [← hsum]
  exact tendsto_const_nhds.mul (tendsto_finsetSum V hconv)

end Cslib.DiagonalRate

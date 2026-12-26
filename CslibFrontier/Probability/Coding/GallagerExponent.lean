/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Gallager's single-letter exponent

The derivative of the single-letter exponent at zero is the mutual information for the
chosen input distribution. The exponent uses natural logarithms, while the mutual
information API uses bits. This is the positivity step in the proof of [Roth2006],
Theorem 4.22 (Chapter 4, Notes).

## Main results

* `hasDerivAt_gallagerExponent_zero` identifies the derivative at zero.
* `exists_pos_gallagerExponent_sub_of_lt_capacity` gives a positive exponent below capacity.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Chapter 4, Notes, pp. 142–144.
-/

public section

namespace Cslib.Probability.PMF

open Filter Finset
open scoped Topology

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Gallager's single-letter exponent in nats for the channel `W` and input law `P`.
The coding bound uses `ρ ∈ [0, 1]`. The formula also defines a real function near zero. -/
@[expose] noncomputable def gallagerExponent (W : X → PMF Y) (P : PMF X) (ρ : ℝ) : ℝ :=
  -Real.log (∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))

private theorem hasDerivAt_rpow_inv_one_add_zero {a : ℝ} (ha : 0 ≤ a) :
    HasDerivAt (fun ρ : ℝ => a ^ (1 / (1 + ρ))) (-(a * Real.log a)) 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_mul, neg_zero]
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
    have hr' : 0 < 1 + r := by linarith
    exact Real.zero_rpow (one_div_ne_zero hr'.ne')
  · have hlin : HasDerivAt (fun ρ : ℝ => 1 + ρ) 1 0 := (hasDerivAt_id 0).const_add 1
    have hinv : HasDerivAt (fun ρ : ℝ => 1 / (1 + ρ)) (-1) 0 := by
      have h := hlin.inv (show (1 : ℝ) + 0 ≠ 0 by norm_num)
      change HasDerivAt (fun ρ : ℝ => (1 + ρ)⁻¹) _ 0 at h
      simpa only [one_div, add_zero, one_pow, div_one] using h
    convert hinv.const_rpow ha using 1
    simp only [add_zero, div_one, Real.rpow_one]
    ring

omit [Fintype Y] in
private theorem hasDerivAt_gallagerTerm (W : X → PMF Y) (P : PMF X) (y : Y) :
    HasDerivAt (fun ρ : ℝ =>
      (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
      (((P.bind W) y).toReal * Real.log ((P.bind W) y).toReal -
        ∑ x, (P x).toReal * ((W x y).toReal * Real.log (W x y).toReal)) 0 := by
  let f (ρ : ℝ) := ∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))
  have hf0 : f 0 = ((P.bind W) y).toReal := by
    simp only [f, add_zero, div_one, Real.rpow_one, bind_apply_toReal]
  change HasDerivAt (fun ρ : ℝ => f ρ ^ (1 + ρ)) _ 0
  rcases (ENNReal.toReal_nonneg (a := (P.bind W) y)).eq_or_lt with hm | hm
  · have hz (x : X) : (P x).toReal * (W x y).toReal = 0 := by
      apply le_antisymm _ (by positivity)
      rw [hm, bind_apply_toReal]
      exact single_le_sum (f := fun x => (P x).toReal * (W x y).toReal)
        (fun i _ => by positivity) (mem_univ x)
    have hzsum : (∑ x, (P x).toReal * ((W x y).toReal * Real.log (W x y).toReal)) = 0 := by
      simp only [← mul_assoc, hz, zero_mul, sum_const_zero]
    rw [← hm, hzsum, zero_mul, sub_zero]
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with r hr
    have hr' : 0 < 1 + r := by linarith
    have hfr : f r = 0 := by
      apply sum_eq_zero
      intro x _
      rcases mul_eq_zero.mp (hz x) with h | h
      · rw [h, zero_mul]
      · rw [h, Real.zero_rpow (by positivity), mul_zero]
    rw [hfr, Real.zero_rpow hr'.ne']
  · have hf : HasDerivAt f
        (∑ x, (P x).toReal * (-((W x y).toReal * Real.log (W x y).toReal))) 0 :=
      HasDerivAt.fun_sum fun x _ =>
        (hasDerivAt_rpow_inv_one_add_zero ENNReal.toReal_nonneg).const_mul _
    have hlin : HasDerivAt (fun ρ : ℝ => 1 + ρ) 1 0 := (hasDerivAt_id 0).const_add 1
    convert hf.rpow hlin (hf0 ▸ hm) using 1
    simp only [hf0, zero_add, add_neg_cancel, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      mul_neg, sum_neg_distrib, sub_eq_add_neg, add_comm]

private theorem gallagerSum_zero (W : X → PMF Y) (P : PMF X) :
    (∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + (0 : ℝ)))) ^
      (1 + (0 : ℝ))) = 1 := by
  simp only [add_zero, div_one, Real.rpow_one, ← bind_apply_toReal]
  exact sum_toReal (P.bind W)

/-- Gallager's single-letter exponent starts at zero for every input law. -/
theorem gallagerExponent_zero (W : X → PMF Y) (P : PMF X) : gallagerExponent W P 0 = 0 := by
  rw [gallagerExponent, gallagerSum_zero W P, Real.log_one, neg_zero]

/-- The derivative at zero of Gallager's exponent in nats is the input–output mutual
information, converted from bits to nats. Zero-probability transitions and outputs are allowed. -/
theorem hasDerivAt_gallagerExponent_zero (W : X → PMF Y) (P : PMF X) :
    HasDerivAt (gallagerExponent W P) (Real.log 2 * mutualInfo (channelJoint P W)) 0 := by
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset Y))
    (fun y _ => hasDerivAt_gallagerTerm W P y)
  have hz := gallagerSum_zero W P
  have hne : (∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + (0 : ℝ)))) ^
      (1 + (0 : ℝ))) ≠ 0 := hz.trans_ne one_ne_zero
  unfold gallagerExponent
  convert (hsum.log hne).neg using 1
  rw [hz, div_one, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, channelJoint,
    map_snd_bind_pair, conditionalEntropy_bind_pair, entropy_eq_sum]
  simp only [entropy_eq_sum, Real.negMulLog, neg_mul, sum_neg_distrib, sum_sub_distrib, mul_neg,
    ← mul_div_assoc, ← sum_div, mul_sum]
  rw [Finset.sum_comm (f := fun x y => (P x).toReal * ((W x y).toReal * Real.log (W x y).toReal))]
  field_simp [ne_of_gt (Real.log_pos one_lt_two)]
  ring

/-- Below the information capacity, some input law and positive Gallager parameter give
a positive single-letter error exponent. Both the rate and the capacity in the hypothesis
are expressed in nats per channel use. -/
theorem exists_pos_gallagerExponent_sub_of_lt_capacity [Nonempty X] (W : X → PMF Y) {R : ℝ}
    (hR : R < Real.log 2 * infoCapacity W) :
    ∃ (P : PMF X) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 0 < gallagerExponent W P ρ - ρ * R := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : R / Real.log 2 < infoCapacity W := (div_lt_iff₀ hlog).2 (by rwa [mul_comm])
  obtain ⟨P, hP⟩ : ∃ P : PMF X, R / Real.log 2 < mutualInfo (channelJoint P W) := by
    by_contra! h
    exact (not_lt_of_ge (infoCapacity_le h)) hlt
  have hgap : 0 < Real.log 2 * mutualInfo (channelJoint P W) - R := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ hlog).1 hP
  let f (ρ : ℝ) := gallagerExponent W P ρ - ρ * R
  have hf : HasDerivAt f (Real.log 2 * mutualInfo (channelJoint P W) - R) 0 := by
    simpa only [id, one_mul] using
      (hasDerivAt_gallagerExponent_zero W P).fun_sub ((hasDerivAt_id 0).mul_const R)
  have hf0 : f 0 = 0 := by simp only [f, gallagerExponent_zero, zero_mul, sub_zero]
  have hslope : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ⁻¹ * f ρ := by
    simpa only [zero_add, hf0, sub_zero, smul_eq_mul] using
      hf.tendsto_slope_zero_right.eventually (eventually_gt_nhds hgap)
  have hnear : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρ₁, hpos⟩ :=
    (eventually_mem_nhdsWithin.and (hnear.and hslope)).exists
  exact ⟨P, ρ, hρ, hρ₁, pos_of_mul_pos_right hpos (inv_nonneg.mpr hρ.le)⟩

/-- The sum inside Gallager's logarithm is positive on the parameter interval. -/
theorem gallagerSum_pos (W : X → PMF Y) (P : PMF X) {ρ : ℝ} :
    0 < ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  obtain ⟨x, hx⟩ := P.support_nonempty
  obtain ⟨y, hy⟩ := (W x).support_nonempty
  have hx' := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (P.apply_ne_top x)
  have hy' := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) ((W x).apply_ne_top y)
  apply (sum_pos_iff_of_nonneg fun i _ => by positivity).2
  refine ⟨y, mem_univ _, Real.rpow_pos_of_pos ?_ _⟩
  exact (sum_pos_iff_of_nonneg fun i _ => by positivity).2
    ⟨x, mem_univ _, mul_pos hx' (Real.rpow_pos_of_pos hy' _)⟩

/-- Gallager's random coding exponent optimized over input laws and the Gallager parameter,
with the rate and the resulting exponent expressed in nats per channel use.
For an empty input alphabet the feasible set is empty and the real supremum is zero. -/
noncomputable def gallagerRateExponent (W : X → PMF Y) (R : ℝ) : ℝ :=
  sSup {e : ℝ | ∃ (P : PMF X) (ρ : ℝ), ρ ∈ Set.Icc 0 1 ∧
    e = gallagerExponent W P ρ - ρ * R}

private theorem continuous_gallagerExponent_simplex (W : X → PMF Y) :
    Continuous (fun z : Convexity.StdSimplex ℝ X × Set.Icc (0 : ℝ) 1 =>
      gallagerExponent W (ofStdSimplex z.1) z.2) := by
  let S := Convexity.StdSimplex ℝ X × Set.Icc (0 : ℝ) 1
  have hρ : Continuous (fun z : S => (z.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
  have hbase : Continuous (fun z : S => 1 + (z.2 : ℝ)) := continuous_const.add hρ
  have hbasepos (z : S) : 0 < 1 + (z.2 : ℝ) := by linarith [z.2.property.1]
  have hpow : Continuous (fun z : S => 1 / (1 + (z.2 : ℝ))) :=
    continuous_const.div hbase (fun z => (hbasepos z).ne')
  have hinner (y : Y) : Continuous (fun z : S =>
      ∑ x, z.1.weights x * (W x y).toReal ^ (1 / (1 + (z.2 : ℝ)))) := by
    apply continuous_finsetSum
    intro x _
    exact ((Convexity.StdSimplex.continuous_weights_apply ℝ x).comp continuous_fst).mul
      (continuous_const.rpow hpow (fun z => Or.inr (one_div_pos.2 (hbasepos z))))
  have hsum : Continuous (fun z : S =>
      ∑ y, (∑ x, z.1.weights x * (W x y).toReal ^ (1 / (1 + (z.2 : ℝ)))) ^ (1 + (z.2 : ℝ))) :=
    continuous_finsetSum _ fun y _ => (hinner y).rpow hbase fun z => Or.inr (hbasepos z)
  unfold gallagerExponent
  simp only [toReal_ofStdSimplex]
  refine (hsum.log fun z => ?_).neg
  simpa only [toReal_ofStdSimplex] using (gallagerSum_pos W (ofStdSimplex z.1) (ρ := z.2)).ne'

/-- A finite channel with a nonempty input alphabet attains the optimized Gallager exponent. -/
theorem exists_gallagerRateExponent_eq [Nonempty X] (W : X → PMF Y) (R : ℝ) :
    ∃ (P : PMF X) (ρ : ℝ), ρ ∈ Set.Icc 0 1 ∧
      gallagerRateExponent W R = gallagerExponent W P ρ - ρ * R ∧
      ∀ (Q : PMF X) (τ : ℝ), τ ∈ Set.Icc 0 1 →
        gallagerExponent W Q τ - τ * R ≤ gallagerRateExponent W R := by
  let S := Convexity.StdSimplex ℝ X × Set.Icc (0 : ℝ) 1
  let : Nonempty S := ⟨toStdSimplex (PMF.pure (Classical.arbitrary X)), ⟨0, le_rfl, zero_le_one⟩⟩
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hρ : Continuous (fun z : S => (z.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
  have hcont : Continuous (fun z : S =>
      gallagerExponent W (ofStdSimplex z.1) z.2 - z.2 * R) :=
    (continuous_gallagerExponent_simplex W).sub (hρ.mul continuous_const)
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  rw [isMaxOn_univ_iff] at hz
  have hmax : IsGreatest
      {e : ℝ | ∃ (P : PMF X) (ρ : ℝ), ρ ∈ Set.Icc 0 1 ∧
        e = gallagerExponent W P ρ - ρ * R}
      (gallagerExponent W (ofStdSimplex z.1) z.2 - z.2 * R) := by
    refine ⟨⟨ofStdSimplex z.1, z.2, z.2.property, rfl⟩, ?_⟩
    rintro e ⟨P, ρ, hρ, rfl⟩
    simpa only [ofStdSimplex_toStdSimplex] using hz (toStdSimplex P, ⟨ρ, hρ⟩)
  refine ⟨ofStdSimplex z.1, z.2, z.2.property, hmax.csSup_eq, ?_⟩
  intro Q τ hτ
  rw [gallagerRateExponent, hmax.csSup_eq]
  exact hmax.2 ⟨Q, τ, hτ, rfl⟩

/-- The optimized Gallager exponent is positive below finite-channel capacity. -/
theorem gallagerRateExponent_pos_of_lt_capacity [Nonempty X] (W : X → PMF Y) {R : ℝ}
    (hR : R < Real.log 2 * infoCapacity W) : 0 < gallagerRateExponent W R := by
  obtain ⟨P, ρ, hρ, hρ₁, hpos⟩ := exists_pos_gallagerExponent_sub_of_lt_capacity W hR
  obtain ⟨_, _, _, _, hmax⟩ := exists_gallagerRateExponent_eq W R
  exact hpos.trans_le (hmax P ρ ⟨hρ.le, hρ₁⟩)

-- The noiseless binary channel with a uniform input has one bit of mutual information.
private example :
    HasDerivAt (gallagerExponent (PMF.pure : Bool → PMF Bool) (PMF.uniformOfFintype Bool))
      (Real.log 2) 0 := by
  have h := hasDerivAt_gallagerExponent_zero (PMF.pure : Bool → PMF Bool)
    (PMF.uniformOfFintype Bool)
  rw [mutualInfo_channelJoint_of_const_entropy (h := 0) entropy_pure, PMF.bind_pure,
    entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
    sub_zero, mul_one] at h
  exact h

-- A constant binary output leaves one output symbol unreachable, even with full input support.
private example :
    HasDerivAt (gallagerExponent (fun _ : Bool => PMF.pure false) (PMF.uniformOfFintype Bool))
      0 0 := by
  simpa only [channelJoint, mutualInfo_bind_map_prodMk, mul_zero] using
    hasDerivAt_gallagerExponent_zero (fun _ : Bool => PMF.pure false) (PMF.uniformOfFintype Bool)

end Cslib.Probability.PMF

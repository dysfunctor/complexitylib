/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.Kernel.Basic
public import CslibFrontier.MachineLearning.LossMinimization.Hinge
public import CslibFrontier.MachineLearning.LossMinimization.Squared
public import CslibFrontier.MachineLearning.Rademacher.Linear
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.MachineLearning.Kernel.Representer
import CslibFrontier.MachineLearning.Rademacher.UniformMargin
import CslibFrontier.Probability.PMF.ToReal

/-!
# Generalization bounds for kernel classes

This module develops statistical learning guarantees for kernel-based hypothesis classes in any
real reproducing kernel Hilbert space `H` over `X`, bridging `CslibFrontier.MachineLearning.Kernel`
with the Rademacher, margin, and stability layers (`Rademacher.Linear`, `Rademacher.UniformMargin`,
`LossMinimization.Hinge`, `LossMinimization.Squared`):

1. **Kernel hypothesis balls and representation independence.** The RKHS norm ball
   `rkhsBall H B = {⇑f | f : H, ‖f‖ ≤ B}` coincides with `linearPredictors (feature H) B`
   (`rkhsBall_eq_linearPredictors`). More strongly, for **any** real Hilbert space `E` and any
   feature map `φ : X → E` realizing the same kernel (`∀ x y, ⟪φ x, φ y⟫ = scalarKernel H x y`),
   the function class `linearPredictors φ B` equals `rkhsBall H B`
   (`linearPredictors_eq_rkhsBall_of_inner_eq`): the hypothesis class depends only on the kernel,
   not on the feature-space realization.
2. **Kernel Rademacher complexity** [MohriRostamizadehTalwalkar2018, Theorem 6.12;
   BartlettMendelson2002, Lemma 22 (Rademacher analogue, without their factor-2 complexity
   convention)]:
   * Trace form (`empiricalRademacherComplexity_rkhsBall_le_sqrt`):
     `R̂_S(rkhsBall H B) ≤ B √(∑ i, scalarKernel H (S i) (S i)) / m`.
   * Diagonal-bound form (`empiricalRademacherComplexity_rkhsBall_le`): when
     `scalarKernel H (S i) (S i) ≤ r²` (`0 ≤ r`), `R̂_S(rkhsBall H B) ≤ B r / √m`.
3. **Kernel margin generalization bounds** [MohriRostamizadehTalwalkar2018, Corollary 6.13,
   Theorem 5.9]: fixed-margin (`rkhsBall_margin_bound`), data-dependent trace
   (`rkhsBall_empirical_margin_bound`), and uniform-in-margin (`rkhsBall_uniform_margin_bound`)
   generalization bounds on finite sample domains (inherited from `Rademacher.Margin` and
   `Rademacher.UniformMargin`).
4. **Kernel Soft-SVM and Kernel Ridge Regression** [ShalevShwartzBenDavid2014, Section 16.2]:
   with positive regularization, both objectives attain their minima in any real RKHS,
   including infinite-dimensional spaces, by the Representer Theorem (`exists_isRLM_kernelSoftSVM`,
   `exists_isRLM_kernelRidge`). Combined with `norm_feature_le_iff`, the general-Hilbert-space
   stability oracle inequalities in `LossMinimization.Hinge`
   (`IsRLM.integral_trueRisk_hingeLoss_le`) and `LossMinimization.Squared`
   (`IsRLM.integral_trueRisk_squaredLoss_le_add`) apply directly on arbitrary measurable spaces.
5. **Classical kernel bounds**: dimension-free Rademacher and margin bounds for the Gaussian RBF
   kernel (`gaussianKernel`, diagonal `1`) and the polynomial kernel (`polyKernel`).

## Main definitions

* `Cslib.MachineLearning.Kernel.rkhsBall`: the function class `{⇑f | f : H, ‖f‖ ≤ B}`.
* `Cslib.MachineLearning.Kernel.kernelPredictors`: the canonical norm-`B` hypothesis class of a
  positive semidefinite kernel `K : Matrix X X ℝ`.

## Main results

* `Cslib.MachineLearning.Kernel.linearPredictors_eq_rkhsBall_of_inner_eq`: representation
  independence of kernel hypothesis balls across all Hilbert-space feature maps realizing `K`.
* `Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le_sqrt`,
  `Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le`,
  `Cslib.MachineLearning.Kernel.rademacherComplexity_rkhsBall_le`: trace and uniform Rademacher
  bounds [MohriRostamizadehTalwalkar2018, Theorem 6.12].
* `Cslib.MachineLearning.Kernel.rkhsBall_margin_bound`,
  `Cslib.MachineLearning.Kernel.rkhsBall_empirical_margin_bound`,
  `Cslib.MachineLearning.Kernel.rkhsBall_uniform_margin_bound`: fixed-margin, data-dependent, and
  uniform-in-margin generalization bounds [MohriRostamizadehTalwalkar2018, Corollary 6.13].
* `Cslib.MachineLearning.Kernel.exists_isRLM_kernelSoftSVM`,
  `Cslib.MachineLearning.Kernel.exists_isRLM_kernelRidge`: Kernel Soft-SVM and Kernel Ridge
  Regression have global minimizers in any real RKHS for every positive regularization weight.
* `Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_gaussianKernel_le`,
  `Cslib.MachineLearning.Kernel.gaussianKernel_submatrix_margin_bound`,
  `Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_polyKernel_le`: concrete Gaussian
  RBF and polynomial kernel bounds.

## References

* [P. L. Bartlett, S. Mendelson, *Rademacher and Gaussian Complexities: Risk Bounds and
  Structural Results*][BartlettMendelson2002], Lemma 22
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Section 6.3.3, Theorem 6.12 and Corollary 6.13
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Sections 16.2 and 26.2
-/

public noncomputable section

open Finset Submodule
open scoped BigOperators RealInnerProductSpace

namespace Cslib.MachineLearning.Kernel

open Cslib.BitString

/-! ### Kernel hypothesis balls and representation independence -/

section HypothesisBall

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H X ℝ]

/-- The ball of radius `B` in a real RKHS `H`, viewed as a set of real-valued predictors on `X`. -/
def rkhsBall (B : ℝ) : Set (X → ℝ) :=
  (fun f : H => (f : X → ℝ)) '' Metric.closedBall 0 B

theorem mem_rkhsBall {B : ℝ} {h : X → ℝ} :
    h ∈ rkhsBall H B ↔ ∃ f : H, ‖f‖ ≤ B ∧ (f : X → ℝ) = h := by
  simp only [rkhsBall, Set.mem_image, Metric.mem_closedBall, dist_zero_right]

variable [CompleteSpace H]

/-- The RKHS ball `rkhsBall H B` coincides with `linearPredictors (feature H) B`. -/
theorem rkhsBall_eq_linearPredictors (B : ℝ) :
    rkhsBall H B = linearPredictors (feature H) B := by
  ext h
  simp only [mem_rkhsBall, mem_linearPredictors]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  have heq : (fun x => ⟪f, feature H x⟫) = (f : X → ℝ) := funext fun x => inner_feature f x
  rw [heq]

/-- The canonical norm-`B` kernel predictor class associated with a positive semidefinite scalar
kernel `K : Matrix X X ℝ`, taking the PSD proof directly so statements need not carry `Fact`. -/
def kernelPredictors (K : Matrix X X ℝ) (hK : K.PosSemidef) (B : ℝ) : Set (X → ℝ) :=
  letI : Fact K.PosSemidef := ⟨hK⟩
  rkhsBall (ScalarRKHS K) B

theorem kernelPredictors_eq_rkhsBall (K : Matrix X X ℝ) [Fact K.PosSemidef] (B : ℝ) :
    kernelPredictors K Fact.out B = rkhsBall (ScalarRKHS K) B := by
  rw [kernelPredictors]

/-- **Representation independence of kernel hypothesis balls**: for any real Hilbert space `E` and
any feature map `φ : X → E` realizing the scalar kernel of `H` (`⟪φ x, φ y⟫ = scalarKernel H x y`),
the bounded-norm linear predictor class `linearPredictors φ B` coincides as a set of functions
`X → ℝ` with `rkhsBall H B`. -/
theorem linearPredictors_eq_rkhsBall_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : X → E}
    (hφ : ∀ x y, ⟪φ x, φ y⟫ = scalarKernel H x y) (B : ℝ) :
    linearPredictors φ B = rkhsBall H B := by
  let S := Submodule.span ℝ (Set.range φ)
  let V : Submodule ℝ E := S.topologicalClosure
  have : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  have hmemφ : ∀ x : X, φ x ∈ V := fun x =>
    Submodule.le_topologicalClosure S (Submodule.subset_span ⟨x, rfl⟩)
  let _instRKHS : RKHS ℝ V X ℝ :=
    { coeCLM := ContinuousLinearMap.pi fun x => (innerSL ℝ (φ x)).comp V.subtypeL
      coeCLM_injective := (injective_iff_map_eq_zero _).2 fun v hv => by
        have hS : S ≤ (ℝ ∙ (v : E))ᗮ := Submodule.span_le.2 <| by
          rintro _ ⟨x, rfl⟩
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          simpa using congrFun hv x
        have hV : V ≤ (ℝ ∙ (v : E))ᗮ :=
          Submodule.topologicalClosure_minimal S hS (ℝ ∙ (v : E)).isClosed_orthogonal
        have hself : ⟪(v : E), (v : E)⟫ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hV v.property))
        exact Subtype.ext (inner_self_eq_zero.1 hself) }
  have hfeat : ∀ x : X, feature V x = (⟨φ x, hmemφ x⟩ : V) := fun x =>
    ext_inner_right ℝ fun v => by rw [feature_inner]; rfl
  have hker : RKHS.kernel V = RKHS.kernel H := by
    rw [← toOpKernel_scalarKernel V, ← toOpKernel_scalarKernel H]
    congr 1
    ext x y
    rw [← inner_feature_feature V, hfeat x, hfeat y]
    exact hφ x y
  let e : V ≃ₗᵢ[ℝ] H := RKHS.equiv hker
  ext h
  simp only [mem_linearPredictors, mem_rkhsBall]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e (V.orthogonalProjectionOnto w),
      (e.norm_map _).trans_le ((V.norm_starProjection_apply_le w).trans hw), ?_⟩
    rw [RKHS.coe_equiv]
    funext x
    change ⟪φ x, V.starProjection w⟫ = ⟪w, φ x⟫
    rw [← Submodule.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 (hmemφ x),
      real_inner_comm]
  · rintro ⟨f, hf, rfl⟩
    let v : V := e.symm f
    refine ⟨(v : E), (e.symm.norm_map f).trans_le hf, funext fun x => ?_⟩
    have hfeq : f = e v := (e.apply_symm_apply f).symm
    rw [hfeq, RKHS.coe_equiv]
    exact real_inner_comm _ _

/-- Representation independence stated directly for `kernelPredictors K hK B` of any positive
semidefinite kernel `K : Matrix X X ℝ`. -/
theorem linearPredictors_eq_kernelPredictors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Matrix X X ℝ} (hK : K.PosSemidef)
    {φ : X → E} (hφ : ∀ x y, ⟪φ x, φ y⟫ = K x y) (B : ℝ) :
    linearPredictors φ B = kernelPredictors K hK B := by
  have : Fact K.PosSemidef := ⟨hK⟩
  rw [kernelPredictors_eq_rkhsBall]
  exact linearPredictors_eq_rkhsBall_of_inner_eq (ScalarRKHS K)
    (fun x y => by rw [scalarKernel_scalarRKHS]; exact hφ x y) B

end HypothesisBall

/-! ### Kernel Rademacher complexity and margin generalization bounds -/

section RademacherAndMargin

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Kernel Rademacher complexity, trace form** [MohriRostamizadehTalwalkar2018, Theorem 6.12;
BartlettMendelson2002, Lemma 22 (Rademacher analogue, without their factor-2 complexity
convention)]: for `B ≥ 0` and any nonempty sample `S : Fin m → X` (`0 < m`), the empirical
Rademacher complexity of `rkhsBall H B` is at most `B √(∑ i, scalarKernel H (S i) (S i)) / m`. -/
theorem empiricalRademacherComplexity_rkhsBall_le_sqrt {B : ℝ} (hB : 0 ≤ B) {m : ℕ} (hm : 0 < m)
    (S : Fin m → X) :
    empiricalRademacherComplexity (rkhsBall H B) S ≤
      B * √(∑ i, scalarKernel H (S i) (S i)) / m := by
  rw [rkhsBall_eq_linearPredictors]
  simpa only [norm_feature_sq] using
    empiricalRademacherComplexity_linearPredictors_le_sqrt (feature H) hB hm S

/-- **Kernel Rademacher complexity, uniform diagonal form** [MohriRostamizadehTalwalkar2018,
Theorem 6.12]: for `B ≥ 0`, `r ≥ 0`, `0 < m`, and a sample `S` with
`scalarKernel H (S i) (S i) ≤ r²`, the empirical Rademacher complexity of `rkhsBall H B` is at most
`B r / √m`. -/
theorem empiricalRademacherComplexity_rkhsBall_le {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) {m : ℕ}
    (hm : 0 < m) (S : Fin m → X) (hS : ∀ i, scalarKernel H (S i) (S i) ≤ r ^ 2) :
    empiricalRademacherComplexity (rkhsBall H B) S ≤ B * r / √m := by
  rw [rkhsBall_eq_linearPredictors]
  exact empiricalRademacherComplexity_linearPredictors_le (feature H) hB hm S fun i =>
    (norm_feature_le_iff H (S i) hr).2 (hS i)

/-- Population Rademacher complexity of `rkhsBall H B` on a finite domain with diagonal bound
`scalarKernel H x x ≤ r²` (`0 ≤ r`, `0 < m`). -/
theorem rademacherComplexity_rkhsBall_le [Fintype X] (D : PMF X) {B r : ℝ} (hB : 0 ≤ B)
    (hr : 0 ≤ r) (hK : ∀ x, scalarKernel H x x ≤ r ^ 2) {m : ℕ} (hm : 0 < m) :
    rademacherComplexity D (rkhsBall H B) m ≤ B * r / √m :=
  rademacherComplexity_le D fun S =>
    empiricalRademacherComplexity_rkhsBall_le H hB hr hm S fun i => hK (S i)

/-- **Margin generalization bound for kernel classifiers** [MohriRostamizadehTalwalkar2018,
Corollary 6.13]: on a finite domain `X` with `scalarKernel H x x ≤ r²` (`0 ≤ r`), for `B ≥ 0`,
margin `ρ > 0`, `m > 0` i.i.d. examples from `D : PMF (X × Bool)`, and `δ > 0`, with probability
at least `1 - δ` every `f : H` with `‖f‖ ≤ B` satisfies
`Pr_D[signVal y * f x ≤ 0] ≤ R̂_{S, ρ}(f) + 2 B r / (ρ √m) + √(log (1 / δ) / (2 m))`. -/
theorem rkhsBall_margin_bound [Finite X] (D : PMF (X × Bool)) {m : ℕ} (hm : 0 < m)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hK : ∀ x, scalarKernel H x x ≤ r ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ((Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {S | ∃ f : H, ‖f‖ ≤ B ∧ empiricalMarginLoss ρ (⇑f) S +
        2 * B * r / (ρ * √m) + √(Real.log (1 / δ) / (2 * m)) <
          (D.toOuterMeasure {p | signVal p.2 * f p.1 ≤ 0}).toReal}).toReal ≤ δ := by
  simpa only [inner_feature] using
    linearPredictors_margin_bound D hm (feature H) hB
      (fun x => (norm_feature_le_iff H x hr).2 (hK x)) hρ hδ

/-- **Data-dependent trace margin bound for kernel classifiers** [MohriRostamizadehTalwalkar2018,
Theorem 6.12 & Theorem 5.8 (5.40)]: on a finite domain `X`, for `B ≥ 0`, margin `ρ > 0`, `m > 0`,
and `δ > 0`, with probability at least `1 - δ` every `f : H` with `‖f‖ ≤ B` satisfies
`Pr_D[signVal y * f x ≤ 0] ≤ R̂_{S, ρ}(f) + 2 B √(∑ i, K(xᵢ, xᵢ)) / (ρ m)
  + 3 √(log (2 / δ) / (2 m))`. -/
theorem rkhsBall_empirical_margin_bound [Finite X] (D : PMF (X × Bool)) {m : ℕ} (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ((Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {S | ∃ f : H, ‖f‖ ≤ B ∧ empiricalMarginLoss ρ (⇑f) S +
        2 * B * √(∑ i, scalarKernel H (S i).1 (S i).1) / (ρ * m) +
          3 * √(Real.log (2 / δ) / (2 * m)) <
          (D.toOuterMeasure {p | signVal p.2 * f p.1 ≤ 0}).toReal}).toReal ≤ δ := by
  simpa only [inner_feature, norm_feature_sq] using
    linearPredictors_empirical_margin_bound D hm (feature H) hB hρ hδ

/-- **Uniform-in-margin generalization bound for kernel classifiers**
[MohriRostamizadehTalwalkar2018, Theorem 5.9 & Theorem 6.12]: on a finite domain `X` with
`scalarKernel H x x ≤ r²` (`0 ≤ r`), for `B ≥ 0`, margin scale `r₀ > 0`, `m > 0`, and `δ > 0`,
with probability at least `1 - δ` every `f : H` with `‖f‖ ≤ B` and every margin `ρ ∈ (0, r₀]`
simultaneously satisfy
`Pr_D[signVal y * f x ≤ 0] ≤ R̂_{S, ρ}(f) + 4 B r / (ρ √m)
  + √(log (log₂ (2 r₀ / ρ)) / m) + √(log (2 / δ) / (2 m))`. -/
theorem rkhsBall_uniform_margin_bound [Finite X] (D : PMF (X × Bool)) {m : ℕ} (hm : 0 < m)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hK : ∀ x, scalarKernel H x x ≤ r ^ 2)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {δ : ℝ} (hδ : 0 < δ) :
    ((Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {S | ∃ f : H, ‖f‖ ≤ B ∧ ∃ ρ ∈ Set.Ioc 0 r₀, empiricalMarginLoss ρ (⇑f) S +
        4 * B * r / (ρ * √m) +
          √(Real.log (Real.logb 2 (2 * r₀ / ρ)) / m) +
          √(Real.log (2 / δ) / (2 * m)) <
          (D.toOuterMeasure {p | signVal p.2 * f p.1 ≤ 0}).toReal}).toReal ≤ δ := by
  have := Fintype.ofFinite X
  have hfeat : ∀ x, ‖feature H x‖ ≤ r := fun x => (norm_feature_le_iff H x hr).2 (hK x)
  have hH : ∀ h ∈ rkhsBall H B, ∀ x, |h x| ≤ B * r := fun h hh x => by
    rw [rkhsBall_eq_linearPredictors] at hh
    exact abs_le_of_mem_linearPredictors hfeat hh x
  have hR := rademacherComplexity_rkhsBall_le H (D.map Prod.fst) hB hr hK hm
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (uniform_rademacherComplexity_margin_bound D hm hH hr₀ hδ)
  rintro S ⟨f, hf, ρ, hρ, hlt⟩
  refine ⟨⇑f, (mem_rkhsBall H).2 ⟨f, hf, rfl⟩, ρ, hρ, ?_⟩
  have hmul : 4 / ρ * rademacherComplexity (D.map Prod.fst) (rkhsBall H B) m ≤
      4 * B * r / (ρ * √m) := by
    calc 4 / ρ * rademacherComplexity (D.map Prod.fst) (rkhsBall H B) m
        ≤ 4 / ρ * (B * r / √m) :=
          mul_le_mul_of_nonneg_left hR (div_nonneg (by norm_num) hρ.1.le)
      _ = 4 * B * r / (ρ * √m) := by ring
  linarith

end RademacherAndMargin

/-! ### Kernel Soft-SVM and Kernel Ridge Regression -/

section KernelRLM

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Existence of Kernel Soft-SVM minimizers in any real RKHS**: for any example space `Z` with
input map `x : Z → X`, real labels `y : Z → ℝ`, regularization `r > 0`, and sample size `m`, there
exists an unconstrained Tikhonov RLM rule minimizing empirical hinge loss plus `r ‖f‖²` over all
of `H`, without requiring `[ProperSpace H]`. -/
theorem exists_isRLM_kernelSoftSVM {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ} (hr : 0 < r)
    (m : ℕ) :
    ∃ A : (Fin m → Z) → H,
      IsRLM (fun f : H => fun z : Z => hingeLoss f (feature H (x z)) (y z))
        (fun f : H => r * ‖f‖ ^ 2) Set.univ A := by
  have heq :
      (fun f : H => fun z : Z => hingeLoss f (feature H (x z)) (y z)) =
        fun f : H => fun z : Z => max (0 : ℝ) (1 - y z * f (x z)) := by
    ext f z
    rw [hingeLoss_def, inner_feature]
  rw [heq]
  exact exists_isRLM_tikhonov_rkhs H (x := x) (loss := fun t z => max (0 : ℝ) (1 - y z * t))
    (fun z => by fun_prop) (fun z => ⟨0, by rintro _ ⟨t, rfl⟩; exact le_max_left _ _⟩) hr m

/-- **Existence of Kernel Ridge Regression minimizers in any real RKHS**: for any example space
`Z` with input map `x : Z → X`, real labels `y : Z → ℝ`, regularization `r > 0`, and sample size
`m`, there exists an unconstrained Tikhonov RLM rule minimizing empirical squared loss plus
`r ‖f‖²` over all of `H`, without requiring `[ProperSpace H]`. -/
theorem exists_isRLM_kernelRidge {Z : Type*} (x : Z → X) (y : Z → ℝ) {r : ℝ} (hr : 0 < r)
    (m : ℕ) :
    ∃ A : (Fin m → Z) → H,
      IsRLM (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z))
        (fun f : H => r * ‖f‖ ^ 2) Set.univ A := by
  have heq :
      (fun f : H => fun z : Z => squaredLoss f (feature H (x z)) (y z)) =
        fun f : H => fun z : Z => (f (x z) - y z) ^ 2 / 2 := by
    ext f z
    rw [squaredLoss_def, inner_feature]
  rw [heq]
  exact exists_isRLM_tikhonov_rkhs H (x := x) (loss := fun t z => (t - y z) ^ 2 / 2)
    (fun z => by fun_prop) (fun z => ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩) hr m

end KernelRLM

/-! ### Classical kernel bounds: Gaussian RBF and polynomial kernels -/

section ClassicalBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gaussian RBF Rademacher complexity bound**: on any real inner product space `E`, for any
nonzero bandwidth `σ ≠ 0`, radius `B ≥ 0`, and nonempty sample `S : Fin m → E` (`0 < m`), the
empirical Rademacher complexity of the norm-`B` Gaussian RBF kernel class is at most `B / √m`,
independent of the dimension of `E` and the norms of the sample points. -/
theorem empiricalRademacherComplexity_gaussianKernel_le {σ : ℝ} (hσ : σ ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    {m : ℕ} (hm : 0 < m) (S : Fin m → E) :
    empiricalRademacherComplexity
      (kernelPredictors (gaussianKernel (E := E) σ) (posSemidef_gaussianKernel hσ) B) S ≤
      B / √m := by
  have : Fact (gaussianKernel (E := E) σ).PosSemidef := ⟨posSemidef_gaussianKernel hσ⟩
  rw [kernelPredictors_eq_rkhsBall]
  simpa only [mul_one] using
    empiricalRademacherComplexity_rkhsBall_le (ScalarRKHS (gaussianKernel (E := E) σ)) hB
      zero_le_one hm S fun i => by simp

/-- **Gaussian RBF margin generalization bound** on any finite input domain `X` embedded into a
real inner product space `E` via `ι : X → E`: for `σ ≠ 0`, `B ≥ 0`, margin `ρ > 0`, `m > 0`, and
`δ > 0`, with probability at least `1 - δ` every predictor `h` in the norm-`B` kernel class of the
pulled-back Gaussian kernel `(gaussianKernel σ).submatrix ι ι` satisfies
`Pr_D[signVal y * h x ≤ 0] ≤ R̂_{S, ρ}(h) + 2 B / (ρ √m) + √(log (1 / δ) / (2 m))`. -/
theorem gaussianKernel_submatrix_margin_bound {X : Type*} [Finite X] (ι : X → E) {σ : ℝ}
    (hσ : σ ≠ 0) (D : PMF (X × Bool)) {m : ℕ} (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ((Probability.PMF.pi fun _ : Fin m => D).toOuterMeasure
      {S | ∃ h ∈ kernelPredictors ((gaussianKernel (E := E) σ).submatrix ι ι)
          ((posSemidef_gaussianKernel hσ).submatrix ι) B,
        empiricalMarginLoss ρ h S +
          2 * B / (ρ * √m) + √(Real.log (1 / δ) / (2 * m)) <
          (D.toOuterMeasure {p | signVal p.2 * h p.1 ≤ 0}).toReal}).toReal ≤ δ := by
  have : Fact ((gaussianKernel (E := E) σ).submatrix ι ι).PosSemidef :=
    ⟨(posSemidef_gaussianKernel hσ).submatrix ι⟩
  have hbound := rkhsBall_margin_bound (ScalarRKHS ((gaussianKernel (E := E) σ).submatrix ι ι))
    D hm hB zero_le_one (fun x => by simp [Matrix.submatrix_apply]) hρ hδ
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
    (by simpa only [mul_one] using hbound)
  rintro S ⟨h, hh, hlt⟩
  rw [kernelPredictors_eq_rkhsBall, mem_rkhsBall] at hh
  obtain ⟨f, hf, rfl⟩ := hh
  exact ⟨f, hf, hlt⟩

/-- **Polynomial kernel Rademacher complexity bound**: for `c ≥ 0`, degree `d : ℕ`, `B ≥ 0`, and
any nonempty sample `S : Fin m → E` (`0 < m`) with `‖S i‖ ≤ R`, the empirical Rademacher
complexity of the norm-`B` polynomial kernel class is at most `B √((R² + c) ^ d) / √m`. -/
theorem empiricalRademacherComplexity_polyKernel_le {c : ℝ} (hc : 0 ≤ c) (d : ℕ) {B R : ℝ}
    (hB : 0 ≤ B) {m : ℕ} (hm : 0 < m) (S : Fin m → E) (hS : ∀ i, ‖S i‖ ≤ R) :
    empiricalRademacherComplexity
      (kernelPredictors (polyKernel (E := E) c d) (posSemidef_polyKernel hc d) B) S ≤
      B * √((R ^ 2 + c) ^ d) / √m := by
  have : Fact (polyKernel (E := E) c d).PosSemidef := ⟨posSemidef_polyKernel hc d⟩
  rw [kernelPredictors_eq_rkhsBall]
  refine empiricalRademacherComplexity_rkhsBall_le (ScalarRKHS (polyKernel (E := E) c d)) hB
    (Real.sqrt_nonneg _) hm S fun i => ?_
  rw [scalarKernel_scalarRKHS, polyKernel_apply, real_inner_self_eq_norm_sq,
    Real.sq_sqrt (by positivity)]
  gcongr
  exact hS i

end ClassicalBounds

end Cslib.MachineLearning.Kernel

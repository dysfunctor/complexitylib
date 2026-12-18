/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Poisson
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter

/-!
# Uniform bounds on shifted lattice Gaussian mass

## Main results

* `ZLattice.abs_gaussianMass_normalized_sub_one_le`: normalized mass at every center differs
  from one by at most the nonzero reciprocal-width dual mass.
* `ZLattice.gaussianMass_mem_Icc_of_dual_mass_le`: a bound on that actual dual mass gives
  the two-sided shifted-mass interval.
* `ZLattice.gaussianMass_le_gaussianMass_zero`: shifted lattice Gaussian mass is maximized at
  the origin for every discrete `ℤ`-submodule.
* `ZLattice.gaussianMass_le_mul_starProjection`: orthogonal-projection fiber bound
  `ρ_t(W) ≤ ρ_t(π_K W) · ρ_t(W ∩ Kᗮ)`.
* `ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le`: smoothing-parameter conversion of
  `gaussianMass_mem_Icc_of_dual_mass_le` via `smoothingParameter_le_iff`.

## References

The uniform estimate is the explicit dual-tail form of [Regev2009], Claim 3.8, printed
page 22 of the May 2, 2009 author version. The source's translate `L + c` corresponds to
center `-c` here. The proof uses the proved Poisson formula, not a flatness assumption.
The shifted-mass maximum (`ZLattice.gaussianMass_le_gaussianMass_zero`) is [MicciancioRegev2007],
Lemma 2.9 (p. 9 of the December 27, 2005 author's copy), extended to arbitrary discrete
`ℤ`-submodules by orthogonal projection onto the real span.
The smoothing-parameter conversion unpacks `ZLattice.smoothingParameter` ([MicciancioRegev2007],
Definition 3.1, p. 10 of the December 27, 2005 author's copy) via `smoothingParameter_le_iff`.
Quotient-distribution statements are separate results.
-/

public section

noncomputable section

open Module ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The normalized shifted mass is uniformly close to one, with the actual nonzero dual
Gaussian mass as error. This statement has no assumed small-tail or flatness premise. -/
theorem abs_gaussianMass_normalized_sub_one_le (s : ℝ) (hs : 0 < s) (c : E) :
    |covolume L / s ^ finrank ℝ E * gaussianMass L s c - 1| ≤
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 := by
  classical
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  let f : D → ℂ := fun w ↦ (gaussianWeight (1 / s) (w : E) : ℂ) *
    (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)
  have hnorm (w : D) : ‖f w‖ = gaussianWeight (1 / s) (w : E) := by
    simp [f, Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
  have hsum : Summable f := summable_norm_iff.mp <| by
    simpa only [hnorm, sub_zero] using summable_gaussianWeight D (1 / s) (one_div_pos.mpr hs) 0
  have hsplit : (∑' w : D, f w) = 1 + ∑' w : ↥{w : D | w ≠ 0}, f w := by
    have h := hsum.sum_add_tsum_compl (s := {0})
    have hset : (↑({0} : Finset D) : Set D)ᶜ = {w | w ≠ 0} := Set.ext fun _ => by simp
    rw [hset] at h
    simpa [f, gaussianWeight] using h.symm
  have hcancel : (covolume L : ℂ) / (s : ℂ) ^ finrank ℝ E *
      ((s : ℂ) ^ finrank ℝ E / (covolume L : ℂ)) = 1 := by
    have : (covolume L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (covolume_pos L volume).ne'
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [gaussianMass_eq_tsum_dual L s hs c, ← mul_assoc, hcancel, one_mul]
  change ‖(∑' w : D, f w) - 1‖ ≤ gaussianMass D (1 / s) 0 - 1
  rw [hsplit, add_sub_cancel_left, gaussianMass_zero_sub_one_eq_tsum D (1 / s) (one_div_pos.mpr hs)]
  simpa only [hnorm] using
    norm_tsum_le_tsum_norm (hsum.norm.subtype _ : Summable fun w : ↥{w : D | w ≠ 0} ↦ ‖f w‖)

/-- A bound on the actual nonzero dual mass gives the Gaussian mass interval uniformly over
all centers. For the source's translate `L + c`, use center `-c`. -/
theorem gaussianMass_mem_Icc_of_dual_mass_le (s : ℝ) (hs : 0 < s) (ε : ℝ)
    (hε : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε)
    (c : E) :
    gaussianMass L s c ∈ Set.Icc
      (s ^ finrank ℝ E / covolume L * (1 - ε))
      (s ^ finrank ℝ E / covolume L * (1 + ε)) := by
  have h := abs_le.mp ((abs_gaussianMass_normalized_sub_one_le L s hs c).trans hε)
  have hc := covolume_pos L volume
  have hp : 0 < s ^ finrank ℝ E := pow_pos hs _
  have heq : s ^ finrank ℝ E / covolume L *
      (covolume L / s ^ finrank ℝ E * gaussianMass L s c) = gaussianMass L s c := by field_simp
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact mul_le_mul_of_nonneg_left (by linarith [h.1]) (div_pos hp hc).le
  · rw [← heq]
    exact mul_le_mul_of_nonneg_left (by linarith [h.2]) (div_pos hp hc).le

/-- Smoothing-parameter conversion of `gaussianMass_mem_Icc_of_dual_mass_le`: shifted lattice
Gaussian mass interval above the smoothing parameter ([Regev2009], Claim 3.8, p. 22). For the
source's translate `L + c`, use center `-c`. -/
theorem gaussianMass_mem_Icc_of_smoothingParameter_le (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) (hη : smoothingParameter L ε ≤ s) (c : E) :
    gaussianMass L s c ∈ Set.Icc
      (s ^ finrank ℝ E / covolume L * (1 - ε))
      (s ^ finrank ℝ E / covolume L * (1 + ε)) :=
  gaussianMass_mem_Icc_of_dual_mass_le L s hs ε ((smoothingParameter_le_iff L hs hε).mp hη) c

section ShiftedMassMax

private theorem gaussianMass_le_gaussianMass_zero_of_isZLattice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass L s c ≤ gaussianMass L s 0 := by
  simpa [gaussianMass_zero_poisson_eq L s hs] using
    (gaussianMass_mem_Icc_of_dual_mass_le L s hs _ le_rfl c).2

/-- Shifted lattice Gaussian mass is maximized at the origin ([MicciancioRegev2007], Lemma 2.9,
p. 9 of the December 27, 2005 author's copy). Holds for every discrete `ℤ`-submodule `L` of a
finite-dimensional real inner product space (not necessarily full-rank) without requiring
`MeasurableSpace E`. -/
theorem gaussianMass_le_gaussianMass_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass L s c ≤ gaussianMass L s 0 := by
  let V : Submodule ℝ E := Submodule.span ℝ (L : Set E)
  let cPar : V := V.orthogonalProjectionOnto c
  have hproj : gaussianMass L s c ≤ gaussianMass L s (cPar : E) := by
    refine Summable.tsum_le_tsum (fun z : L ↦ ?_)
      (summable_gaussianWeight L s hs c) (summable_gaussianWeight L s hs (cPar : E))
    have hinner : ⟪(z : E) - (cPar : E), c - (cPar : E)⟫ = 0 :=
      (Submodule.mem_orthogonal V _).mp (V.sub_starProjection_mem_orthogonal c) _
        (V.sub_mem (Submodule.subset_span z.property) cPar.property)
    have hsq : ‖(z : E) - (cPar : E)‖ ^ 2 ≤ ‖(z : E) - c‖ ^ 2 := by
      have hsub : ‖(z : E) - c‖ ^ 2 =
          ‖(z : E) - (cPar : E)‖ ^ 2 + ‖c - (cPar : E)‖ ^ 2 := by
        calc
          ‖(z : E) - c‖ ^ 2 = ‖((z : E) - (cPar : E)) - (c - (cPar : E))‖ ^ 2 := by
            rw [← sub_sub_sub_cancel_right (z : E) c (cPar : E)]
          _ = ‖(z : E) - (cPar : E)‖ ^ 2 - 2 * ⟪(z : E) - (cPar : E), c - (cPar : E)⟫ +
              ‖c - (cPar : E)‖ ^ 2 := norm_sub_sq_real _ _
          _ = ‖(z : E) - (cPar : E)‖ ^ 2 + ‖c - (cPar : E)‖ ^ 2 := by rw [hinner]; ring
      nlinarith [sq_nonneg ‖c - (cPar : E)‖]
    refine Real.exp_le_exp.mpr ?_
    simp only [neg_mul, neg_div]
    gcongr
  have hLV_disc : DiscreteTopology (restrictToSpan L) := discreteTopology_restrictToSpan L
  have hLV_lat : IsZLattice ℝ (restrictToSpan L) := isZLattice_restrictToSpan L
  have hmass_eq (y : V) : gaussianMass (restrictToSpan L) s y = gaussianMass L s (y : E) := by
    unfold gaussianMass
    rw [← (restrictToSpanHomeomorph L).toEquiv.tsum_eq
      (fun z : L ↦ gaussianWeight s ((z : E) - (y : E)))]
    exact tsum_congr fun _ ↦ rfl
  have hborel : @BorelSpace V _ (borel V) := @BorelSpace.mk V _ (borel V) rfl
  calc
    gaussianMass L s c ≤ gaussianMass L s (cPar : E) := hproj
    _ = gaussianMass (restrictToSpan L) s cPar := (hmass_eq cPar).symm
    _ ≤ gaussianMass (restrictToSpan L) s 0 :=
      @gaussianMass_le_gaussianMass_zero_of_isZLattice V _ _ _ (borel V) hborel
        (restrictToSpan L) hLV_disc hLV_lat s hs cPar
    _ = gaussianMass L s 0 := hmass_eq 0

/-- Orthogonal-projection fiber bound for lattice Gaussian mass:
`ρ_t(W) ≤ ρ_t(π_K W) · ρ_t(W ∩ Kᗮ)`. -/
theorem gaussianMass_le_mul_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℤ E} [DiscreteTopology W]
    {t : ℝ} (ht : 0 < t) (K : Submodule ℝ E)
    [hQ : DiscreteTopology (W.map ((K.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ))] :
    gaussianMass W t 0 ≤
      gaussianMass (W.map ((K.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ)) t 0 *
        gaussianMass (W ⊓ Kᗮ.restrictScalars ℤ) t 0 := by
  have hker (x : E) : (K.starProjection : E →ₗ[ℝ] E) x = 0 ↔ x ∈ Kᗮ :=
    Submodule.starProjection_apply_eq_zero_iff K
  have hsub (y : E) : y - (K.starProjection : E →ₗ[ℝ] E) y ∈ Kᗮ :=
    K.sub_starProjection_mem_orthogonal y
  have horth_K (x y : E) (hy : y ∈ Kᗮ) : ⟪(K.starProjection : E →ₗ[ℝ] E) x, y⟫ = 0 :=
    (Submodule.mem_orthogonal K _).1 hy _ (Submodule.starProjection_apply_mem K x)
  generalize (K.starProjection : E →ₗ[ℝ] E) = π at hQ hker hsub horth_K ⊢
  let Q : Submodule ℤ E := W.map (π.restrictScalars ℤ)
  let W₀ : Submodule ℤ E := W ⊓ Kᗮ.restrictScalars ℤ
  have : DiscreteTopology W₀ := DiscreteTopology.of_subset inferInstance inf_le_left
  choose σ hσW hσproj using fun q : Q ↦ q.property
  let e : Q × W₀ ≃ W := {
    toFun := fun ⟨q, w₀⟩ ↦ ⟨σ q + w₀.val, W.add_mem (hσW q) w₀.property.1⟩
    invFun := fun w ↦
      let q : Q := ⟨π w.val, ⟨w.val, w.property, rfl⟩⟩
      ⟨q, ⟨w.val - σ q, W.sub_mem w.property (hσW q),
        (hker _).1 (by rw [map_sub, show π (σ q) = (q : E) from hσproj q, sub_self])⟩⟩
    left_inv := fun ⟨q, w₀⟩ ↦ by
      have hq : (⟨π (σ q + w₀.val), ⟨σ q + w₀.val, W.add_mem (hσW q) w₀.property.1, rfl⟩⟩ : Q) =
          q := Subtype.ext <| by
        change π (σ q + w₀.val) = (q : E)
        rw [map_add, show π (σ q) = (q : E) from hσproj q, (hker _).2 w₀.property.2, add_zero]
      refine Prod.ext hq (Subtype.ext ?_)
      change σ q + w₀.val - σ _ = w₀.val
      rw [hq, add_sub_cancel_left]
    right_inv := fun w ↦ Subtype.ext (add_sub_cancel _ _)
  }
  have hsplit (p : Q × W₀) : gaussianWeight t ((e p : E) - 0) =
      gaussianWeight t (p.1 : E) * gaussianWeight t ((p.2 : E) - ((p.1 : E) - σ p.1)) := by
    have horth : ⟪(p.1 : E), (p.2 : E) - ((p.1 : E) - σ p.1)⟫ = 0 := by
      rw [← show π (σ p.1) = (p.1 : E) from hσproj p.1,
        show (p.2 : E) - (π (σ p.1) - σ p.1) = (p.2 : E) + (σ p.1 - π (σ p.1)) by abel]
      exact horth_K _ _ (Kᗮ.add_mem p.2.property.2 (hsub (σ p.1)))
    have hnorm : ‖(e p : E)‖ ^ 2 = ‖(p.1 : E)‖ ^ 2 + ‖(p.2 : E) - ((p.1 : E) - σ p.1)‖ ^ 2 := by
      rw [show (e p : E) = (p.1 : E) + ((p.2 : E) - ((p.1 : E) - σ p.1)) from
        show σ p.1 + (p.2 : E) = _ by abel, norm_add_sq_real, horth]
      ring
    simp only [sub_zero, gaussianWeight, hnorm, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  let F : Q → W₀ → ℝ := fun q w₀ ↦
    gaussianWeight t (q : E) * gaussianWeight t ((w₀ : E) - ((q : E) - σ q))
  have hsum_prod : Summable (Function.uncurry F) :=
    (e.summable_iff.2 (summable_gaussianWeight W t ht 0)).congr hsplit
  have hsumQ : Summable fun q : Q ↦ gaussianWeight t (q : E) := by
    simpa only [sub_zero] using summable_gaussianWeight Q t ht 0
  have hle_pt (q : Q) := mul_le_mul_of_nonneg_left
    (gaussianMass_le_gaussianMass_zero W₀ t ht ((q : E) - σ q)) (gaussianWeight_pos t (q : E)).le
  calc gaussianMass W t 0
      = ∑' p : Q × W₀, Function.uncurry F p :=
        ((e.tsum_eq (fun w : W ↦ gaussianWeight t ((w : E) - 0))).symm).trans (tsum_congr hsplit)
    _ = ∑' q : Q, gaussianWeight t (q : E) * gaussianMass W₀ t ((q : E) - σ q) :=
        hsum_prod.tsum_prod.trans (tsum_congr fun q ↦ tsum_mul_left (a := gaussianWeight t (q : E)))
    _ ≤ ∑' q : Q, gaussianWeight t (q : E) * gaussianMass W₀ t 0 :=
        Summable.tsum_le_tsum hle_pt (Summable.of_nonneg_of_le (fun _ ↦
          mul_nonneg (gaussianWeight_pos _ _).le (tsum_nonneg fun _ ↦ (gaussianWeight_pos _ _).le))
          hle_pt (hsumQ.mul_right _)) (hsumQ.mul_right _)
    _ = gaussianMass Q t 0 * gaussianMass W₀ t 0 := by
        rw [tsum_mul_right, show (∑' q : Q, gaussianWeight t (q : E)) = gaussianMass Q t 0 from
          tsum_congr fun _ ↦ by rw [sub_zero]]

end ShiftedMassMax

end ZLattice

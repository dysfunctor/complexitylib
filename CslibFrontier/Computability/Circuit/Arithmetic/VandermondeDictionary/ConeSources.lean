/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.FactorPrice
import CslibFrontier.Foundations.Geometry.CAT0.ProdLp

/-!
# No-ports dictionary sources from a cone certificate

The pointwise certificate [Anonymous2026MonotoneCNF, Theorem 17] supplies the centered sites
and the common suppliers. A spectral realization on the same cone with spare Hilbert coordinates
gives both minor-table prices and the diagonal rate [OpenAI2026HamiltonianPermanent,
Lemmas 2.2 and 11.1 and Theorem 8.1]. Their combination supplies the dictionary bound of
Section 9. Existence of these realizations for the class of the field is a hypothesis.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 2, 8 and 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real Filter

namespace Cslib.Circuits

open Cslib.CAT0 Cslib.PartyTensor Cslib.SubspaceExpr Cslib.DiagonalRate SpectralSpace

/-- The spectral realization needed on each cone of a class. Its zero lift lies in a spectral
space whose cone prices are homogeneous and convex, with the diagonal laws of Lemma 2.2. -/
@[expose] def ConeSpectralRealizations (K : Type) [Field K]
    (Mem : (Y : Type) → [MetricSpace Y] → Prop) : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [DecidableEq (WithLp 2 (Y × SpareHilbert))], Mem Y →
    ∀ C : EuclideanCone Y, ∃ (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert)))
      (E : SiteCone (WithLp 2 (Y × SpareHilbert))),
      zeroLift C.tip = E.tip ∧ S.HasHomogeneousPrice E ∧ S.HasConvexPrice E ∧
        DiagonalRate.Axioms S.delta

private theorem isBarycenter_of_centered {Y : Type} [MetricSpace Y] {d : ℕ}
    (C : EuclideanCone Y) (u : Fin d → Y) (hc : C.Centered u) :
    IsBarycenter (fun _ => 1) u C.tip := by
  intro y
  have h := hc y
  simp only [pairing, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [dist_comm y C.tip]
  linarith

/-- A class providing the pointwise supplier certificate and compatible spectral realizations
supplies the Section 9 dictionary sources, with deficit constant `20000` and sharing constant
`5`. -/
noncomputable def dictionarySourcesOfConeCertificates {K : Type} [Field K] [Infinite K]
    (Mem : (Y : Type) → [MetricSpace Y] → Prop)
    (hcat : ∀ (Y : Type) [MetricSpace Y], Mem Y → CompleteCAT0Space Y)
    (hreal : ConeSpectralRealizations K Mem) {κ lamp radius : ℝ}
    (hκ : 0 < κ) (hlamp : 0 < lamp) (hradius : 0 < radius)
    (hcert : ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < κ →
      ∀ᶠ d : ℕ in atTop, ∀ (D : Type) [Fintype D] (sites : D → Finset (Fin d)),
        (∃ f, (sites f).Nonempty) → (∀ f, ((sites f).card : ℝ) ≤ (d : ℝ) ^ α) →
        logb 2 (Fintype.card D) ≤ Cη * (d : ℝ) ^ η →
        ∃ (Y : Type) (_ : MetricSpace Y) (C : EuclideanCone Y) (u : Fin d → Y) (Z : D → Y),
          Mem Y ∧ (∀ i, dist C.tip (u i) = 1) ∧ C.Centered u ∧
          (∀ f, dist C.tip (Z f) ^ 2 ≤ radius * log (2 * d * Fintype.card D)) ∧
          ∀ f, ∀ i ∈ sites f, lamp * √(log (2 * d)) ≤ pairing C.tip (u i) (Z f)) :
    DictionarySources K where
  infinite := inferInstance
  certExponent := κ
  certExponent_pos := hκ
  lamp := lamp
  lamp_pos := hlamp
  radius := radius
  radius_pos := hradius
  star := 20000
  star_nonneg := by norm_num
  sharing := 5
  sharing_nonneg := by norm_num
  exists_pricing α η Cη hα hη hsum := by
    classical
    filter_upwards [hcert α η Cη hα hη hsum, eventually_ge_atTop 3] with d hc hd
    intro q t D L hde hq ht hD A term H
    let sites : Fin D → Finset (Fin d) := fun f => (A f).image siteOf
    have hL := H.products_pos (fun i => Infinite.natEmbedding K i)
      ((Infinite.natEmbedding K).injective.comp Fin.val_injective)
    have hcover := (H.2.1 ⟨0, hL⟩).2
    have hcol : (0 : ℕ) < d * q := Nat.mul_pos (by omega) hq
    have hmem : (⟨0, hcol⟩ : Fin (d * q)) ∈ (term ⟨0, hL⟩).biUnion A := by simp [hcover]
    obtain ⟨f, _, hf⟩ := mem_biUnion.mp hmem
    obtain ⟨Y, _, C, u, Z, hY, hu, hcent, hnorm, hpair⟩ :=
      hc (Fin D) sites ⟨f, ⟨_, mem_image_of_mem _ hf⟩⟩
        (fun f => (Nat.cast_le.2 (card_image_le.trans (H.1 f).2)).trans ht) (by simpa using hD)
    let := hcat Y hY
    obtain ⟨S, E, htip, hhom, hconv, hδ⟩ := hreal Y hY C
    have hu' (i : Fin d) : dist (u i) C.tip = 1 := (dist_comm _ _).trans (hu i)
    refine ⟨coneDictionaryPricing S C zeroLift u Z q hu', H.certifies_cone S C E zeroLift
      dist_zeroLift htip hhom hconv (by omega) hq (hde.mul_right q) u Z
      (isBarycenter_zeroLift (isBarycenter_of_centered C u hcent)) hu'
      (fun f i hi => hpair f _ (mem_image_of_mem _ hi)) (by simpa using hnorm) ?_⟩
    refine (S.rate_zeroLift_le_of_axioms hδ (by omega) u C.tip (fun i => (hu' i).le)).trans ?_
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) d]

end Cslib.Circuits

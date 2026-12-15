/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Semiring
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPolynomial
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Specialization of exterior values of supplier images

For affine families of supplier maps, each copied sector can use the original
domains as its local coordinates. A section of the map onto its range gives the
reverse restriction. Uniform upper bounds at nonzero parameters therefore bound
the exterior supplier value at zero, even when the ranks of the maps drop.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset

namespace Cslib.PartyTensor

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {n : ℕ} {M : Fin n → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  [∀ i, FiniteDimensional K (M i)]

private abbrev copiesMap {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (h : ℕ) (f : U →ₗ[K] V) := LinearMap.piMap (fun _ : Fin h => f)

/-- Copies of the original supplier maps and copies of their range inclusions give
mutually restricting sector tensors. -/
theorem supplierSector_range_equiv (F : ∀ i, M i →ₗ[K] E) (h : ℕ) (p : Fin n → ℕ)
    (v : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (supplierSector (fun i => (F i).range) h p v)
      (exteriorSectorTensor (fun i => LinearMap.piMap (fun _ : Fin h => F i)) p v) := by
  let R i := (F i).rangeRestrict
  choose g hg using fun i => (R i).exists_rightInverse_of_surjective (F i).range_rangeRestrict
  have he (i) : (F i).comp (g i) = (F i).range.subtype := by
    change ((F i).range.subtype.comp (R i)).comp _ = _
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
  constructor
  · have hh (i) : (copiesMap h (F i)).comp (copiesMap h (g i)) =
        copiesMap h (F i).range.subtype := by
      exact LinearMap.ext fun x => funext fun j => DFunLike.congr_fun (he i) (x j)
    change exteriorSectorTensor (fun i => copiesMap h (F i).range.subtype) p v ≤
      exteriorSectorTensor (fun i => copiesMap h (F i)) p v
    simpa only [hh] using exteriorSectorTensor_comp_le (fun i => copiesMap h (F i))
      (fun i => copiesMap h (g i)) p v
  · exact exteriorSectorTensor_comp_le (fun i => copiesMap h (F i).range.subtype)
      (fun i => copiesMap h (R i)) p v

/-- A nonzero entry of a restriction implies that its source has a nonzero entry. -/
theorem exists_entry_ne_zero_of_le [Nonempty (Fin n)] {s t : PartyTensor K (Fin n)}
    (h : s ≤ t)
    (hs : ∃ x, s.entry x ≠ 0) : ∃ y, t.entry y ≠ 0 := by
  obtain ⟨x, hx⟩ := hs
  by_contra! hz
  exact hx (entry_eq_zero_of_le_zero (h.trans (le_of_entry_eq_zero hz 0)) x)

namespace SpectralSpace

variable {X : Type} [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

private theorem placed_fin (A : Fin n → Submodule K E) (lab : Fin n → X × ℝ) :
    S.supplierValue A lab = supplierExteriorValue A (S.point (Prod.fst ∘ lab))
      (S.delta (univ.image (Prod.fst ∘ lab))) (Prod.snd ∘ lab) :=
  S.supplierValue_eq_enumeration (Equiv.refl _) A lab

/-- If the images of affine supplier maps have uniformly bounded exterior value at
every nonzero parameter, the spanning special fiber at zero satisfies the same bound. -/
theorem supplierValue_range_le_at_zero [Infinite K] [Nonempty (Fin n)]
    (f g : ∀ i, M i →ₗ[K] E) (lab : Fin n → X × ℝ) {b : ℝ}
    (hb : ∀ t : K, t ≠ 0 → S.supplierValue (fun i => (f i + t • g i).range) lab ≤ b)
    (hA : ⨆ i, (f i).range = ⊤) : S.supplierValue (fun i => (f i).range) lab ≤ b := by
  let z := Prod.fst ∘ lab
  let θ := Prod.snd ∘ lab
  let P := S.toPricedSpace
  rw [S.placed_fin]
  have := SupplierSectorIndex.nonempty_of_spanning hA
  apply ciSup_le
  intro w
  let k := w.copies
  let p := w.degree
  let vol := topVolume K (Fin k → E)
  let F (t : K) (i : Fin n) := f i + t • g i
  let B (t : K) (i : Fin n) := (F t i).range
  let c := ∑ i, θ i * (p i : ℝ)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr w.copies_pos
  let U (t : K) := exteriorSectorTensor
    (fun i => copiesMap k (f i) + t • copiesMap k (g i)) p vol
  have he (t : K) : AntisymmRel (· ≤ ·) (supplierSector (B t) k p vol) (U t) :=
    supplierSector_range_equiv (F t) k p vol
  have ht (t : K) (ht : t ≠ 0) (hne : ∃ x, (U t).entry x ≠ 0) :
      P.price z (U t) ≤ b * k - c := by
    let w' : SupplierSectorIndex (B t) :=
      ⟨k, w.copies_pos, p, exists_entry_ne_zero_of_le (he t).2 hne⟩
    have hv := w'.score_le_value (r := S.delta (univ.image z)) (B t) (S.point z) θ
    have hb' := hb t ht
    rw [S.placed_fin] at hb'
    have hs := hv.trans hb'
    change (P.price z (supplierSector (B t) k p vol) + c) / k ≤ b at hs
    rw [div_le_iff₀ hk] at hs
    rw [← P.price_congr z (he t)]
    linarith
  have hrel := supplierSector_range_equiv f k p vol
  have hprice := exteriorSectorTensor_price_le_at_zero P z
    (fun i => copiesMap k (f i)) (fun i => copiesMap k (g i)) p vol ht
    (exists_entry_ne_zero_of_le hrel.1 w.nonzero)
  change (P.price z (supplierSector (fun i => (f i).range) k p vol) + c) / k ≤ b
  rw [div_le_iff₀ hk, P.price_congr z hrel]
  linarith

/-- Specialization at zero for arbitrary finite supplier families. -/
theorem supplierValue_range_le_at_zero_finite [Infinite K] {I : Type} [Fintype I] [DecidableEq I]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] [∀ i, FiniteDimensional K (N i)]
    (f g : ∀ i, N i →ₗ[K] E) (lab : I → X × ℝ) {b : ℝ}
    (hb : ∀ t : K, t ≠ 0 → S.supplierValue (fun i => (f i + t • g i).range) lab ≤ b)
    (hA : ⨆ i, (f i).range = ⊤) : S.supplierValue (fun i => (f i).range) lab ≤ b := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have he : (fun i => (f i).range) = (fun i => (f i + (1 : K) • g i).range) :=
      funext fun i => isEmptyElim i
    rw [he]
    exact hb 1 one_ne_zero
  let e := (Fintype.equivFin I).symm
  have : Nonempty (Fin (Fintype.card I)) := e.nonempty
  have he (B : I → Submodule K E) :
      S.supplierValue (B ∘ e) (lab ∘ e) = S.supplierValue B lab := by
    rw [S.supplierValue_comp (B ∘ e) lab e]
    exact finiteSupplierExteriorValue_reindex e B (S.point (Prod.fst ∘ lab)) _ (Prod.snd ∘ lab)
  rw [← he]
  apply S.supplierValue_range_le_at_zero (fun i => f (e i)) (fun i => g (e i)) (lab ∘ e)
  · intro t ht
    exact (he (fun i => (f i + t • g i).range)).le.trans (hb t ht)
  · exact (e.surjective.iSup_comp (fun i => (f i).range)).trans hA

end SpectralSpace
end Cslib.PartyTensor

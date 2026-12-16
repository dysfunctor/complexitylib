/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierOrder
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierConsolidation
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductPrice

/-!
# Exterior supplier values in a spectral space

The price-push rule identifies the scaled log price of every nonzero sector before
and after grouping its legs. Thus a placed supplier family can be evaluated using a
larger family of site labels, even when the two placements have different rates.

## Main definitions

* `Cslib.PartyTensor.SpectralSpace.supplierValue`: the exterior supplier value of a family
  of subspaces placed at labelled sites, using the spectral point of the occupied sites and
  their rate.

## Main results

* `Cslib.PartyTensor.SpectralSpace.supplierValue_comp`: a placement pulled back along a map
  of index types can be evaluated with the spectral point and rate of the larger label system.
* `Cslib.PartyTensor.SpectralSpace.supplierValue_congr_labels`: the placed value depends only
  on the subspace supplied at each label.
* `Cslib.PartyTensor.SpectralSpace.supplierValue_productSummands`: spanning families in the
  two summands of a direct sum have additive placed values.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor.SpectralSpace

variable {K E X : Type*} {I J : Type} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The exterior supplier value at the occupied-site rate of a spectral space. -/
@[expose] noncomputable def supplierValue (A : I → Submodule K E) (lab : I → X × ℝ) : ℝ :=
  let z := Prod.fst ∘ lab
  finiteSupplierExteriorValue A (S.point z) (S.delta (univ.image z)) (Prod.snd ∘ lab)

/-- A placement induced by a finite system of labels can use the rate and pulled-back
point of that system when evaluating all exterior sectors. -/
theorem supplierValue_comp (A : I → Submodule K E) (lab : J → X × ℝ) (f : I → J) :
    S.supplierValue A (lab ∘ f) = finiteSupplierExteriorValue A
      ((S.point (Prod.fst ∘ lab)).pull f) (S.delta (univ.image (Prod.fst ∘ lab)))
        (Prod.snd ∘ lab ∘ f) := by
  let z := Prod.fst ∘ lab
  let e := (Fintype.equivFin I).symm
  unfold supplierValue finiteSupplierExteriorValue supplierExteriorValue
  refine iSup_congr fun w => ?_
  obtain ⟨x, hx⟩ := w.nonzero
  have hp := S.price_push z f (push e w.tensor) _ (push_entry_ne_zero e hx)
  simp only [SupplierSectorIndex.score, SpectralPoint.pull_apply]
  congr 2
  simpa only [z, e, Function.comp_def] using hp.symm

/-- The placed value depends only on the sum of the suppliers at each site and bias. -/
theorem supplierValue_congr_labels {I' : Type} [Fintype I'] [DecidableEq I']
    (A : I → Submodule K E) (lab : I → X × ℝ) (B : I' → Submodule K E) (lab' : I' → X × ℝ)
    (h : ∀ l, SubspaceExpr.labSum A lab l = SubspaceExpr.labSum B lab' l) :
    S.supplierValue A lab = S.supplierValue B lab' := by
  classical
  let L := univ.image lab ∪ univ.image lab'
  let e := L.equivFin
  let f (i : I) : Fin L.card := e ⟨lab i, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  let g (i : I') : Fin L.card := e ⟨lab' i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  let labels (k : Fin L.card) : X × ℝ := (e.symm k).val
  have hlf : labels ∘ f = lab := funext fun i => by simp [labels, f]
  have hlg : labels ∘ g = lab' := funext fun i => by simp [labels, g]
  rw [← hlf, ← hlg, S.supplierValue_comp A labels f, S.supplierValue_comp B labels g]
  refine finiteSupplierExteriorValue_congr_labels A B f g (S.point (Prod.fst ∘ labels))
    (S.delta_nonneg _) (Prod.snd ∘ labels) ?_
  intro k
  have hf (i : I) : f i = k ↔ lab i = labels k := e.eq_symm_apply.symm.trans Subtype.ext_iff
  have hg (i : I') : g i = k ↔ lab' i = labels k := e.eq_symm_apply.symm.trans Subtype.ext_iff
  simpa only [SubspaceExpr.labSum, hf, hg] using h (labels k)

/-- Spanning suppliers in complementary summands have additive placed values. -/
theorem supplierValue_productSummands {H : Type*} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] (A : I → Submodule K E) (B : J → Submodule K H)
    (lab : I → X × ℝ) (lab' : J → X × ℝ) (hA : ⨆ i, A i = ⊤) (hB : ⨆ j, B j = ⊤) :
    S.supplierValue (Sum.elim (fun i => (A i).map (LinearMap.inl K E H))
      (fun j => (B j).map (LinearMap.inr K E H))) (Sum.elim lab lab') =
      S.supplierValue A lab + S.supplierValue B lab' := by
  let l := Sum.elim lab lab'
  change _ = S.supplierValue A (l ∘ Sum.inl) + S.supplierValue B (l ∘ Sum.inr)
  rw [S.supplierValue_comp A, S.supplierValue_comp B]
  exact finiteSupplierExteriorValue_productSummands A B _ (S.delta_nonneg _)
    _ hA hB

end Cslib.PartyTensor.SpectralSpace

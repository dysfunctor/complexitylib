/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierConsolidation
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductPrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierZero

/-!
# Exterior supplier values in a spectral space

The price-push rule identifies the scaled log price of every nonzero sector before
and after grouping its legs. Thus a placed supplier family can be evaluated using a
larger family of site labels, even when the two placements have different rates.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor.SpectralSpace

variable {K E X I J : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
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
  let f (i : I) : L := ⟨lab i, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
  let g (i : I') : L := ⟨lab' i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
  let labels : L → X × ℝ := Subtype.val
  change S.supplierValue A (labels ∘ f) = S.supplierValue B (labels ∘ g)
  rw [S.supplierValue_comp A labels f, S.supplierValue_comp B labels g]
  refine finiteSupplierExteriorValue_congr_labels A B f g (S.point (Prod.fst ∘ labels))
    (S.delta_nonneg _) (Prod.snd ∘ labels) ?_
  intro l
  have hf (i : I) : f i = l ↔ lab i = l.val := Subtype.ext_iff
  have hg (i : I') : g i = l ↔ lab' i = l.val := Subtype.ext_iff
  simpa only [SubspaceExpr.labSum, hf, hg] using h l.val

/-- Additional suppliers cannot lower the placed value of a spanning family. -/
theorem supplierValue_le_add (A : I → Submodule K E) (B : J → Submodule K E)
    (lab : I → X × ℝ) (lab' : J → X × ℝ) (hA : ⨆ i, A i = ⊤) :
    S.supplierValue A lab ≤ S.supplierValue (Sum.elim A B) (Sum.elim lab lab') := by
  let l := Sum.elim lab lab'
  change S.supplierValue A (l ∘ Sum.inl) ≤ _
  rw [S.supplierValue_comp A l Sum.inl]
  exact finiteSupplierExteriorValue_le_add A B (S.point (Prod.fst ∘ l)) (S.delta_nonneg _)
    (Prod.snd ∘ l) hA

/-- Spanning suppliers in complementary summands have additive placed values. -/
theorem supplierValue_productSummands {H : Type} [AddCommGroup H] [Module K H]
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

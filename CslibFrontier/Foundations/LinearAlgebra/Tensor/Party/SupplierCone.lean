/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierDirectSum

/-!
# Exterior values on a cone of sites

Dilation and convexity of prices of nonzero tensors pass to the exterior value. The
bias contributions satisfy the same rules by linearity, and the sector index set is
independent of the labels.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor.SpectralSpace

variable {K E X I : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [PseudoMetricSpace X] [DecidableEq X] [Fintype I] [DecidableEq I]
  (S : SpectralSpace K X) (C : SubspaceExpr.SiteCone X)

/-- Dilating all sites dilates the price of each nonzero tensor by the same factor. -/
@[expose] def HasHomogeneousPrice : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (z : J → X) (T : PartyTensor K J)
    (y : ∀ j, T.Index j), T.entry y ≠ 0 → ∀ c : ℝ, 0 < c →
      S.toPricedSpace.price (fun j => C.dil c (z j)) T = c * S.toPricedSpace.price z T

/-- A nonzero tensor's price is convex under simultaneous geodesic interpolation of its sites. -/
@[expose] def HasConvexPrice : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (z₀ z₁ : J → X) (T : PartyTensor K J)
    (y : ∀ j, T.Index j), T.entry y ≠ 0 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      S.toPricedSpace.price (fun j => C.geo (z₀ j) (z₁ j) t) T ≤
        (1 - t) * S.toPricedSpace.price z₀ T + t * S.toPricedSpace.price z₁ T

private noncomputable abbrev ordered (A : I → Submodule K E) := A ∘ (Fintype.equivFin I).symm

private noncomputable def sectorScore (A : I → Submodule K E) (w : SupplierSectorIndex (ordered A))
    (lab : I → X × ℝ) : ℝ :=
  let e := (Fintype.equivFin I).symm
  (S.toPricedSpace.price (Prod.fst ∘ lab) (push e w.tensor) +
    ∑ i, (lab (e i)).2 * w.degree i) / w.copies

private theorem value_lub (A : I → Submodule K E) (hA : ⨆ i, A i = ⊤) (lab : I → X × ℝ) :
    IsLUB (Set.range fun w => S.sectorScore A w lab) (S.supplierValue A lab) := by
  let e := (Fintype.equivFin I).symm
  apply isLUB_supplierExteriorValue (ordered A) ((S.point (Prod.fst ∘ lab)).pull e)
    ((e.surjective.iSup_comp A).trans hA) (Prod.snd ∘ lab ∘ e)

/-- The exterior supplier value is homogeneous whenever its underlying tensor prices are. -/
theorem supplierValue_dilate (hp : S.HasHomogeneousPrice C) (A : I → Submodule K E)
    (lab : I → X × ℝ) (hA : ⨆ i, A i = ⊤) (c : ℝ) (hc : 0 < c) :
    S.supplierValue A (fun i => (C.dil c (lab i).1, c * (lab i).2)) =
      c * S.supplierValue A lab := by
  let e := (Fintype.equivFin I).symm
  let l (i : I) := (C.dil c (lab i).1, c * (lab i).2)
  have hs (w : SupplierSectorIndex (ordered A)) :
      S.sectorScore A w l = c * S.sectorScore A w lab := by
    obtain ⟨x, hx⟩ := w.nonzero
    have ht := hp (Prod.fst ∘ lab) (push e w.tensor) _ (push_entry_ne_zero e hx) c hc
    unfold sectorScore
    change (S.toPricedSpace.price _ _ + ∑ i, (c * (lab (e i)).2) * (w.degree i : ℝ)) / _ = _
    rw [show Prod.fst ∘ l = (fun i => C.dil c ((Prod.fst ∘ lab) i)) from rfl, ht]
    simp only [e, mul_assoc, ← mul_sum, ← mul_add, mul_div_assoc]
  have hl := S.value_lub A hA l
  have hb := S.value_lub A hA lab
  apply le_antisymm
  · exact hl.2 (Set.forall_mem_range.mpr fun w =>
      (hs w).le.trans (mul_le_mul_of_nonneg_left (hb.1 ⟨w, rfl⟩) hc.le))
  · apply (le_div_iff₀' hc).mp
    apply hb.2
    exact Set.forall_mem_range.mpr fun w =>
      (le_div_iff₀' hc).mpr ((hs w).symm.le.trans (hl.1 ⟨w, rfl⟩))

/-- Geodesic convexity of tensor prices gives joint convexity in the sites and biases. -/
theorem supplierValue_convex (hp : S.HasConvexPrice C) (A : I → Submodule K E)
    (l₀ l₁ : I → X × ℝ) (hA : ⨆ i, A i = ⊤) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.supplierValue A (fun i =>
      (C.geo (l₀ i).1 (l₁ i).1 t, (1 - t) * (l₀ i).2 + t * (l₁ i).2)) ≤
      (1 - t) * S.supplierValue A l₀ + t * S.supplierValue A l₁ := by
  let e := (Fintype.equivFin I).symm
  let l (i : I) := (C.geo (l₀ i).1 (l₁ i).1 t, (1 - t) * (l₀ i).2 + t * (l₁ i).2)
  apply (S.value_lub A hA l).2
  refine Set.forall_mem_range.mpr fun w => ?_
  have hb₀ := (S.value_lub A hA l₀).1 (Set.mem_range_self w)
  have hb₁ := (S.value_lub A hA l₁).1 (Set.mem_range_self w)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hb₀ (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hb₁ ht))
  obtain ⟨x, hx⟩ := w.nonzero
  have hprice := hp (Prod.fst ∘ l₀) (Prod.fst ∘ l₁) (push e w.tensor) _
    (push_entry_ne_zero e hx) t ht ht'
  unfold sectorScore
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mul_add, l, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp only [Function.comp_def, e] at hprice ⊢
  linarith only [hprice]

open scoped Classical in
/-- The named-list form of diminishing increments: put two additional lists on opposite
sides of a common spanning list. -/
@[expose] def HasDiminishingIncrements : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (A : α → Submodule K H) (B : β → Submodule K H) (D : γ → Submodule K H)
    (a : α → X × ℝ) (b : β → X × ℝ) (d : γ → X × ℝ), (⨆ i, A i = ⊤) →
      S.supplierValue (Sum.elim (Sum.elim A B) D) (Sum.elim (Sum.elim a b) d) +
        S.supplierValue A a ≤
      S.supplierValue (Sum.elim A B) (Sum.elim a b) + S.supplierValue (Sum.elim A D) (Sum.elim a d)

/-- The choice of decidable equality on the finite party type does not affect the value. -/
theorem value_classical_eq (A : I → Submodule K E) (lab : I → X × ℝ) :
    S.supplierValue A lab = @supplierValue K E X I _ _ _ _ _ _ S _ (Classical.decEq I) A lab :=
  congrArg (fun d : DecidableEq I => @supplierValue K E X I _ _ _ _ _ _ S _ d A lab)
    (Subsingleton.elim _ _)

/-- The actual exterior value supplies the Section 9 threshold-rank interface given
homogeneity and convexity of tensor prices and the common-list diminishing-increments bound. -/
@[expose] noncomputable def toSupplierValue (hd : S.HasHomogeneousPrice C)
    (hc : S.HasConvexPrice C) (hs : S.HasDiminishingIncrements) :
    SubspaceExpr.AdditiveSupplierValue K C := by
  classical
  refine {
    val := fun A lab => S.supplierValue A lab
    val_map := fun u A lab => S.supplierValue_map u A lab
    val_congr := fun A l B l' h => S.supplierValue_congr_labels A l B l' h
    continuous_val := fun A h => S.continuous_supplierValue A h
    val_dilate := fun A lab h c hpos => S.supplierValue_dilate C hd A lab h c hpos
    val_convex := fun A l l' h t ht ht' => S.supplierValue_convex C hc A l l' h t ht ht'
    val_mono_bias := fun A l l' _ hh => S.supplierValue_mono_bias A l l' hh
    val_shift := fun A lab h t => S.supplierValue_shift A lab h t
    val_prod := fun A B a b h h' => by
      simpa only [value_classical_eq] using S.supplierValue_productSummands A B a b h h'
    val_pi := fun A lab h => by simpa only [value_classical_eq] using S.supplierValue_pi A lab h
    val_submod := ?_ }
  intro H _ _ _ α β γ _ _ _ A a B b D d hA hAB
  unfold HasDiminishingIncrements at hs
  have hv := hs A B D a b d hA
  have hab l : SubspaceExpr.labSum (Sum.elim A B) (Sum.elim a b) l = SubspaceExpr.labSum B b l := by
    rw [SubspaceExpr.labSum_sumElim, sup_eq_right.mpr (hAB l)]
  have hjoin l : SubspaceExpr.labSum (Sum.elim (Sum.elim A B) D) (Sum.elim (Sum.elim a b) d) l =
      SubspaceExpr.labSum (Sum.elim B D) (Sum.elim b d) l := by
    rw [SubspaceExpr.labSum_sumElim, hab, SubspaceExpr.labSum_sumElim]
  rw [S.supplierValue_congr_labels _ _ _ _ hjoin, S.supplierValue_congr_labels _ _ B b hab] at hv
  simp only [value_classical_eq] at hv
  linarith only [hv]

end Cslib.PartyTensor.SpectralSpace

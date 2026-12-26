/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Foundations.BooleanAnalysis.AffinePartition
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Computability.DecisionTree.PathPartition
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import Mathlib.LinearAlgebra.StdBasis

/-!
# From decision trees to affine partitions

## Main definitions

* `DecisionTree.IsParityTree` restricts the linear queries on each structural path.

## Main results

* `DecisionTree.isParityTree_one` realizes ordinary tests as independent linear forms.
* `DecisionTree.exists_affinePartition_mulVec` realizes parity trees as affine partitions.
* `DecisionTree.exists_subcubePartition` specializes this to ordinary trees.
* `BitString.SubcubePartition.IsPartition.exists_affinePartition` converts an arbitrary
  monochromatic family of partial assignments to an affine partition.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.26(a)–(b).
-/

public section

namespace Cslib

open BitString Finset Matrix Module

variable {ι κ β : Type*} [Fintype ι]

private def rowKernel (M : Matrix κ ι Bool) (K : Finset κ) :=
  LinearMap.ker (M.submatrix (fun j : K => j.val) id).mulVecLin

private theorem mem_rowKernel (M : Matrix κ ι Bool) (K : Finset κ) (x y : ι → Bool) :
    x + y ∈ rowKernel M K ↔ ∀ i ∈ K, (M *ᵥ x) i = (M *ᵥ y) i := by
  rw [rowKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_add, funext_iff]
  have h (a b : Bool) : a + b = 0 ↔ a = b := by decide +revert
  simp only [Pi.add_apply, Pi.zero_apply, h, Subtype.forall]
  rfl

private theorem codim_rowKernel_le (M : Matrix κ ι Bool) (K : Finset κ) :
    finrank Bool (orthogonal (rowKernel M K)) ≤ #K := by
  rw [rowKernel, orthogonal_ker_mulVecLin_bool]
  have h := finrank_range_add_finrank_ker_bool
    (M.submatrix (fun j : K => j.val) id).transpose.mulVecLin
  rw [Fintype.card_coe] at h
  exact Nat.le.intro h

namespace DecisionTree

variable [DecidableEq κ]

/-- Nodes indexed by `j` read the dot product with row `j` of `M`. On each path
the indices are distinct and the corresponding rows are linearly independent.
The size and depth are the ordinary leaf count and depth of `t`. -/
@[expose] def IsParityTree (t : DecisionTree κ β) (M : Matrix κ ι Bool) : Prop :=
  t.QueriesDistinct ∧ ∀ y, LinearIndependent Bool (fun j : ↥(t.queries y) => M j.val)

variable [DecidableEq ι]

omit [Fintype ι] in
/-- Ordinary decision trees test rows of the identity matrix. This preserves
both resources exactly since the underlying tree is unchanged. -/
theorem isParityTree_one {t : DecisionTree ι β} (h : t.QueriesDistinct) :
    t.IsParityTree (1 : Matrix ι ι Bool) := by
  refine ⟨h, fun y => ?_⟩
  convert (Pi.linearIndependent_single_one ι Bool).comp
    (fun j : ↥(t.queries y) => j.val) Subtype.val_injective using 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

omit [DecidableEq ι] in
/-- Each reachable path of a parity tree determines one coset of the simultaneous kernel
of the queried rows. The upper bounds hold even for dependent or repeated tests. -/
theorem exists_affinePartition_mulVec (t : DecisionTree κ β) (M : Matrix κ ι Bool)
    {f : (ι → Bool) → β} (hf : ∀ x, t.eval (M *ᵥ x) = f x) :
    ∃ I : Finset (List Bool), #I ≤ t.leafCount ∧
      ∃ P : AffinePartition f ↥I, (∀ p, P.codim p ≤ t.depth) ∧
        ∀ p x, x + P.center p ∈ P.direction p ↔
          ∀ i ∈ t.queries (M *ᵥ P.center p), (M *ᵥ x) i = (M *ᵥ P.center p) i := by
  classical
  let I := univ.image fun x => t.path (M *ᵥ x)
  have hsub : I ⊆ t.paths.toFinset := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact List.mem_toFinset.mpr (t.path_mem_paths _)
  have hr (p : I) : ∃ x, t.path (M *ᵥ x) = p.val := by
    obtain ⟨x, _, hx⟩ := mem_image.mp p.property
    exact ⟨x, hx⟩
  choose r hr using hr
  let K (p : I) := t.queries (M *ᵥ r p)
  have he (p : I) (x : ι → Bool) : x + r p ∈ rowKernel M (K p) ↔
      t.path (M *ᵥ x) = p.val := by
    rw [mem_rowKernel, ← hr p, path_eq_iff_forall_mem_queries]
  have hu (x : ι → Bool) : ∃! p : I, x + r p ∈ rowKernel M (K p) := by
    simp only [he]
    exact ⟨⟨_, mem_image_of_mem _ (mem_univ x)⟩, rfl, fun _ h => Subtype.ext h.symm⟩
  refine ⟨I, (card_le_card hsub).trans_eq (by
    rw [List.toFinset_card_of_nodup t.nodup_paths, length_paths]),
    ⟨r, fun p => rowKernel M (K p), hu, fun p x h => by
      rw [← hf, ← hf]
      exact t.eval_eq_of_path_eq (((he p x).mp h).trans (hr p).symm)⟩,
    fun p => (codim_rowKernel_le M (K p)).trans (t.card_queries_le_depth _),
    fun p x => mem_rowKernel M (K p) x (r p)⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Ordinary decision trees give partitions by fixing at most the depth many coordinates. -/
theorem exists_subcubePartition [Finite ι] (t : DecisionTree ι β) :
    ∃ I : Finset (List Bool), #I ≤ t.leafCount ∧
      ∃ P : AffinePartition t.eval ↥I, P.IsSubcube t.depth := by
  classical
  let := Fintype.ofFinite ι
  have h := t.exists_affinePartition_mulVec (1 : Matrix ι ι Bool)
    (f := t.eval) (fun x => by rw [one_mulVec])
  simp only [one_mulVec] at h
  obtain ⟨I, hi, P, _, he⟩ := h
  exact ⟨I, hi, P, fun p => ⟨_, t.card_queries_le_depth _, he p⟩⟩

/-- One independent parity query can have degree two. Its two cosets also
witness failure of the degree bound for affine partitions of codimension one. -/
theorem exists_parityTree_depth_one_fourierCoeff_pair :
    ∃ (t : DecisionTree Unit Bool) (M : Matrix Unit (Fin 2) Bool), t.IsParityTree M ∧
      t.depth = 1 ∧ fourierCoeff (fun x => signVal (t.eval (M *ᵥ x))) univ = 1 := by
  let t : DecisionTree Unit Bool := node () (.leaf false) (.leaf true)
  let M : Matrix Unit (Fin 2) Bool := Matrix.of fun _ _ => true
  refine ⟨t, M, ⟨by simp [t, QueriesDistinct, QueriesDistinctFrom], fun y => ?_⟩, rfl, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    rw [sum_eq_single j (fun i _ hi => (hi (Subsingleton.elim _ _)).elim)
      (by simp)] at hc
    have h := congrFun hc 0
    simpa [M, smul_eq_mul, show true = (1 : Bool) from rfl] using h
  · have he : (fun x => signVal (t.eval (M *ᵥ x))) = chi ℝ univ := by
      funext x
      have hv : t.eval (M *ᵥ x) = M () ⬝ᵥ x := by
        simp [t, eval, mulVec]
      rw [hv, signVal_dotProduct]
      simp [M]
    rw [he, fourierCoeff_chi, ite_eq_left rfl]

end DecisionTree

namespace BitString.SubcubePartition

variable [DecidableEq ι]

/-- Every monochromatic partition by partial assignments is an affine partition
on exactly the same cells, preserving the codimension bound. -/
theorem IsPartition.exists_affinePartition {C : Finset (PartialAssignment ι)}
    (h : IsPartition C) {f : (ι → Bool) → β}
    (hf : ∀ ρ ∈ C, ∀ x y, ρ.Agrees x → ρ.Agrees y → f x = f y)
    {k : ℕ} (hk : ∀ ρ ∈ C, #ρ.freeᶜ ≤ k) :
    ∃ P : AffinePartition f ↥C, P.IsSubcube k ∧
      ∀ (i : ↥C) x, x + P.center i ∈ P.direction i ↔ i.val.Agrees x := by
  let a (i : ↥C) := i.val.fill 0
  let H (i : ↥C) := rowKernel (1 : Matrix ι ι Bool) i.val.freeᶜ
  have he (i : ↥C) (x : ι → Bool) : x + a i ∈ H i ↔
      ∀ j ∈ i.val.freeᶜ, x j = a i j := by
    unfold H
    rw [mem_rowKernel, one_mulVec, one_mulVec]
  have ha (i : ↥C) (x : ι → Bool) : x + a i ∈ H i ↔ i.val.Agrees x := by
    rw [he]
    constructor
    · intro hx j b hj
      exact (hx j (by simp [hj])).trans (i.val.agrees_fill _ j b hj)
    · intro hx j hj
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
        (mt PartialAssignment.mem_free.mpr (mem_compl.mp hj))
      exact (hx j b hb).trans (i.val.agrees_fill _ j b hb).symm
  have hu (x) : ∃! i, x + a i ∈ H i := by
    obtain ⟨ρ, ⟨hr, hx⟩, hu⟩ := h x
    exact ⟨⟨ρ, hr⟩, (ha _ _).mpr hx,
      fun j hj => Subtype.ext (hu _ ⟨j.property, (ha _ _).mp hj⟩)⟩
  exact ⟨⟨a, H, hu, fun i x hx => hf i.val i.property _ _
    ((ha i x).mp hx) (i.val.agrees_fill _)⟩, fun i => ⟨_, hk _ i.property, he i⟩, ha⟩

end BitString.SubcubePartition

end Cslib

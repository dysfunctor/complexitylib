/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend-Free Triangle Mean-Width Law and Odd-Harmonic Sharpness

Any translation-invariant, central-inversion-invariant, positively `1`-homogeneous,
convex-hull-monotone, Minkowski-subadditive, intersecting-submodular width functional `δ` on finite
subsets of a real normed space `E` normalized on pairs by `δ {u, v} = dist u v` evaluates on every
triangle `{v₁, v₂, v₃}` to its half-perimeter `(dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`
(`SymmetricSubmodularWidth.apply_triangle`).

Unlike the arithmetic restriction route through Behrend's 3-AP-free sets, the proof is purely
geometric and holds in every real seminormed vector space admitting a `SymmetricSubmodularWidth`
functional (note that `SymmetricSubmodularWidth` is uninhabited on `(Fin 3 → ℝ)` with the sup
norm—proved in `isEmpty_symmetricSubmodularWidth_fin3_sup`, where segment additivity and subset
monotonicity force `6 ≤ 4` for `{0, 2}³` inside the 4-generator body-diagonal zonotope—so the
theorems are vacuous there and non-vacuous/unique on `EuclideanSpace ℝ (Fin D)`):
1. Telescoping `⋃_{j=0}^m (S + {j • v})` with intersecting submodularity yields exact segment
   additivity `δ (S + {0, v}) = δ S + ‖v‖` (`SymmetricSubmodularWidth.add_segment`) and zonotope
   additivity `δ (∑ i ∈ s, {0, g i}) = ∑ i ∈ s, ‖g i‖` (`SymmetricSubmodularWidth.apply_zonotope`).
2. Covering the 5-point midpoint configuration `Q = {v₁, v₂, m₁₂, m₁₃, m₂₃}` by two midpoint
   parallelograms `A = {v₁, m₁₂, m₁₃, m₂₃}` and `B = {v₂, m₁₂, m₁₃, m₂₃}` whose intersection
   contains the homothetic copy `{m₁₂, m₁₃, m₂₃}` of `-{v₁, v₂, v₃} / 2`, while `Q - Q` contains all
   eight vertices of a shifted 3-segment zonotope of total length
   `(3 / 2) dist v₁ v₂ + (1 / 2) dist v₃ v₁ + (1 / 2) dist v₂ v₃`, forces the exact half-perimeter
   equality.

Central-inversion symmetry `δ (-S) = δ S` cannot be omitted: on `EuclideanSpace ℝ (Fin 2)`, the
planar odd-harmonic functional `planarOddHarmonicWidth ε` (`|ε| ≤ 1`) satisfies translation
invariance, positive `1`-homogeneity, convex-hull monotonicity, exact Minkowski additivity,
Euclidean wire normalization `∀ u v, F_ε {u, v} = dist u v`, and intersecting submodularity, yet for
`ε ≠ 0` takes distinct values on the equilateral triangle and its central inversion and deviates
from half-perimeter by `(3 √3 / 16) ε` (`planarOddHarmonicWidth_equilateralTriangle`).

## Main definitions

* `Cslib.Geometry.SymmetricSubmodularWidth`: axiomatic bundle for symmetric submodular width
  functionals on finite subsets of a real normed vector space.
* `Cslib.Geometry.TriangleSubmodularWidth`: axiomatic bundle replacing central-inversion symmetry
  `map_neg` by the triangle half-perimeter law `apply_triangle`.
* `Cslib.Geometry.SymmetricSubmodularWidth.toTriangleSubmodularWidth`: canonical embedding of
  every `SymmetricSubmodularWidth` into `TriangleSubmodularWidth` via `apply_triangle`.
* `Cslib.Geometry.planarOddHarmonicWidth`: planar support-function integral weighted by
  `(1 + ε cos(3θ)) / 2`.
* `Cslib.Geometry.planarMeanWidth`: concrete 2D `SymmetricSubmodularWidth` instance (`ε = 0`).
* `Cslib.Geometry.equilateralTriangle`: unit-circumradius equilateral triangle in
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `Cslib.Geometry.SymmetricSubmodularWidth.union_eq_of_subset_convexHull`: convex-hull invariance
  `δ (S ∪ T) = δ S` when `T ⊆ convexHull ℝ S`.
* `Cslib.Geometry.SymmetricSubmodularWidth.add_segment`: segment additivity
  `δ (S + {0, v}) = δ S + ‖v‖` for nonempty `S`.
* `Cslib.Geometry.SymmetricSubmodularWidth.apply_zonotope`: zonotope evaluation
  `δ (∑ i ∈ s, {0, g i}) = ∑ i ∈ s, ‖g i‖` in arbitrary dimension.
* `Cslib.Geometry.SymmetricSubmodularWidth.apply_triangle`: Behrend-free triangle half-perimeter
  theorem `δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`.
* `Cslib.Geometry.TriangleSubmodularWidth.map_pair`,
  `Cslib.Geometry.TriangleSubmodularWidth.map_empty`,
  `Cslib.Geometry.TriangleSubmodularWidth.add_segment`,
  `Cslib.Geometry.TriangleSubmodularWidth.apply_zonotope`: pair normalization, empty-set
  vanishing, segment additivity, and zonotope evaluation without assuming central-inversion
  symmetry.
* `Cslib.Geometry.isEmpty_symmetricSubmodularWidth_fin3_sup`: `SymmetricSubmodularWidth` is
  uninhabited on `(Fin 3 → ℝ)` with the sup norm.
* `Cslib.Geometry.planarOddHarmonicWidth_pair`, `planarOddHarmonicWidth_add`,
  `planarOddHarmonicWidth_submodular_inter`, `planarOddHarmonicWidth_equilateralTriangle`,
  `planarOddHarmonicWidth_ne_halfPerimeter`: sharpness of central-inversion symmetry.
-/

public section

namespace Cslib.Geometry

open Finset
open scoped Pointwise

section GeneralNormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- **Symmetry-Free Segment Additivity:** For any real seminormed space `E` and any width functional
`δ : Finset E → ℝ` satisfying translation invariance, nonempty subset monotonicity, Minkowski
subadditivity, pair distance normalization, and intersecting submodularity (without requiring
central-inversion symmetry or positive homogeneity), Minkowski-adding `{0, v}` to any nonempty
finite set `S` increases `δ` by `‖v‖`. -/
theorem add_segment_of_submodular
    (δ : Finset E → ℝ)
    (h_translate : ∀ (S : Finset E) (v : E), δ (S.image (· + v)) = δ S)
    (h_mono : ∀ ⦃T S : Finset E⦄, T.Nonempty → T ⊆ S → δ T ≤ δ S)
    (h_add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → δ (A + B) ≤ δ A + δ B)
    (h_pair : ∀ (u v : E), δ {u, v} = dist u v)
    (h_submod : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty → δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B)
    ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hpair : ({0, v} : Finset E).Nonempty := ⟨0, by simp⟩
  have hupper : δ (S + {0, v}) ≤ δ S + ‖v‖ := by
    refine (h_add_le hS hpair).trans_eq ?_
    rw [h_pair 0 v, dist_zero_left]
  refine le_antisymm hupper ?_
  by_contra! hlt
  set η : ℝ := δ S + ‖v‖ - δ (S + {0, v})
  have hη : 0 < η := by dsimp [η]; linarith
  let shift (j : ℕ) : Finset E := S.image (· + (j : ℝ) • v)
  let U (k : ℕ) : Finset E := (Finset.range (k + 1)).biUnion shift
  have hshift_zero : shift 0 = S := by
    ext x
    simp [shift]
  have hU_zero : U 0 = S := by
    simp [U, hshift_zero]
  have hU_succ : ∀ k, U (k + 1) = U k ∪ shift (k + 1) := by
    intro k
    simp [U, Finset.range_add_one, union_comm]
  have hmem_U : ∀ j m, j ≤ m → shift j ⊆ U m := by
    intro j m hjm
    exact Finset.subset_biUnion_of_mem shift (mem_range.mpr (Nat.lt_succ_of_le hjm))
  have hstep_eq : ∀ k, shift k ∪ shift (k + 1) = (S + {0, v}).image (· + (k : ℝ) • v) := by
    intro k
    ext x
    simp only [shift, mem_union, mem_image, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s + 0, ⟨s, hs, 0, Or.inl rfl, rfl⟩, by simp⟩
      · refine ⟨s + v, ⟨s, hs, v, Or.inr rfl, rfl⟩, ?_⟩
        push_cast
        module
    · rintro ⟨y, ⟨s, hs, w, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl ⟨s, hs, by simp⟩
      · refine Or.inr ⟨s, hs, ?_⟩
        push_cast
        module
  have hU_bound : ∀ k : ℕ, δ (U k) ≤ δ S + (k : ℝ) * (δ (S + {0, v}) - δ S) := by
    intro k
    induction k with
    | zero =>
      simp [hU_zero]
    | succ k ih =>
      have hsub_inter : shift k ⊆ U k ∩ (shift k ∪ shift (k + 1)) :=
        subset_inter (hmem_U k k le_rfl) subset_union_left
      have hne_shift : (shift k).Nonempty := hS.image _
      have hinter_ne : (U k ∩ (shift k ∪ shift (k + 1))).Nonempty := hne_shift.mono hsub_inter
      have hunion_eq : U k ∪ (shift k ∪ shift (k + 1)) = U (k + 1) := by
        rw [← union_assoc, union_eq_left.mpr (hmem_U k k le_rfl), hU_succ]
      have hsub := h_submod hinter_ne
      have hlow_inter : δ S ≤ δ (U k ∩ (shift k ∪ shift (k + 1))) := by
        calc δ S = δ (shift k) := (h_translate S _).symm
          _ ≤ δ (U k ∩ (shift k ∪ shift (k + 1))) := h_mono hne_shift hsub_inter
      have hstep_val : δ (shift k ∪ shift (k + 1)) = δ (S + {0, v}) := by
        rw [hstep_eq k, h_translate]
      rw [hunion_eq, hstep_val] at hsub
      push_cast
      linarith
  have ⟨s₀, hs₀⟩ := hS
  have hlin : ∀ m : ℕ, (m : ℝ) * η ≤ δ S := by
    intro m
    have hs0_mem : s₀ ∈ U m :=
      hmem_U 0 m (Nat.zero_le m) (by simpa [hshift_zero] using hs₀)
    have hsm_mem : s₀ + (m : ℝ) • v ∈ U m :=
      hmem_U m m le_rfl (mem_image.mpr ⟨s₀, hs₀, rfl⟩)
    have hpair_sub : ({s₀, s₀ + (m : ℝ) • v} : Finset E) ⊆ U m := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hs0_mem
      · rw [mem_singleton.mp hx]
        exact hsm_mem
    have hdist : (m : ℝ) * ‖v‖ = δ {s₀, s₀ + (m : ℝ) • v} := by
      rw [h_pair, dist_eq_norm s₀ (s₀ + (m : ℝ) • v),
        show s₀ - (s₀ + (m : ℝ) • v) = -((m : ℝ) • v) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
    have hle1 : (m : ℝ) * ‖v‖ ≤ δ (U m) :=
      hdist ▸ h_mono ⟨s₀, by simp⟩ hpair_sub
    have hle2 := hU_bound m
    dsimp [η]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (δ S / η)
  have hm' : δ S < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
  linarith [hlin m]

omit [NormedSpace ℝ E] in
private theorem zonotope_nonempty {ι : Type*} (s : Finset ι) (g : ι → E) :
    (∑ i ∈ s, ({0, g i} : Finset E)).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h0 : ({0, g a} : Finset E).Nonempty := ⟨0, by simp⟩
    exact h0.add ih

/-- A triangle-normalized submodular width functional on finite subsets of a real normed space `E`,
replacing the central-inversion symmetry axiom `map_neg` of `SymmetricSubmodularWidth` with the
triangle half-perimeter law `apply_triangle`. -/
structure TriangleSubmodularWidth (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] where
  /-- Evaluation of the width functional on a finite set of sites. -/
  toFun : Finset E → ℝ
  /-- Translation invariance `δ (S + v) = δ S`. -/
  map_translate : ∀ (S : Finset E) (v : E), toFun (S.image (· + v)) = toFun S
  /-- Positive `1`-homogeneity under dilation `c > 0`. -/
  map_smul_pos : ∀ (S : Finset E) {c : ℝ}, 0 < c → toFun (S.image (c • ·)) = c * toFun S
  /-- Convex-hull monotonicity: if nonempty `T` lies in `convexHull ℝ S`, then `δ T ≤ δ S`. -/
  mono_convexHull : ∀ ⦃T S : Finset E⦄, T.Nonempty →
    (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E) → toFun T ≤ toFun S
  /-- Minkowski subadditivity on nonempty finite sets. -/
  add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → toFun (A + B) ≤ toFun A + toFun B
  /-- Triangle half-perimeter law `δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`. -/
  apply_triangle : ∀ (v₁ v₂ v₃ : E),
    toFun {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2
  /-- Intersecting submodularity on finite sets with nonempty overlap. -/
  submodular_inter : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty →
    toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B

namespace TriangleSubmodularWidth

instance : CoeFun (TriangleSubmodularWidth E) fun _ => Finset E → ℝ := ⟨toFun⟩

variable (δ : TriangleSubmodularWidth E)

/-- Wire normalization on two-point sets, derived from `apply_triangle` on the degenerate triple
`{u, v, v}`. -/
theorem map_pair (u v : E) : δ {u, v} = dist u v := by
  have h : ({u, v, v} : Finset E) = {u, v} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  have ht := δ.apply_triangle u v v
  rw [h, dist_self, dist_comm v u] at ht
  linarith

/-- A singleton has width `0`. -/
@[simp]
theorem map_singleton (u : E) : δ {u} = 0 := by
  simpa using δ.map_pair u u

/-- Every `TriangleSubmodularWidth` evaluates to `0` on `∅` (by positive `1`-homogeneity at
`c = 2`). -/
@[simp]
theorem map_empty : δ ∅ = 0 := by
  have h := δ.map_smul_pos ∅ (zero_lt_two : (0 : ℝ) < 2)
  rw [Finset.image_empty] at h
  linarith

/-- Subset monotonicity on nonempty finite sets. -/
theorem mono_subset ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.mono_convexHull hT ((Finset.coe_subset.mpr h).trans (subset_convexHull ℝ (↑S : Set E)))

/-- Widths of nonempty finite sets are nonnegative. -/
theorem nonneg ⦃S : Finset E⦄ (hS : S.Nonempty) : 0 ≤ δ S := by
  obtain ⟨u, hu⟩ := hS
  simpa [δ.map_singleton u] using δ.mono_subset (singleton_nonempty u) (singleton_subset_iff.mpr hu)

/-- Convex-hull invariance: adjoining finitely many points inside `convexHull ℝ S` to a nonempty
finite set `S` leaves `δ` unchanged. -/
theorem union_eq_of_subset_convexHull ⦃S T : Finset E⦄ (hS : S.Nonempty)
    (hT : (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E)) : δ (S ∪ T) = δ S := by
  refine le_antisymm ?_ (δ.mono_subset hS subset_union_left)
  refine δ.mono_convexHull (hS.mono subset_union_left) ?_
  rw [Finset.coe_union]
  exact Set.union_subset (subset_convexHull ℝ (↑S : Set E)) hT

/-- Translating via Minkowski addition with `{v}` preserves `δ`. -/
theorem map_add_singleton (S : Finset E) (v : E) : δ (S + {v}) = δ S := by
  have heq : S + {v} = S.image (· + v) := by
    ext x
    simp only [mem_add, mem_singleton, mem_image, exists_eq_left]
  rw [heq]
  exact δ.map_translate S v

/-- **Segment Additivity:** Minkowski-adding a segment `{0, v}` to any nonempty finite set `S`
increases `δ` by `‖v‖`. -/
theorem add_segment ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  add_segment_of_submodular δ δ.map_translate δ.mono_subset δ.add_le δ.map_pair δ.submodular_inter
    hS v

/-- **Zonotope Evaluation:** On any finite Minkowski sum of segments `{0, g i}`, `δ` equals the sum
of the segment lengths `∑ i ∈ s, ‖g i‖`, in arbitrary dimension. -/
theorem apply_zonotope {ι : Type*} (s : Finset ι) (g : ι → E) :
    δ (∑ i ∈ s, ({0, g i} : Finset E)) = ∑ i ∈ s, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact δ.map_singleton 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm ({0, g a} : Finset E),
      δ.add_segment (zonotope_nonempty s g) (g a), ih]
    ring

end TriangleSubmodularWidth

/-- A symmetric submodular width functional on finite subsets of a real seminormed space `E`,
capturing the structural properties satisfied by both Gaussian mean width and homogeneous Euclidean
shared-label spectral prices. Note: this structure is uninhabited on some normed spaces (such as
`(Fin 3 → ℝ)` with the sup norm, proved in `isEmpty_symmetricSubmodularWidth_fin3_sup`) and is
non-vacuously (and uniquely) inhabited on `EuclideanSpace ℝ (Fin D)`. -/
structure SymmetricSubmodularWidth (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] where
  /-- Evaluation of the width functional on a finite set of sites. -/
  toFun : Finset E → ℝ
  /-- Translation invariance `δ (S + v) = δ S`. -/
  map_translate : ∀ (S : Finset E) (v : E), toFun (S.image (· + v)) = toFun S
  /-- Central-inversion symmetry `δ (-S) = δ S`. -/
  map_neg : ∀ (S : Finset E), toFun (S.image (- ·)) = toFun S
  /-- Positive `1`-homogeneity under dilation `c > 0`. -/
  map_smul_pos : ∀ (S : Finset E) {c : ℝ}, 0 < c → toFun (S.image (c • ·)) = c * toFun S
  /-- Convex-hull monotonicity: if nonempty `T` lies in `convexHull ℝ S`, then `δ T ≤ δ S`. -/
  mono_convexHull : ∀ ⦃T S : Finset E⦄, T.Nonempty →
    (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E) → toFun T ≤ toFun S
  /-- Minkowski subadditivity on nonempty finite sets. -/
  add_le : ∀ ⦃A B : Finset E⦄, A.Nonempty → B.Nonempty → toFun (A + B) ≤ toFun A + toFun B
  /-- Wire normalization on two-point sets (including degenerate singletons `u = v`). -/
  map_pair : ∀ (u v : E), toFun {u, v} = dist u v
  /-- Intersecting submodularity on finite sets with nonempty overlap. -/
  submodular_inter : ∀ ⦃A B : Finset E⦄, (A ∩ B).Nonempty →
    toFun (A ∪ B) + toFun (A ∩ B) ≤ toFun A + toFun B

namespace SymmetricSubmodularWidth

instance : CoeFun (SymmetricSubmodularWidth E) fun _ => Finset E → ℝ := ⟨toFun⟩

variable (δ : SymmetricSubmodularWidth E)

private theorem map_sub_self_le ⦃Q : Finset E⦄ (hQ : Q.Nonempty) : δ (Q - Q) ≤ 2 * δ Q := by
  have hneg : (-Q : Finset E) = Q.image (- ·) := rfl
  rw [sub_eq_add_neg]
  calc δ (Q + -Q) ≤ δ Q + δ (-Q) := δ.add_le hQ hQ.neg
    _ = δ Q + δ (Q.image (- ·)) := by rw [hneg]
    _ = 2 * δ Q := by rw [δ.map_neg Q]; ring

private theorem mono_subset_aux ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.mono_convexHull hT ((Finset.coe_subset.mpr h).trans (subset_convexHull ℝ (↑S : Set E)))

private theorem add_segment_aux ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  add_segment_of_submodular δ δ.map_translate δ.mono_subset_aux δ.add_le δ.map_pair
    δ.submodular_inter hS v

private theorem midpoint_parallelogram_eq_and_apply (u v w : E) :
    (({u} : Finset E) + {0, (1 / 2 : ℝ) • (v - u)} + {0, (1 / 2 : ℝ) • (w - u)}) =
      {u, (1 / 2 : ℝ) • (u + v), (1 / 2 : ℝ) • (u + w), (1 / 2 : ℝ) • (v + w)} ∧
    δ (({u} : Finset E) + {0, (1 / 2 : ℝ) • (v - u)} + {0, (1 / 2 : ℝ) • (w - u)}) =
      (dist u v + dist w u) / 2 := by
  constructor
  · ext x
    simp only [mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ab, ⟨a, rfl, b, rfl | rfl, rfl⟩, c, rfl | rfl, rfl⟩
      · exact Or.inl (by module)
      · exact Or.inr (Or.inr (Or.inl (by module)))
      · exact Or.inr (Or.inl (by module))
      · exact Or.inr (Or.inr (Or.inr (by module)))
    · intro hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact ⟨u + 0, ⟨u, rfl, 0, Or.inl rfl, rfl⟩, 0, Or.inl rfl, by module⟩
      · exact ⟨u + (1 / 2 : ℝ) • (v - u), ⟨u, rfl, _, Or.inr rfl, rfl⟩, 0, Or.inl rfl, by module⟩
      · exact ⟨u + 0, ⟨u, rfl, 0, Or.inl rfl, rfl⟩, _, Or.inr rfl, by module⟩
      · exact ⟨u + (1 / 2 : ℝ) • (v - u), ⟨u, rfl, _, Or.inr rfl, rfl⟩, _, Or.inr rfl, by module⟩
  · have h1 : ({u} : Finset E).Nonempty := singleton_nonempty u
    have hs1 : ({0, (1 / 2 : ℝ) • (v - u)} : Finset E).Nonempty := ⟨0, by simp⟩
    have hsing : δ {u} = 0 := by simpa using δ.map_pair u u
    rw [δ.add_segment_aux (h1.add hs1), δ.add_segment_aux h1, hsing, zero_add,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      dist_eq_norm u v, norm_sub_rev u v, dist_eq_norm w u]
    ring

/-- **Behrend-Free Triangle Mean-Width Law:** For every triple of points `v₁, v₂, v₃` in `E`,
`δ {v₁, v₂, v₃}` equals the half-perimeter `(dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2`. -/
theorem apply_triangle (v₁ v₂ v₃ : E) :
    δ {v₁, v₂, v₃} = (dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁) / 2 := by
  let T : Finset E := {v₁, v₂, v₃}
  have hT_ne : T.Nonempty := ⟨v₁, by simp [T]⟩
  -- Step 1: Lower bound via exact 3-edge zonotope inside T - T
  let ZT : Finset E := ({0, v₂ - v₁} : Finset E) + {0, v₃ - v₂} + {0, v₁ - v₃}
  have hp1 : ({0, v₂ - v₁} : Finset E).Nonempty := ⟨0, by simp⟩
  have hp2 : ({0, v₃ - v₂} : Finset E).Nonempty := ⟨0, by simp⟩
  have hp3 : ({0, v₁ - v₃} : Finset E).Nonempty := ⟨0, by simp⟩
  have hZT_ne : ZT.Nonempty := (hp1.add hp2).add hp3
  have hZT_val : δ ZT = dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁ := by
    rw [δ.add_segment_aux (hp1.add hp2), δ.add_segment_aux hp1, δ.map_pair, dist_zero_left,
      dist_eq_norm v₁ v₂, norm_sub_rev v₁ v₂, dist_eq_norm v₂ v₃, norm_sub_rev v₂ v₃,
      dist_eq_norm v₃ v₁, norm_sub_rev v₃ v₁]
  have hZT_sub : ZT ⊆ T - T := by
    intro x hx
    simp only [ZT, mem_add, mem_insert, mem_singleton] at hx
    obtain ⟨ab, ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩, c, rfl | rfl, rfl⟩ := hx
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₃, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₃, by simp [T], v₂, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₂, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₂, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₂, by simp [T], v₃, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₃, by simp [T], v₁, by simp [T], by abel⟩
    · exact mem_sub.mpr ⟨v₁, by simp [T], v₁, by simp [T], by abel⟩
  have hlower : dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁ ≤ 2 * δ T := by
    calc dist v₁ v₂ + dist v₂ v₃ + dist v₃ v₁
        = δ ZT := hZT_val.symm
      _ ≤ δ (T - T) := δ.mono_subset_aux hZT_ne hZT_sub
      _ ≤ 2 * δ T := δ.map_sub_self_le hT_ne
  -- Step 2: Upper bound via 5-point midpoint parallelogram cover Q = A ∪ B
  let m₁₂ : E := (1 / 2 : ℝ) • (v₁ + v₂)
  let m₁₃ : E := (1 / 2 : ℝ) • (v₁ + v₃)
  let m₂₃ : E := (1 / 2 : ℝ) • (v₂ + v₃)
  let A : Finset E :=
    ({v₁} : Finset E) + {0, (1 / 2 : ℝ) • (v₂ - v₁)} + {0, (1 / 2 : ℝ) • (v₃ - v₁)}
  let B : Finset E :=
    ({v₂} : Finset E) + {0, (1 / 2 : ℝ) • (v₁ - v₂)} + {0, (1 / 2 : ℝ) • (v₃ - v₂)}
  have hA_eq : A = {v₁, m₁₂, m₁₃, m₂₃} :=
    (δ.midpoint_parallelogram_eq_and_apply v₁ v₂ v₃).1
  have hA_val : δ A = (dist v₁ v₂ + dist v₃ v₁) / 2 :=
    (δ.midpoint_parallelogram_eq_and_apply v₁ v₂ v₃).2
  obtain ⟨hB_raw, hB_raw_val⟩ := δ.midpoint_parallelogram_eq_and_apply v₂ v₁ v₃
  have hB_eq : B = {v₂, m₁₂, m₁₃, m₂₃} := by
    dsimp only [B]
    rw [hB_raw]
    ext x
    simp only [m₁₂, m₁₃, m₂₃, add_comm v₂ v₁, mem_insert, mem_singleton]
    tauto
  have hB_val : δ B = (dist v₁ v₂ + dist v₂ v₃) / 2 := by
    dsimp only [B]
    rw [hB_raw_val, dist_comm v₂ v₁, dist_comm v₃ v₂]
  -- Medial triangle M = {m₁₂, m₁₃, m₂₃} inside A ∩ B
  let M : Finset E := {m₁₂, m₁₃, m₂₃}
  have hM_ne : M.Nonempty := ⟨m₁₂, by simp [M]⟩
  have hM_sub : M ⊆ A ∩ B := by
    rw [hA_eq, hB_eq]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · rcases mem_insert.mp hx with rfl | hx
      · simp
      · rw [mem_singleton.mp hx]
        simp
  have hM_eq : M = ((T.image (- ·)).image ((1 / 2 : ℝ) • ·)).image
      (· + (1 / 2 : ℝ) • (v₁ + v₂ + v₃)) := by
    ext x
    simp only [M, T, mem_insert, mem_singleton, mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨(1 / 2 : ℝ) • (-v₃), ⟨-v₃, ⟨v₃, Or.inr (Or.inr rfl), rfl⟩, rfl⟩,
          by dsimp [m₁₂]; module⟩
      · exact ⟨(1 / 2 : ℝ) • (-v₂), ⟨-v₂, ⟨v₂, Or.inr (Or.inl rfl), rfl⟩, rfl⟩,
          by dsimp [m₁₃]; module⟩
      · exact ⟨(1 / 2 : ℝ) • (-v₁), ⟨-v₁, ⟨v₁, Or.inl rfl, rfl⟩, rfl⟩,
          by dsimp [m₂₃]; module⟩
    · rintro ⟨_, ⟨_, ⟨w, rfl | rfl | rfl, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inr (Or.inr (by dsimp [m₂₃]; module))
      · exact Or.inr (Or.inl (by dsimp [m₁₃]; module))
      · exact Or.inl (by dsimp [m₁₂]; module)
  have hM_val : δ M = (1 / 2 : ℝ) * δ T := by
    rw [hM_eq, δ.map_translate, δ.map_smul_pos _ (by positivity : (0 : ℝ) < 1 / 2), δ.map_neg]
  have hinter_ne : (A ∩ B).Nonempty := hM_ne.mono hM_sub
  have hinter_ge : (1 / 2 : ℝ) * δ T ≤ δ (A ∩ B) :=
    hM_val ▸ δ.mono_subset_aux hM_ne hM_sub
  -- Shifted 3-segment zonotope ZQ inside Q - Q where Q = A ∪ B
  let Q : Finset E := A ∪ B
  have hQ_ne : Q.Nonempty := ⟨m₁₂, mem_union_left _ (mem_inter.mp (hM_sub (by simp [M]))).1⟩
  have hQ_mem : v₁ ∈ Q ∧ v₂ ∈ Q ∧ m₁₂ ∈ Q ∧ m₁₃ ∈ Q ∧ m₂₃ ∈ Q := by
    rw [show Q = {v₁, m₁₂, m₁₃, m₂₃} ∪ {v₂, m₁₂, m₁₃, m₂₃} by rw [← hA_eq, ← hB_eq]]
    refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  let ZQ : Finset E :=
    ({v₁ - m₂₃} : Finset E) + {0, (3 / 2 : ℝ) • (v₂ - v₁)} +
      {0, (1 / 2 : ℝ) • (v₃ - v₁)} + {0, (1 / 2 : ℝ) • (v₃ - v₂)}
  have hq0 : ({v₁ - m₂₃} : Finset E).Nonempty := singleton_nonempty _
  have hq1 : ({0, (3 / 2 : ℝ) • (v₂ - v₁)} : Finset E).Nonempty := ⟨0, by simp⟩
  have hq2 : ({0, (1 / 2 : ℝ) • (v₃ - v₁)} : Finset E).Nonempty := ⟨0, by simp⟩
  have hq3 : ({0, (1 / 2 : ℝ) • (v₃ - v₂)} : Finset E).Nonempty := ⟨0, by simp⟩
  have hZQ_ne : ZQ.Nonempty := ((hq0.add hq1).add hq2).add hq3
  have hZQ_sub : ZQ ⊆ Q - Q := by
    rcases hQ_mem with ⟨hv1, hv2, hm12, hm13, hm23⟩
    intro x hx
    simp only [ZQ, mem_add, mem_insert, mem_singleton] at hx
    obtain ⟨abc, ⟨ab, ⟨s, rfl, a, rfl | rfl, rfl⟩, b, rfl | rfl, rfl⟩, c, rfl | rfl, rfl⟩ := hx
    · exact mem_sub.mpr ⟨v₁, hv1, m₂₃, hm23, by dsimp [m₂₃]; module⟩
    · exact mem_sub.mpr ⟨v₁, hv1, v₂, hv2, by dsimp [m₂₃]; module⟩
    · exact mem_sub.mpr ⟨v₁, hv1, m₁₂, hm12, by dsimp [m₁₂, m₂₃]; module⟩
    · exact mem_sub.mpr ⟨m₁₃, hm13, v₂, hv2, by dsimp [m₁₃, m₂₃]; module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, m₁₃, hm13, by dsimp [m₁₃, m₂₃]; module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, m₁₂, hm12, by dsimp [m₁₂, m₂₃]; module⟩
    · exact mem_sub.mpr ⟨v₂, hv2, v₁, hv1, by dsimp [m₂₃]; module⟩
    · exact mem_sub.mpr ⟨m₂₃, hm23, v₁, hv1, by dsimp [m₂₃]; module⟩
  have hsing0 : δ {v₁ - m₂₃} = 0 := by simpa using δ.map_pair (v₁ - m₂₃) (v₁ - m₂₃)
  have hZQ_val : δ ZQ = (3 / 2 : ℝ) * dist v₁ v₂ + (1 / 2 : ℝ) * dist v₃ v₁ +
      (1 / 2 : ℝ) * dist v₂ v₃ := by
    rw [δ.add_segment_aux ((hq0.add hq1).add hq2), δ.add_segment_aux (hq0.add hq1),
      δ.add_segment_aux hq0, hsing0, zero_add, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      dist_eq_norm v₁ v₂, norm_sub_rev v₁ v₂, dist_eq_norm v₃ v₁,
      dist_eq_norm v₂ v₃, norm_sub_rev v₂ v₃]
  have hQ_ge : (3 / 2 : ℝ) * dist v₁ v₂ + (1 / 2 : ℝ) * dist v₃ v₁ +
      (1 / 2 : ℝ) * dist v₂ v₃ ≤ 2 * δ Q := by
    calc (3 / 2 : ℝ) * dist v₁ v₂ + (1 / 2 : ℝ) * dist v₃ v₁ + (1 / 2 : ℝ) * dist v₂ v₃
        = δ ZQ := hZQ_val.symm
      _ ≤ δ (Q - Q) := δ.mono_subset_aux hZQ_ne hZQ_sub
      _ ≤ 2 * δ Q := δ.map_sub_self_le hQ_ne
  have hsubmod : δ Q + δ (A ∩ B) ≤ δ A + δ B := δ.submodular_inter hinter_ne
  linarith

/-- Every `SymmetricSubmodularWidth` yields a `TriangleSubmodularWidth` via the Behrend-free
triangle half-perimeter theorem `SymmetricSubmodularWidth.apply_triangle`. -/
@[expose] def toTriangleSubmodularWidth : TriangleSubmodularWidth E where
  toFun := δ.toFun
  map_translate := δ.map_translate
  map_smul_pos := δ.map_smul_pos
  mono_convexHull := δ.mono_convexHull
  add_le := δ.add_le
  apply_triangle := δ.apply_triangle
  submodular_inter := δ.submodular_inter

@[simp]
theorem toTriangleSubmodularWidth_apply (S : Finset E) :
    δ.toTriangleSubmodularWidth S = δ S :=
  rfl

/-- A singleton has width `0`. -/
@[simp]
theorem map_singleton (u : E) : δ {u} = 0 :=
  δ.toTriangleSubmodularWidth.map_singleton u

/-- Subset monotonicity on nonempty finite sets. -/
theorem mono_subset ⦃T S : Finset E⦄ (hT : T.Nonempty) (h : T ⊆ S) : δ T ≤ δ S :=
  δ.toTriangleSubmodularWidth.mono_subset hT h

/-- Widths of nonempty finite sets are nonnegative. -/
theorem nonneg ⦃S : Finset E⦄ (hS : S.Nonempty) : 0 ≤ δ S :=
  δ.toTriangleSubmodularWidth.nonneg hS

/-- Convex-hull invariance: adjoining finitely many points inside `convexHull ℝ S` to a nonempty
finite set `S` leaves `δ` unchanged. -/
theorem union_eq_of_subset_convexHull ⦃S T : Finset E⦄ (hS : S.Nonempty)
    (hT : (↑T : Set E) ⊆ convexHull ℝ (↑S : Set E)) : δ (S ∪ T) = δ S :=
  δ.toTriangleSubmodularWidth.union_eq_of_subset_convexHull hS hT

/-- Translating via Minkowski addition with `{v}` preserves `δ`. -/
theorem map_add_singleton (S : Finset E) (v : E) : δ (S + {v}) = δ S :=
  δ.toTriangleSubmodularWidth.map_add_singleton S v

/-- **Segment Additivity:** Minkowski-adding a segment `{0, v}` to any nonempty finite set `S`
increases `δ` by `‖v‖`. -/
theorem add_segment ⦃S : Finset E⦄ (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ :=
  δ.toTriangleSubmodularWidth.add_segment hS v

/-- **Zonotope Evaluation:** On any finite Minkowski sum of segments `{0, g i}`, `δ` equals the sum
of the segment lengths `∑ i ∈ s, ‖g i‖`, in arbitrary dimension. -/
theorem apply_zonotope {ι : Type*} (s : Finset ι) (g : ι → E) :
    δ (∑ i ∈ s, ({0, g i} : Finset E)) = ∑ i ∈ s, ‖g i‖ :=
  δ.toTriangleSubmodularWidth.apply_zonotope s g

end SymmetricSubmodularWidth

/-- No subset-monotone, pair-normalized, segment-additive functional exists on `(Fin 3 → ℝ)` with
the sup norm: the cube `{0, 2}³` has zonotope width `6` yet is a subset of the 4-generator
body-diagonal zonotope `{0, g₀} + {0, g₁} + {0, g₂} + {0, g₃}` of width `4`. -/
theorem not_segmentAdditive_fin3_sup [DecidableEq (Fin 3 → ℝ)]
    (f : Finset (Fin 3 → ℝ) → ℝ)
    (hmono : ∀ ⦃A B : Finset (Fin 3 → ℝ)⦄, A.Nonempty → A ⊆ B → f A ≤ f B)
    (hpair : ∀ u v : Fin 3 → ℝ, f {u, v} = dist u v)
    (hseg : ∀ ⦃S : Finset (Fin 3 → ℝ)⦄, S.Nonempty → ∀ v : Fin 3 → ℝ,
      f (S + ({0, v} : Finset (Fin 3 → ℝ))) = f S + ‖v‖) : False := by
  let e₀ : Fin 3 → ℝ := ![2, 0, 0]
  let e₁ : Fin 3 → ℝ := ![0, 2, 0]
  let e₂ : Fin 3 → ℝ := ![0, 0, 2]
  let g₀ : Fin 3 → ℝ := ![1, 1, 1]
  let g₁ : Fin 3 → ℝ := ![1, 1, -1]
  let g₂ : Fin 3 → ℝ := ![1, -1, 1]
  let g₃ : Fin 3 → ℝ := ![-1, 1, 1]
  let C : Finset (Fin 3 → ℝ) := ({0, e₀} : Finset _) + {0, e₁} + {0, e₂}
  let Z : Finset (Fin 3 → ℝ) := ({0, g₀} : Finset _) + {0, g₁} + {0, g₂} + {0, g₃}
  have he0 : ({0, e₀} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have he1 : ({0, e₁} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have he2 : ({0, e₂} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have hg0 : ({0, g₀} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have hg1 : ({0, g₁} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have hg2 : ({0, g₂} : Finset (Fin 3 → ℝ)).Nonempty := ⟨0, by simp⟩
  have hnorm_eq : ∀ (v : Fin 3 → ℝ) (c : ℝ) (i₀ : Fin 3), 0 ≤ c →
      (∀ i, ‖v i‖ ≤ c) → c ≤ ‖v i₀‖ → ‖v‖ = c := fun v c i₀ hc hle hge =>
    le_antisymm ((pi_norm_le_iff_of_nonneg hc).2 hle) (hge.trans (norm_le_pi_norm v i₀))
  have hne0 : ‖e₀‖ = 2 := hnorm_eq e₀ 2 0 (by norm_num)
    (fun i => by fin_cases i <;> simp [e₀]) (by simp [e₀])
  have hne1 : ‖e₁‖ = 2 := hnorm_eq e₁ 2 1 (by norm_num)
    (fun i => by fin_cases i <;> simp [e₁]) (by simp [e₁])
  have hne2 : ‖e₂‖ = 2 := hnorm_eq e₂ 2 2 (by norm_num)
    (fun i => by fin_cases i <;> simp [e₂]) (by simp [e₂])
  have hng0 : ‖g₀‖ = 1 := hnorm_eq g₀ 1 0 (by norm_num)
    (fun i => by fin_cases i <;> simp [g₀]) (by simp [g₀])
  have hng1 : ‖g₁‖ = 1 := hnorm_eq g₁ 1 0 (by norm_num)
    (fun i => by fin_cases i <;> simp [g₁]) (by simp [g₁])
  have hng2 : ‖g₂‖ = 1 := hnorm_eq g₂ 1 0 (by norm_num)
    (fun i => by fin_cases i <;> simp [g₂]) (by simp [g₂])
  have hng3 : ‖g₃‖ = 1 := hnorm_eq g₃ 1 0 (by norm_num)
    (fun i => by fin_cases i <;> simp [g₃]) (by simp [g₃])
  have hmemZ : ∀ a ∈ ({0, g₀} : Finset (Fin 3 → ℝ)),
      ∀ b ∈ ({0, g₁} : Finset (Fin 3 → ℝ)),
      ∀ c ∈ ({0, g₂} : Finset (Fin 3 → ℝ)),
      ∀ d ∈ ({0, g₃} : Finset (Fin 3 → ℝ)), a + b + c + d ∈ Z := fun a ha b hb c hc d hd =>
    add_mem_add (add_mem_add (add_mem_add ha hb) hc) hd
  have hCZ : C ⊆ Z := by
    intro x hx
    simp only [C, mem_add, mem_insert, mem_singleton] at hx
    rcases hx with ⟨_, ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩, _, rfl | rfl, rfl⟩
    · exact (by ext i; fin_cases i <;> simp : (0 : Fin 3 → ℝ) + 0 + 0 = 0 + 0 + 0 + 0) ▸
        hmemZ 0 (by simp) 0 (by simp) 0 (by simp) 0 (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₂, g₂, g₃] :
        (0 : Fin 3 → ℝ) + 0 + e₂ = 0 + 0 + g₂ + g₃) ▸
        hmemZ 0 (by simp) 0 (by simp) g₂ (by simp) g₃ (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₁, g₁, g₃] :
        (0 : Fin 3 → ℝ) + e₁ + 0 = 0 + g₁ + 0 + g₃) ▸
        hmemZ 0 (by simp) g₁ (by simp) 0 (by simp) g₃ (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₁, e₂, g₀, g₃] :
        (0 : Fin 3 → ℝ) + e₁ + e₂ = g₀ + 0 + 0 + g₃) ▸
        hmemZ g₀ (by simp) 0 (by simp) 0 (by simp) g₃ (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₀, g₁, g₂] :
        e₀ + (0 : Fin 3 → ℝ) + 0 = 0 + g₁ + g₂ + 0) ▸
        hmemZ 0 (by simp) g₁ (by simp) g₂ (by simp) 0 (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₀, e₂, g₀, g₂] :
        e₀ + (0 : Fin 3 → ℝ) + e₂ = g₀ + 0 + g₂ + 0) ▸
        hmemZ g₀ (by simp) 0 (by simp) g₂ (by simp) 0 (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₀, e₁, g₀, g₁] :
        e₀ + e₁ + (0 : Fin 3 → ℝ) = g₀ + g₁ + 0 + 0) ▸
        hmemZ g₀ (by simp) g₁ (by simp) 0 (by simp) 0 (by simp)
    · exact (by ext i; fin_cases i <;> norm_num [e₀, e₁, e₂, g₀, g₁, g₂, g₃] :
        e₀ + e₁ + e₂ = g₀ + g₁ + g₂ + g₃) ▸
        hmemZ g₀ (by simp) g₁ (by simp) g₂ (by simp) g₃ (by simp)
  have hC_val : f C = 6 := by
    dsimp only [C]
    rw [hseg (he0.add he1), hseg he0, hpair, dist_zero_left, hne0, hne1, hne2]
    norm_num
  have hZ_val : f Z = 4 := by
    dsimp only [Z]
    rw [hseg ((hg0.add hg1).add hg2), hseg (hg0.add hg1), hseg hg0, hpair, dist_zero_left,
      hng0, hng1, hng2, hng3]
    norm_num
  have hle : f C ≤ f Z := hmono ((he0.add he1).add he2) hCZ
  linarith

/-- `SymmetricSubmodularWidth` is uninhabited on `(Fin 3 → ℝ)` equipped with the sup norm. -/
theorem isEmpty_symmetricSubmodularWidth_fin3_sup [DecidableEq (Fin 3 → ℝ)] :
    IsEmpty (SymmetricSubmodularWidth (Fin 3 → ℝ)) :=
  ⟨fun δ => not_segmentAdditive_fin3_sup δ δ.mono_subset δ.map_pair
    (fun _ hS v => δ.add_segment hS v)⟩

end GeneralNormedSpace

/-! ### Planar Odd-Harmonic Sharpness Witness and 2D Mean Width -/

section PlanarSharpness

open MeasureTheory intervalIntegral

/-- Unit circle vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ, Real.sin θ]

private theorem inner_unitCircleVec (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (unitCircleVec θ) x = Real.cos θ * x 0 + Real.sin θ * x 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [unitCircleVec, mul_comm]

private theorem unitCircleVec_add_pi (θ : ℝ) :
    unitCircleVec (θ + Real.pi) = -unitCircleVec θ := by
  ext i
  fin_cases i <;> simp [unitCircleVec, Real.cos_add_pi, Real.sin_add_pi]

private theorem unitCircleVec_add_two_pi (θ : ℝ) :
    unitCircleVec (θ + 2 * Real.pi) = unitCircleVec θ := by
  ext i
  fin_cases i <;> simp [unitCircleVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem continuous_unitCircleVec : Continuous unitCircleVec := by
  change Continuous fun θ : ℝ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Planar support-function functional weighted by `(1 + ε cos(3θ)) / 2` over `[0, 2π]`.
For `ε = 0` this is the Euclidean planar mean width; for `0 < |ε| ≤ 1` it satisfies every axiom of
`SymmetricSubmodularWidth` except central-inversion symmetry. -/
noncomputable def planarOddHarmonicWidth (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  if h : S.Nonempty then
    (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + ε * Real.cos (3 * θ)) * S.sup' h (fun x => inner ℝ (unitCircleVec θ) x)
  else 0

private theorem continuous_sup_inner {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    Continuous (fun θ : ℝ => S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact (not_nonempty_empty hS).elim
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [cons_empty, sup'_singleton]
      exact Continuous.inner continuous_unitCircleVec continuous_const
    · have hcne : (cons a s ha).Nonempty := ⟨a, mem_cons_self a s⟩
      have heq : ∀ θ : ℝ, (cons a s ha).sup' hcne
          (fun x => inner ℝ (unitCircleVec θ) x) =
          max (inner ℝ (unitCircleVec θ) a) (s.sup' hs (fun x => inner ℝ (unitCircleVec θ) x)) :=
        fun θ => sup'_cons hs _
      simp_rw [heq]
      exact (Continuous.inner continuous_unitCircleVec continuous_const).max (ih hs)

private theorem intervalIntegrable_oddHarmonic_sup (ε : ℝ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty) :
    IntervalIntegrable
      (fun θ => (1 + ε * Real.cos (3 * θ)) * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x))
      volume 0 (2 * Real.pi) :=
  ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
    (continuous_sup_inner hS)).intervalIntegrable _ _

private theorem oddHarmonicWeight_nonneg {ε : ℝ} (hε : ε ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ) :
    0 ≤ 1 + ε * Real.cos (3 * θ) := by
  rcases hε with ⟨h1, h2⟩
  nlinarith [Real.neg_one_le_cos (3 * θ), Real.cos_le_one (3 * θ)]

private theorem integral_cos_nat_mul {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (Nat.cast_ne_zero.mpr hn),
    integral_cos, mul_zero, Real.sin_zero, sub_zero,
    show (n : ℝ) * (2 * Real.pi) = 0 + n * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_zero, smul_zero]

private theorem integral_sin_nat_mul {n : ℕ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) (Nat.cast_ne_zero.mpr hn),
    integral_sin, mul_zero, Real.cos_zero,
    Real.cos_nat_mul_two_pi, sub_self, smul_zero]

private theorem integral_trig_lincomb_zero {f g h : ℝ → ℝ} (c : ℝ)
    (hg : Continuous g) (hh : Continuous h) (heq : ∀ θ, f θ = (g θ + c * h θ) / 2)
    (hIg : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0)
    (hIh : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  rw [show f = fun θ => (g θ + c * h θ) / 2 from funext heq, intervalIntegral.integral_div,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      ((hh.const_mul c).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hIg, hIh]
  ring

private theorem integral_cos_three_mul_cos :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * θ) * Real.cos θ = 0 :=
  integral_trig_lincomb_zero (g := fun θ => Real.cos ((4 : ℕ) * θ))
    (h := fun θ => Real.cos ((2 : ℕ) * θ)) 1 (by fun_prop) (by fun_prop) (fun θ => by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) * θ = 3 * θ + θ by ring,
        show (2 : ℝ) * θ = 3 * θ - θ by ring, Real.cos_add, Real.cos_sub]
      ring)
    (integral_cos_nat_mul (by decide)) (integral_cos_nat_mul (by decide))

private theorem integral_cos_three_mul_sin :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (3 * θ) * Real.sin θ = 0 :=
  integral_trig_lincomb_zero (g := fun θ => Real.sin ((4 : ℕ) * θ))
    (h := fun θ => Real.sin ((2 : ℕ) * θ)) (-1) (by fun_prop) (by fun_prop) (fun θ => by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, show (4 : ℝ) * θ = 3 * θ + θ by ring,
        show (2 : ℝ) * θ = 3 * θ - θ by ring, Real.sin_add, Real.sin_sub]
      ring)
    (integral_sin_nat_mul (by decide)) (integral_sin_nat_mul (by decide))

private theorem integral_weight_mul_inner (ε : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v = 0 := by
  have heq : (fun θ : ℝ => (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v) =
      fun θ => v 0 * Real.cos θ + v 1 * Real.sin θ +
        (ε * v 0) * (Real.cos (3 * θ) * Real.cos θ) +
        (ε * v 1) * (Real.cos (3 * θ) * Real.sin θ) := by
    ext θ
    rw [inner_unitCircleVec]
    ring
  rw [heq]
  have hi1 : IntervalIntegrable (fun θ => v 0 * Real.cos θ) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => v 0 * Real.cos θ).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => v 1 * Real.sin θ) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => v 1 * Real.sin θ).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => (ε * v 0) * (Real.cos (3 * θ) * Real.cos θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun θ => (ε * v 0) * (Real.cos (3 * θ) * Real.cos θ)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ => (ε * v 1) * (Real.cos (3 * θ) * Real.sin θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun θ => (ε * v 1) * (Real.cos (3 * θ) * Real.sin θ)).intervalIntegrable _ _
  rw [integral_add (hi1.add hi2 |>.add hi3) hi4, integral_add (hi1.add hi2) hi3,
    integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin, integral_cos_three_mul_cos, integral_cos_three_mul_sin]
  simp

private theorem integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hc : Continuous fun θ : ℝ => |Real.cos θ| := by fun_prop
  have h1 : IntervalIntegrable (fun θ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
    hc.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (Real.pi / 2)
      (3 * Real.pi / 2) := hc.intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (3 * Real.pi / 2)
      (2 * Real.pi) := hc.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (h1.trans h2) h3,
    ← integral_add_adjacent_intervals h1 h2]
  have e1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have e2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))
  have e3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
      ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
      simpa [sub_eq_add_neg] using (Real.cos_sub_two_pi θ).symm
    rw [abs_of_nonneg]
    rw [hcos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
      by linarith [hθ.2, Real.pi_pos]⟩
  rw [e1, e2, e3, intervalIntegral.integral_neg, integral_cos, integral_cos, integral_cos]
  have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [Real.sin_pi_div_two, Real.sin_zero, hs3, Real.sin_two_pi]
  ring

private theorem integral_abs_inner_unitCircleVec (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |inner ℝ (unitCircleVec θ) v| = 4 * ‖v‖ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_norm : ‖z‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  have hv0 : v 0 = ‖v‖ * Real.cos z.arg := by
    rw [← hz_norm]
    exact (Complex.norm_mul_cos_arg z).symm
  have hv1 : v 1 = ‖v‖ * Real.sin z.arg := by
    rw [← hz_norm]
    exact (Complex.norm_mul_sin_arg z).symm
  have dinner : ∀ θ : ℝ, |inner ℝ (unitCircleVec θ) v| = ‖v‖ * |Real.cos (θ - z.arg)| := by
    intro θ
    rw [inner_unitCircleVec, hv0, hv1,
      show Real.cos θ * (‖v‖ * Real.cos z.arg) + Real.sin θ * (‖v‖ * Real.sin z.arg) =
        ‖v‖ * (Real.cos θ * Real.cos z.arg + Real.sin θ * Real.sin z.arg) by ring,
      ← Real.cos_sub, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [dinner]
  rw [intervalIntegral.integral_const_mul, integral_comp_sub_right (fun x => |Real.cos x|) z.arg]
  have hper : Function.Periodic (fun x : ℝ => |Real.cos x|) (2 * Real.pi) := fun x => by
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-z.arg) 0
  simp only [zero_add] at hshift
  rw [zero_sub, show 2 * Real.pi - z.arg = -z.arg + 2 * Real.pi by ring,
    hshift, integral_abs_cos_two_pi]
  ring

private theorem integral_cos_three_mul_abs_inner (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) v| = 0 := by
  let f : ℝ → ℝ := fun θ => Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) v|
  have hf_cont : Continuous f :=
    (Real.continuous_cos.comp (by fun_prop)).mul
      (continuous_abs.comp (Continuous.inner continuous_unitCircleVec continuous_const))
  have h1 : IntervalIntegrable f volume 0 Real.pi := hf_cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable f volume Real.pi (2 * Real.pi) := hf_cont.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals h1 h2]
  have hshift : ∫ θ in Real.pi..(2 * Real.pi), f θ = -∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hcomp := (integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)).symm
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
    rw [hcomp]
    have hneg : ∀ θ : ℝ, f (θ + Real.pi) = -f θ := by
      intro θ
      dsimp [f]
      have hc : Real.cos (3 * (θ + Real.pi)) = -Real.cos (3 * θ) := by
        rw [show 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_pi]
      rw [hc, unitCircleVec_add_pi, inner_neg_left, abs_neg]
      ring
    simp_rw [hneg]
    exact intervalIntegral.integral_neg
  rw [hshift, add_neg_cancel]

/-- Translation invariance of `planarOddHarmonicWidth ε`. -/
theorem planarOddHarmonicWidth_translate [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    planarOddHarmonicWidth ε (S.image (· + v)) = planarOddHarmonicWidth ε S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSv : (S.image (· + v)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSv, ↓reduceDIte]
    have hsup : ∀ θ : ℝ,
        (S.image (· + v)).sup' hSv (fun x => inner ℝ (unitCircleVec θ) x) =
          S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x) + inner ℝ (unitCircleVec θ) v := by
      intro θ
      rw [Finset.sup'_image]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun x hx => ?_
        rw [Function.comp_apply, inner_add_right]
        linarith [Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) hx]
      · obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup' hS (fun y => inner ℝ (unitCircleVec θ) y)
        rw [hmax, ← inner_add_right]
        exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) (y + v)) hx
    simp_rw [hsup, mul_add]
    have hi1 := intervalIntegrable_oddHarmonic_sup ε hS
    have hi2 : IntervalIntegrable
        (fun θ => (1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) v)
        volume 0 (2 * Real.pi) :=
      ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
        (Continuous.inner continuous_unitCircleVec continuous_const)).intervalIntegrable _ _
    rw [integral_add hi1 hi2, integral_weight_mul_inner, add_zero]

/-- Central inversion flips the sign of the odd-harmonic parameter `ε`. -/
theorem planarOddHarmonicWidth_neg [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    planarOddHarmonicWidth ε (S.image (- ·)) = planarOddHarmonicWidth (-ε) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSn : (S.image (- ·)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSn, ↓reduceDIte]
    congr 1
    let g : ℝ → ℝ := fun θ =>
      (1 - ε * Real.cos (3 * θ)) * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ
      dsimp [g]
      have hc : Real.cos (3 * (θ + 2 * Real.pi)) = Real.cos (3 * θ) := by
        simpa [show 3 * (θ + 2 * Real.pi) = 3 * θ + 3 * (2 * Real.pi) by ring] using
          Real.cos_add_nat_mul_two_pi (3 * θ) 3
      simp_rw [hc, unitCircleVec_add_two_pi]
    have heq : ∀ θ : ℝ,
        (1 + ε * Real.cos (3 * θ)) *
            (S.image (- ·)).sup' hSn (fun x => inner ℝ (unitCircleVec θ) x) =
          g (θ + Real.pi) := by
      intro θ
      dsimp [g]
      have hc : Real.cos (3 * (θ + Real.pi)) = -Real.cos (3 * θ) := by
        rw [show 3 * (θ + Real.pi) = (3 * θ + Real.pi) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_add_pi]
      have hsup : (S.image (- ·)).sup' hSn (fun x => inner ℝ (unitCircleVec θ) x) =
          S.sup' hS (fun x => inner ℝ (unitCircleVec (θ + Real.pi)) x) := by
        rw [Finset.sup'_image]
        congr 1; ext x
        simp [unitCircleVec_add_pi]
      rw [hc, hsup]
      ring
    simp_rw [heq]
    rw [integral_comp_add_right g Real.pi, zero_add,
      show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    simp only [zero_add] at hshift
    rw [hshift]
    refine integral_congr fun θ _ => ?_
    dsimp [g]
    ring

/-- Positive `1`-homogeneity of `planarOddHarmonicWidth ε`. -/
theorem planarOddHarmonicWidth_smul_pos [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : 0 < c) :
    planarOddHarmonicWidth ε (S.image (c • ·)) = c * planarOddHarmonicWidth ε S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [planarOddHarmonicWidth]
  · have hSc : (S.image (c • ·)).Nonempty := hS.image _
    simp only [planarOddHarmonicWidth, hS, hSc, ↓reduceDIte]
    have hsup : ∀ θ : ℝ,
        (S.image (c • ·)).sup' hSc (fun x => inner ℝ (unitCircleVec θ) x) =
          c * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x) := by
      intro θ
      rw [Finset.sup'_image]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun x hx => ?_
        rw [Function.comp_apply, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) hx) hc.le
      · obtain ⟨x, hx, hmax⟩ := S.exists_mem_eq_sup' hS (fun y => inner ℝ (unitCircleVec θ) y)
        rw [hmax, ← real_inner_smul_right]
        exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) (c • y)) hx
    simp_rw [hsup, show ∀ θ : ℝ, (1 + ε * Real.cos (3 * θ)) *
        (c * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)) =
        c * ((1 + ε * Real.cos (3 * θ)) * S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x))
      from fun _ => by ring]
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Convex-hull monotonicity of `planarOddHarmonicWidth ε` for `ε ∈ [-1, 1]`. -/
theorem planarOddHarmonicWidth_mono_convexHull {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {T S : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.Nonempty)
    (hsub : (↑T : Set (EuclideanSpace ℝ (Fin 2))) ⊆ convexHull ℝ (↑S : Set _)) :
    planarOddHarmonicWidth ε T ≤ planarOddHarmonicWidth ε S := by
  have hS : S.Nonempty := by
    by_contra hSno
    rw [Finset.not_nonempty_iff_eq_empty] at hSno
    subst hSno
    obtain ⟨x, hx⟩ := hT
    have := hsub hx
    simp at this
  simp only [planarOddHarmonicWidth, hT, hS, ↓reduceDIte]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_on (by positivity) (intervalIntegrable_oddHarmonic_sup ε hT)
    (intervalIntegrable_oddHarmonic_sup ε hS) fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (oddHarmonicWeight_nonneg hε θ)
  refine Finset.sup'_le _ _ fun y hy => ?_
  let M := S.sup' hS (fun x => inner ℝ (unitCircleVec θ) x)
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | inner ℝ (unitCircleVec θ) z ≤ M} :=
    (convex_Iic M).linear_preimage (innerSL ℝ (unitCircleVec θ)).toLinearMap
  have hS_le : (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {z | inner ℝ (unitCircleVec θ) z ≤ M} := fun x hx =>
    Finset.le_sup' (fun z => inner ℝ (unitCircleVec θ) z) (Finset.mem_coe.mp hx)
  exact convexHull_min hS_le hconv (hsub hy)

/-- Exact Minkowski additivity of `planarOddHarmonicWidth ε` on nonempty finite sets. -/
theorem planarOddHarmonicWidth_add [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (hA : A.Nonempty) (hB : B.Nonempty) :
    planarOddHarmonicWidth ε (A + B) =
      planarOddHarmonicWidth ε A + planarOddHarmonicWidth ε B := by
  have hAB : (A + B).Nonempty := hA.add hB
  simp only [planarOddHarmonicWidth, hA, hB, hAB, ↓reduceDIte]
  have hsup : ∀ θ : ℝ,
      (A + B).sup' hAB (fun x => inner ℝ (unitCircleVec θ) x) =
        A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x) +
          B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x) := by
    intro θ
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun z hz => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [inner_add_right]
      exact add_le_add (Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) ha)
        (Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) hb)
    · obtain ⟨a, ha, ha_eq⟩ := A.exists_mem_eq_sup' hA (fun x => inner ℝ (unitCircleVec θ) x)
      obtain ⟨b, hb, hb_eq⟩ := B.exists_mem_eq_sup' hB (fun x => inner ℝ (unitCircleVec θ) x)
      rw [ha_eq, hb_eq, ← inner_add_right]
      exact Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) (add_mem_add ha hb)
  simp_rw [hsup, mul_add]
  rw [integral_add (intervalIntegrable_oddHarmonic_sup ε hA)
    (intervalIntegrable_oddHarmonic_sup ε hB), mul_add]

/-- Euclidean wire normalization: for every `ε : ℝ` and all `u, v`, `planarOddHarmonicWidth ε`
agrees identically with Euclidean distance `dist u v` on two-point sets. -/
theorem planarOddHarmonicWidth_pair [DecidableEq (EuclideanSpace ℝ (Fin 2))] (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planarOddHarmonicWidth ε {u, v} = dist u v := by
  set w := v - u with hw_def
  have himg : ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).image (· + u) = {u, v} := by
    ext x
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl (zero_add u)
      · exact Or.inr (by rw [hw_def]; exact sub_add_cancel v u)
    · intro hx
      rcases hx with hx | hx <;> rw [hx]
      · exact ⟨0, Or.inl rfl, zero_add u⟩
      · exact ⟨w, Or.inr rfl, by rw [hw_def]; exact sub_add_cancel v u⟩
  rw [← himg, planarOddHarmonicWidth_translate]
  have hne : ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨0, by simp⟩
  simp only [planarOddHarmonicWidth, hne, ↓reduceDIte]
  have hsup : ∀ θ : ℝ,
      ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).sup' hne
          (fun x => inner ℝ (unitCircleVec θ) x) =
        (1 / 2 : ℝ) * inner ℝ (unitCircleVec θ) w +
          (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w| := by
    intro θ
    have h0w : ({0, w} : Finset (EuclideanSpace ℝ (Fin 2))).sup' hne
        (fun x => inner ℝ (unitCircleVec θ) x) = max 0 (inner ℝ (unitCircleVec θ) w) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun x hx => ?_
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · rw [mem_singleton.mp hx]; exact le_max_right _ _
      · refine max_le ?_ ?_
        · have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({0, w} : Finset _) := by simp
          have := Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) hmem0
          simp only [inner_zero_right] at this
          exact this
        · exact Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) (by simp)
    rw [h0w]
    rcases le_total 0 (inner ℝ (unitCircleVec θ) w) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]; ring
    · rw [max_eq_left h, abs_of_nonpos h]; ring
  simp_rw [hsup]
  have hdecomp : ∀ θ : ℝ,
      (1 + ε * Real.cos (3 * θ)) *
          ((1 / 2 : ℝ) * inner ℝ (unitCircleVec θ) w +
            (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w|) =
        (1 / 2 : ℝ) * ((1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) w) +
          (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w| +
          (ε / 2) * (Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) w|) := fun θ => by ring
  simp_rw [hdecomp]
  have hi1 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * ((1 + ε * Real.cos (3 * θ)) * inner ℝ (unitCircleVec θ) w))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (by fun_prop)))).mul
      (Continuous.inner continuous_unitCircleVec continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * |inner ℝ (unitCircleVec θ) w|)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_abs.comp
      (Continuous.inner continuous_unitCircleVec continuous_const))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ => (ε / 2) * (Real.cos (3 * θ) * |inner ℝ (unitCircleVec θ) w|))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((Real.continuous_cos.comp (by fun_prop)).mul (continuous_abs.comp
      (Continuous.inner continuous_unitCircleVec continuous_const)))).intervalIntegrable _ _
  rw [integral_add (hi1.add hi2) hi3, integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_weight_mul_inner, integral_abs_inner_unitCircleVec,
    integral_cos_three_mul_abs_inner]
  rw [hw_def, dist_eq_norm u v, norm_sub_rev u v]
  ring

/-- Intersecting submodularity of `planarOddHarmonicWidth ε` for `ε ∈ [-1, 1]`. -/
theorem planarOddHarmonicWidth_submodular_inter [DecidableEq (EuclideanSpace ℝ (Fin 2))] {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) {A B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAB : (A ∩ B).Nonempty) :
    planarOddHarmonicWidth ε (A ∪ B) + planarOddHarmonicWidth ε (A ∩ B) ≤
      planarOddHarmonicWidth ε A + planarOddHarmonicWidth ε B := by
  have hA : A.Nonempty := hAB.mono inter_subset_left
  have hB : B.Nonempty := hAB.mono inter_subset_right
  have hU : (A ∪ B).Nonempty := hA.mono subset_union_left
  simp only [planarOddHarmonicWidth, hA, hB, hAB, hU, ↓reduceDIte]
  have hiU := intervalIntegrable_oddHarmonic_sup ε hU
  have hiI := intervalIntegrable_oddHarmonic_sup ε hAB
  have hiA := intervalIntegrable_oddHarmonic_sup ε hA
  have hiB := intervalIntegrable_oddHarmonic_sup ε hB
  rw [← mul_add, ← mul_add, ← integral_add hiU hiI, ← integral_add hiA hiB]
  refine mul_le_mul_of_nonneg_left (integral_mono_on (by positivity) (hiU.add hiI) (hiA.add hiB)
    fun θ _ => ?_) (by positivity)
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (oddHarmonicWeight_nonneg hε θ)
  have hmax : (A ∪ B).sup' hU (fun x => inner ℝ (unitCircleVec θ) x) =
      max (A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x))
        (B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x)) :=
    Finset.sup'_union hA hB _
  have hmin : (A ∩ B).sup' hAB (fun x => inner ℝ (unitCircleVec θ) x) ≤
      min (A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x))
        (B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x)) :=
    le_min (Finset.sup'_le _ _ fun x hx =>
        Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) (mem_inter.mp hx).1)
      (Finset.sup'_le _ _ fun x hx =>
        Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y) (mem_inter.mp hx).2)
  rw [hmax]
  linarith [max_add_min (A.sup' hA (fun x => inner ℝ (unitCircleVec θ) x))
    (B.sup' hB (fun x => inner ℝ (unitCircleVec θ) x))]

/-- Concrete 2D `SymmetricSubmodularWidth` instance given by the planar mean width (`ε = 0`),
witnessing non-vacuity of `SymmetricSubmodularWidth` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarMeanWidth [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    SymmetricSubmodularWidth (EuclideanSpace ℝ (Fin 2)) where
  toFun := planarOddHarmonicWidth 0
  map_translate := planarOddHarmonicWidth_translate 0
  map_neg S := by simpa using planarOddHarmonicWidth_neg 0 S
  map_smul_pos := planarOddHarmonicWidth_smul_pos 0
  mono_convexHull _ _ hT hsub :=
    planarOddHarmonicWidth_mono_convexHull ⟨by norm_num, by norm_num⟩ hT hsub
  add_le _ _ hA hB := (planarOddHarmonicWidth_add 0 hA hB).le
  map_pair := planarOddHarmonicWidth_pair 0
  submodular_inter _ _ hAB :=
    planarOddHarmonicWidth_submodular_inter ⟨by norm_num, by norm_num⟩ hAB

/-- Vertices of the standard equilateral triangle inscribed in the unit circle of `ℝ²`. -/
noncomputable def equilateralVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  | 2 => !₂[-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]

/-- The standard equilateral triangle `{w₀, w₁, w₂}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralTriangle [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  {equilateralVertex 0, equilateralVertex 1, equilateralVertex 2}

/-- Half-perimeter of `equilateralTriangle` is `3 √3 / 2`. -/
theorem equilateralTriangle_halfPerimeter :
    (dist (equilateralVertex 0) (equilateralVertex 1) +
      dist (equilateralVertex 1) (equilateralVertex 2) +
      dist (equilateralVertex 2) (equilateralVertex 0)) / 2 = 3 * Real.sqrt 3 / 2 := by
  have hd01 : dist (equilateralVertex 0) (equilateralVertex 1) = Real.sqrt 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    have h : (1 - -(1 / 2 : ℝ)) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h]
  have hd12 : dist (equilateralVertex 1) (equilateralVertex 2) = Real.sqrt 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    have h : (-(1 / 2 : ℝ) - -(1 / 2 : ℝ)) ^ 2 +
        (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 = 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h]
  have hd20 : dist (equilateralVertex 2) (equilateralVertex 0) = Real.sqrt 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    have h : (-(1 / 2 : ℝ) - 1) ^ 2 + (-(Real.sqrt 3 / 2) - 0) ^ 2 = 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h]
  rw [hd01, hd12, hd20]
  ring

private theorem sup_equilateral_sector0 {θ : ℝ} (hθ : θ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3))
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec θ) x) = Real.cos θ := by
  have hc : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    rcases le_total 0 θ with h0 | h0
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hθ.2
    · rw [← Real.cos_neg θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith [hθ.1])
  have hs_sq : Real.sin θ ^ 2 ≤ 3 / 4 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, hc]
  have hs_abs : |Real.sin θ| ≤ Real.sqrt 3 / 2 := by
    have h1 : |Real.sin θ| * |Real.sin θ| ≤ Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) := by
      have hsq : |Real.sin θ| * |Real.sin θ| = Real.sin θ ^ 2 := by
        rw [← sq, sq_abs]
      rw [hsq]
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), hs_sq]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) h1
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs_abs
  have hv0 : inner ℝ (unitCircleVec θ) (equilateralVertex 0) = Real.cos θ := by
    simp [inner_unitCircleVec, equilateralVertex]
  have hv1 : inner ℝ (unitCircleVec θ) (equilateralVertex 1) ≤ Real.cos θ := by
    rw [inner_unitCircleVec]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3, hc, hs2]
  have hv2 : inner ℝ (unitCircleVec θ) (equilateralVertex 2) ≤ Real.cos θ := by
    rw [inner_unitCircleVec]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3, hc, hs1]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x hx => ?_
    simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv0.le
    · exact hv1
    · exact hv2
  · rw [← hv0]
    exact Finset.le_sup' (fun x => inner ℝ (unitCircleVec θ) x) (by simp [equilateralTriangle])

private theorem sup_equilateral_rotate (θ : ℝ) [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) x) =
      equilateralTriangle.sup' ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
        (fun x => inner ℝ (unitCircleVec θ) x) := by
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) (equilateralVertex 0) =
      inner ℝ (unitCircleVec θ) (equilateralVertex 2) := by
    rw [inner_unitCircleVec, inner_unitCircleVec, Real.cos_add, Real.sin_add, hc23, hs23]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 : inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) (equilateralVertex 1) =
      inner ℝ (unitCircleVec θ) (equilateralVertex 0) := by
    rw [inner_unitCircleVec, inner_unitCircleVec, Real.cos_add, Real.sin_add, hc23, hs23]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) * -(1 / 2) +
          (Real.sin θ * -(1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) * (Real.sqrt 3 / 2)
        = (1 / 4 : ℝ) * Real.cos θ * (1 + Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = Real.cos θ * 1 + Real.sin θ * 0 := by rw [hsq3]; ring
  have h2 : inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) (equilateralVertex 2) =
      inner ℝ (unitCircleVec θ) (equilateralVertex 1) := by
    rw [inner_unitCircleVec, inner_unitCircleVec, Real.cos_add, Real.sin_add, hc23, hs23]
    simp only [equilateralVertex, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) * -(1 / 2) +
          (Real.sin θ * -(1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) * -(Real.sqrt 3 / 2)
        = (1 / 4 : ℝ) * Real.cos θ * (1 - Real.sqrt 3 * Real.sqrt 3) +
            Real.sin θ * (Real.sqrt 3 / 2) := by ring
      _ = Real.cos θ * -(1 / 2) + Real.sin θ * (Real.sqrt 3 / 2) := by rw [hsq3]; ring
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x hx => ?_
    simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [h0]; exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y)
        (by simp [equilateralTriangle])
    · rw [h1]; exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y)
        (by simp [equilateralTriangle])
    · rw [h2]; exact Finset.le_sup' (fun y => inner ℝ (unitCircleVec θ) y)
        (by simp [equilateralTriangle])
  · refine Finset.sup'_le _ _ fun x hx => ?_
    simp only [equilateralTriangle, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [← h1]; exact Finset.le_sup'
        (fun y => inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) y) (by simp [equilateralTriangle])
    · rw [← h2]; exact Finset.le_sup'
        (fun y => inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) y) (by simp [equilateralTriangle])
    · rw [← h0]; exact Finset.le_sup'
        (fun y => inner ℝ (unitCircleVec (θ + 2 * Real.pi / 3)) y) (by simp [equilateralTriangle])

private theorem integral_sector_oddHarmonic (ε : ℝ) :
    ∫ θ in -(Real.pi / 3)..(Real.pi / 3), (1 + ε * Real.cos (3 * θ)) * Real.cos θ =
      Real.sqrt 3 + (Real.sqrt 3 / 8) * ε := by
  let F : ℝ → ℝ := fun θ =>
    Real.sin θ + ε * ((1 / 8 : ℝ) * Real.sin (4 * θ) + (1 / 4 : ℝ) * Real.sin (2 * θ))
  have hderiv : ∀ θ ∈ Set.uIcc (-(Real.pi / 3)) (Real.pi / 3),
      HasDerivAt F ((1 + ε * Real.cos (3 * θ)) * Real.cos θ) θ := by
    intro θ _
    have h4 : HasDerivAt (fun t : ℝ => (4 : ℝ) * t) 4 θ := by
      simpa using (hasDerivAt_id θ).const_mul 4
    have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hd := (Real.hasDerivAt_sin θ).add
      ((((Real.hasDerivAt_sin (4 * θ)).comp θ h4).const_mul (1 / 8 : ℝ) |>.add
        (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (1 / 4 : ℝ))).const_mul ε)
    refine hd.congr_deriv ?_
    have hc4 : Real.cos (4 * θ) = Real.cos (3 * θ + θ) := by ring_nf
    have hc2 : Real.cos (2 * θ) = Real.cos (3 * θ - θ) := by ring_nf
    rw [hc4, hc2, Real.cos_add, Real.cos_sub]
    ring
  have hint : IntervalIntegrable (fun x => (1 + ε * Real.cos (3 * x)) * Real.cos x) volume
      (-(Real.pi / 3)) (Real.pi / 3) :=
    (by fun_prop :
      Continuous fun x => (1 + ε * Real.cos (3 * x)) * Real.cos x).intervalIntegrable _ _
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, hs1]
  have hs4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, hs1]
  dsimp [F]
  rw [show (4 : ℝ) * -(Real.pi / 3) = -(4 * (Real.pi / 3)) by ring,
    show (2 : ℝ) * -(Real.pi / 3) = -(2 * (Real.pi / 3)) by ring,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, hs1, hs2, hs4]
  ring

/-- Exact evaluation of `planarOddHarmonicWidth ε` on `equilateralTriangle`:
`3 √3 / 2 + (3 √3 / 16) ε`. -/
theorem planarOddHarmonicWidth_equilateralTriangle [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (ε : ℝ) :
    planarOddHarmonicWidth ε equilateralTriangle =
      3 * Real.sqrt 3 / 2 + (3 * Real.sqrt 3 / 16) * ε := by
  have hne : equilateralTriangle.Nonempty := ⟨equilateralVertex 0, by simp [equilateralTriangle]⟩
  simp only [planarOddHarmonicWidth, hne, ↓reduceDIte]
  let g : ℝ → ℝ := fun θ =>
    (1 + ε * Real.cos (3 * θ)) * equilateralTriangle.sup' hne (fun x => inner ℝ (unitCircleVec θ) x)
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (by fun_prop)))).mul
      (continuous_sup_inner hne)
  have hg_per3 : Function.Periodic g (2 * Real.pi / 3) := by
    intro θ
    dsimp [g]
    have hc : Real.cos (3 * (θ + 2 * Real.pi / 3)) = Real.cos (3 * θ) := by
      rw [show 3 * (θ + 2 * Real.pi / 3) = 3 * θ + 2 * Real.pi by ring, Real.cos_add_two_pi]
    rw [hc, sup_equilateral_rotate]
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    have h1 := hg_per3 (θ + 2 * Real.pi / 3 + 2 * Real.pi / 3)
    have h2 := hg_per3 (θ + 2 * Real.pi / 3)
    have h3 := hg_per3 θ
    rw [show θ + 2 * Real.pi / 3 + 2 * Real.pi / 3 + 2 * Real.pi / 3 = θ + 2 * Real.pi by ring]
      at h1
    exact h1.trans (h2.trans h3)
  have hshift := hg_per.intervalIntegral_add_eq (-(Real.pi / 3)) 0
  simp only [zero_add] at hshift
  rw [show -(Real.pi / 3) + 2 * Real.pi = 5 * Real.pi / 3 by ring] at hshift
  change (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = _
  rw [← hshift]
  have hi1 : IntervalIntegrable g volume (-(Real.pi / 3)) (Real.pi / 3) :=
    hg_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume (Real.pi / 3) Real.pi :=
    hg_cont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable g volume Real.pi (5 * Real.pi / 3) :=
    hg_cont.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← integral_add_adjacent_intervals hi1 hi2]
  have hsec2 : ∫ θ in (Real.pi / 3)..Real.pi, g θ =
      ∫ θ in -(Real.pi / 3)..(Real.pi / 3), g θ := by
    have := integral_comp_add_right g (2 * Real.pi / 3) (a := -(Real.pi / 3)) (b := Real.pi / 3)
    rw [show -(Real.pi / 3) + 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring] at this
    rw [← this]
    exact integral_congr fun θ _ => hg_per3 θ
  have hsec3 : ∫ θ in Real.pi..(5 * Real.pi / 3), g θ =
      ∫ θ in (Real.pi / 3)..Real.pi, g θ := by
    have := integral_comp_add_right g (2 * Real.pi / 3) (a := Real.pi / 3) (b := Real.pi)
    rw [show Real.pi / 3 + 2 * Real.pi / 3 = Real.pi by ring,
      show Real.pi + 2 * Real.pi / 3 = 5 * Real.pi / 3 by ring] at this
    rw [← this]
    exact integral_congr fun θ _ => hg_per3 θ
  have hsec1 : ∫ θ in -(Real.pi / 3)..(Real.pi / 3), g θ =
      Real.sqrt 3 + (Real.sqrt 3 / 8) * ε := by
    rw [← integral_sector_oddHarmonic ε]
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    dsimp [g]
    rw [sup_equilateral_sector0 hθ]
  rw [hsec3, hsec2, hsec1]
  ring

/-- **Odd-Harmonic Sharpness:** For any `ε ≠ 0`, `planarOddHarmonicWidth ε` violates both
central-inversion symmetry and the triangle half-perimeter law on `equilateralTriangle` (while for
`ε ∈ [-1, 1]` satisfying every other axiom of `SymmetricSubmodularWidth`). -/
theorem planarOddHarmonicWidth_ne_halfPerimeter [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {ε : ℝ} (hε0 : ε ≠ 0) :
    planarOddHarmonicWidth ε (equilateralTriangle.image (- ·)) ≠
        planarOddHarmonicWidth ε equilateralTriangle ∧
      planarOddHarmonicWidth ε equilateralTriangle ≠
        (dist (equilateralVertex 0) (equilateralVertex 1) +
          dist (equilateralVertex 1) (equilateralVertex 2) +
          dist (equilateralVertex 2) (equilateralVertex 0)) / 2 := by
  rw [planarOddHarmonicWidth_neg, planarOddHarmonicWidth_equilateralTriangle,
    planarOddHarmonicWidth_equilateralTriangle, equilateralTriangle_halfPerimeter]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor <;> intro h <;> exact hε0 (by nlinarith)

end PlanarSharpness

end Cslib.Geometry

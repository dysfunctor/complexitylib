/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SegmentWidth
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Minkowski addition of spectral diagonals on a homogeneous flat

Joint convexity at the midpoint and homogeneity under doubling bound the price of a Minkowski
sum by the sum of the prices. Translation therefore preserves the price. When one summand is a
segment, the reverse bound follows by chaining translates and applying submodularity
[OpenAI2026EuclideanSpectrum, Mean width on Euclidean flats].
The finite sets in the formulas list vertices; adding points of their convex hull preserves
the price by `delta_insert_eq_of_mem_convexHull`.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset SubspaceExpr
open scoped Pointwise

variable {K E Y : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y) (e : E → Y)

/-- Homogeneous and jointly convex prices give Minkowski subadditivity on a flat respecting
midpoints and doubling. The diagonal for the product index set simultaneously prices both
lists of summands. -/
theorem delta_image_add_le (C : SiteCone Y) (hhom : S.HasHomogeneousPrice C)
    (hconv : S.HasConvexPrice C) (hdouble : ∀ x, C.dil 2 (e x) = e ((2 : ℝ) • x))
    (hmid : ∀ x y, C.geo (e x) (e y) (1 / 2) = e ((1 / 2 : ℝ) • (x + y)))
    {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty) :
    S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e) := by
  classical
  let J := A × B
  have : Nonempty A := hA.to_subtype
  have : Nonempty B := hB.to_subtype
  let x (p : J) : E := p.1
  let y (p : J) : E := p.2
  let m (p : J) := e ((1 / 2 : ℝ) • (x p + y p))
  let T := unit K J 2
  have ht : T.entry (fun _ => (0 : Fin 2)) ≠ 0 := by simp [T, unit_entry]
  have hc := hconv (e ∘ x) (e ∘ y) T _ ht (1 / 2) (by norm_num) (by norm_num)
  have hd := hhom m T _ ht 2 (by norm_num)
  have hm : (fun j => C.geo ((e ∘ x) j) ((e ∘ y) j) (1 / 2)) = m :=
    funext fun j => hmid (x j) (y j)
  have hh : (fun j => C.dil 2 (m j)) = fun j => e (x j + y j) := by
    funext j
    simp [m, hdouble, smul_smul]
  rw [hm] at hc
  rw [hh] at hd
  have hx : univ.image (e ∘ x) = A.image e := by
    ext a
    simp [J, x]
  have hy : univ.image (e ∘ y) = B.image e := by
    ext b
    simp [J, y]
  have hxy : univ.image (fun j => e (x j + y j)) = (A + B).image e := by
    ext v
    simp [J, x, y, mem_add]
  simp only [T, S.price_unit_two, hx, hy, hxy] at hc hd
  exact (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (by linarith)

variable (hadd : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty →
  S.delta ((A + B).image e) ≤ S.delta (A.image e) + S.delta (B.image e))

omit [NormedSpace ℝ E] in
include hadd in
/-- Common translation preserves a Minkowski-subadditive spectral diagonal price. -/
theorem delta_image_add_singleton {A : Finset E} (hA : A.Nonempty) (v : E) :
    S.delta ((A + {v}).image e) = S.delta (A.image e) := by
  have hsingle (x : E) : S.delta (({x} : Finset E).image e) = 0 := by
    rw [image_singleton, ← insert_eq_of_mem (mem_singleton_self (e x)), S.delta_pair, dist_self]
  refine le_antisymm (by simpa only [hsingle, add_zero] using hadd hA (singleton_nonempty v)) ?_
  have h := hadd (hA.add (singleton_nonempty v)) (singleton_nonempty (-v))
  simpa only [add_assoc, singleton_add_singleton, add_neg_cancel, singleton_zero, add_zero, hsingle]
    using h

include hadd in
/-- Adding a segment with one endpoint at the origin increases the diagonal rate by its
length. The two translates of `A` list the vertices of the Minkowski sum. -/
theorem delta_image_add_zero_pair [Infinite K] (he : Isometry e) {A : Finset E}
    (hA : A.Nonempty) (v : E) :
    S.delta ((A + {0, v}).image e) = S.delta (A.image e) + ‖v‖ := by
  let d (F : Finset E) := S.delta (F.image e)
  let G := A + ({0, v} : Finset E)
  have hpair : d {0, v} = ‖v‖ := by
    simp only [d, image_insert, image_singleton, S.delta_pair, he.dist_eq, dist_zero_left]
  have hupper : d G ≤ d A + ‖v‖ :=
    (hadd hA (insert_nonempty 0 {v})).trans_eq (congrArg (d A + ·) hpair)
  have htrans {F : Finset E} (hF : F.Nonempty) (u : E) : d (F + {u}) = d F :=
    S.delta_image_add_singleton e hadd hF u
  let T (n : ℕ) := A + {n • v}
  let F (n : ℕ) := (range (n + 1)).biUnion T
  have hT (n) : (T n).Nonempty := hA.add (singleton_nonempty _)
  have hTF (n) : T n ⊆ F n := subset_biUnion_of_mem T (mem_range.mpr n.lt_succ_self)
  have hT0 : T 0 = A := by simp [T, singleton_zero]
  have hTG (n : ℕ) : T n ∪ T (n + 1) = G + {n • v} := by
    have hp : ({0, v} : Finset E) = {0} ∪ {v} := by simp
    rw [show G = A + {0, v} from rfl, hp, add_assoc, union_add, singleton_add_singleton,
      singleton_add_singleton, zero_add, add_union, add_comm v, ← succ_nsmul]
  have hG : G.Nonempty := hA.add (insert_nonempty ..)
  have hstep (n : ℕ) : d (F (n + 1)) - d (F n) ≤ d G - d A := by
    let U := (F n).image e
    let V := (T n ∪ T (n + 1)).image e
    have hsub : (T n).image e ⊆ U ∩ V :=
      subset_inter (image_subset_image (hTF n)) (image_subset_image subset_union_left)
    have hs := S.delta_submod (((hT n).image e).mono hsub)
    have hm := S.delta_mono hsub
    have hUnion : U ∪ V = (F (n + 1)).image e := by
      rw [show F (n + 1) = T (n + 1) ∪ F n by unfold F; rw [range_add_one, biUnion_insert]]
      simp only [U, V, image_union, ← union_assoc]
      rw [union_eq_left.mpr (image_subset_image (hTF n)), union_comm]
    rw [hUnion] at hs
    have hV : S.delta V = d G := (congrArg d (hTG n)).trans (htrans hG _)
    have ht : S.delta ((T n).image e) = d A := htrans hA _
    rw [hV] at hs
    rw [ht] at hm
    change S.delta ((F (n + 1)).image e) - S.delta U ≤ _
    linarith
  have hchain (n : ℕ) : d (F n) ≤ d A + n * (d G - d A) := by
    induction n with
    | zero => simp [F, hT0]
    | succ n ih => push_cast; linarith [hstep n]
  obtain ⟨a, ha⟩ := hA
  have hlow (n : ℕ) : (n : ℝ) * ‖v‖ ≤ d (F n) := by
    have ha₀ : a ∈ F n := (subset_biUnion_of_mem T (mem_range.mpr (Nat.zero_lt_succ n)))
      (hT0 ▸ ha)
    have han : a + n • v ∈ F n := hTF n (add_mem_add ha (mem_singleton_self _))
    have hp := S.delta_mono
      (insert_subset (mem_image_of_mem e ha₀) (singleton_subset_iff.mpr (mem_image_of_mem e han)))
    rw [S.delta_pair, he.dist_eq, dist_self_add_right, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_natCast] at hp
    exact hp
  refine le_antisymm hupper ?_
  by_contra! hh
  have hx : 0 < (d A + ‖v‖) - d G := sub_pos.mpr hh
  obtain ⟨n, hn⟩ := exists_nat_gt (d A / ((d A + ‖v‖) - d G))
  have hlo := (hlow n).trans (hchain n)
  linarith [(div_lt_iff₀ hx).mp hn]

include hadd in
/-- On a homogeneous spectral flat, adding an arbitrary segment costs its endpoint distance. -/
theorem delta_image_add_pair [Infinite K] (he : Isometry e) {A : Finset E}
    (hA : A.Nonempty) (a b : E) :
    S.delta ((A + {a, b}).image e) = S.delta (A.image e) + dist a b := by
  have hset : ({0, b - a} : Finset E) + {a} = {a, b} := by
    rw [show ({0, b - a} : Finset E) = {0} ∪ {b - a} by simp, union_add, singleton_add_singleton,
      singleton_add_singleton, zero_add, sub_add_cancel, singleton_union]
  rw [← hset, ← add_assoc, S.delta_image_add_singleton e hadd (hA.add (insert_nonempty ..)),
    S.delta_image_add_zero_pair e hadd he hA, dist_eq_norm', sub_eq_add_neg]

/-- The difference body of a triangle has the same finite vertex generators as the sum of
its three oriented edge segments. The zero vector is retained in both finite sets. -/
theorem triangle_add_reflection {G : Type*} [AddCommGroup G] [DecidableEq G] (a b c : G) :
    ({a, b, c} : Finset G) + {-a, -b, -c} = {0, b - a} + {0, c - b} + {0, a - c} := by
  ext w
  simp only [insert_eq, union_add, add_union, singleton_add_singleton, mem_union, mem_singleton]
  abel_nf
  tauto

include hadd in
/-- Adding a triangle increases the diagonal price by half its perimeter. This applies to
degenerate triangles, including repeated vertices. -/
theorem delta_image_add_triple [Infinite K] (he : Isometry e) {A : Finset E} (hA : A.Nonempty)
    (a b c : E) :
    S.delta ((A + {a, b, c}).image e) = S.delta (A.image e) +
      (dist a b + dist b c + dist c a) / 2 := by
  classical
  let d (F : Finset E) := S.delta (F.image e)
  let T : Finset E := {a, b, c}
  let R : Finset E := {-a, -b, -c}
  let p := dist a b + dist b c + dist c a
  have hT : T.Nonempty := insert_nonempty ..
  have hR : R.Nonempty := insert_nonempty ..
  have htr (x y z : E) :
      2 * d {x, y, z} ≤ dist x y + dist y z + dist z x := by
    simpa only [d, image_insert, image_singleton, he.dist_eq] using
      S.two_mul_delta_triple_le (e x) (e y) (e z)
  have hneg : 2 * d R ≤ p := by simpa only [R, p, dist_neg_neg] using htr (-a) (-b) (-c)
  have hpos : 2 * d T ≤ p := htr a b c
  have hupper : d (A + T) ≤ d A + d T := hadd hA hT
  have hboth : d (A + T + R) ≤ d (A + T) + d R := hadd (hA.add hT) hR
  have hfull : d (A + T + R) = d A + p := by
    rw [add_assoc, show T + R = _ from triangle_add_reflection a b c, ← add_assoc, ← add_assoc]
    unfold d
    rw [S.delta_image_add_zero_pair e hadd he
        ((hA.add (insert_nonempty ..)).add (insert_nonempty ..)),
      S.delta_image_add_zero_pair e hadd he (hA.add (insert_nonempty ..)),
      S.delta_image_add_zero_pair e hadd he hA]
    simp only [p, dist_eq_norm']
    ring
  change d (A + T) = d A + p / 2
  linarith

end Cslib.PartyTensor.SpectralSpace

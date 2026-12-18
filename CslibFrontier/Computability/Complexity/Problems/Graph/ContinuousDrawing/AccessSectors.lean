/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Topology.FirstContact
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Subpath

/-!
# Access to sectors in the cut drawing

The part of a complement access path after its last meeting with the starting vertex
circle stays in the cut complement when the path avoids the other disks. The open
radial segment at that contact lies in the target's component and determines a unique
clockwise sector at the starting vertex.

## Main results

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.exists_access_vertexSector`.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Cslib.Polygonal RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- Follow the last contact of a complement access path radially into the cut
disk. The ray stays in the same cut-complement component as the path's target. -/
private theorem exists_last_contact_with_access_ray {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) {x : ℂ} (p : Path (D.vertex v) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    (hx : cuts.radius v < dist x (D.vertex v))
    (hclear : ∀ w ∈ G.vertices, w ≠ v →
      Disjoint (range p) (Metric.closedBall (D.vertex w) (cuts.radius w))) :
    ∃ t : unitInterval, p t ∈ Metric.sphere (D.vertex v) (cuts.radius v) ∧
      (∀ u : unitInterval, t < u → cuts.radius v < dist (p u) (D.vertex v)) ∧
      (∀ d : G.Dart, d.vertex = v → ((p t - D.vertex v).arg : Real.Angle) ≠ cuts.direction d) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1,
        JoinedIn cuts.supportᶜ x (AffineMap.lineMap (D.vertex v) (p t) s) := by
  have hr := cuts.radius_pos v hv
  obtain ⟨u, _, hu, htail⟩ := p.exists_last_sphere_contact
    (by simpa only [dist_self] using hr.le) hx
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, p.source, dist_self] at hu
    exact hr.ne' hu.symm
  have hθ := cuts.direction_ne_of_mem_sphere_of_notMem_support
    (Metric.mem_sphere.mpr hu) (hp u hu₀)
  have hray (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      AffineMap.lineMap (D.vertex v) (p u) s ∉ cuts.support := by
    let z := AffineMap.lineMap (D.vertex v) (p u) s
    have hdist : dist z (D.vertex v) = s * cuts.radius v := by
      dsimp only [z]
      rw [dist_lineMap_left, Real.norm_of_nonneg hs.1.le, dist_comm, hu]
    have hz : z ∈ Metric.closedBall (D.vertex v) (cuts.radius v) :=
      Metric.mem_closedBall.mpr (hdist.trans_le (mul_le_of_le_one_left hr.le hs.2))
    have hzne : z ≠ D.vertex v := by
      intro he
      rw [he, dist_self] at hdist
      exact (mul_pos hs.1 hr).ne' hdist.symm
    intro hm
    rcases (cuts.mem_support_iff_in_disk hG hv hz).mp hm with he | ⟨d, hd, hseg⟩
    · exact hzne he
    · have ha := arg_sub_eq_of_mem_segment_left
        (lineMap_mem_segment ℝ (D.vertex v) (p u) ⟨hs.1.le, hs.2⟩) hzne
      have hb := arg_sub_eq_of_mem_segment_left hseg (by simpa only [hd] using hzne)
      rw [hd, ha] at hb
      have harg := congrArg (fun a : ℝ => (a : Real.Angle)) hb
      exact hθ d hd (by simpa only [direction, hd] using harg)
  have hcutTail (w : unitInterval) (hw : u ≤ w) : p w ∉ cuts.support := by
    rcases hw.eq_or_lt with rfl | hw
    · simpa only [AffineMap.lineMap_apply_one] using hray 1 ⟨zero_lt_one, le_rfl⟩
    have hw₀ : w ≠ 0 := fun h => (h ▸ hw).not_ge u.property.1
    rintro ((hvertex | htrimmed) | hradial)
    · exact hp w hw₀ (Or.inl hvertex)
    · obtain ⟨e, he⟩ := mem_iUnion.mp htrimmed
      exact hp w hw₀ (cuts.trimmed_subset_support e he)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hradial
      have hdecl := vertex_mem hG d
      have hball := cuts.radialSegment_subset_disk d hdecl hd
      by_cases hdv : d.vertex = v
      · rw [hdv] at hball
        exact (htail w hw).not_ge (Metric.mem_closedBall.mp hball)
      · exact Set.disjoint_left.mp (hclear _ hdecl hdv) (mem_range_self w) hball
  have hj : JoinedIn cuts.supportᶜ (p u) x := by
    refine ⟨(p.subpath u 1).cast rfl p.target.symm, fun w => ?_⟩
    change p (Icc.convexComb u 1 w) ∉ cuts.support
    exact hcutTail _ (Icc.le_convexComb u.property.2 _)
  refine ⟨u, Metric.mem_sphere.mpr hu, htail, hθ, fun s hs => hj.symm.trans ?_⟩
  let A := (AffineMap.lineMap (D.vertex v) (p u)) '' Ioc (0 : ℝ) 1
  have hA : IsPathConnected A :=
    ((convex_Ioc (0 : ℝ) 1).isPathConnected ⟨1, zero_lt_one, le_rfl⟩).image
      AffineMap.lineMap_continuous
  exact (hA.joinedIn _ ⟨1, ⟨zero_lt_one, le_rfl⟩, AffineMap.lineMap_apply_one _ _⟩ _
    ⟨s, hs, rfl⟩).mono (by rintro _ ⟨a, ha, rfl⟩; exact hray a ha)

/-- A complement access path from a vertex has a unique sector at its last contact
with the vertex circle. The inward ray at that contact joins the path's target
in the cut complement. -/
theorem exists_access_vertexSector (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (a : G.Dart) {x : ℂ}
    (p : Path (D.vertex a.vertex) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    (hfar : cuts.radius a.vertex < dist x (D.vertex a.vertex))
    (hclear : ∀ v ∈ G.vertices, v ≠ a.vertex →
      Disjoint (range p) (Metric.closedBall (D.vertex v) (cuts.radius v))) :
    ∃ t : unitInterval, p t ∈ Metric.sphere (D.vertex a.vertex) (cuts.radius a.vertex) ∧
      (∀ u : unitInterval, t < u → cuts.radius a.vertex < dist (p u) (D.vertex a.vertex)) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1,
        JoinedIn cuts.supportᶜ x (AffineMap.lineMap (D.vertex a.vertex) (p t) s)) ∧
      ∃! d : G.Dart, d.vertex = a.vertex ∧
        cuts.InVertexSector r d ((p t - D.vertex a.vertex).arg : Real.Angle) := by
  have hv := RotationSystem.vertex_mem hG a
  obtain ⟨t, ht, hpost, hθ, hray⟩ :=
    exists_last_contact_with_access_ray cuts hG hv p hp hfar hclear
  exact ⟨t, ht, hpost, hray, cuts.existsUnique_vertexSector hD hR a hθ⟩

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

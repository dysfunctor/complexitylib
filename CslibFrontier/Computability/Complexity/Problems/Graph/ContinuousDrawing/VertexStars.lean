/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcStar
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Geometry.Polygonal.AnnularPaths
import CslibFrontier.Foundations.Topology.ClosedBallSeparation
import CslibFrontier.Foundations.Topology.FirstContact
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Subpath

/-!
# Complement components under radial cuts

In each drawing, a contractible star of incident end arcs covers the support
near each vertex. The stars of the original drawing and those of its radial
replacement let complement components reach the shared exterior. Joining the
same pairs of exterior points then identifies the original and cut components,
including their frontiers near a protected set. For sufficiently small disk cuts,
the incident edge prefixes also give the same clockwise rotation.

## Main results

* `IsEmbedding.exists_cut_complement_escape_radius` gives one positive bound on
  the cut radii and vertex disk radii. For any cuts and vertex disk within that
  bound, every point of the cut complement in the closed disk can reach its
  bounding circle while staying in the cut complement inside the disk.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Bornology Metric RotationSystem Set

variable {G : Graph} {D : ContinuousDrawing G}

private noncomputable def endTime (side : Bool) (t : ℝ) : ℝ :=
  if side then 1 - t / 3 else t / 3

private theorem endTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool) :
    endTime side t ∈ Icc 0 1 := by
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [ht.1, ht.2]

private theorem endTime_mem_interior (t : unitInterval) (ht : t ≠ 0) (side : Bool) :
    endTime side t ∈ Ioo 0 1 := by
  have hpos : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun hz => ht (Subtype.ext hz.symm))
  cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [t.property.2]

private noncomputable def endArc {v : ℕ} (d : {d : G.Dart // d.vertex = v}) :
    Path (D.vertex v) ((D.route d.val.1).extend (endTime d.val.2 1)) :=
  Path.ofLine (f := fun t => (D.route d.val.1).extend (endTime d.val.2 t))
    ((D.route d.val.1).continuous_extend.comp
      (by unfold endTime; split <;> fun_prop)).continuousOn
    (by
      have he := congrArg D.vertex d.property
      obtain ⟨⟨e, side⟩, hd⟩ := d
      cases side
      · change (D.route e).extend (0 / 3) = D.vertex v
        rw [zero_div, Path.extend_zero]
        exact he
      · change (D.route e).extend (1 - 0 / 3) = D.vertex v
        rw [zero_div, sub_zero, Path.extend_one]
        exact he)
    rfl

private theorem endArc_injective (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) : Function.Injective (endArc (D := D) d) := by
  intro t u he
  by_cases ht : t = 0
  · subst t
    by_cases hu : u = 0
    · exact hu.symm
    · exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior u hu _) v hv
        (he.symm.trans (endArc (D := D) d).source)).elim
  by_cases hu : u = 0
  · subst u
    exact (h.vertex_contacts d.val.1 _ (endTime_mem_interior t ht _) v hv
      (he.trans (endArc (D := D) d).source)).elim
  have htime := h.simple d.val.1 (endTime_mem_interior t ht d.val.2)
    (endTime_mem_interior u hu d.val.2) he
  apply Subtype.ext
  unfold endTime at htime
  split at htime <;> linarith

private theorem endArc_avoids_center (h : D.IsEmbedding) {v : ℕ} (hv : v ∈ G.vertices)
    (d : {d : G.Dart // d.vertex = v}) {t : unitInterval} (ht : t ≠ 0) :
    endArc (D := D) d t ≠ D.vertex v :=
  fun he => ht (endArc_injective h hv d (he.trans (endArc d).source.symm))

private theorem endArc_meet (h : D.IsEmbedding) {v : ℕ}
    (d e : {d : G.Dart // d.vertex = v}) (hne : d ≠ e) (t u : unitInterval)
    (he : endArc (D := D) d t = endArc (D := D) e u) :
    endArc (D := D) d t = D.vertex v := by
  by_cases ht : t = 0
  · subst t
    exact (endArc d).source
  by_cases hu : u = 0
  · subst u
    exact he.trans (endArc e).source
  have hsame : d.val.1 = e.val.1 := by
    by_contra hne'
    exact h.edge_contacts _ _ hne' _ _ (endTime_mem_interior t ht _)
      (endTime_mem_interior u hu _) he
  have hside : d.val.2 ≠ e.val.2 :=
    fun h => hne (Subtype.ext (Prod.ext hsame h))
  have hp : (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route d.val.1).extend (endTime e.val.2 u) := by
    change (D.route d.val.1).extend (endTime d.val.2 t) =
      (D.route e.val.1).extend (endTime e.val.2 u) at he
    rwa [← hsame] at he
  have htime := h.simple _ (endTime_mem_interior t ht _) (endTime_mem_interior u hu _) hp
  have hclock {s r : Bool} {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
      (heq : endTime s a = endTime r b) : s = r := by
    cases s <;> cases r
    · rfl
    · change a / 3 = 1 - b / 3 at heq
      linarith
    · change 1 - a / 3 = b / 3 at heq
      linarith
    · rfl
  exact (hside (hclock t.property.2 u.property.2 htime)).elim

private theorem endArc_mem_support {v : ℕ} (d : {d : G.Dart // d.vertex = v}) (t : unitInterval) :
    endArc (D := D) d t ∈ D.support :=
  Or.inr (mem_iUnion.mpr ⟨d.val.1, endTime d.val.2 t, endTime_mem t.property _, rfl⟩)

private theorem IsEmbedding.endArcs_disjoint_with_access (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {a b : {d : G.Dart // d.vertex = v}} (hab : a ≠ b)
    {x : ℂ} (p : Path (D.vertex v) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    let ends : Fin 3 → ℂ := Fin.cases ((D.route a.val.1).extend (endTime a.val.2 1))
      (Fin.cases x (fun _ => (D.route b.val.1).extend (endTime b.val.2 1)))
    let paths : ∀ i, Path (D.vertex v) (ends i) :=
      Fin.cases (endArc (D := D) a) (Fin.cases p (fun _ => endArc (D := D) b))
    ∀ i j : Fin 3, i ≠ j → ∀ t u : unitInterval, t ≠ 0 → u ≠ 0 → paths i t ≠ paths j u := by
  intro ends paths i j hij t u ht hu he
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hp u hu (he ▸ endArc_mem_support a t)
  · exact endArc_avoids_center h hv a ht (endArc_meet h a b hab t u he)
  · exact hp t ht (he.symm ▸ endArc_mem_support a u)
  · exact hij rfl
  · exact hp t ht (he.symm ▸ endArc_mem_support b u)
  · exact endArc_avoids_center h hv b ht (endArc_meet h b a hab.symm t u he)
  · exact hp u hu (he ▸ endArc_mem_support b t)
  · exact hij rfl

private theorem exists_stable_path_contact_order {z : ℂ} {x : Fin 3 → ℂ}
    (p : ∀ i, Path z (x i))
    (hnz : ∀ i (t : unitInterval), t ≠ 0 → p i t ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ (s t : unitInterval), s ≠ 0 → t ≠ 0 → p i s ≠ p j t) :
    ∃ δ > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → r < δ → 0 < R → R < δ →
      ∀ (s t : Fin 3 → unitInterval),
        (∀ i, dist (p i (s i)) z = r) →
        (∀ i (u : unitInterval), s i < u → r < dist (p i u) z) →
        (∀ i, dist (p i (t i)) z = R) →
        (∀ i (u : unitInterval), t i < u → R < dist (p i u) z) →
        (sbtw ((p 0 (s 0) - z).arg : Real.Angle) ((p 1 (s 1) - z).arg : Real.Angle)
          ((p 2 (s 2) - z).arg : Real.Angle) ↔
        sbtw ((p 0 (t 0) - z).arg : Real.Angle) ((p 1 (t 1) - z).arg : Real.Angle)
          ((p 2 (t 2) - z).arg : Real.Angle)) := by
  let A (i : Fin 3) := ((p i).map
    (continuous_id.sub (continuous_const (y := z)))).cast (sub_self z).symm rfl
  have hA (i : Fin 3) (t : unitInterval) : A i t = p i t - z := rfl
  have hne (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : A i t ≠ 0 := by
    rw [hA, sub_ne_zero]
    exact hnz i t ht
  have hAdisj (i j : Fin 3) (hij : i ≠ j) (s t : unitInterval) (hs : s ≠ 0) (ht : t ≠ 0) :
      A i s ≠ A j t := by
    rw [hA, hA]
    exact fun he => hdisj i j hij s t hs ht (sub_left_injective he)
  obtain ⟨R, hR, hfar⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ))
    (fun i => norm_pos_iff.mpr (hne i 1 one_ne_zero))
  obtain ⟨δ, _, hδ, _, hstable⟩ :=
    Cslib.Polygonal.exists_stable_sbtw_last_contacts A hR (fun i => by
      simpa only [zero_add, Path.target] using hfar i) hne hAdisj
  refine ⟨δ, hδ, fun hr hsmall hR hsmall' s t hs hpostS ht hpostT => ?_⟩
  have hdist (i : Fin 3) (u : unitInterval) : ‖A i u‖ = dist (p i u) z := by
    rw [hA, dist_eq_norm]
  exact (hstable hr hsmall s (fun i => (hdist i _).trans (hs i))
    (fun i u hu => (hpostS i u hu).trans_eq (hdist i u).symm)).trans
    (hstable hR hsmall' t (fun i => (hdist i _).trans (ht i))
      (fun i u hu => (hpostT i u hu).trans_eq (hdist i u).symm)).symm

private theorem DiskCuts.exists_endArc_last_contact (cuts : D.DiskCuts) {v : ℕ}
    (hv : v ∈ G.vertices) (d : {d : G.Dart // d.vertex = v}) :
    ∃ t : unitInterval, endArc (D := D) d t = cuts.contact d.val ∧
      dist (endArc (D := D) d t) (D.vertex v) = cuts.radius v ∧
      (∀ u : unitInterval, t < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v)) ∧
      (∀ u : unitInterval, t ≤ u →
        endArc (D := cuts.toContinuousDrawing) d u = endArc (D := D) d u) ∧
      ∀ u : unitInterval, u ≤ t →
        endArc (D := cuts.toContinuousDrawing) d u ∈ cuts.radialSegment d.val := by
  let t : unitInterval :=
    ⟨if d.val.2 then 3 * (1 - cuts.finish d.val.1) else 3 * cuts.start d.val.1,
      by split <;> linarith [(cuts.finish_mem d.val.1).2, (cuts.start_mem d.val.1).1],
      by split <;> linarith [(cuts.finish_mem d.val.1).1, (cuts.start_mem d.val.1).2]⟩
  have he : endArc (D := D) d t = cuts.contact d.val := by
    change (D.route d.val.1).extend (endTime d.val.2 t) = cuts.contact d.val
    rw [DiskCuts.contact]
    congr 1
    cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] <;> ring
  refine ⟨t, he, ?_, ?_, ?_, ?_⟩
  · rw [he]
    simpa only [d.property] using Metric.mem_sphere.mp (cuts.contact_mem_sphere d.val)
  · intro u hu
    have hlt : (t : ℝ) < (u : ℝ) := hu
    have hin : endTime d.val.2 u ∈ Ioo (cuts.start d.val.1) (cuts.finish d.val.1) := by
      cases he : d.val.2 <;> simp only [endTime, t, he, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
        constructor <;> linarith [u.property.2, (cuts.start_mem d.val.1).2,
          (cuts.finish_mem d.val.1).1]
    exact lt_of_not_ge fun hle => cuts.outside d.val.1 _ hin v hv (mem_closedBall.mpr hle)
  · intro u hu
    have hle : (t : ℝ) ≤ (u : ℝ) := hu
    apply cuts.toContinuousDrawing_extend_eq_of_mem_trimmed
    cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;>
      constructor <;> linarith [u.property.2, (cuts.start_mem d.val.1).2,
        (cuts.finish_mem d.val.1).1]
  · intro u hu
    have hle : (u : ℝ) ≤ (t : ℝ) := hu
    apply cuts.toContinuousDrawing_extend_mem_radialSegment
    cases hs : d.val.2 <;> simp only [endTime, t, hs, Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;>
      constructor <;> linarith [u.property.1]

private theorem IsEmbedding.exists_stable_disk_contact_order (h : D.IsEmbedding)
    {a b c : G.Dart} (ha : a.vertex ∈ G.vertices)
    (hab : a.vertex = b.vertex) (hac : a.vertex = c.vertex)
    (hnab : a ≠ b) (hnac : a ≠ c) (hnbc : b ≠ c) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      (sbtw ((P.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((P.contact c - D.vertex a.vertex).arg : Real.Angle) ↔
        sbtw ((Q.contact a - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact b - D.vertex a.vertex).arg : Real.Angle)
          ((Q.contact c - D.vertex a.vertex).arg : Real.Angle)) := by
  let d : Fin 3 → {x : G.Dart // x.vertex = a.vertex} := ![⟨a, rfl⟩, ⟨b, hab.symm⟩, ⟨c, hac.symm⟩]
  have hd : Function.Injective d := by
    apply Fin.cons_injective_of_injective
    · simpa using And.intro hnac hnab
    · exact Matrix.injective_pair_iff_ne.mpr (fun he => hnbc (congrArg Subtype.val he))
  have hcenter (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) :
      endArc (D := D) (d i) t ≠ D.vertex a.vertex :=
    endArc_avoids_center h ha (d i) ht
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order
    (fun i => endArc (D := D) (d i)) hcenter
    (fun i j hij s t hs _ he => hcenter i s hs (endArc_meet h (d i) (d j) (hd.ne hij) s t he))
  have hdata (P : D.DiskCuts) (i : Fin 3) := P.exists_endArc_last_contact ha (d i)
  choose time hpoint hnorm hpost _ _ using hdata
  refine ⟨δ, hδ, fun P Q hp hq => ?_⟩
  have he := hstable (P.radius_pos _ ha) hp (Q.radius_pos _ ha) hq
    (time P) (time Q) (hnorm P) (hpost P) (hnorm Q) (hpost Q)
  have hda : (d 0).val = a := rfl
  have hdb : (d 1).val = b := rfl
  have hdc : (d 2).val = c := rfl
  simpa only [hpoint, hda, hdb, hdc] using he

/-- A path from an embedded vertex into the complement has a stable angular
position relative to any two distinct outgoing darts at sufficiently small
last-contact circles. -/
theorem IsEmbedding.exists_stable_access_contact_order (h : D.IsEmbedding)
    {a b : G.Dart} (ha : a.vertex ∈ G.vertices) (hab : a.vertex = b.vertex) (hne : a ≠ b)
    {x : ℂ} (p : Path (D.vertex a.vertex) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ (P Q : D.DiskCuts), P.radius a.vertex < δ → Q.radius a.vertex < δ →
      ∀ s t : unitInterval,
        p s ∈ sphere (D.vertex a.vertex) (P.radius a.vertex) →
        (∀ u : unitInterval, s < u → P.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        p t ∈ sphere (D.vertex a.vertex) (Q.radius a.vertex) →
        (∀ u : unitInterval, t < u → Q.radius a.vertex < dist (p u) (D.vertex a.vertex)) →
        (sbtw (P.direction a) ((p s - D.vertex a.vertex).arg : Real.Angle) (P.direction b) ↔
          sbtw (Q.direction a) ((p t - D.vertex a.vertex).arg : Real.Angle) (Q.direction b)) := by
  let v := a.vertex
  let da : {d : G.Dart // d.vertex = v} := ⟨a, rfl⟩
  let db : {d : G.Dart // d.vertex = v} := ⟨b, hab.symm⟩
  let xEnd : Fin 3 → ℂ := Fin.cases ((D.route a.1).extend (endTime a.2 1))
    (Fin.cases x (fun _ => (D.route b.1).extend (endTime b.2 1)))
  let q : ∀ i : Fin 3, Path (D.vertex v) (xEnd i) :=
    Fin.cases (endArc (D := D) da) (Fin.cases p (fun _ => endArc (D := D) db))
  have hvertex : D.vertex v ∈ D.support := Or.inl ⟨v, ha, rfl⟩
  have hneq (i : Fin 3) (t : unitInterval) (ht : t ≠ 0) : q i t ≠ D.vertex v := by
    fin_cases i
    · exact endArc_avoids_center h ha da ht
    · exact fun he => hp t ht (he.symm ▸ hvertex)
    · exact endArc_avoids_center h ha db ht
  have hdab : da ≠ db := fun he => hne (congrArg Subtype.val he)
  have hdisj := h.endArcs_disjoint_with_access ha hdab p hp
  obtain ⟨δ, hδ, hstable⟩ := exists_stable_path_contact_order q hneq hdisj
  have hdata (C : D.DiskCuts) (u : unitInterval) (hu : p u ∈ sphere (D.vertex v) (C.radius v))
      (hpost : ∀ w : unitInterval, u < w → C.radius v < dist (p w) (D.vertex v)) :
      ∃ k : Fin 3 → unitInterval,
        (∀ i, dist (q i (k i)) (D.vertex v) = C.radius v) ∧
        (∀ i w, k i < w → C.radius v < dist (q i w) (D.vertex v)) ∧
        q 0 (k 0) = C.contact a ∧ q 1 (k 1) = p u ∧ q 2 (k 2) = C.contact b := by
    obtain ⟨sa, heA, hdA, hA, _, _⟩ := C.exists_endArc_last_contact ha da
    obtain ⟨sb, heB, hdB, hB, _, _⟩ := C.exists_endArc_last_contact ha db
    let k : Fin 3 → unitInterval := ![sa, u, sb]
    refine ⟨k, ?_, ?_, heA, rfl, heB⟩
    · intro i
      fin_cases i
      · exact hdA
      · exact mem_sphere.mp hu
      · exact hdB
    · intro i
      fin_cases i
      · exact hA
      · exact hpost
      · exact hB
  refine ⟨δ, hδ, fun P Q hP hQ s t hs hpostS ht hpostT => ?_⟩
  obtain ⟨j, hj, hjpost, hja, hjp, hjb⟩ := hdata P s hs hpostS
  obtain ⟨k, hk, hkpost, hka, hkp, hkb⟩ := hdata Q t ht hpostT
  have he := hstable (P.radius_pos _ ha) hP (Q.radius_pos _ ha) hQ j k hj hjpost hk hkpost
  simpa only [hja, hjp, hjb, hka, hkp, hkb, DiskCuts.direction, ← hab, v] using he

/-- The rotation read from the last contacts of an embedded drawing is fixed for
all sufficiently small choices of vertex disks. Such cuts exist, and their
common rotation has numerical genus zero. -/
theorem IsEmbedding.exists_stable_diskCuts_rotation (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ (ε : ℝ) (r : RotationSystem G), 0 < ε ∧ r.NumericalGenusZero ∧
      (∃ P : D.DiskCuts, ∀ v ∈ G.vertices, P.radius v < ε) ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) → Q.ClockwiseOrder r := by
  let T := {p : G.Dart × G.Dart × G.Dart //
    p.1.vertex = p.2.1.vertex ∧ p.1.vertex = p.2.2.vertex ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  have htriple (t : T) := h.exists_stable_disk_contact_order (vertex_mem hG t.val.1)
    t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2.1 t.property.2.2.2.2
  choose radius hpos hstable using htriple
  obtain ⟨ε, hε₀, hbound⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  let U (v : ℕ) := ball (D.vertex v) ε
  obtain ⟨P, hP, _, _⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG U
    (fun _ => isOpen_ball) (fun v _ => mem_ball_self hε₀)
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : P.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε₀.le (hP v hv)
  obtain ⟨r, hr, hPr⟩ := P.exists_rotation h hG
  refine ⟨ε, r, hε₀, hr, ⟨P, hsmall⟩, fun Q hQ a b c hab hbc hneab hnebc hneac => ?_⟩
  let t : T := ⟨(c, b, a), hbc.symm, (hab.trans hbc).symm, hnebc.symm,
    hneac.symm, hneab.symm⟩
  have hδ : ε < radius t := by simpa only [zero_add] using hbound t
  have hv := vertex_mem hG c
  have horder := hstable t P Q ((hsmall _ hv).trans hδ) ((hQ _ hv).trans hδ)
  have heq : sbtw (P.direction c) (P.direction b) (P.direction a) ↔
      sbtw (Q.direction c) (Q.direction b) (Q.direction a) := by
    simpa only [DiskCuts.direction, hab, hbc] using horder
  exact heq.symm.trans (hPr a b c hab hbc hneab hnebc hneac)

private theorem extend_mem_endArc_image {v : ℕ} {e : Fin G.edges.length} {t : ℝ}
    (ht : t ∈ Icc 0 1) (side : Bool) (he : G.edgeEndpoint e side = v) (s : unitInterval)
    (hnear : if side then endTime side s ≤ t else t ≤ endTime side s) :
    (D.route e).extend t ∈ endArc (D := D) (⟨(e, side), he⟩ : {d : G.Dart // d.vertex = v}) ''
      Iic s := by
  cases side
  · simp only [endTime, Bool.false_eq_true, ↓reduceIte] at hnear
    let u : unitInterval := ⟨3 * t, by constructor <;> linarith [ht.1, s.property.2]⟩
    refine ⟨u, show (u : ℝ) ≤ (s : ℝ) by dsimp [u]; linarith, ?_⟩
    change (D.route e).extend (3 * t / 3) = _
    congr 1
    ring
  · simp only [endTime, ↓reduceIte] at hnear
    let u : unitInterval := ⟨3 * (1 - t), by constructor <;> linarith [ht.2, s.property.2]⟩
    refine ⟨u, show (u : ℝ) ≤ (s : ℝ) by dsimp [u]; linarith, ?_⟩
    change (D.route e).extend (1 - 3 * (1 - t) / 3) = _
    congr 1
    ring

private theorem extend_mem_iUnion_endArc_ranges {v : ℕ} {e : Fin G.edges.length} {t : ℝ}
    (ht : t ∈ Icc 0 1)
    (hnear : (G.edgeEndpoint e false = v ∧ t ≤ 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 ≤ t)) :
    (D.route e).extend t ∈ ⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d) := by
  rcases hnear with ⟨he, htime⟩ | ⟨he, htime⟩
  · exact mem_iUnion.mpr ⟨⟨(e, false), he⟩, image_subset_range _ _
      (extend_mem_endArc_image ht false he 1 htime)⟩
  · exact mem_iUnion.mpr ⟨⟨(e, true), he⟩, image_subset_range _ _
      (extend_mem_endArc_image ht true he 1 (by
        change 1 - 1 / 3 ≤ t
        linarith))⟩

private theorem IsEmbedding.isCompact_contractible_endArc_star (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) :
    let A := insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d))
    IsCompact A ∧ ContractibleSpace ↥A ∧ A ⊆ D.support := by
  let p := fun d : {d : G.Dart // d.vertex = v} => endArc (D := D) d
  refine ⟨(isCompact_iUnion fun d => isCompact_range (p d).continuous).insert _,
    contractibleSpace_insert_iUnion_range_of_paths p (endArc_injective h hv) (endArc_meet h), ?_⟩
  rintro z (rfl | hz)
  · exact Or.inl ⟨v, hv, rfl⟩
  · obtain ⟨d, t, rfl⟩ := mem_iUnion.mp hz
    exact endArc_mem_support d t

private theorem local_support_subset_endArcStar {v : ℕ} {R : ℝ}
    (hcenter : ∀ w ∈ G.vertices, D.vertex w ∈ closedBall (D.vertex v) R → w = v)
    (hlocal : ∀ e (t : ℝ), t ∈ Icc 0 1 →
      (D.route e).extend t ∈ closedBall (D.vertex v) R →
      (G.edgeEndpoint e false = v ∧ t ≤ 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 ≤ t)) :
    D.support ∩ closedBall (D.vertex v) R ⊆
      insert (D.vertex v) (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := D) d)) := by
  rintro z ⟨hz, hball⟩
  rcases hz with ⟨w, hw, rfl⟩ | he
  · obtain rfl := hcenter w hw hball
    exact mem_insert _ _
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp he
    exact mem_insert_of_mem _ (extend_mem_iUnion_endArc_ranges ht (hlocal e t ht hball))

private theorem vertex_eq_of_mem_closedBall {R : ℕ → ℝ}
    (hpos : ∀ w ∈ G.vertices, 0 < R w)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (closedBall (D.vertex v) (R v)) (closedBall (D.vertex w) (R w)))
    {v w : ℕ} (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
    (hball : D.vertex w ∈ closedBall (D.vertex v) (R v)) : w = v := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj w hw v hv hne)
    (mem_closedBall_self (hpos w hw).le) hball

private theorem DiskCuts.support_inter_closedBall_subset_endArcStar (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {R : ℕ → ℝ}
    (hpos : ∀ w ∈ G.vertices, 0 < R w)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ G.vertices, v ≠ w →
      Disjoint (closedBall (D.vertex v) (R v)) (closedBall (D.vertex w) (R w)))
    (hsmall : ∀ w ∈ G.vertices, cuts.radius w ≤ R w) {v : ℕ} (hv : v ∈ G.vertices)
    (hlocal : ∀ e (t : ℝ), t ∈ Icc 0 1 →
      (D.route e).extend t ∈ closedBall (D.vertex v) (R v) →
      (G.edgeEndpoint e false = v ∧ t < 1 / 3) ∨
      (G.edgeEndpoint e true = v ∧ 2 / 3 < t)) :
    cuts.support ∩ closedBall (D.vertex v) (R v) ⊆
      insert (D.vertex v)
        (⋃ d : {d : G.Dart // d.vertex = v}, range (endArc (D := cuts.toContinuousDrawing) d)) := by
  rw [← cuts.toContinuousDrawing_support]
  apply local_support_subset_endArcStar (D := cuts.toContinuousDrawing)
    (fun w hw => vertex_eq_of_mem_closedBall hpos hdisj hv hw)
  intro e t ht hball
  have hvertex (d : G.Dart) (hradial : (cuts.toContinuousDrawing.route e).extend t ∈
      cuts.radialSegment d) : d.vertex = v := by
    have hd := vertex_mem hG d
    by_contra hne
    exact Set.disjoint_left.mp (hdisj d.vertex hd v hv hne)
      (closedBall_subset_closedBall (hsmall d.vertex hd)
        (cuts.radialSegment_subset_disk d hd hradial)) hball
  by_cases hstart : t ≤ cuts.start e
  · exact Or.inl ⟨hvertex (e, false)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, false) ⟨ht.1, hstart⟩),
      hstart.trans (cuts.start_mem e).2.le⟩
  by_cases hfinish : cuts.finish e ≤ t
  · exact Or.inr ⟨hvertex (e, true)
      (cuts.toContinuousDrawing_extend_mem_radialSegment (e, true) ⟨hfinish, ht.2⟩),
      (cuts.finish_mem e).1.le.trans hfinish⟩
  have he := cuts.toContinuousDrawing_extend_eq_of_mem_trimmed e
    ⟨(le_of_not_ge hstart), (le_of_not_ge hfinish)⟩
  exact (hlocal e t ht (he ▸ hball)).imp (fun hh => ⟨hh.1, hh.2.le⟩) (fun hh => ⟨hh.1, hh.2.le⟩)

private theorem DiskCuts.exists_vertex_paths_of_last_le_first (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) {r : ℝ} (hr : cuts.radius v < r)
    {τ s : {d : G.Dart // d.vertex = v} → unitInterval}
    (hst : ∀ d, s d < τ d)
    (hbefore : ∀ d u, u < τ d → endArc (D := D) d u ∈ ball (D.vertex v) r)
    (hpost : ∀ d u, s d < u → cuts.radius v < dist (endArc (D := D) d u) (D.vertex v))
    (hkeep : ∀ d u, s d ≤ u →
      endArc (D := cuts.toContinuousDrawing) d u = endArc (D := D) d u)
    (hradial : ∀ d u, u ≤ s d → endArc (D := cuts.toContinuousDrawing) d u ∈
      cuts.radialSegment d.val) :
    ∃ q : ∀ d : {d : G.Dart // d.vertex = v}, Path (D.vertex v) (endArc (D := D) d (τ d)),
      (∀ d, Function.Injective (q d)) ∧
      (∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v) ∧
      (∀ d, range (q d) ⊆ cuts.support) ∧
      (∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r) ∧
      ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆ cuts.radialSegment d.val := by
  let DartAt := {d : G.Dart // d.vertex = v}
  let a (d : DartAt) := endArc (D := cuts.toContinuousDrawing) d
  let q (d : DartAt) : Path (D.vertex v) (endArc (D := D) d (τ d)) :=
    ((a d).subpath 0 (τ d)).cast (a d).source.symm (hkeep d _ (hst d).le).symm
  let time (d : DartAt) := Icc.convexComb (0 : unitInterval) (τ d)
  have hq (d : DartAt) (t : unitInterval) : q d t = a d (time d t) := rfl
  have ht (d : DartAt) : StrictMono (time d) :=
    Icc.strictMono_convexComb ((s d).property.1.trans_lt (hst d))
  have hD := cuts.toContinuousDrawing_isEmbedding h hG
  have hradialBall (d : DartAt) {z : ℂ} (hz : z ∈ cuts.radialSegment d.val) :
      z ∈ closedBall (D.vertex v) (cuts.radius v) := by
    simpa only [d.property] using cuts.radialSegment_subset_disk d.val (d.property.symm ▸ hv) hz
  refine ⟨q, fun d => (endArc_injective hD hv d).comp (ht d).injective, ?_, ?_, ?_, ?_⟩
  · intro d e hde t u he
    exact endArc_meet hD d e hde _ _ he
  · rintro d _ ⟨t, rfl⟩
    rw [← cuts.toContinuousDrawing_support, hq]
    exact endArc_mem_support d (time d t)
  · intro d t ht₁
    rw [hq]
    by_cases hle : time d t ≤ s d
    · exact mem_ball.mpr ((mem_closedBall.mp
        (hradialBall d (hradial d _ hle))).trans_lt hr)
    · rw [show a d (time d t) = endArc (D := D) d (time d t) from
        hkeep d _ (le_of_not_ge hle)]
      apply hbefore
      have hlt : t < 1 := t.property.2.lt_of_ne (fun he => ht₁ (Subtype.ext he))
      simpa only [time, Icc.convexComb_one] using (ht d) hlt
  · rintro d _ ⟨⟨t, rfl⟩, hball⟩
    have hle : time d t ≤ s d := by
      by_contra! hlt
      have hdist := mem_closedBall.mp hball
      rw [hq, show a d (time d t) = endArc (D := D) d (time d t) from
        hkeep d _ hlt.le] at hdist
      exact (hpost d _ hlt).not_ge hdist
    exact hradial d _ hle

private theorem IsEmbedding.exists_first_endArc_contacts (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ τ : {d : G.Dart // d.vertex = v} → unitInterval,
        (∀ d, τ d ≠ 0) ∧ (∀ d, endArc (D := D) d (τ d) ∈ sphere (D.vertex v) r) ∧
        ∀ d u, u < τ d → endArc (D := D) d u ∈ ball (D.vertex v) r := by
  obtain ⟨R, hR, _, _, hlocal⟩ := h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty
    (fun _ _ => notMem_empty _)
  refine ⟨R v, hR v hv, fun r hr => ?_⟩
  let DartAt := {d : G.Dart // d.vertex = v}
  let p (d : DartAt) := endArc (D := D) d
  have hout (d : DartAt) : R v < dist (p d 1) (D.vertex v) := by
    apply lt_of_not_ge
    intro hd
    change dist ((D.route d.val.1).extend (endTime d.val.2 1)) (D.vertex v) ≤ R v at hd
    rcases hlocal v hv d.val.1 _ (endTime_mem (1 : unitInterval).property d.val.2)
      (mem_closedBall.mpr hd) with ⟨_, hnear⟩ | ⟨_, hnear⟩ <;>
      cases hs : d.val.2 <;> norm_num [endTime, hs] at hnear
  have hfirst (d : DartAt) : ∃ t : unitInterval, t ≠ 0 ∧
      p d t ∈ sphere (D.vertex v) r ∧
      ∀ u : unitInterval, u < t → p d u ∈ ball (D.vertex v) r := by
    obtain ⟨t, ht, he, hpre⟩ := (p d).exists_first_sphere_contact (c := D.vertex v)
      (by simpa only [dist_self] using hr.1) (hr.2.trans (hout d).le)
    exact ⟨t, ht, mem_sphere.mpr he, fun s hs => mem_ball.mpr (hpre s hs)⟩
  choose τ hτ hcircle hbefore using hfirst
  exact ⟨τ, hτ, hcircle, hbefore⟩

private theorem IsEmbedding.sbtw_access_iff_contacts (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {r : ℝ} {cuts : D.DiskCuts} (hr : cuts.radius v < r)
    {a b : {d : G.Dart // d.vertex = v}} (hab : a ≠ b)
    {x : ℂ} (p : Path (D.vertex v) x) (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support)
    {ta tb sa sb s : unitInterval} (ha : sa < ta) (hb : sb < tb) (hs : s < 1)
    (hca : endArc (D := D) a sa = cuts.contact a.val)
    (hcb : endArc (D := D) b sb = cuts.contact b.val)
    (hsa : dist (endArc (D := D) a sa) (D.vertex v) = cuts.radius v)
    (hsb : dist (endArc (D := D) b sb) (D.vertex v) = cuts.radius v)
    (hss : dist (p s) (D.vertex v) = cuts.radius v)
    (hta : endArc (D := D) a ta ∈ sphere (D.vertex v) r)
    (htb : endArc (D := D) b tb ∈ sphere (D.vertex v) r) (hx : x ∈ sphere (D.vertex v) r)
    (hpostA : ∀ u : unitInterval, sa < u →
      cuts.radius v < dist (endArc (D := D) a u) (D.vertex v))
    (hpostB : ∀ u : unitInterval, sb < u →
      cuts.radius v < dist (endArc (D := D) b u) (D.vertex v))
    (hpostP : ∀ u : unitInterval, s < u → cuts.radius v < dist (p u) (D.vertex v))
    (hpreA : ∀ u : unitInterval, u < ta → endArc (D := D) a u ∈ ball (D.vertex v) r)
    (hpreB : ∀ u : unitInterval, u < tb → endArc (D := D) b u ∈ ball (D.vertex v) r)
    (hpreP : ∀ u : unitInterval, u ≠ 1 → p u ∈ ball (D.vertex v) r) :
    sbtw (cuts.direction a.val) ((p s - D.vertex v).arg : Real.Angle) (cuts.direction b.val) ↔
      sbtw ((endArc (D := D) a ta - D.vertex v).arg : Real.Angle)
        ((x - D.vertex v).arg : Real.Angle)
        ((endArc (D := D) b tb - D.vertex v).arg : Real.Angle) := by
  let ends : Fin 3 → ℂ := Fin.cases ((D.route a.val.1).extend (endTime a.val.2 1))
    (Fin.cases x (fun _ => (D.route b.val.1).extend (endTime b.val.2 1)))
  let paths : ∀ i, Path (D.vertex v) (ends i) :=
    Fin.cases (endArc (D := D) a) (Fin.cases p (fun _ => endArc (D := D) b))
  have hdisj := h.endArcs_disjoint_with_access hv hab p hp
  let inner : Fin 3 → unitInterval := ![sa, s, sb]
  let outer : Fin 3 → unitInterval := ![ta, 1, tb]
  have ho := Cslib.Polygonal.sbtw_arg_last_contacts_iff_first_contacts paths
    (cuts.radius_pos v hv) hr inner outer
    (fun i => by fin_cases i; exacts [ha, hs, hb])
    (fun i => by fin_cases i; exacts [hsa, hss, hsb])
    (fun i => by
      fin_cases i
      · exact mem_sphere.mp hta
      · change dist (p 1) (D.vertex v) = r
        rw [p.target]
        exact mem_sphere.mp hx
      · exact mem_sphere.mp htb)
    (fun i => by fin_cases i; exacts [hpostA, hpostP, hpostB])
    (fun i u hu => by
      fin_cases i
      · exact mem_ball.mp (hpreA u hu)
      · exact mem_ball.mp (hpreP u hu.ne)
      · exact mem_ball.mp (hpreB u hu))
    hdisj
  change sbtw ((endArc (D := D) a sa - D.vertex v).arg : Real.Angle)
    ((p s - D.vertex v).arg : Real.Angle) ((endArc (D := D) b sb - D.vertex v).arg : Real.Angle) ↔
    sbtw ((endArc (D := D) a ta - D.vertex v).arg : Real.Angle)
      ((p 1 - D.vertex v).arg : Real.Angle)
      ((endArc (D := D) b tb - D.vertex v).arg : Real.Angle) at ho
  simpa only [hca, hcb, Path.target, DiskCuts.direction, a.property, b.property] using ho

/-- Small circles around an embedded vertex have a family of incident edge
contacts. Every sufficiently small cut preserves those contacts and supplies
disjoint initial paths whose portions in the cut disk lie on the radial segments.
An access ending at its first contact with the outer circle has the same angular
order relative to the incident arms there and at its last contact with the cut. -/
theorem IsEmbedding.exists_cut_paths_to_sphere (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ x : {d : G.Dart // d.vertex = v} → ℂ,
        (∀ d, x d ∈ sphere (D.vertex v) r ∩ D.support) ∧
        (∀ d, ∃ t : unitInterval, x d = D.route d.val.1 t ∧
          if d.val.2 then (2 : ℝ) / 3 ≤ t.val else t.val ≤ (1 : ℝ) / 3) ∧
        Function.Injective x ∧
        ∃ δ > (0 : ℝ), δ < r ∧ ∀ cuts : D.DiskCuts, cuts.radius v < δ →
          (∃ q : ∀ d, Path (D.vertex v) (x d),
            (∀ d, Function.Injective (q d)) ∧
            (∀ d e, d ≠ e → ∀ t u, q d t = q e u → q d t = D.vertex v) ∧
            (∀ d, range (q d) ⊆ cuts.support) ∧
            (∀ d (t : unitInterval), t ≠ 1 → q d t ∈ ball (D.vertex v) r) ∧
            ∀ d, range (q d) ∩ closedBall (D.vertex v) (cuts.radius v) ⊆
              cuts.radialSegment d.val) ∧
          ∀ {y : ℂ}, y ∈ sphere (D.vertex v) r → ∀ p : Path (D.vertex v) y,
            (∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) →
            (∀ t : unitInterval, t ≠ 1 → p t ∈ ball (D.vertex v) r) →
            ∃ s : unitInterval, p s ∈ sphere (D.vertex v) (cuts.radius v) ∧
              (∀ u : unitInterval, s < u → cuts.radius v < dist (p u) (D.vertex v)) ∧
              (∀ a : {d : G.Dart // d.vertex = v}, p s ≠ cuts.contact a.val) ∧
              ∀ a b : {d : G.Dart // d.vertex = v}, a ≠ b →
                (sbtw (cuts.direction a.val) ((p s - D.vertex v).arg : Real.Angle)
                  (cuts.direction b.val) ↔
                sbtw ((x a - D.vertex v).arg : Real.Angle) ((y - D.vertex v).arg : Real.Angle)
                  ((x b - D.vertex v).arg : Real.Angle)) := by
  obtain ⟨R, hR, hcontact⟩ := h.exists_first_endArc_contacts hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨τ, hτ, hcircle, hbefore⟩ := hcontact r hr
  let DartAt := {d : G.Dart // d.vertex = v}
  let p (d : DartAt) := endArc (D := D) d
  have hpositive (d : DartAt) : ∃ m > (0 : ℝ),
      ∀ u : unitInterval, τ d ≤ u → m ≤ dist (p d u) (D.vertex v) := by
    obtain ⟨w, hw, hmin⟩ := (isCompact_Icc (a := τ d) (b := (1 : unitInterval))).exists_isMinOn
      ⟨τ d, ⟨le_rfl, (τ d).property.2⟩⟩
      ((p d).continuous.dist continuous_const).continuousOn
    have hw₀ : w ≠ 0 := fun h0 => hτ d (le_antisymm (h0 ▸ hw.1) (τ d).property.1)
    exact ⟨dist (p d w) (D.vertex v), dist_pos.mpr (endArc_avoids_center h hv d hw₀),
      fun u hu => hmin ⟨hu, u.property.2⟩⟩
  choose m hm hbound using hpositive
  obtain ⟨δ, hδ, hδm⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hm
  simp only [zero_add] at hδm
  let ε := min δ (r / 2)
  have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr.1)
  refine ⟨fun d => p d (τ d), fun d => ⟨hcircle d, endArc_mem_support d (τ d)⟩,
    ?_, ?_, ε, lt_min hδ (half_pos hr.1), hεr, fun cuts hsmall => ?_⟩
  · intro d
    let t : unitInterval := ⟨endTime d.val.2 (τ d), endTime_mem (τ d).property _⟩
    refine ⟨t, Path.extend_apply _ t.property, ?_⟩
    cases hs : d.val.2 <;>
      simp only [t, endTime, hs, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [(τ d).property.2]
  · intro d e he
    by_contra hne
    have hcenter := endArc_meet h d e hne _ _ he
    exact hr.1.ne (by simpa only [hcenter, dist_self] using mem_sphere.mp (hcircle d))
  choose t hct hdist hafter hkeep hradial using
    fun d : DartAt => cuts.exists_endArc_last_contact hv d
  have hlt (d : DartAt) : t d < τ d := by
    by_contra! hle
    have hd := (hsmall.trans_le (min_le_left _ _)).trans ((hδm d).trans_le (hbound d _ hle))
    exact hd.ne' (hdist d)
  have hcut := hsmall.trans hεr
  refine ⟨cuts.exists_vertex_paths_of_last_le_first h hG hv hcut
    hlt hbefore hafter hkeep hradial, ?_⟩
  intro y hy access hfree hinside
  obtain ⟨s, hs, hsdist, hspost⟩ := access.exists_last_sphere_contact
    (by simpa only [dist_self] using (cuts.radius_pos v hv).le)
    (hcut.trans_eq (mem_sphere.mp hy).symm)
  have hs₀ : s ≠ 0 := by
    intro he
    rw [he, access.source, dist_self] at hsdist
    exact (cuts.radius_pos v hv).ne' hsdist.symm
  exact ⟨s, mem_sphere.mpr hsdist, hspost,
    fun a he => hfree s hs₀ (((hct a).trans he.symm) ▸ endArc_mem_support a (t a)),
    fun a b hab => h.sbtw_access_iff_contacts hv hcut hab access hfree (hlt a) (hlt b) hs
      (hct a) (hct b) (hdist a) (hdist b) hsdist (hcircle a) (hcircle b) hy
      (hafter a) (hafter b) hspost (hbefore a) (hbefore b) hinside⟩

private theorem IsEmbedding.edge_time_eq_of_extend_eq_interior (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {e f : Fin G.edges.length} {t s : ℝ}
    (ht : t ∈ Icc 0 1) (hs : s ∈ Ioo 0 1)
    (he : (D.route e).extend t = (D.route f).extend s) : e = f ∧ t = s := by
  rcases ht.1.eq_or_lt with hzero | hpos
  · rw [← hzero, Path.extend_zero] at he
    exact (h.vertex_contacts f s hs _ (vertex_mem hG (e, false)) he.symm).elim
  rcases ht.2.eq_or_lt with hone | hlt
  · rw [hone, Path.extend_one] at he
    exact (h.vertex_contacts f s hs _ (vertex_mem hG (e, true)) he.symm).elim
  by_cases hef : e = f
  · subst f
    exact ⟨rfl, h.simple e ⟨hpos, hlt⟩ hs he⟩
  · exact (h.edge_contacts e f hef t s ⟨hpos, hlt⟩ hs he).elim

private theorem IsEmbedding.exists_cropped_star_tails (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {τ : {d : G.Dart // d.vertex = v} → unitInterval} (hτ : ∀ d, τ d ≠ 0)
    {r : ℝ} (hcircle : ∀ d, endArc (D := D) d (τ d) ∈ sphere (D.vertex v) r) :
    let P := insert (D.vertex v)
      (⋃ d : {d : G.Dart // d.vertex = v}, endArc (D := D) d '' Iic (τ d))
    ∃ T : Set ℂ, IsCompact T ∧ D.support = P ∪ T ∧ D.vertex v ∉ T ∧
      P ∩ T ⊆ sphere (D.vertex v) r := by
  intro P
  let E := Fin G.edges.length
  let cut (e : E) (side : Bool) : unitInterval :=
    if he : G.edgeEndpoint e side = v then τ ⟨(e, side), he⟩ else 0
  have hcut (e : E) (side : Bool) (he : G.edgeEndpoint e side = v) :
      cut e side = τ ⟨(e, side), he⟩ := dite_eq_left he
  let a (e : E) := endTime false (cut e false)
  let b (e : E) := endTime true (cut e true)
  have hmiddle (e : E) : Icc (a e) (b e) ⊆ Icc 0 1 :=
    Icc_subset_Icc (endTime_mem (cut e false).property false).1
      (endTime_mem (cut e true).property true).2
  let U := D.vertex '' {w | w ∈ G.vertices ∧ w ≠ v}
  let T := U ∪ ⋃ e : E, (D.route e).extend '' Icc (a e) (b e)
  have hW : {w : ℕ | w ∈ G.vertices ∧ w ≠ v}.Finite :=
    G.vertices.finite_toSet.subset (fun _ hw => hw.1)
  have hT : IsCompact T := (hW.image D.vertex).isCompact.union
      (isCompact_iUnion fun e => isCompact_Icc.image (D.route e).continuous_extend)
  have hcenter : D.vertex v ∉ T := by
    rintro (⟨w, ⟨hw, hne⟩, he⟩ | hm)
    · exact hne (h.vertices_injective hw hv he)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp hm
      obtain ⟨side, rfl, hend⟩ := h.exists_end_of_extend_eq_vertex hG hv (hmiddle e ht) he
      have hne : cut e side ≠ 0 := by rw [hcut e side hend]; exact hτ _
      have hi := endTime_mem_interior (cut e side) hne side
      cases side
      · exact hi.1.not_ge ht.1
      · exact hi.2.not_ge ht.2
  have hcrop {e : E} {t : ℝ} (ht : t ∈ Icc 0 1) (side : Bool)
      (hnear : if side then endTime side (cut e side) < t else t < endTime side (cut e side)) :
      (D.route e).extend t ∈ P := by
    by_cases he : G.edgeEndpoint e side = v
    · rw [hcut e side he] at hnear
      exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨⟨(e, side), he⟩,
        extend_mem_endArc_image ht side he (τ ⟨(e, side), he⟩) (by cases side <;> exact hnear.le)⟩)
    · rw [show cut e side = 0 from dite_eq_right he] at hnear
      cases side <;> simp only [endTime, Bool.false_eq_true, ↓reduceIte,
        Set.Icc.coe_zero, zero_div, sub_zero] at hnear
      · exact (ht.1.not_gt hnear).elim
      · exact (ht.2.not_gt hnear).elim
  refine ⟨T, hT, ?_, hcenter, ?_⟩
  · apply subset_antisymm
    · rintro z (⟨w, hw, rfl⟩ | hm)
      · by_cases he : w = v
        · subst w
          exact Or.inl (mem_insert _ _)
        · exact Or.inr (Or.inl ⟨w, ⟨hw, he⟩, rfl⟩)
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hm
        by_cases hstart : t < a e
        · exact Or.inl (hcrop ht false hstart)
        by_cases hfinish : b e < t
        · exact Or.inl (hcrop ht true hfinish)
        exact Or.inr (Or.inr
          (mem_iUnion.mpr ⟨e, t, ⟨le_of_not_gt hstart, le_of_not_gt hfinish⟩, rfl⟩))
    · rintro z ((rfl | hp) | ⟨w, hw, rfl⟩ | hm)
      · exact Or.inl ⟨v, hv, rfl⟩
      · obtain ⟨d, u, _, rfl⟩ := mem_iUnion.mp hp
        exact endArc_mem_support d u
      · exact Or.inl ⟨w, hw.1, rfl⟩
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hm
        exact Or.inr (mem_iUnion.mpr ⟨e, t, hmiddle e ht, rfl⟩)
  · rintro z ⟨hp, ht⟩
    rcases hp with rfl | hp
    · exact (hcenter ht).elim
    obtain ⟨d, u, hu, rfl⟩ := mem_iUnion.mp hp
    have hu₀ : u ≠ 0 := fun he => hcenter (by simpa only [he, Path.source] using ht)
    have hs := endTime_mem_interior u hu₀ d.val.2
    rcases ht with ⟨w, hw, he⟩ | ht
    · exact (h.vertex_contacts d.val.1 _ hs w hw.1 he.symm).elim
    obtain ⟨e, t, ht, he⟩ := mem_iUnion.mp ht
    obtain ⟨rfl, htime⟩ := h.edge_time_eq_of_extend_eq_interior hG (hmiddle e ht) hs he
    have hle : τ d ≤ u := by
      rw [htime] at ht
      obtain ⟨⟨e, side⟩, hd⟩ := d
      change G.edgeEndpoint e side = v at hd
      change (τ ⟨(e, side), hd⟩ : ℝ) ≤ (u : ℝ)
      cases side <;> rcases ht with ⟨hl, hu⟩
      · simp only [a, hcut e false hd, endTime, Bool.false_eq_true, ↓reduceIte] at hl
        linarith
      · simp only [b, hcut e true hd, endTime, ↓reduceIte] at hu
        linarith
    have hut : u = τ d := le_antisymm (show u ≤ τ d from hu) hle
    simpa only [hut] using hcircle d

/-- At each sufficiently small sphere about an embedded vertex, the first
incident paths give a star of proper arcs to the sphere. For two points in a
smaller concentric ball, removing the tails of the drawing beyond that star
preserves joins in the complement inside the outer ball. -/
theorem IsEmbedding.exists_cropped_vertex_star (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      ∃ (δ : ℝ) (x : {d : G.Dart // d.vertex = v} → ℂ) (p : ∀ d, Path (D.vertex v) (x d)),
        δ ∈ Ioc 0 r ∧
        (∀ d, x d ∈ sphere (D.vertex v) r) ∧
        (∀ d, Function.Injective (p d)) ∧
        (∀ d t, t ≠ 1 → p d t ∈ ball (D.vertex v) r) ∧
        (∀ d e, d ≠ e → ∀ t u, p d t = p e u → p d t = D.vertex v) ∧
        let star := insert (D.vertex v) (⋃ d, range (p d))
        ∀ a ∈ ball (D.vertex v) δ, ∀ b ∈ ball (D.vertex v) δ,
          (JoinedIn (ball (D.vertex v) r \ D.support) a b ↔
            JoinedIn (ball (D.vertex v) r \ star) a b) := by
  obtain ⟨R, hR, hfirst⟩ := h.exists_first_endArc_contacts hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨τ, hτ, hcircle, hbefore⟩ := hfirst r hr
  obtain ⟨T, hT, hsupport, hc, hmeet⟩ := h.exists_cropped_star_tails hG hv hτ hcircle
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT.isClosed.isOpen_compl _ hc
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr.1
  have hδr : δ ≤ r := min_le_right _ _
  have haway : Disjoint T (ball (D.vertex v) δ) :=
    Set.disjoint_left.mpr fun _ hmem hnear =>
      (hball (ball_subset_ball (min_le_left _ _) hnear)) hmem
  let DartAt := {d : G.Dart // d.vertex = v}
  let x (d : DartAt) := endArc (D := D) d (τ d)
  let p (d : DartAt) : Path (D.vertex v) (x d) :=
    ((endArc (D := D) d).subpath 0 (τ d)).cast (endArc d).source.symm rfl
  let time (d : DartAt) := Icc.convexComb (0 : unitInterval) (τ d)
  have hp (d : DartAt) (t : unitInterval) : p d t = endArc (D := D) d (time d t) := rfl
  have htime (d : DartAt) : StrictMono (time d) :=
    Icc.strictMono_convexComb (bot_lt_iff_ne_bot.mpr (hτ d))
  refine ⟨δ, x, p, ⟨hδ, hδr⟩, hcircle,
    fun d => (endArc_injective h hv d).comp (htime d).injective, ?_, ?_, ?_⟩
  · intro d t ht
    rw [hp]
    apply hbefore
    have ht' : t < (1 : unitInterval) := lt_top_iff_ne_top.mpr ht
    simpa only [time, Icc.convexComb_one] using htime d ht'
  · intro d e hde t u he
    exact endArc_meet h d e hde _ _ he
  · dsimp only
    intro a ha b hb
    have hrange (d : DartAt) : range (p d) = endArc (D := D) d '' Iic (τ d) := by
      change range (((endArc (D := D) d).subpath 0 (τ d)).cast (endArc d).source.symm rfl) = _
      rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (τ d).property.1]
      congr 1
      exact Set.ext fun t => ⟨fun h => h.2, fun h => ⟨t.property.1, h⟩⟩
    change JoinedIn (ball (D.vertex v) r \ D.support) a b ↔
      JoinedIn (ball (D.vertex v) r \ insert (D.vertex v) (⋃ d, range (p d))) a b
    simp only [hrange]
    rw [hsupport]
    have hcompact (d : DartAt) : IsCompact (endArc (D := D) d '' Iic (τ d)) := by
      rw [← hrange]
      exact isCompact_range (p d).continuous
    exact joinedIn_ball_sdiff_union_iff_of_radial_collapse
      ((isCompact_iUnion hcompact).insert _) hT hδ hδr haway hmeet ha hb

/-- With sufficiently small cuts, a cut-complement point in any sufficiently small
concentric disk can reach its boundary without leaving that disk. The incident
end arcs cover the cut support inside the disk, including any returns of an edge
after its first boundary contact. -/
theorem IsEmbedding.exists_cut_complement_escape_radius (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ (cuts : D.DiskCuts), (∀ w ∈ G.vertices, cuts.radius w ≤ R) →
      ∀ v ∈ G.vertices, ∀ r ≤ R, ∀ z ∈ closedBall (D.vertex v) r, z ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) r,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) r) z y := by
  obtain ⟨radius, hpos, hdisj, _, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG isClosed_empty (fun _ _ => notMem_empty _)
  let V := {v // v ∈ G.vertices}
  have hfinite : Finite V := G.vertices.finite_toSet
  obtain ⟨R, hR, hle⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : V => (0 : ℝ))
    (y := fun v : V => radius v) (fun v => hpos v v.property)
  simp only [zero_add] at hle
  refine ⟨R, hR, fun cuts hsmall v hv r hr z hz hfree => ?_⟩
  obtain ⟨hcompact, hcontract, hsub⟩ :=
    (cuts.toContinuousDrawing_isEmbedding h hG).isCompact_contractible_endArc_star hv
  rw [cuts.toContinuousDrawing_support] at hsub
  have hcover := cuts.support_inter_closedBall_subset_endArcStar hG hpos hdisj
    (fun w hw => (hsmall w hw).trans (hle ⟨w, hw⟩).le) hv (hlocal v hv)
  exact exists_joinedIn_sphere_of_local_cover hcompact.isBounded
    (isPathConnected_compl_of_compact_contractible hcompact) hsub
    (fun _ hx => hcover ⟨hx.1, closedBall_subset_closedBall (hr.trans (hle ⟨v, hv⟩).le) hx.2⟩)
    hfree (mem_closedBall.mp hz)

/-- Radial cuts of radius below any positive bound can be chosen so that the
original and cut supports and the frontiers of matched complementary components
agree near a prescribed closed set missing the vertices. A cut-complement point
in a deformation disk can reach its boundary within that closed disk. The boundary
point lies in the corresponding original component. The same cuts preserve joins
inside balls whose spheres are protected, for complementary points in the common
neighborhood. -/
theorem IsEmbedding.exists_diskCuts_preserving_frontiers (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε : ℝ} (hε : 0 < ε)
    {K : Set ℂ} (hK : IsClosed K) (hKvertex : ∀ v ∈ G.vertices, D.vertex v ∉ K) :
    ∃ (cuts : D.DiskCuts)
      (e : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} ≃
        {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C})
      (W : Set ℂ) (ρ : ℕ → ℝ),
      (∀ v ∈ G.vertices, cuts.radius v < ρ v ∧ ρ v ≤ ε) ∧
      IsOpen W ∧ K ⊆ W ∧ D.support ∩ W = cuts.support ∩ W ∧
      (∀ C, C.val ∩ W = (e C).val ∩ W) ∧
      (∀ C, frontier C.val ∩ W = frontier (e C).val ∩ W) ∧
      (∀ C, ∃ z ∉ D.support, z ∉ cuts.support ∧
        connectedComponentIn D.supportᶜ z = C.val ∧
        connectedComponentIn cuts.supportᶜ z = (e C).val) ∧
      (∀ (c : ℂ) (R : ℝ), sphere c R ⊆ K →
        ∀ x ∈ W ∩ ball c R, x ∉ D.support → ∀ y ∈ W ∩ ball c R, y ∉ D.support →
          (JoinedIn (ball c R \ D.support) x y ↔ JoinedIn (ball c R \ cuts.support) x y)) ∧
      ∀ v ∈ G.vertices, ∀ x ∈ closedBall (D.vertex v) (ρ v), x ∉ cuts.support →
        ∃ y ∈ sphere (D.vertex v) (ρ v), ∃ hy : y ∉ D.support,
          JoinedIn (cuts.supportᶜ ∩ closedBall (D.vertex v) (ρ v)) x y ∧
          (e ⟨_, y, hy, rfl⟩).val = connectedComponentIn cuts.supportᶜ x := by
  obtain ⟨radius, hpos, hdisj, hclear, hlocal⟩ :=
    h.exists_vertex_disks_avoiding_other_arcs hG hK hKvertex
  let ρ (v : ℕ) := min (radius v) ε
  have hρ (v : ℕ) (hv : v ∈ G.vertices) : 0 < ρ v := lt_min (hpos v hv) hε
  have hsub (v : ℕ) : closedBall (D.vertex v) (ρ v) ⊆ closedBall (D.vertex v) (radius v) :=
    closedBall_subset_closedBall (min_le_left _ _)
  let U (v : ℕ) := ball (D.vertex v) (ρ v)
  obtain ⟨cuts, F, E, hcuts, h0, h1, hloc⟩ := h.exists_diskCuts_with_local_supportHomotopy hG U
    (fun _ => isOpen_ball) (fun _ => convex_ball _ _) (fun v hv => mem_ball_self (hρ v hv))
  have hsmall (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < ρ v ∧ ρ v ≤ ε :=
    ⟨radius_lt_of_closedBall_subset_ball (hρ v hv).le (hcuts v hv), min_le_right _ _⟩
  have hdisj' (v : ℕ) (hv : v ∈ G.vertices) (w : ℕ) (hw : w ∈ G.vertices) (hne : v ≠ w) :
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    (hdisj v hv w hw hne).mono (hsub v) (hsub w)
  let exterior (z : ℂ) := ∀ v ∈ G.vertices, z ∉ U v
  have hterminal (z : ↥cuts.support) : F (1, E.symm z) = z :=
    (h1 (E.symm z)).trans (congrArg Subtype.val (E.apply_symm_apply z))
  have houtside {z : ℂ} (hz : exterior z) {s : unitInterval} {w : ↥D.support}
      (he : F (s, w) = z) : w.val = z := by
    rcases hloc s w with hf | ⟨v, hv, _, hw⟩
    · exact hf.symm.trans he
    · exact (hz v hv (he ▸ hw)).elim
  have hshared {z : ℂ} (hz : exterior z) : z ∈ D.support ↔ z ∈ cuts.support := by
    constructor
    · intro hm
      let w : ↥D.support := ⟨z, hm⟩
      have he : F (1, w) = z := by
        rcases hloc 1 w with hf | ⟨v, hv, hw, _⟩
        · exact hf
        · exact (hz v hv hw).elim
      exact ((h1 w).symm.trans he) ▸ (E w).property
    · intro hm
      exact (houtside hz (hterminal ⟨z, hm⟩)) ▸ (E.symm ⟨z, hm⟩).property
  have hcutStar (v : ℕ) (hv : v ∈ G.vertices) :
      ∃ B : Set ℂ, IsBounded B ∧ IsPathConnected Bᶜ ∧ B ⊆ cuts.support ∧
        cuts.support ∩ closedBall (D.vertex v) (ρ v) ⊆ B := by
    obtain ⟨hA, hcontract, hsubCut⟩ :=
      (cuts.toContinuousDrawing_isEmbedding h hG).isCompact_contractible_endArc_star hv
    rw [cuts.toContinuousDrawing_support] at hsubCut
    have hcover := cuts.support_inter_closedBall_subset_endArcStar hG hpos hdisj
      (fun w hw => (hsmall w hw).1.le.trans (min_le_left _ _)) hv (hlocal v hv)
    exact ⟨_, hA.isBounded, isPathConnected_compl_of_compact_contractible hA, hsubCut,
      fun _ hx => hcover ⟨hx.1, hsub v hx.2⟩⟩
  let V := {v // v ∈ G.vertices}
  have hpair : Pairwise fun v w : V =>
      Disjoint (closedBall (D.vertex v) (ρ v)) (closedBall (D.vertex w) (ρ w)) :=
    fun v w hne => hdisj' v v.property w w.property (fun he => hne (Subtype.ext he))
  let S := {z | z ∉ D.support ∧ exterior z}
  have hsD : S ⊆ D.supportᶜ := fun z hz => hz.1
  have hsC : S ⊆ cuts.supportᶜ := fun z hz hm => hz.1 ((hshared hz.2).mpr hm)
  have hrepD (x : ℂ) (hx : x ∉ D.support) : ∃ y ∈ S, JoinedIn D.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => by
        obtain ⟨hA, hcontract, hs⟩ := h.isCompact_contractible_endArc_star v.property
        have hcover := local_support_subset_endArcStar
          (fun w hw => vertex_eq_of_mem_closedBall hpos hdisj v.property hw)
          (fun e t ht hb => (hlocal v v.property e t ht hb).imp
            (fun he => ⟨he.1, he.2.le⟩) (fun he => ⟨he.1, he.2.le⟩))
        exact ⟨_, hA.isBounded, isPathConnected_compl_of_compact_contractible hA, hs,
          fun _ hz => hcover ⟨hz.1, hsub v hz.2⟩⟩) hx
    exact ⟨y, ⟨hj.target_mem, fun v hv => hy ⟨v, hv⟩⟩, hj⟩
  have hrepC (x : ℂ) (hx : x ∉ cuts.support) : ∃ y ∈ S, JoinedIn cuts.supportᶜ x y := by
    obtain ⟨y, hj, hy⟩ := exists_joinedIn_outside_disjoint_disks_of_local_covers
      (fun v : V => D.vertex v) (fun v => ρ v) hpair
      (fun v => hcutStar v v.property) hx
    have hy' : exterior y := fun v hv => hy ⟨v, hv⟩
    exact ⟨y, ⟨fun hm => hj.target_mem ((hshared hy').mp hm), hy'⟩, hj⟩
  have hav {z : ℂ} (hz : z ∈ S) (p : unitInterval × ↥D.support) : F p ≠ z :=
    fun he => hz.1 ((houtside hz.2 he) ▸ p.2.property)
  have hj (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      JoinedIn D.supportᶜ x y ↔ JoinedIn cuts.supportᶜ x y :=
    joinedIn_compl_iff_of_homotopy_homeomorph
      D.isCompact_support E F h0 h1 (hav hx) (hav hy)
  obtain ⟨e, he, hmatch⟩ := IsOpen.exists_componentEquiv_of_shared_points
    D.isCompact_support.isClosed.isOpen_compl cuts.isCompact_support.isClosed.isOpen_compl
    hsD hsC hrepD hrepC hj
  have : Finite V := G.vertices.finite_toSet
  let W := (⋃ v : V, closedBall (D.vertex v) (ρ v))ᶜ
  have hopenW : IsOpen W := (isClosed_iUnion_of_finite fun _ => isClosed_closedBall).isOpen_compl
  have hKW : K ⊆ W := fun z hz hm => by
    obtain ⟨v, hv⟩ := mem_iUnion.mp hm
    exact Set.disjoint_left.mp (hclear v v.property) (hsub v hv) hz
  have hWext {z : ℂ} (hz : z ∈ W) : exterior z :=
    fun v hv hball => hz (mem_iUnion.mpr ⟨⟨v, hv⟩, ball_subset_closedBall hball⟩)
  have hsupport : D.support ∩ W = cuts.support ∩ W := by
    ext z
    exact ⟨fun hz => ⟨(hshared (hWext hz.2)).mp hz.1, hz.2⟩,
      fun hz => ⟨(hshared (hWext hz.2)).mpr hz.1, hz.2⟩⟩
  have component_subset {A C : Set ℂ} (hC : ∃ z ∈ A, connectedComponentIn A z = C) :
      C ⊆ A := by
    obtain ⟨z, _, rfl⟩ := hC
    exact connectedComponentIn_subset A z
  have hcomponents (C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}) :
      C.val ∩ W = (e C).val ∩ W := by
    ext z
    constructor
    · rintro ⟨hzC, hzW⟩
      have hzD : z ∉ D.support := component_subset (A := D.supportᶜ) C.property hzC
      exact ⟨(hmatch C z ⟨hzD, hWext hzW⟩).mp hzC, hzW⟩
    · rintro ⟨hzC, hzW⟩
      have hzD : z ∉ D.support := fun hm =>
        component_subset (A := cuts.supportᶜ) (e C).property hzC ((hshared (hWext hzW)).mp hm)
      exact ⟨(hmatch C z ⟨hzD, hWext hzW⟩).mpr hzC, hzW⟩
  refine ⟨cuts, e, W, ρ, hsmall, hopenW, hKW, hsupport, hcomponents, ?_, fun C => ?_, ?_, ?_⟩
  · intro C
    rw [← frontier_inter_open_inter (s := C.val) hopenW,
      ← frontier_inter_open_inter (s := (e C).val) hopenW, hcomponents C]
  · obtain ⟨z, hz, hD, hC⟩ := he C
    exact ⟨z, hsD hz, hsC hz, hD, hC⟩
  · intro c R hsphere x hx hxD y hy hyD
    have havoid (v : ℕ) (hv : v ∈ G.vertices) {z : ℂ} (hz : z ∈ U v) : z ∉ sphere c R :=
      fun hm => Set.disjoint_left.mp (hclear v hv) (hsub v (ball_subset_closedBall hz)) (hsphere hm)
    have hfixed (t : unitInterval) (z : ↥D.support) :
        F (t, z) = z ∨ z.val ∉ sphere c R ∧ F (t, z) ∉ sphere c R := by
      rcases hloc t z with he | ⟨v, hv, hz, hto⟩
      · exact Or.inl he
      · exact Or.inr ⟨havoid v hv hz, havoid v hv hto⟩
    exact joinedIn_ball_sdiff_iff_of_homotopy_homeomorph D.isCompact_support
      E F h0 h1 hfixed hx.2 hy.2
      (hav ⟨hxD, hWext hx.1⟩) (hav ⟨hyD, hWext hy.1⟩)
  · intro v hv x hx hxcut
    obtain ⟨B, hB, hBconn, hBsub, hcover⟩ := hcutStar v hv
    obtain ⟨y, hy, hpath⟩ := exists_joinedIn_sphere_of_local_cover
      hB hBconn hBsub hcover hxcut (mem_closedBall.mp hx)
    have hyext : exterior y := by
      intro w hw hyw
      by_cases heq : v = w
      · subst w
        exact (mem_ball.mp hyw).ne (mem_sphere.mp hy)
      · exact Set.disjoint_left.mp (hdisj' v hv w hw heq)
          (sphere_subset_closedBall hy) (ball_subset_closedBall hyw)
    have hj := hpath.mono inter_subset_left
    have hyD : y ∉ D.support := fun hm => hj.target_mem ((hshared hyext).mp hm)
    let C := (⟨_, y, hyD, rfl⟩ : {C : Set ℂ | ∃ z ∉ D.support,
      connectedComponentIn D.supportᶜ z = C})
    have hyC : y ∈ (e C).val := (hmatch C y ⟨hyD, hyext⟩).mp (mem_connectedComponentIn hyD)
    obtain ⟨z, _, hz⟩ := (e C).property
    have heq : (e C).val = connectedComponentIn cuts.supportᶜ y :=
      hz.symm.trans (connectedComponentIn_eq (hz.symm ▸ hyC))
    exact ⟨y, hy, hyD, hpath, heq.trans hj.connectedComponentIn_eq.symm⟩

end Cslib.Complexity.Graph.ContinuousDrawing

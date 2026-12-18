/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Graph
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Geometry.Orthogonal.Macrocell
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import Mathlib.Data.List.GetD

/-!
# Grid drawings of Plesník gadgets

The drawings keep the vertex labels of the arc tables adapted from [Uljaj2026RollingDie].
The coordinates and spacing are original.

## Main definitions

* `ThreeOr.capDrawing` draws the clause of [Plesnik1979, Figure 2] with its return arc on the
  west boundary and its three bypass arcs open for the first relay column.
* `ExclusiveOr.slabDrawing` draws the XOR of [Plesnik1979, Figure 4] in a single relay lane.
  `ExclusiveOr.complementDrawing` draws the same patch at the two stations of a variable.
* `Crossover.drawing` draws the crossing patch of [Plesnik1979, Figure 5] as installed by
  `SlotGraph.crossed`, with four independent arcs at the boundary.

## Main results

The drawings are planar and their routes touch the attachment boundaries only at the listed
terminals. Finite contact checks certify intersections of full real segments.
-/

public section

namespace Cslib.Complexity.Plesnik

open Orthogonal

private def gadgetGraph (n : ℕ) (next : Fin n → List (Fin n)) : Graph :=
  ⟨List.range n, (List.finRange n).flatMap fun u => (next u).map fun v => (u.val, v.val)⟩

private theorem gadgetGraph_eq_listed {n : ℕ} (g : SlotGraph (Fin n)) :
    gadgetGraph n (fun u => ([false, true].filter (g.enabled u)).map (g.dest u)) =
      Layout.listed g := by
  simp only [gadgetGraph, Layout.listed, Layout.arcs, List.map_coe_finRange_eq_range,
    List.map_flatMap, List.map_map, Function.comp_def]

/-- The tile boundary before patching, with `k + 1` independent arcs.
Arc `i` goes from the even label `2 * i` to the next odd label in slot zero. -/
@[expose] def terminalArcs (k : ℕ) : SlotGraph (Fin (2 * k + 2)) where
  root := 0
  dest v _ := v + 1
  enabled v s := !s && v.val % 2 == 0

private def gadgetDrawing (G : Graph) (position : ℕ → Point) (route : ℕ × ℕ → Route) :
    Graph.OrthogonalDrawing :=
  ⟨G.vertices.map position, G.edges.map route⟩

private def reverseHeight (h : ℤ) (p : Point) : Point := (p.1, h - p.2)

private theorem vertical_contacts {d : Graph.OrthogonalDrawing} {k h : ℕ}
    (check : ∀ r ∈ d.routes, ∀ x ∈ ([0, 45] : List ℤ),
      routeContactCheck (d.positions.take k) r [(x, 0), (x, h)] = true)
    {r : Route} (hr : r ∈ d.routes) {x : ℤ} (hx : x = 0 ∨ x = 45)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hw : p ∈ Orthogonal.segment (x, 0) (x, h)) :
    ∃ q ∈ d.positions.take k, p = realPoint q := by
  have hx' : x ∈ ([0, 45] : List ℤ) := by simpa using hx
  exact routeContactCheck_sound (check r hr x hx') hp (by simpa only [support_pair] using hw)

private def sharedEnds (e f : ℕ × ℕ) : List ℕ :=
  [e.1, e.2].filter fun v => v == f.1 || v == f.2

private theorem mem_sharedEnds {v : ℕ} {e f : ℕ × ℕ} :
    v ∈ sharedEnds e f ↔ (v = e.1 ∨ v = e.2) ∧ (v = f.1 ∨ v = f.2) := by
  simp [sharedEnds]

private abbrev gadgetEdgeChecks (n : ℕ) (next : Fin n → List (Fin n))
    (position : ℕ → Point) (route : ℕ × ℕ → Route) : Prop :=
  let G := gadgetGraph n next
  ∀ i : Fin G.edges.length,
    let e := G.edges[i.val]
    e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (route e).head? = some (position e.1) ∧
      (route e).getLast? = some (position e.2) ∧ (route e).Nodup ∧
      (∀ p ∈ (route e).consecutivePairs,
        (p.1.1 = p.2.1 ∨ p.1.2 = p.2.2) ∧ p.1 ≠ p.2) ∧
      (∀ a ∈ (route e).consecutivePairs, ∀ b ∈ (route e).consecutivePairs, a ≠ b →
        segmentContactCheck (consecutiveContact a b) a.1 a.2 b.1 b.2 = true) ∧
      (∀ v : Fin n, v.val ≠ e.1 → v.val ≠ e.2 →
        routeContactCheck [] (route e) [position v.val] = true)

private abbrev gadgetPairChecks (n : ℕ) (next : Fin n → List (Fin n))
    (position : ℕ → Point) (route : ℕ × ℕ → Route) : Prop :=
  (gadgetGraph n next).edges.Pairwise fun e f =>
    routeContactCheck ((sharedEnds e f).map position) (route e) (route f) = true

private theorem gadget_planar (n : ℕ) (next : Fin n → List (Fin n))
    (position : ℕ → Point) (route : ℕ × ℕ → Route)
    (distinct : ((List.range n).map position).Nodup)
    (checkedEdge : gadgetEdgeChecks n next position route)
    (checkedPair : gadgetPairChecks n next position route) :
    Graph.IsPlanarOrthogonalDrawing (gadgetGraph n next)
      (gadgetDrawing (gadgetGraph n next) position route) := by
  let G := gadgetGraph n next
  let d := gadgetDrawing G position route
  have routes (i : ℕ) (hi : i < G.edges.length) : d.routes.getD i [] = route G.edges[i] := by
    rw [List.getD_eq_getElem _ _ (by simpa [d, gadgetDrawing] using hi)]
    simp only [d, gadgetDrawing, List.getElem_map]
  have positions (v : ℕ) (hv : v ∈ G.vertices) : Graph.drawingPosition G d v = position v := by
    have h := List.idxOf_lt_length_of_mem hv
    rw [Graph.drawingPosition, List.getD_eq_getElem _ _ (by simpa [d, gadgetDrawing] using h)]
    simp only [d, gadgetDrawing, List.getElem_map, List.getElem_idxOf]
  refine ⟨by simp [gadgetDrawing], by simp [gadgetDrawing],
    List.nodup_range, distinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨List.mem_range.mpr (checkedEdge ⟨i, hi⟩).1, List.mem_range.mpr (checkedEdge ⟨i, hi⟩).2.1⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact (checkedEdge ⟨i, hi⟩).2.2.1
  · intro i hi
    obtain ⟨ha, hb, _, hs, ht, _⟩ := checkedEdge ⟨i, hi⟩
    exact Or.inl ⟨by rw [routes i hi, positions _ (List.mem_range.mpr ha), hs],
      by rw [routes i hi, positions _ (List.mem_range.mpr hb), ht]⟩
  · intro i hi
    rw [routes i hi]
    obtain ⟨_, _, _, _, _, _, hu, _⟩ := checkedEdge ⟨i, hi⟩
    exact hu
  · intro i hi
    rw [routes i hi]
    obtain ⟨_, _, _, _, _, hn, _, hs, _⟩ := checkedEdge ⟨i, hi⟩
    exact isSimple_of_segmentContactCheck hn hs
  · intro i hi v hv hc
    obtain ⟨_, _, _, _, _, _, _, _, ha⟩ := checkedEdge ⟨i, hi⟩
    rw [routes i hi, positions _ hv] at hc
    by_contra! h
    exact not_mem_support_of_routeContactCheck (ha ⟨v, List.mem_range.mp hv⟩ h.1 h.2) hc
  · intro i hi j hj hne p hp hq
    have contact (k l : ℕ) (hk : k < G.edges.length) (hl : l < G.edges.length) (hkl : k < l)
        (hpk : p ∈ support (d.routes.getD k [])) (hpl : p ∈ support (d.routes.getD l [])) :
        ∃ v ∈ G.vertices, (v = G.edges[k].1 ∨ v = G.edges[k].2) ∧
          (v = G.edges[l].1 ∨ v = G.edges[l].2) ∧ p = realPoint (Graph.drawingPosition G d v) := by
      rw [routes k hk] at hpk
      rw [routes l hl] at hpl
      obtain ⟨ha, hb, _⟩ := checkedEdge ⟨k, hk⟩
      have h := List.pairwise_iff_getElem.mp checkedPair k l hk hl hkl
      obtain ⟨_, hp, heq⟩ := routeContactCheck_sound h hpk hpl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hvk, hvl⟩ := mem_sharedEnds.mp hv
      have hmem : v ∈ G.vertices :=
        hvk.elim (fun h => h ▸ List.mem_range.mpr ha) (fun h => h ▸ List.mem_range.mpr hb)
      exact ⟨v, hmem, hvk, hvl, heq.trans (congrArg realPoint (positions _ hmem).symm)⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact contact i j hi hj h hp hq
    · obtain ⟨v, hv, hvi, hvj, eq⟩ := contact j i hj hi h hq hp
      exact ⟨v, hv, hvj, hvi, eq⟩

private theorem gadget_planar_prodMap {f g : ℤ → ℤ} (hf : StrictMono f) (hg : StrictMono g)
    {n : ℕ} {next : Fin n → List (Fin n)} {pos : ℕ → Point} {route : ℕ × ℕ → Route}
    (distinct : ((List.range n).map pos).Nodup)
    (checkedEdge : gadgetEdgeChecks n next pos route)
    (checkedPair : gadgetPairChecks n next pos route) :
    Graph.IsPlanarOrthogonalDrawing (gadgetGraph n next)
      (gadgetDrawing (gadgetGraph n next) (Prod.map f g ∘ pos)
        (fun e => (route e).map (Prod.map f g))) := by
  let mapPoint := Prod.map f g
  have injective : Function.Injective mapPoint := hf.injective.prodMap hg.injective
  refine gadget_planar n next _ _ ?_ ?_ ?_
  · rw [← List.map_map]
    exact distinct.map injective
  · intro i
    obtain ⟨ha, hb, ne, hs, ht, nd, orth, simple, avoids⟩ := checkedEdge i
    let e := (gadgetGraph n next).edges[i.val]
    have pairs : ((route e).map mapPoint).consecutivePairs =
        (route e).consecutivePairs.map (Prod.map mapPoint mapPoint) :=
      List.consecutivePairs_map mapPoint (route e)
    refine ⟨ha, hb, ne, ?_, ?_, nd.map injective, ?_, ?_, ?_⟩
    · simp [List.head?_map, hs]
    · simp [List.getLast?_map, ht]
    · rw [pairs]
      rintro _ he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      rcases orth a ha with ⟨h | h, hne⟩
      · exact ⟨Or.inl (congrArg f h), injective.ne hne⟩
      · exact ⟨Or.inr (congrArg g h), injective.ne hne⟩
    · rw [pairs]
      intro p hp q hq hne
      obtain ⟨a, hasA, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, hasB, rfl⟩ := List.mem_map.mp hq
      have hcontact :
          consecutiveContact (Prod.map mapPoint mapPoint a) (Prod.map mapPoint mapPoint b) =
            (consecutiveContact a b).map mapPoint := by
        simp only [consecutiveContact, Prod.map_fst, Prod.map_snd, injective.eq_iff]
        split_ifs <;> rfl
      rw [hcontact]
      exact (segmentContactCheck_prodMap hf hg _ _ _ _ _).trans
        (simple a hasA b hasB (ne_of_apply_ne _ hne))
    · intro v hv hv'
      simpa only [List.map_nil, List.map_cons, Function.comp_apply,
        routeContactCheck_prodMap hf hg] using
          (routeContactCheck_prodMap hf hg [] (route e) [pos v.val]).trans (avoids v hv hv')
  · apply checkedPair.imp
    intro e e' h
    rw [← List.map_map, routeContactCheck_prodMap hf hg]
    exact h

namespace ExclusiveOr

private def slabSlotGraph :=
  ((Numbering.fin 4).sum (Numbering.fin 8)).renumber
    ((terminalArcs 1).xor (0, false) (2, false))

private def slabNext (v : Fin 12) : List (Fin 12) :=
  ([false, true].filter (slabSlotGraph.enabled v)).map (slabSlotGraph.dest v)

/-- The single XOR patch with one pair of terminals at each side of the column. -/
def slabGraph : Graph := gadgetGraph 12 slabNext

/-- The first four labels are the terminals and the last eight label the XOR ladder. -/
theorem slabGraph_vertices : slabGraph.vertices = List.range 12 := by
  simp [slabGraph, gadgetGraph]

/-- The XOR tile uses exactly the numbered slot rewrite, including its arc list order. -/
theorem slabGraph_eq_listed :
    slabGraph = Layout.listed (((Numbering.fin 4).sum (Numbering.fin 8)).renumber
      ((terminalArcs 1).xor (0, false) (2, false))) :=
  gadgetGraph_eq_listed slabSlotGraph

private def slabPosition (v : ℕ) : Point :=
  if h : v < 4 then ([(0, 8), (0, 11), (45, 11), (45, 8)] : List Point)[v]'h
  else
    let i := v - 4
    (if i < 4 then 21 else 24, (8 + i % 4 : ℕ))

private def slabRoute (e : ℕ × ℕ) : Route :=
  [slabPosition e.1, slabPosition e.2]

private def orientedSlabPosition (down : Bool) (v : ℕ) : Point :=
  if down then slabPosition v else reverseHeight 19 (slabPosition v)

private def orientedSlabRoute (down : Bool) (e : ℕ × ℕ) : Route :=
  if down then slabRoute e else (slabRoute e).map (reverseHeight 19)

/-- Every vertex of the slab template is incident to a template edge. -/
theorem slabGraph_incident :
    ∀ v ∈ slabGraph.vertices, ∃ e ∈ slabGraph.edges, v = e.1 ∨ v = e.2 := by
  decide +kernel

/-- The single patch in a relay lane of height 20, facing a downward or upward column. -/
def slabDrawing (down : Bool) : Graph.OrthogonalDrawing :=
  gadgetDrawing slabGraph (orientedSlabPosition down) (orientedSlabRoute down)

/-- The single patch is planar and fits in one column lane in either orientation. -/
theorem slabDrawing_planar (down : Bool) :
    Graph.IsPlanarOrthogonalDrawing slabGraph (slabDrawing down) ∧
    Graph.drawingFits (slabDrawing down) 45 19 := by
  cases down
  all_goals
    refine ⟨gadget_planar 12 slabNext _ _ ?_ ?_ ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold Graph.drawingFits
      decide +kernel

/-- Every new slab vertex lies strictly between the two terminal walls. -/
theorem slabDrawing_newPositions_between_walls (down : Bool) :
    ∀ p ∈ (slabDrawing down).positions.drop 4, 0 < p.1 ∧ p.1 < 45 := by
  cases down <;> decide +kernel

/-- The source pair lies at the left and the target pair at the right, in their directed order. -/
theorem slabDrawing_terminals (down : Bool) : (slabDrawing down).positions.take 4 =
    if down then [(0, 8), (0, 11), (45, 11), (45, 8)]
    else [(0, 11), (0, 8), (45, 8), (45, 11)] := by
  cases down <;> decide +kernel

/-- A route meets the full vertical side of its tile only at a terminal. -/
theorem slabDrawing_vertical_contacts (down : Bool) {r : Route}
    (hr : r ∈ (slabDrawing down).routes) {x : ℤ} (hx : x = 0 ∨ x = 45)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hw : p ∈ Orthogonal.segment (x, 0) (x, 19)) :
    ∃ q ∈ (slabDrawing down).positions.take 4, p = realPoint q :=
  vertical_contacts (by cases down <;> decide +kernel) hr hx hp hw

private def complementPosition (v : ℕ) : Point :=
  if v < 4 then (0, if v < 2 then (3 * v : ℕ) else (v + 2 : ℕ))
  else
    let i := v - 4
    (if i < 4 then 2 else 6, (i % 4 : ℕ))

private def complementRoute (e : ℕ × ℕ) : Route :=
  let a := complementPosition e.1
  let b := complementPosition e.2
  if e.1 = 2 then [a, (6, 4), b]
  else if e.2 = 3 then [a, (8, 0), (8, 5), b]
  else [a, b]

private def complementHeight (a b c d y : ℤ) : ℤ :=
  if y ≤ 2 then a + y else if y = 3 then b else if y = 4 then c else d + (y - 5)

private theorem complementHeight_strictMono {a b c d : ℤ} (hab : a + 2 < b)
    (hbc : b < c) (hcd : c < d) : StrictMono (complementHeight a b c d) := by
  intro x y h
  dsimp [complementHeight]
  split_ifs <;> omega

private def placeComplement (x a b c d : ℤ) : Point → Point :=
  Prod.map (x + ·) (complementHeight a b c d)

/-- Draw the single XOR with all four terminals on the west boundary. From bottom to top,
they are the source and target of the first arc, then the source and target of the second. -/
def complementDrawing (x a b c d : ℤ) : Graph.OrthogonalDrawing :=
  gadgetDrawing slabGraph (placeComplement x a b c d ∘ complementPosition)
    (fun e => (complementRoute e).map (placeComplement x a b c d))

/-- The four terminals determine a planar drawing when the first two allow room for the rungs. -/
theorem complementDrawing_planar {x a b c d : ℤ} (hab : a + 2 < b)
    (hbc : b < c) (hcd : c < d) :
    Graph.IsPlanarOrthogonalDrawing slabGraph (complementDrawing x a b c d) := by
  refine gadget_planar_prodMap (f := (x + ·)) (fun _ _ h => add_lt_add_right h x)
    (complementHeight_strictMono hab hbc hcd) (next := slabNext)
    (pos := complementPosition) (route := complementRoute) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The four old vertices appear first, in port order. -/
theorem complementDrawing_terminals (x a b c d : ℤ) :
    (complementDrawing x a b c d).positions.take 4 =
      [(x, a), (x, b), (x, c), (x, d)] := by
  simp [complementDrawing, gadgetDrawing, slabGraph, gadgetGraph, List.range_succ,
    placeComplement, complementPosition, complementHeight]

private def complementTemplate : Graph.OrthogonalDrawing :=
  gadgetDrawing slabGraph complementPosition complementRoute

private theorem complementTemplate_fits : Graph.drawingFits complementTemplate 8 5 := by
  unfold Graph.drawingFits
  decide +kernel

private theorem complementDrawing_map (x a b c d : ℤ) :
    let f := placeComplement x a b c d
    complementDrawing x a b c d =
      ⟨complementTemplate.positions.map f, complementTemplate.routes.map (List.map f)⟩ := by
  simp [complementDrawing, complementTemplate, gadgetDrawing, List.map_map, Function.comp_def]

/-- The new complement vertices lie strictly east of the terminal wall. -/
theorem complementDrawing_newPositions_east (x a b c d : ℤ) {p : Point}
    (hp : p ∈ (complementDrawing x a b c d).positions.drop 4) : x < p.1 := by
  simp only [complementDrawing_map, ← List.map_drop] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have east : ∀ q ∈ complementTemplate.positions.drop 4, 0 < q.1 := by decide +kernel
  exact lt_add_of_pos_right x (east q hq)

private theorem complementPoint_bounds {x a b c d : ℤ} (hab : a + 2 < b) (hbc : b < c)
    (hcd : c < d) {z : Point} (hx : 0 ≤ z.1) (hx' : z.1 ≤ 8) (hy : 0 ≤ z.2) (hy' : z.2 ≤ 5) :
    realPoint (placeComplement x a b c d z) ∈
      Set.Icc (x : ℝ) ((x : ℝ) + 8) ×ˢ Set.Icc (a : ℝ) (d : ℝ) := by
  have mono := (complementHeight_strictMono hab hbc hcd).monotone
  have hzero : complementHeight a b c d 0 = a := by simp [complementHeight]
  have hfive : complementHeight a b c d 5 = d := by norm_num [complementHeight]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (x : ℝ) ≤ ((x + z.1 : ℤ) : ℝ)
    exact_mod_cast (show x ≤ x + z.1 by omega)
  · change ((x + z.1 : ℤ) : ℝ) ≤ (x : ℝ) + 8
    exact_mod_cast (show x + z.1 ≤ x + 8 by omega)
  · change (a : ℝ) ≤ (complementHeight a b c d z.2 : ℝ)
    exact_mod_cast (hzero ▸ mono hy)
  · change (complementHeight a b c d z.2 : ℝ) ≤ (d : ℝ)
    exact_mod_cast (hfive ▸ mono hy')

/-- Every displayed vertex of the complement tile stays between the outer ports, within
eight columns east of the station rail. -/
theorem complementDrawing_position_bounds {x a b c d : ℤ} (hab : a + 2 < b)
    (hbc : b < c) (hcd : c < d) {p : Point}
    (hp : p ∈ (complementDrawing x a b c d).positions) :
    realPoint p ∈ Set.Icc (x : ℝ) ((x : ℝ) + 8) ×ˢ Set.Icc (a : ℝ) (d : ℝ) := by
  rw [complementDrawing_map] at hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hx, hx', hy, hy'⟩ := complementTemplate_fits.1 z hz
  exact complementPoint_bounds hab hbc hcd hx hx' hy hy'

/-- A route of the complement tile stays in an eight-column band between the outer ports. -/
theorem complementDrawing_route_bounds {x a b c d : ℤ} (hab : a + 2 < b)
    (hbc : b < c) (hcd : c < d) {r : Route} (hr : r ∈ (complementDrawing x a b c d).routes) :
    support r ⊆ Set.Icc (x : ℝ) ((x : ℝ) + 8) ×ˢ Set.Icc (a : ℝ) (d : ℝ) := by
  rw [complementDrawing_map] at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  apply support_subset_rectangle
  intro p hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hx, hx', hy, hy'⟩ := complementTemplate_fits.2 q hq z hz
  exact complementPoint_bounds hab hbc hcd hx hx' hy hy'

/-- The west boundary of the complement tile is touched only at its four terminal vertices. -/
theorem complementDrawing_west_contact {x a b c d : ℤ} (hab : a + 2 < b)
    (hbc : b < c) (hcd : c < d) {r : Route} (hr : r ∈ (complementDrawing x a b c d).routes)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hpx : p.1 = (x : ℝ)) :
    ∃ q ∈ (complementDrawing x a b c d).positions.take 4, p = realPoint q := by
  have hb := (complementDrawing_route_bounds hab hbc hcd hr hp).2
  have wall : p ∈ support [(x, a), (x, d)] := by
    have had : (a : ℝ) ≤ d := by exact_mod_cast (show a ≤ d by omega)
    simpa only [support_pair, Orthogonal.segment, realPoint, mem_vertical, Set.uIcc_of_le had,
      hpx, true_and] using hb
  rw [complementDrawing_map] at hr ⊢
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  rw [← List.map_take]
  have checked : ∀ z ∈ complementTemplate.routes,
      routeContactCheck (complementTemplate.positions.take 4) z [(0, 0), (0, 5)] = true := by
    decide +kernel
  have h := (routeContactCheck_prodMap (f := (x + ·)) (fun _ _ h => add_lt_add_right h x)
    (complementHeight_strictMono hab hbc hcd) _ q [(0, 0), (0, 5)]).trans (checked q hq)
  have hw : ([(0, 0), (0, 5)] : Route).map (placeComplement x a b c d) =
      [(x, a), (x, d)] := by norm_num [placeComplement, complementHeight]
  exact routeContactCheck_sound (hw ▸ h) hp wall

end ExclusiveOr

namespace ThreeOr

/-- The clause adjacency lists after opening the three bypass arcs, in slot order.
The outgoing bridge at the exit belongs to the host cycle. -/
@[expose] def capNext (u : Fin 24) : List (Fin 24) :=
  ([false, true].filter fun b => u != clauseStation.exit && clauseStation.enabled u b &&
    (b || (List.finRange 3).all (fun i => u != site i))).map (clauseStation.dest u)

/-- The clause with its three bypass arcs opened for the first relay column. -/
def capGraph : Graph := gadgetGraph 24 capNext

/-- The clause cap retains all 24 station labels in order. -/
theorem capGraph_vertices : capGraph.vertices = List.range 24 := by simp [capGraph, gadgetGraph]

/-- The clause cap lists each remaining slot in source order and then slot order. -/
theorem capGraph_edges : capGraph.edges =
    (List.finRange 24).flatMap fun u => (capNext u).map fun v => (u.val, v.val) := by
  simp [capGraph, gadgetGraph]

/-- The remaining arcs are exactly the station's internal slots except its bypass slots. -/
theorem mem_capNext_iff (u v : Fin 24) :
    v ∈ capNext u ↔ u ≠ clauseStation.exit ∧
      ∃ b : Bool, clauseStation.enabled u b = true ∧ clauseStation.dest u b = v ∧
        (b = true ∨ ∀ i : Fin 3, u ≠ site i) := by
  revert u v
  decide +kernel

private def capPosition (v : ℕ) : Point :=
  let offset := v % 8
  (4 - (offset / 2 : ℕ), (20 * (v / 8) + 8 + 3 * (offset % 2) : ℕ))

private def capRoute (e : ℕ × ℕ) : Route :=
  if e = (6, 23) then [capPosition 6, (0, 8), (0, 51), capPosition 23]
  else [capPosition e.1, capPosition e.2]

/-- The clause drawing with one of its literal pairs aligned to each of three relay lanes. -/
def capDrawing : Graph.OrthogonalDrawing := gadgetDrawing capGraph capPosition capRoute

/-- The first position is the host entry of the clause cap. -/
theorem capDrawing_entry : capDrawing.positions[0]? = some (4, 8) := by decide +kernel

/-- Vertex 17 is the host exit of the clause cap. -/
theorem capDrawing_exit : capDrawing.positions[17]? = some (4, 51) := by decide +kernel

/-- The opened clause fits in a three-lane rectangle for the left end of the relay array. -/
theorem capDrawing_planar : Graph.IsPlanarOrthogonalDrawing capGraph capDrawing ∧
    Graph.drawingFits capDrawing 4 59 := by
  refine ⟨gadget_planar 24 capNext capPosition capRoute ?_ ?_ ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Graph.drawingFits
    decide +kernel

/-- The opened clause routes stay between the entry and exit heights. -/
theorem capDrawing_route_heights :
    ∀ r ∈ capDrawing.routes, ∀ p ∈ r, 8 ≤ p.2 ∧ p.2 ≤ 51 := by
  decide +kernel

/-- Either endpoint of an opened clause bypass, in its literal's relay lane. -/
@[expose] def capPin (i : Fin 3) (upper : Bool) : Point :=
  (4, (20 * i.val + if upper then 11 else 8 : ℕ))

/-- The port coordinates are the actual positions of the bypass vertices. -/
theorem capPin_position (i : Fin 3) (upper : Bool) :
    Graph.drawingPosition capGraph capDrawing
      ((site i).val + (if upper then 1 else 0)) = capPin i upper := by
  revert i upper
  decide +kernel

/-- A horizontal attachment from a clause terminal is isolated from all clause routes
except at that same terminal. -/
theorem capDrawing_attachment_contact (i : Fin 3) (upper : Bool)
    {r : Route} (hr : r ∈ capDrawing.routes) {p : ℝ × ℝ} (hp : p ∈ support r)
    (hq : p ∈ Orthogonal.segment (capPin i upper) (capPin i upper + (1, 0))) :
    p = realPoint (capPin i upper) := by
  have hx := (support_bounds_of_points (capDrawing_planar.2.2 r hr) hp).2.1
  obtain ⟨hw, hy⟩ := mem_segment_bounds hq
  simp only [capPin, Prod.mk_add_mk, Int.reduceAdd, add_zero, Int.cast_ofNat,
    Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5), Set.mem_Icc,
    Set.uIcc_self, Set.mem_singleton_iff] at hw hy
  exact Prod.ext (le_antisymm hx hw.1) hy

end ThreeOr

namespace Crossover

open SlotGraph

private def indexed :=
  (Numbering.expandedNumbering (((Numbering.fin 8).sum (Numbering.fin 8)).sum
    Numbering.fourPairs) 5).renumber
      (crossed (terminalArcs 3) ((0, false), (2, false)) ((4, false), (6, false)))

private def next (v : Fin 64) : List (Fin 64) :=
  ([false, true].filter (indexed.enabled v)).map (indexed.dest v)

/-- The actual crossing patch installed between four separate directed arcs. -/
def graph : Graph := gadgetGraph 64 next

/-- The first eight labels are the terminals and the last 56 label the crossing patch. -/
theorem graph_vertices : graph.vertices = List.range 64 := by simp [graph, gadgetGraph]

/-- Every vertex of the crossover template is incident to a template edge. -/
theorem graph_incident :
    ∀ v ∈ graph.vertices, ∃ e ∈ graph.edges, v = e.1 ∨ v = e.2 := by
  decide +kernel

/-- The crossover tile uses the numbered crossing patch, retaining its arc list order. -/
theorem graph_eq_listed :
    graph = Layout.listed ((Numbering.expandedNumbering (((Numbering.fin 8).sum
      (Numbering.fin 8)).sum Numbering.fourPairs) 5).renumber
        (crossed (terminalArcs 3) ((0, false), (2, false)) ((4, false), (6, false)))) :=
  gadgetGraph_eq_listed indexed

private def innerPosition (v : ℕ) : Point :=
  if v < 16 then
    let i := v - 8
    ((6 + 4 * (i % 4) : ℕ), if i < 4 then 8 else 1)
  else if v < 24 then
    let i := (v - 16) / 2
    let finish := v % 2
    ((6 + 4 * i : ℕ), if i % 2 = finish then 6 else 3)
  else
    let strip := (v - 24) / 8
    let side := (v - 24) / 4 % 2
    let level := (v - 24) % 4
    ((3 + 4 * strip + 2 * side : ℕ), if strip % 2 = 0 then (3 + level : ℕ) else 6 - (level : ℕ))

private def leftSourcesPosition (v : ℕ) : Point :=
  if h : v < 8 then
    ([(-5, 23), (-5, 26), (40, 6), (40, 3), (-5, 3), (-5, 6), (40, 26), (40, 23)] :
      List Point)[v]'h + (5, 5)
  else innerPosition v + (5, 5)

private def leftSourcesRoute (e : ℕ × ℕ) : Route :=
  match e with
    | (0, _) => [(0, 28), (11, 28), (11, 13)]
    | (_, 1) => [(23, 13), (23, 31), (0, 31)]
    | (2, _) => [(45, 11), (37, 11), (37, 3), (23, 3), (23, 6)]
    | (_, 3) => [(11, 6), (11, 1), (40, 1), (40, 8), (45, 8)]
    | (6, _) => [(45, 31), (31, 31), (31, 11), (26, 11)]
    | (_, 7) => [(26, 8), (34, 8), (34, 28), (45, 28)]
    | _ => [leftSourcesPosition e.1, leftSourcesPosition e.2]

private def alternatingPosition (v : ℕ) : Point :=
  if h : v < 8 then
    ([(0, 8), (0, 11), (45, 31), (45, 28), (45, 11), (45, 8), (0, 28), (0, 31)] :
      List Point)[v]'h
  else (27 - (innerPosition v).2, 5 + (innerPosition v).1)

private def alternatingRoute (e : ℕ × ℕ) : Route :=
  match e with
  | (0, _) => [(0, 8), (16, 8), (16, 11), (19, 11)]
  | (_, 1) => [(19, 23), (14, 23), (14, 11), (0, 11)]
  | (2, _) => [(45, 31), (31, 31), (31, 23), (26, 23)]
  | (_, 3) => [(26, 11), (34, 11), (34, 28), (45, 28)]
  | (4, _) => [(45, 11), (37, 11), (37, 3), (24, 3), (24, 8)]
  | (_, 5) => [(21, 8), (21, 1), (40, 1), (40, 8), (45, 8)]
  | (6, _) => [(0, 28), (14, 28), (14, 30), (21, 30), (21, 26)]
  | (_, 7) => [(24, 26), (24, 32), (13, 32), (13, 31), (0, 31)]
  | _ => [alternatingPosition e.1, alternatingPosition e.2]

private def position (down : Bool) (v : ℕ) : Point :=
  if down then alternatingPosition v else reverseHeight 39 (leftSourcesPosition v)

private def route (down : Bool) (e : ℕ × ℕ) : Route :=
  if down then alternatingRoute e else (leftSourcesRoute e).map (reverseHeight 39)

/-- Draw the crossing for the port order of a downward or upward relay column. The downward
column reverses the second coupling, as in `Layout.pieceOp`. -/
def drawing (down : Bool) : Graph.OrthogonalDrawing :=
  gadgetDrawing graph (position down) (route down)

/-- The crossing fits in two consecutive lanes in either column orientation. -/
theorem drawing_planar (down : Bool) : Graph.IsPlanarOrthogonalDrawing graph (drawing down) ∧
    Graph.drawingFits (drawing down) 45 39 := by
  cases down
  all_goals
    refine ⟨gadget_planar 64 next _ _ ?_ ?_ ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold Graph.drawingFits
      decide +kernel

/-- The two lane pairs change order across the patch. The order within each pair follows the
column's orientation, including the reversed second coupling in a downward column. -/
theorem drawing_terminals (down : Bool) : (drawing down).positions.take 8 =
    if down then [(0, 8), (0, 11), (45, 31), (45, 28), (45, 11), (45, 8), (0, 28), (0, 31)]
    else [(0, 11), (0, 8), (45, 28), (45, 31), (0, 31), (0, 28), (45, 8), (45, 11)] := by
  cases down <;> decide +kernel

/-- A route meets the full vertical side of the crossing only at a terminal. -/
theorem drawing_vertical_contacts (down : Bool) {r : Route}
    (hr : r ∈ (drawing down).routes) {x : ℤ} (hx : x = 0 ∨ x = 45)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hw : p ∈ Orthogonal.segment (x, 0) (x, 39)) :
    ∃ q ∈ (drawing down).positions.take 8, p = realPoint q :=
  vertical_contacts (by cases down <;> decide +kernel) hr hx hp hw

end Crossover

end Cslib.Complexity.Plesnik

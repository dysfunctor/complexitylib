/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.Fin.Order
import CslibFrontier.Tactic.LinarithCast

/-!
# Single-segment polygonal routes

The one-segment constructor and simplicity criterion connect finite route data to
Mathlib's actual real affine segment. In particular a one-segment loop is not simple.

Both end tags refer to the literal orientation from the first named point to the second.

Translation acts on every listed point and every actual segment, preserves the route
parameter and its two ends, and leaves outgoing germs unchanged.

Reversal retains the finite listed chain and reverses its point indices. It preserves
its entire continuous support and simplicity, including permitted closed-endpoint
identification. The actual segment parameter map is `(i.rev, 1-t)` for every real `t`.
Outgoing germs swap end tags without an extra sign.

The factor-first constructor retains every listed node and its index. Multiplication
commutes with actual affine evaluation for ALL real parameters; for a nonzero factor it
preserves continuum simplicity, including the two-end identification of a closed route.

`mulComplex` and `support_mulComplex` are extracted once from the positioned-embedding
necessity construction. The low API is also used by actual conjugated vertex transport.
This is original finite geometry, not an arbitrary affine-map or ambient-extension framework.

A finite set of real coordinate levels cuts a segment at distinct strict interior parameters.
The sorted parameter list also includes the endpoints. Its consecutive closed intervals cover
the original segment, and no level lies strictly between their endpoint coordinates. A map
that preserves affine interpolation on each such region therefore preserves interpolation
on every piece. Plateau shear uses the imaginary coordinate; frozen-reference compression
uses the real coordinate.

## Main definitions

* `Cslib.Polygonal.Route.reverse`: reversal of the existing finite indexed route.

## Main results

* `Cslib.Polygonal.Route.support_line`: a one-segment route has exactly the actual real segment
  as its continuous support.
* `Cslib.Polygonal.Route.translate_line`: literal translation of a single cut line.
* `Cslib.Polygonal.Route.support_translate`: the full translated support is the translated image.
* `Cslib.Polygonal.Route.eval_reverse`: actual affine parameter reversal.
* `Cslib.Polygonal.Route.position_reverse`: exact reversal of the global chain parameter.
* `Cslib.Polygonal.Route.endpoint_reverse`: endpoints swap their Boolean end tags.
* `Cslib.Polygonal.Route.germ_reverse`: actual outgoing germs swap their end tags.
* `Cslib.Polygonal.Route.reverse_reverse`: reversal is an involution.
* `Cslib.Polygonal.Route.support_reverse`: every actual support point is preserved.
* `Cslib.Polygonal.Route.IsSimple.reverse`: simplicity, with closed ends admitted, is preserved.
* `Cslib.Polygonal.Route.reverse_line`: reversal of a single segment is literally a single segment.

This graph-free API supplies source orientation for reference detour placement. The global
objectives of #3091 are complete: polygonal Hanani–Tutte is
`Cslib.Complexity.Graph.PolygonalDrawing.HasRegularContacts.exists_embedding_of_evenCrossings`
and the planar Boolean CSP dichotomy is `Cslib.Complexity.OrderedPolygonalCSPSAT.dichotomy`.

## Interface laws

* `mulComplex`, `eval_mulComplex`, `endpoint_mulComplex`, `germ_mulComplex`.
* `support_mulComplex`: actual full support image, without a nonzero-factor premise.
* `IsSimple.mulComplex`: nonzero multiplication preserves the actual route model.
-/

public section

namespace Cslib.Polygonal.Route

/-- One actual real planar segment, including its two distinct parameter ends. -/
@[expose] def line (a b : ℂ) : Route where
  bends := 0
  point := fun i => if i = 0 then a else b

/-- The first end of a single-segment route. -/
@[simp] theorem start_line (a b : ℂ) : (line a b).start = a := rfl

/-- The last end of a single-segment route. -/
@[simp] theorem finish_line (a b : ℂ) : (line a b).finish = b := rfl

/-- Evaluating the single-segment route is Mathlib's full real affine interpolation. -/
theorem eval_line (a b : ℂ) (i : Fin (line a b).segments) (t : ℝ) :
    (line a b).eval i t = AffineMap.lineMap a b t :=
  (Subsingleton.elim (α := Fin 1) i 0) ▸ rfl

/-- The full continuous support of a single-segment route is its actual real segment. -/
theorem support_line (a b : ℂ) : (line a b).support = segment ℝ a b := Set.ext fun z => by
  simp only [(Route.line a b).mem_support_iff, segment_eq_image_lineMap, Set.mem_image, eval_line]
  exact ⟨fun ⟨_, t, ht, h⟩ => ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨0, t, ht, h⟩⟩

/-- A segment joining distinct points is a simple polygonal route. -/
theorem isSimple_line {a b : ℂ} (hab : a ≠ b) : (line a b).IsSimple :=
  fun i j _ _ _ _ heq => .inl <|
    Subsingleton.elim (α := Fin 1) i j ▸
      congrArg _ (AffineMap.lineMap_injective ℝ hab (by simpa only [eval_line] using heq))

/-- Nondegeneracy is necessary as well as sufficient, even if a route is allowed to close. -/
theorem isSimple_line_iff (a b : ℂ) : (line a b).IsSimple ↔ a ≠ b :=
  ⟨fun h => h.segment_ne 0, isSimple_line⟩

end Cslib.Polygonal.Route

/-! ### Ends and outgoing germs of a single planar segment -/

namespace Cslib.Polygonal.Route

/-- A single segment reaches its tagged end exactly at the corresponding unit time. -/
theorem atEnd_line_iff (a b : ℂ) (i : Fin (line a b).segments) (t : ℝ) (side : Bool) :
    (line a b).AtEnd i t side ↔ t = if side then 1 else 0 := by
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  cases side <;> simp [AtEnd, position, line, segments]

/-- The two outgoing germs of a single segment retain their opposite orientations. -/
theorem germ_line (a b : ℂ) (side : Bool) :
    (line a b).germ side = if side then a - b else b - a := by
  cases side <;> rfl

end Cslib.Polygonal.Route

/-! ### Translating finite polygonal routes -/

namespace Cslib.Polygonal.Route

/-- Translate every point of a finite polygonal route by the same plane vector. -/
@[expose] def translate (p : Route) (z : ℂ) : Route where
  bends := p.bends
  point := fun i => z + p.point i

/-- Translation commutes with the actual affine segment evaluation. -/
@[simp] theorem eval_translate (p : Route) (z : ℂ) (i : Fin p.segments) (t : ℝ) :
    (p.translate z).eval i t = z + p.eval i t := by
  simp only [eval, translate, AffineMap.lineMap_apply_module', add_sub_add_left_eq_sub]
  ac_rfl

/-- Translation moves either endpoint by the same plane vector. -/
@[simp] theorem endpoint_translate (p : Route) (z : ℂ) (b : Bool) :
    (p.translate z).endpoint b = z + p.endpoint b := by
  cases b <;> rfl

/-- Translation preserves the actual outgoing end vectors, including both loop ends. -/
@[simp] theorem germ_translate (p : Route) (z : ℂ) (b : Bool) :
    (p.translate z).germ b = p.germ b := by
  cases b <;> simp only [germ, translate, start, finish, Bool.false_eq_true, ↓reduceIte,
    add_sub_add_left_eq_sub]
  rfl

/-- Translating a literal one-segment cut retains that one-segment representation. -/
theorem translate_line (a b z : ℂ) :
    (line a b).translate z = line (z + a) (z + b) :=
  congrArg (Route.mk 0) <| funext fun i => by fin_cases i <;> rfl

private theorem support_affineMap (p : Route) (f : ℂ →ᵃ[ℝ] ℂ) :
    (Route.mk p.bends (fun i => f (p.point i))).support = f '' p.support :=
  (Set.iUnion_congr fun _ => (image_segment ℝ f _ _).symm).trans (Set.image_iUnion).symm

/-- Translation carries the entire continuous support to its translated image. -/
theorem support_translate (p : Route) (z : ℂ) :
    (p.translate z).support = (fun w => z + w) '' p.support :=
  support_affineMap p (AffineMap.const ℝ ℂ z + AffineMap.id ℝ ℂ)

/-- Translating a simple route preserves simplicity at every real segment parameter. -/
theorem IsSimple.translate {p : Route} (hp : p.IsSimple) (z : ℂ) :
    (p.translate z).IsSimple := fun i j s t hs ht heq =>
  hp i j s t hs ht (add_left_cancel ((eval_translate p z i s).symm.trans
    (heq.trans (eval_translate p z j t))))

end Cslib.Polygonal.Route

/-! ### Reversing indexed polygonal routes -/

namespace Cslib.Polygonal.Route

/-- Reverse all listed points, retaining the same number of bends and actual segments. -/
@[expose] def reverse (p : Route) : Route where
  bends := p.bends
  point := fun i => p.point i.rev

/-- Reversing twice gives the original finite route, not merely its support. -/
@[simp] theorem reverse_reverse (p : Route) : p.reverse.reverse = p := by
  cases p
  simp only [reverse, Fin.rev_rev]

/-- Reversal swaps endpoints with the opposite original end tag. -/
@[simp] theorem endpoint_reverse (p : Route) (b : Bool) :
    p.reverse.endpoint b = p.endpoint (!b) := by
  cases b
  · exact congrArg p.point (Fin.rev_zero (n := p.bends + 1))
  · simp [reverse, endpoint, start, finish, segments, Fin.rev_last]

/-- Outgoing germs swap their tags. Both definitions already point into the route,
so no extra negation is introduced, even at the two ends of a closed route. -/
@[simp] theorem germ_reverse (p : Route) (b : Bool) :
    p.reverse.germ b = p.germ (!b) := by
  cases b
  · change p.point (0 : Fin (p.bends + 1)).succ.rev - p.point (0 : Fin (p.bends + 1 + 1)).rev =
      p.point (Fin.last p.bends).castSucc - p.point (Fin.last (p.bends + 1))
    rw [Fin.rev_succ, Fin.rev_zero, Fin.rev_zero]
  · simp [reverse, germ, start, finish, segments, Fin.rev_last, Fin.rev_castSucc]

/-- Every actual reversed segment is the original segment with complementary real time.
The equation holds for all real parameters, including outside the unit interval. -/
theorem eval_reverse (p : Route) (i : Fin p.reverse.segments) (t : ℝ) :
    p.reverse.eval i t = p.eval i.rev (1 - t) := by
  change AffineMap.lineMap (p.point i.castSucc.rev) (p.point i.succ.rev) t =
    AffineMap.lineMap (p.point i.rev.castSucc) (p.point i.rev.succ) (1 - t)
  rw [Fin.rev_castSucc, Fin.rev_succ, AffineMap.lineMap_apply_one_sub]

/-- Global chain positions sum to the number of segments under the actual parameter map. -/
theorem position_reverse (p : Route) (i : Fin p.reverse.segments) (t : ℝ) :
    p.reverse.position i t = (p.segments : ℝ) - p.position i.rev (1 - t) := by
  change Fin (p.bends + 1) at i
  change (i.val : ℝ) + t = ((p.bends + 1 : ℕ) : ℝ) - ((i.rev.val : ℝ) + (1 - t))
  simp only [Nat.cast_add, Nat.cast_one]
  cast_linarith [Fin.add_rev_cast i]

private theorem atEnd_reverse (p : Route) (i : Fin p.reverse.segments) (t : ℝ) (b : Bool) :
    p.reverse.AtEnd i t b ↔ p.AtEnd i.rev (1 - t) (!b) := by
  change (p.reverse.position i t = if b then (p.segments : ℝ) else 0) ↔ _
  rw [position_reverse]
  cases b <;> simp only [AtEnd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- Reversal preserves the full continuum of actual support points. -/
@[simp] theorem support_reverse (p : Route) : p.reverse.support = p.support :=
  have sub (r : Route) : r.reverse.support ⊆ r.support := fun z hz =>
    let ⟨i, t, ht, heq⟩ := (r.reverse.mem_support_iff z).mp hz
    (r.mem_support_iff z).mpr
      ⟨i.rev, 1 - t, Set.Icc.one_sub_mem ht, (eval_reverse r i t).symm.trans heq⟩
  Set.Subset.antisymm (sub p) (by simpa only [reverse_reverse] using sub p.reverse)

/-- Reversal preserves simplicity without excluding the permitted identification of the
two ends of a closed route. Both closing alternatives are swapped by the end-tag map. -/
theorem IsSimple.reverse {p : Route} (hp : p.IsSimple) : p.reverse.IsSimple :=
  fun i j s t hs ht heq =>
    (hp i.rev j.rev (1 - s) (1 - t) (Set.Icc.one_sub_mem hs) (Set.Icc.one_sub_mem ht)
      (by simpa only [eval_reverse] using heq)).imp
      (fun h => by rw [position_reverse, position_reverse, h])
      (Or.symm ∘ Or.imp
        (And.imp (atEnd_reverse p i s true).mpr (atEnd_reverse p j t false).mpr)
        (And.imp (atEnd_reverse p i s false).mpr (atEnd_reverse p j t true).mpr))

/-- A reversed one-segment route is literally the one-segment route with swapped ends. -/
@[simp] theorem reverse_line (a b : ℂ) : (line a b).reverse = line b a :=
  congrArg (Route.mk 0) <| funext fun i => by fin_cases i <;> rfl

end Cslib.Polygonal.Route

/-! ### Complex multiplication of indexed polygonal routes -/

namespace Cslib.Polygonal.Route

/-- Multiply every listed node by the complex factor, retaining bends and source indices.
The explicit factor-first order is intentional. Zero factors remain admitted route data. -/
@[expose] def mulComplex (u : ℂ) (p : Route) : Route where
  bends := p.bends
  point := fun k => u * p.point k

/-- Full real affine evaluation commutes with complex multiplication. -/
theorem eval_mulComplex (u : ℂ) (p : Route) (i : Fin p.segments) (t : ℝ) :
    (mulComplex u p).eval i t = u * p.eval i t :=
  (((LinearMap.mulLeft ℂ u).restrictScalars ℝ).toAffineMap.apply_lineMap _ _ t).symm

/-- Multiplication preserves either literal end tag, including both ends of a loop. -/
theorem endpoint_mulComplex (u : ℂ) (p : Route) (b : Bool) :
    (mulComplex u p).endpoint b = u * p.endpoint b := by
  cases b <;> rfl

/-- Outgoing germs are multiplied, without swapping their tags or adding a sign. -/
theorem germ_mulComplex (u : ℂ) (p : Route) (b : Bool) :
    (mulComplex u p).germ b = u * p.germ b := by
  cases b <;> simp only [germ, start, finish, mulComplex, Bool.false_eq_true, ↓reduceIte, mul_sub]
  rfl

/-- Complex multiplication carries the complete continuous support to its image,
including degenerate or closed routes and the zero factor. -/
theorem support_mulComplex (u : ℂ) (p : Route) :
    (mulComplex u p).support = (fun z => u * z) '' p.support :=
  support_affineMap p ((LinearMap.mulLeft ℂ u).restrictScalars ℝ).toAffineMap

/-- Nonzero complex multiplication preserves actual simplicity and both closed-end alternatives. -/
theorem IsSimple.mulComplex {p : Route} (hp : p.IsSimple) {u : ℂ} (hu : u ≠ 0) :
    (mulComplex u p).IsSimple := fun i j s t hs ht he =>
  hp i j s t hs ht (mul_left_cancel₀ hu
    ((eval_mulComplex u p i s).symm.trans (he.trans (eval_mulComplex u p j t))))

end Cslib.Polygonal.Route

/-! ### Splitting segments at coordinate levels -/

namespace Cslib.Polygonal

/-- Strict interior parameters where the affine coordinate from `a` to `b` reaches a level.
A constant coordinate contributes no cuts, even if it lies at a declared level. -/
@[expose] noncomputable def segmentInteriorCuts (levels : Finset ℝ) (a b : ℝ) : Finset ℝ :=
  if b = a then ∅ else
    (levels.image fun y => (y - a) / (b - a)).filter fun t => 0 < t ∧ t < 1

/-- There are at most as many strict interior parameters as supplied coordinate levels. -/
theorem segmentInteriorCuts_card_le (levels : Finset ℝ) (a b : ℝ) :
    (segmentInteriorCuts levels a b).card ≤ levels.card := by
  unfold segmentInteriorCuts
  split_ifs
  exacts [Nat.zero_le _, (Finset.card_filter_le _ _).trans Finset.card_image_le]

/-- The strictly increasing list of interior cut parameters together with 0 and 1. -/
noncomputable def segmentCuts (levels : Finset ℝ) (a b : ℝ) : List ℝ :=
  (insert 0 (insert 1 (segmentInteriorCuts levels a b))).sort

private theorem segmentInteriorCuts_mem_Ioo {levels : Finset ℝ} {a b : ℝ} {t : ℝ}
    (ht : t ∈ segmentInteriorCuts levels a b) : t ∈ Set.Ioo 0 1 := by
  unfold segmentInteriorCuts at ht
  split_ifs at ht
  exacts [(Finset.notMem_empty t ht).elim, (Finset.mem_filter.mp ht).2]

/-- Membership splits into the two endpoints and the strict interior parameters. -/
theorem mem_segmentCuts {levels : Finset ℝ} {a b : ℝ} {t : ℝ} :
    t ∈ segmentCuts levels a b ↔ t = 0 ∨ t = 1 ∨ t ∈ segmentInteriorCuts levels a b := by
  simp only [segmentCuts, Finset.mem_sort, Finset.mem_insert]

/-- All listed parameters lie in the closed unit interval. -/
theorem segmentCuts_mem_Icc {levels : Finset ℝ} {a b : ℝ} {t : ℝ}
    (ht : t ∈ segmentCuts levels a b) : t ∈ Set.Icc 0 1 :=
  (mem_segmentCuts.mp ht).elim (fun h => h.symm ▸ ⟨le_rfl, zero_le_one⟩) fun h => h.elim
    (fun h => h.symm ▸ ⟨zero_le_one, le_rfl⟩) fun h =>
      ⟨(segmentInteriorCuts_mem_Ioo h).1.le, (segmentInteriorCuts_mem_Ioo h).2.le⟩

/-- The sorted cut list has strictly increasing parameters. -/
theorem segmentCuts_sorted (levels : Finset ℝ) (a b : ℝ) : (segmentCuts levels a b).SortedLT :=
  Finset.sortedLT_sort _

/-- The two endpoints add two entries to the distinct strict interior parameters. -/
theorem segmentCuts_length_eq (levels : Finset ℝ) (a b : ℝ) :
    (segmentCuts levels a b).length = (segmentInteriorCuts levels a b).card + 2 := by
  have h0 : (0 : ℝ) ∉ segmentInteriorCuts levels a b :=
    fun ht => (segmentInteriorCuts_mem_Ioo ht).1.ne rfl
  have h1 : (1 : ℝ) ∉ segmentInteriorCuts levels a b :=
    fun ht => (segmentInteriorCuts_mem_Ioo ht).2.ne rfl
  simp [segmentCuts, h0, h1]

private theorem segmentCuts_length_ge_two (levels : Finset ℝ) (a b : ℝ) :
    2 ≤ (segmentCuts levels a b).length :=
  (segmentCuts_length_eq levels a b).symm ▸ Nat.le_add_left 2 _

/-- The first and last listed parameters are the ends of the original segment. -/
theorem segmentCuts_first_last (levels : Finset ℝ) (a b : ℝ) :
    (segmentCuts levels a b)[0]'(by have := segmentCuts_length_ge_two levels a b; omega) = 0 ∧
      (segmentCuts levels a b)[(segmentCuts levels a b).length - 1]'(by
        have := segmentCuts_length_ge_two levels a b; omega) = 1 := by
  let L := segmentCuts levels a b
  have hmono := (segmentCuts_sorted levels a b).strictMono_get.monotone
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_segmentCuts.mpr (.inl rfl) : (0 : ℝ) ∈ L)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (mem_segmentCuts.mpr (.inr (.inl rfl)) : (1 : ℝ) ∈ L)
  exact ⟨le_antisymm ((hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq hi)
      (segmentCuts_mem_Icc (List.get_mem L _)).1,
    le_antisymm (segmentCuts_mem_Icc (List.get_mem L _)).2
      (hj.symm.trans_le (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))))⟩

private theorem segmentCuts_adjacent_no_level_real {levels : Finset ℝ} {a b : ℝ} {k : ℕ}
    (hk : k + 1 < (segmentCuts levels a b).length) :
    ∀ y ∈ levels,
      y ∉ Set.Ioo
        (min (AffineMap.lineMap a b (segmentCuts levels a b)[k])
          (AffineMap.lineMap a b (segmentCuts levels a b)[k + 1]))
        (max (AffineMap.lineMap a b (segmentCuts levels a b)[k])
          (AffineMap.lineMap a b (segmentCuts levels a b)[k + 1])) := by
  set L := segmentCuts levels a b
  have hmono := (segmentCuts_sorted levels a b).strictMono_get
  have hαβ : L[k] < L[k + 1] := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  intro y hy hbetween
  have hne : b - a ≠ 0 := fun he => by
    simp only [Set.mem_Ioo, AffineMap.lineMap_apply_ring', he, mul_zero, zero_add,
      min_self, max_self] at hbetween
    exact hbetween.1.not_ge hbetween.2.le
  rw [← openSegment_eq_Ioo' ((AffineMap.lineMap_injective ℝ (sub_ne_zero.mp hne).symm).ne hαβ.ne),
    ← image_openSegment ℝ (AffineMap.lineMap a b), openSegment_eq_Ioo hαβ] at hbetween
  obtain ⟨t, ht, hty⟩ := hbetween
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp <| mem_segmentCuts.mpr <| .inr <| .inr <| by
    rw [segmentInteriorCuts, ite_eq_right (sub_ne_zero.mp hne), Finset.mem_filter]
    exact ⟨Finset.mem_image.mpr ⟨y, hy, by
      rw [← hty, AffineMap.lineMap_apply_ring', add_sub_cancel_right, mul_div_cancel_right₀ _ hne]⟩,
      (segmentCuts_mem_Icc (List.getElem_mem (l := L) (by omega))).1.trans_lt ht.1,
      ht.2.trans_le (segmentCuts_mem_Icc (List.getElem_mem (l := L) hk)).2⟩
  have hkj := (hmono.lt_iff_lt (a := ⟨k, by omega⟩)).mp (hj ▸ ht.1)
  have hjk := (hmono.lt_iff_lt (b := ⟨k + 1, hk⟩)).mp (hj ▸ ht.2)
  exact (lt_irrefl j.val) (Nat.lt_of_lt_of_le hjk hkj)

/-- Every closed unit parameter belongs to a consecutive closed cut interval. -/
theorem segmentCuts_cover {levels : Finset ℝ} {a b : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ (k : ℕ) (hk : k + 1 < (segmentCuts levels a b).length),
      (segmentCuts levels a b)[k] ≤ t ∧ t ≤ (segmentCuts levels a b)[k + 1] := by
  let L := segmentCuts levels a b
  change ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] ≤ t ∧ t ≤ L[k + 1]
  have hlen : 2 ≤ L.length := segmentCuts_length_ge_two levels a b
  have hends : L[0] = 0 ∧ L[L.length - 1] = 1 := segmentCuts_first_last levels a b
  rcases eq_or_ne t 1 with rfl | ht1
  · exact ⟨L.length - 2, by omega, (segmentCuts_mem_Icc (List.getElem_mem (l := L) (by omega))).2,
      by simp only [show L.length - 2 + 1 = L.length - 1 by omega, hends.2, le_rfl]⟩
  · obtain ⟨i, hlo, hhi⟩ := Cslib.ForMathlib.Fin.exists_le_lt_adjacent
      (f := fun j : Fin (L.length - 1 + 1) => L[j.val]'(Nat.lt_of_lt_of_le j.isLt (by omega)))
      (x := t) (by simpa only [Fin.val_zero, hends.1] using ht.1)
      (by simpa only [Fin.val_last, hends.2] using lt_of_le_of_ne ht.2 ht1)
    exact ⟨i.val, Nat.add_lt_of_lt_sub i.isLt, hlo, hhi.le⟩

/-- Every listed parameter except the final endpoint is strictly below one. -/
theorem segmentCuts_dropLast_bounds {levels : Finset ℝ} {a b : ℝ} {t : ℝ}
    (ht : t ∈ (segmentCuts levels a b).dropLast) : 0 ≤ t ∧ t < 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  rw [List.length_dropLast] at hi
  rw [List.getElem_dropLast]
  refine ⟨(segmentCuts_mem_Icc (List.getElem_mem (by omega))).1, ?_⟩
  simpa only [List.get_eq_getElem, (segmentCuts_first_last levels a b).2] using
    (segmentCuts_sorted levels a b).strictMono_get
      (show (⟨i, by omega⟩ : Fin (segmentCuts levels a b).length) <
        ⟨(segmentCuts levels a b).length - 1, by omega⟩ from hi)

/-- No level lies strictly between consecutive sample coordinates, for any real affine
coordinate on the plane. -/
theorem segmentCuts_adjacent_no_level (levels : Finset ℝ) (coordinate : ℂ →ᵃ[ℝ] ℝ)
    {a b : ℂ} {k : ℕ} (hk : k + 1 < (segmentCuts levels (coordinate a) (coordinate b)).length) :
    let L := segmentCuts levels (coordinate a) (coordinate b)
    ∀ y ∈ levels, y ∉ Set.Ioo
      (min (coordinate (AffineMap.lineMap a b L[k])) (coordinate (AffineMap.lineMap a b L[k + 1])))
      (max (coordinate (AffineMap.lineMap a b L[k]))
        (coordinate (AffineMap.lineMap a b L[k + 1]))) := fun y hy => by
  simpa only [coordinate.apply_lineMap] using segmentCuts_adjacent_no_level_real hk y hy

/-- A map preserving straight interpolation between declared coordinate levels preserves it on
each consecutive indexed piece of the cut segment, including both parameter endpoints. -/
theorem segmentCuts_map_lineMap (levels : Finset ℝ) (coordinate : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ)
    (hF : ∀ a b : ℂ,
      (∀ y ∈ levels, y ∉ Set.Ioo (min (coordinate a) (coordinate b))
          (max (coordinate a) (coordinate b))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        F (AffineMap.lineMap a b t) = AffineMap.lineMap (F a) (F b) t)
    (a b : ℂ) {k : ℕ} (hk : k + 1 < (segmentCuts levels (coordinate a) (coordinate b)).length)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    let L := segmentCuts levels (coordinate a) (coordinate b)
    F (AffineMap.lineMap a b (AffineMap.lineMap L[k] L[k + 1] t)) =
      AffineMap.lineMap (F (AffineMap.lineMap a b L[k]))
        (F (AffineMap.lineMap a b L[k + 1])) t :=
  by simpa only [AffineMap.apply_lineMap] using
    hF _ _ (segmentCuts_adjacent_no_level levels coordinate hk) t ht

end Cslib.Polygonal

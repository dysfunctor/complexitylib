/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Tactic.LinarithCast

/-!
# Polygonal route images across coordinate cuts

Split each indexed source segment at a finite set of levels of an affine coordinate, keep
the samples in source order, and join the mapped samples. When interpolation is preserved
between levels, the resulting route has exactly the image support and has the same tagged
endpoints under the map. An injective map preserves simplicity, including closed routes.
The construction and its indexed proofs are shared by plateau shear and inverse strip
compression.
-/

public section

namespace Cslib.Polygonal.Route

open scoped BigOperators

private noncomputable abbrev cuts (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (a b : ℂ) : List ℝ :=
  segmentCuts S (c a) (c b)

private theorem cuts_length_bounds (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (a b : ℂ) :
    2 ≤ (cuts S c a b).length ∧ (cuts S c a b).length ≤ S.card + 2 := by
  have := segmentInteriorCuts_card_le S (c a) (c b)
  simp only [cuts, segmentCuts_length_eq]
  omega

private noncomputable def sourceBlock (p : Route) (S : Finset ℝ)
    (c : ℂ →ᵃ[ℝ] ℝ) (i : Fin p.segments) :
    List (Fin p.segments × ℝ) :=
  (cuts S c (p.point i.castSucc) (p.point i.succ)).dropLast.map fun t => (i, t)

private noncomputable def sourceSamples (p : Route) (S : Finset ℝ)
    (c : ℂ →ᵃ[ℝ] ℝ) : List (Fin p.segments × ℝ) :=
  ((List.finRange p.segments).flatMap (sourceBlock p S c)) ++ [(Fin.last p.bends, 1)]

private def sourcePosition {p : Route} (x : Fin p.segments × ℝ) : ℝ :=
  (x.1.val : ℝ) + x.2

private theorem sourceSamples_ordered (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) :
    (sourceSamples p S c).Pairwise (fun a b => sourcePosition a < sourcePosition b) :=
  List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun i _ =>
    List.pairwise_map.mpr <|
      (((segmentCuts_sorted S _ _).pairwise).sublist (List.dropLast_sublist _)).imp
        fun h => by simpa [sourcePosition] using h,
    (List.sortedLT_finRange p.segments).pairwise.imp fun {i j} hij _ hx _ hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      dsimp [sourcePosition]
      cast_linarith [Fin.lt_def.1 hij,
        segmentCuts_dropLast_bounds hs, segmentCuts_dropLast_bounds ht]⟩,
    by simp, fun _ hx _ hy => by
      simp only [sourceBlock, List.mem_flatMap, List.mem_map, List.mem_singleton] at hx hy
      obtain ⟨⟨i, _, t, hcut, rfl⟩, rfl⟩ := And.intro hx hy
      dsimp [sourcePosition]
      cast_linarith [show i.val < p.bends + 1 from i.isLt, segmentCuts_dropLast_bounds hcut]⟩

private theorem sourceBlock_length (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (i : Fin p.segments) :
    1 ≤ (sourceBlock p S c i).length ∧ (sourceBlock p S c i).length ≤ S.card + 1 := by
  have := cuts_length_bounds S c (p.point i.castSucc) (p.point i.succ)
  simp only [sourceBlock, List.length_map, List.length_dropLast]
  omega

private theorem sourceBlock_ne_nil (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (i : Fin p.segments) :
    sourceBlock p S c i ≠ [] :=
  List.ne_nil_of_length_pos (sourceBlock_length p S c i).1

private theorem sourceBlock_head (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (i : Fin p.segments) :
    (sourceBlock p S c i).head (sourceBlock_ne_nil p S c i) = (i, 0) := by
  simp only [List.head_eq_getElem, sourceBlock, List.getElem_map, List.getElem_dropLast,
    (segmentCuts_first_last S (c (p.point i.castSucc)) (c (p.point i.succ))).1]

private theorem sourceBlock_last (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (i : Fin p.segments) :
    (sourceBlock p S c i).getLast (sourceBlock_ne_nil p S c i) =
      (i, (cuts S c (p.point i.castSucc) (p.point i.succ))[
        (cuts S c (p.point i.castSucc) (p.point i.succ)).length - 2]'(by
          have := cuts_length_bounds S c (p.point i.castSucc) (p.point i.succ)
          omega)) := by
  simp only [List.getLast_eq_getElem, sourceBlock, List.length_map, List.length_dropLast,
    List.getElem_map, List.getElem_dropLast, Nat.sub_sub]

private theorem sourceSamples_length_eq_sum (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) :
    (sourceSamples p S c).length =
      (∑ i : Fin p.segments, (sourceBlock p S c i).length) + 1 := by
  simp only [sourceSamples, List.length_append, List.length_singleton, List.length_flatMap,
    ← List.ofFn_eq_map, List.sum_ofFn]

private theorem sourceSamples_length (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) :
    p.segments + 1 ≤ (sourceSamples p S c).length ∧
      (sourceSamples p S c).length ≤ (S.card + 1) * p.segments + 1 := by
  have hlo := Finset.card_nsmul_le_sum Finset.univ _ 1 fun i _ => (sourceBlock_length p S c i).1
  have hhi := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (sourceBlock_length p S c i).2
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm p.segments] at hlo hhi
  rw [sourceSamples_length_eq_sum]
  omega

private theorem sourceSamples_nontrivial (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) :
    ∃ x y rest, sourceSamples p S c = x :: y :: rest := by
  have hn := (sourceSamples_length p S c).1
  match h : sourceSamples p S c with
  | [] | [_] => simp [h, Route.segments] at hn
  | x :: y :: rest => exact ⟨x, y, rest, rfl⟩

private theorem sourceSamples_ends (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) :
    (sourceSamples p S c)[0]'(by
      have := sourceSamples_length p S c
      omega) = (0, 0) ∧
      (sourceSamples p S c)[(sourceSamples p S c).length - 1]'(by
        have := sourceSamples_length p S c
        omega) = (Fin.last p.bends, 1) := by
  have hfin : List.finRange p.segments ≠ [] := by simp [Route.segments]
  have hsource : sourceSamples p S c ≠ [] := by simp [sourceSamples]
  exact ⟨(List.head_eq_getElem hsource).symm.trans <|
      (List.head_append_of_ne_nil (List.flatMap_ne_nil hfin fun i _ =>
        sourceBlock_ne_nil p S c i)).trans <|
      (List.head_flatMap hfin fun i _ => sourceBlock_ne_nil p S c i).trans <|
      (sourceBlock_head p S c _).trans (Prod.ext (Fin.ext (by simp [List.head_eq_getElem])) rfl),
    (List.getLast_eq_getElem hsource).symm.trans
      (List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil _ _))⟩

-- The two source descriptions at a shared old knot are retained; only their geometric
-- endpoint equality is used. No lookup by geometric point value occurs here.
private theorem final_cut_endpoint (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (a b : ℂ) :
    (cuts S c a b)[(cuts S c a b).length - 2 + 1]'(by
      have := cuts_length_bounds S c a b
      omega) = 1 := by
  have hlen := cuts_length_bounds S c a b
  simpa only [show (cuts S c a b).length - 2 + 1 = (cuts S c a b).length - 1 by omega] using
    (segmentCuts_first_last S (c a) (c b)).2

private theorem sourceSamples_adjacent (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ)
    {x y : Fin p.segments × ℝ} (hxy : (x, y) ∈ (sourceSamples p S c).consecutivePairs) :
    ∃ (i : Fin p.segments) (k : ℕ)
      (hk : k + 1 < (cuts S c (p.point i.castSucc) (p.point i.succ)).length),
      p.eval x.1 x.2 = p.eval i (cuts S c (p.point i.castSucc) (p.point i.succ))[k] ∧
      p.eval y.1 y.2 = p.eval i (cuts S c (p.point i.castSucc) (p.point i.succ))[k + 1] ∧
      sourcePosition x = p.position i (cuts S c (p.point i.castSucc) (p.point i.succ))[k] ∧
      sourcePosition y = p.position i (cuts S c (p.point i.castSucc) (p.point i.succ))[k + 1] := by
  let L := List.finRange p.segments
  have hL : L ≠ [] := by simp [L, Route.segments]
  rw [sourceSamples, List.consecutivePairs_append
    (List.flatMap_ne_nil hL fun i _ => sourceBlock_ne_nil p S c i) (List.cons_ne_nil _ _)] at hxy
  rcases List.mem_append.mp hxy with hxy | hxy
  · rcases (List.mem_consecutivePairs_flatMap hL (sourceBlock_ne_nil p S c)).mp hxy with
      ⟨i, _, hxy⟩ | ⟨⟨i, j⟩, hij, hx, hy⟩
    · obtain ⟨k, hk, hx, hy⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp hxy
      simp only [sourceBlock, List.length_map, List.length_dropLast, List.getElem_map,
        List.getElem_dropLast] at hk hx hy
      exact hx ▸ hy ▸ ⟨i, k, by omega, rfl, rfl, rfl, rfl⟩
    · obtain ⟨k, _, hi, hj⟩ := List.mem_consecutivePairs_iff_exists_getElem.mp hij
      have hji : j.val = i.val + 1 := by simp [← hi, ← hj, L]
      obtain rfl := hx.trans (sourceBlock_last p S c i)
      obtain rfl := hy.trans (sourceBlock_head p S c j)
      have := cuts_length_bounds S c (p.point i.castSucc) (p.point i.succ)
      exact ⟨i, _, by omega, rfl,
        by simp only [final_cut_endpoint, eval_zero, eval_one, (Fin.ext hji : j.castSucc = i.succ)],
        rfl, by simp only [final_cut_endpoint, sourcePosition, position, hji, Nat.cast_add,
          Nat.cast_one, add_zero]⟩
  · simp only [List.consecutivePairs_singleton, List.mem_singleton, Prod.mk.injEq] at hxy
    obtain rfl := hxy.2
    obtain rfl := hxy.1.trans ((List.getLast_flatMap hL fun i _ => sourceBlock_ne_nil p S c i).trans
      ((congrArg (fun a => (sourceBlock p S c a).getLast (sourceBlock_ne_nil p S c a))
        (Fin.ext (by simp [List.getLast_eq_getElem, L, Route.segments]) :
          L.getLast hL = Fin.last p.bends)).trans (sourceBlock_last p S c _)))
    have := cuts_length_bounds S c (p.point (Fin.last p.bends).castSucc)
      (p.point (Fin.last p.bends).succ)
    exact ⟨Fin.last p.bends, _, by omega, rfl, (congrArg _ (final_cut_endpoint _ _ _ _)).symm,
      rfl, (congrArg _ (final_cut_endpoint _ _ _ _)).symm⟩

/-- Join the mapped samples in source order after splitting each indexed segment at its cuts. -/
noncomputable def mapAtCuts (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) : Route :=
  match sourceSamples p S c with
  | x :: y :: rest =>
      (rest.map fun z => F (p.eval z.1 z.2)).foldl Route.append
        (Route.line (F (p.eval x.1 x.2)) (F (p.eval y.1 y.2)))
  | _ => p

private theorem mapAtCuts_segments (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    (mapAtCuts p S c F).segments = (sourceSamples p S c).length - 1 := by
  obtain ⟨x, y, rest, hw⟩ := sourceSamples_nontrivial p S c
  simp only [mapAtCuts, hw, Route.segments_foldl_append, Route.segments, Route.line,
    List.length_map, List.length_cons]
  omega

/-- Each old indexed segment contributes one piece plus the number of its strict cuts. -/
theorem segments_mapAtCuts_eq (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    (p.mapAtCuts S c F).segments = ∑ i : Fin p.segments,
      (1 + (segmentInteriorCuts S (c (p.point i.castSucc)) (c (p.point i.succ))).card) := by
  rw [mapAtCuts_segments, sourceSamples_length_eq_sum, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sourceBlock, List.length_map, List.length_dropLast, cuts, segmentCuts_length_eq]
  omega

/-- Each old indexed segment contributes at least one piece and at most one more than the
number of supplied levels. -/
theorem segments_mapAtCuts (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    p.segments ≤ (p.mapAtCuts S c F).segments ∧
    (p.mapAtCuts S c F).segments ≤ (S.card + 1) * p.segments := by
  rw [mapAtCuts_segments]
  have := sourceSamples_length p S c
  omega

private theorem mapAtCuts_nodeCount (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    (mapAtCuts p S c F).bends + 2 = (sourceSamples p S c).length := by
  have hseg := mapAtCuts_segments p S c F
  have hlen := sourceSamples_length p S c
  dsimp only [Route.segments] at hseg
  omega

-- A scalar auxiliary route, not the geometric image route, records old chain positions.
-- Its strict real order is the existing CoordinateOrder caller that permits arbitrary loops.
private noncomputable def parameterRoute (p : Route) (S : Finset ℝ)
    (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) : Route where
  bends := (mapAtCuts p S c F).bends
  point := fun i => (sourcePosition ((sourceSamples p S c)[i.val]'(by
    rw [← mapAtCuts_nodeCount p S c F]
    exact i.isLt)) : ℝ)

private theorem parameterRoute_ordered (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    StrictMono fun i => ((parameterRoute p S c F).point i).re := fun i j hij =>
  List.pairwise_iff_get.mp (sourceSamples_ordered p S c)
    ⟨i.val, mapAtCuts_nodeCount p S c F ▸ i.isLt⟩
    ⟨j.val, mapAtCuts_nodeCount p S c F ▸ j.isLt⟩ hij

private theorem parameterRoute_ends (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    (parameterRoute p S c F).start = 0 ∧
      (parameterRoute p S c F).finish = (p.segments : ℝ) := by
  have he := sourceSamples_ends p S c
  exact ⟨by simp only [parameterRoute, Route.start, Fin.val_zero, he.1, sourcePosition,
      Nat.cast_zero, zero_add, Complex.ofReal_zero],
    by simp only [parameterRoute, Route.finish, Fin.val_last, mapAtCuts_segments p S c F, he.2,
      sourcePosition, Route.segments, Nat.cast_add, Nat.cast_one]⟩

private theorem mapAtCuts_adjacent (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ)
    (i : Fin (mapAtCuts p S c F).segments) :
    let W := sourceSamples p S c
    let x := W[i.val]'(by
      have := i.isLt
      have := mapAtCuts_segments p S c F
      dsimp only [W]
      omega)
    let y := W[i.val + 1]'(by
      have := i.isLt
      have := mapAtCuts_segments p S c F
      dsimp only [W]
      omega)
    (∀ t : ℝ, (mapAtCuts p S c F).eval i t =
      AffineMap.lineMap (F (p.eval x.1 x.2)) (F (p.eval y.1 y.2)) t) ∧
    (∀ t : ℝ, ((parameterRoute p S c F).eval i t).re =
      AffineMap.lineMap (sourcePosition x) (sourcePosition y) t) := by
  obtain ⟨x, y, rest, hw⟩ := sourceSamples_nontrivial p S c
  refine ⟨fun t => ?_, fun t => by
    simp only [Route.eval, parameterRoute, AffineMap.lineMap_apply_module', Complex.add_re,
      Complex.smul_re, Complex.sub_re, Complex.ofReal_re, Fin.val_succ, Fin.val_castSucc]⟩
  let g : Fin p.segments × ℝ → ℂ := fun z => F (p.eval z.1 z.2)
  have hraw : mapAtCuts p S c F = (rest.map g).foldl Route.append (Route.line (g x) (g y)) := by
    simp [mapAtCuts, hw, g]
  have hcast : ∀ {r : Route} (hr : mapAtCuts p S c F = r),
      (mapAtCuts p S c F).eval i t = r.eval ⟨i.val, hr ▸ i.isLt⟩ t
    | _, rfl => rfl
  rw [hcast hraw]
  simpa only [show g x :: g y :: rest.map g = (x :: y :: rest).map g from rfl, ← hw,
    List.getElem_map, g] using
    Route.eval_foldl_append_line (g x) (g y) (rest.map g) ⟨i.val, hraw ▸ i.isLt⟩ t

private theorem lineMap_mem_unit {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : t ∈ Set.Icc 0 1) : AffineMap.lineMap a b t ∈ Set.Icc 0 1 :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).lineMap_mem ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ ht

section Interpolation

variable {S : Finset ℝ} {c : ℂ →ᵃ[ℝ] ℝ} {F : ℂ → ℂ}
  (hF : ∀ a b : ℂ,
    (∀ y ∈ S, y ∉ Set.Ioo (min (c a) (c b)) (max (c a) (c b))) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F (AffineMap.lineMap a b t) = AffineMap.lineMap (F a) (F b) t)

include hF in
private theorem mapAtCuts_parameter (p : Route)
    (i : Fin (mapAtCuts p S c F).segments) :
    ∃ (j : Fin p.segments) (α β : ℝ),
      0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      (∀ y ∈ S, ¬(min (c (p.eval j α)) (c (p.eval j β)) < y ∧
        y < max (c (p.eval j α)) (c (p.eval j β)))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (mapAtCuts p S c F).eval i t =
          F (p.eval j (AffineMap.lineMap α β t))) ∧
      (∀ t : ℝ, ((parameterRoute p S c F).eval i t).re =
        p.position j (AffineMap.lineMap α β t)) := by
  obtain ⟨heval, hpos⟩ := mapAtCuts_adjacent p S c F i
  obtain ⟨j, k, hk, hx, hy, hxp, hyp⟩ := sourceSamples_adjacent p S c
    (List.getElem_mem_consecutivePairs (sourceSamples p S c) i.val
      (Nat.add_lt_of_lt_sub (mapAtCuts_segments p S c F ▸ i.isLt)))
  let C := cuts S c (p.point j.castSucc) (p.point j.succ)
  refine ⟨j, C[k], C[k + 1], (segmentCuts_mem_Icc (List.getElem_mem (Nat.lt_of_succ_lt hk))).1,
    (segmentCuts_sorted S _ _).strictMono_get (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)),
    (segmentCuts_mem_Icc (List.getElem_mem hk)).2, segmentCuts_adjacent_no_level S c hk,
    fun t ht => by
      rw [heval, hx, hy]
      exact (segmentCuts_map_lineMap S c F hF _ _ hk ht).symm,
    fun t => by
      simp only [hpos, hxp, hyp, position, AffineMap.lineMap_apply_ring']
      ring⟩

private theorem parameterRoute_real (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ)
    (i : Fin (mapAtCuts p S c F).segments) (t : ℝ) :
    (parameterRoute p S c F).eval i t =
      (((parameterRoute p S c F).eval i t).re : ℝ) :=
  Complex.ext (by simp)
    (by simp [Route.eval, parameterRoute, AffineMap.lineMap_apply_module'])

private theorem parameterRoute_open (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ) :
    (parameterRoute p S c F).start ≠ (parameterRoute p S c F).finish := by
  rw [(parameterRoute_ends p S c F).1, (parameterRoute_ends p S c F).2]
  exact_mod_cast (Nat.zero_lt_succ p.bends).ne

private theorem mapAtCuts_atEnd (p : Route) (S : Finset ℝ) (c : ℂ →ᵃ[ℝ] ℝ) (F : ℂ → ℂ)
    (i : Fin (mapAtCuts p S c F).segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (b : Bool) :
    (mapAtCuts p S c F).AtEnd i t b ↔
      ((parameterRoute p S c F).eval i t).re = if b then (p.segments : ℝ) else 0 := by
  let q := parameterRoute p S c F
  have hend : q.endpoint b = (if b then (p.segments : ℝ) else 0 : ℝ) := by
    cases b <;> simp only [q, Route.endpoint, Bool.false_eq_true, ↓reduceIte,
      (parameterRoute_ends p S c F).1, (parameterRoute_ends p S c F).2, Complex.ofReal_zero]
  exact ⟨fun he => by
      rw [show (parameterRoute p S c F).eval i t = q.endpoint b from q.at_eq_endpoint i ht b he,
        hend, Complex.ofReal_re],
    fun he =>
      (Route.isSimple_of_strictMono_re (parameterRoute_ordered p S c F)).atEnd_of_eval_eq_endpoint
      (parameterRoute_open p S c F) i ht b
      ((parameterRoute_real p S c F i t).trans (he ▸ hend.symm))⟩

include hF in
/-- Each indexed image piece comes from one strictly positive source parameter interval.
No level lies strictly between that interval's endpoint coordinates. Evaluation and both
tagged ends agree with the source evaluation on closed parameters, including for loops. -/
theorem eval_mapAtCuts (p : Route) (i : Fin (p.mapAtCuts S c F).segments) :
    ∃ (j : Fin p.segments) (α β : ℝ), 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      (∀ y ∈ S, y ∉ Set.Ioo (min (c (p.eval j α)) (c (p.eval j β)))
        (max (c (p.eval j α)) (c (p.eval j β)))) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (p.mapAtCuts S c F).eval i t = F (p.eval j (AffineMap.lineMap α β t)) ∧
        ∀ b : Bool, (p.mapAtCuts S c F).AtEnd i t b ↔
          p.AtEnd j (AffineMap.lineMap α β t) b :=
  let ⟨j, α, β, ha, hab, hb, hn, he, hp⟩ := mapAtCuts_parameter hF p i
  ⟨j, α, β, ha, hab, hb, hn, fun t ht => ⟨he t ht,
    fun b => (mapAtCuts_atEnd p S c F i ht b).trans (hp t ▸ Iff.rfl)⟩⟩

include hF in
/-- Injectivity and cutwise interpolation preserve the simplicity of the original route. -/
protected theorem IsSimple.mapAtCuts {p : Route} (hp : p.IsSimple)
    (hInjective : Function.Injective F) : (mapAtCuts p S c F).IsSimple :=
  fun i j s t hs ht heq => by
  obtain ⟨k, α, β, hα, hαβ, hβ, _, hi, hip⟩ := mapAtCuts_parameter hF p i
  obtain ⟨l, γ, δ, hγ, hγδ, hδ, _, hj, hjp⟩ := mapAtCuts_parameter hF p j
  rcases hp k l _ _ (lineMap_mem_unit hα hαβ.le hβ hs) (lineMap_mem_unit hγ hγδ.le hδ ht)
      (hInjective ((hi s hs).symm.trans (heq.trans (hj t ht)))) with he | ⟨he₀, he₁⟩ | ⟨he₁, he₀⟩
  exacts [.inl <|
      (Route.isSimple_of_strictMono_re (parameterRoute_ordered p S c F)).position_eq_of_eval_eq
        (parameterRoute_open p S c F) i j hs ht (by
          rw [parameterRoute_real p S c F i s, parameterRoute_real p S c F j t, hip, hjp, he]),
    .inr <| .inl ⟨(mapAtCuts_atEnd p S c F i hs false).mpr ((hip s).trans he₀),
      (mapAtCuts_atEnd p S c F j ht true).mpr ((hjp t).trans he₁)⟩,
    .inr <| .inr ⟨(mapAtCuts_atEnd p S c F i hs true).mpr ((hip s).trans he₁),
      (mapAtCuts_atEnd p S c F j ht false).mpr ((hjp t).trans he₀)⟩]

include hF in
/-- The two tagged endpoints are the images of their corresponding source endpoints. -/
theorem endpoint_mapAtCuts (p : Route) (b : Bool) :
    (mapAtCuts p S c F).endpoint b = F (p.endpoint b) := by
  let i : Fin (mapAtCuts p S c F).segments := if b then Fin.last (mapAtCuts p S c F).bends else 0
  let t : ℝ := if b then 1 else 0
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by cases b <;> constructor <;> norm_num [t]
  have he : (mapAtCuts p S c F).AtEnd i t b := by
    cases b <;> simp [Route.AtEnd, Route.position, i, t, Route.segments]
  obtain ⟨j, α, β, hα, hαβ, hβ, _, hj, hjp⟩ := mapAtCuts_parameter hF p i
  rw [← (mapAtCuts p S c F).at_eq_endpoint i ht b he, hj t ht,
    p.at_eq_endpoint j (lineMap_mem_unit hα hαβ.le hβ ht) b
      ((hjp t).symm.trans ((mapAtCuts_atEnd p S c F i ht b).mp he))]

private theorem sourceSamples_piece (p : Route) (S : Finset ℝ)
    (c : ℂ →ᵃ[ℝ] ℝ) (j : Fin p.segments) {k : ℕ}
    (hk : k + 1 < (cuts S c (p.point j.castSucc) (p.point j.succ)).length) :
    ∃ (q : ℕ) (hq : q + 1 < (sourceSamples p S c).length),
      (sourceSamples p S c)[q] = (j, (cuts S c (p.point j.castSucc) (p.point j.succ))[k]) ∧
      p.eval ((sourceSamples p S c)[q + 1]).1 ((sourceSamples p S c)[q + 1]).2 =
        p.eval j (cuts S c (p.point j.castSucc) (p.point j.succ))[k + 1] := by
  let L := List.finRange p.segments
  let f := sourceBlock p S c
  have hslen : (sourceSamples p S c).length = (L.flatMap f).length + 1 := List.length_append
  have hflatElem (m : Fin p.segments) (r : ℕ) (hr : r < (f m).length) :
      ∃ hlt : ((L.take m.val).flatMap f).length + r < (L.flatMap f).length,
        (sourceSamples p S c)[((L.take m.val).flatMap f).length + r]'
          (hslen ▸ Nat.lt_succ_of_lt hlt) = (f m)[r] :=
    have hm : m.val < L.length := by simpa only [L, List.length_finRange] using m.isLt
    have h0 := List.flatMap_prefix_add_lt L f hm (by simpa [L] using hr)
    ⟨h0, (List.getElem_append_left (bs := [(Fin.last p.bends, 1)]) h0).trans
      (by simpa [L] using List.getElem_flatMap_prefix_add L f hm (by simpa [L] using hr))⟩
  let prefLen := ((L.take j.val).flatMap f).length
  have hlen : (f j).length = (cuts S c (p.point j.castSucc) (p.point j.succ)).length - 1 :=
    (List.length_map _).trans List.length_dropLast
  obtain ⟨hq0, hget0⟩ := hflatElem j k (by omega)
  refine ⟨prefLen + k, hslen ▸ Nat.add_lt_add_right hq0 1,
    by simp only [prefLen, hget0, f, sourceBlock, List.getElem_map, List.getElem_dropLast], ?_⟩
  by_cases hnext : k + 1 < (f j).length
  · obtain ⟨_, hget1⟩ := hflatElem j (k + 1) hnext
    simp only [prefLen, Nat.add_assoc, hget1, f, sourceBlock, List.getElem_map,
      List.getElem_dropLast]
  · have hfinish : (cuts S c (p.point j.castSucc) (p.point j.succ))[k + 1] = 1 := by
      simpa only [show k + 1 = (cuts S c (p.point j.castSucc) (p.point j.succ)).length - 1 by omega]
        using (segmentCuts_first_last S _ _).2
    have hpref : ((L.take (j.val + 1)).flatMap f).length = prefLen + (f j).length := by
      rw [List.take_succ_eq_append_getElem (by simpa only [L, List.length_finRange] using j.isLt),
        List.flatMap_append, List.flatMap_singleton, List.length_append]
      simp [L, prefLen]
    by_cases hjnext : j.val + 1 < p.segments
    · let j' : Fin p.segments := ⟨j.val + 1, hjnext⟩
      obtain ⟨_, hget1⟩ := hflatElem j' 0 (sourceBlock_length p S c j').1
      simp only [show prefLen + k + 1 = ((L.take j'.val).flatMap f).length + 0 by
          simp only [j', hpref, add_zero]
          omega,
        hget1, show (f j')[0]'(sourceBlock_length p S c j').1 = (j', 0) by
          simpa only [List.head_eq_getElem] using sourceBlock_head p S c j',
        eval_zero, hfinish, eval_one]
      rfl
    · obtain rfl : j = Fin.last p.bends := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt)
        (Nat.le_of_not_lt fun h => hjnext (Nat.succ_lt_succ h)))
      rw [show (Fin.last p.bends).val + 1 = L.length by simp [L], List.take_length] at hpref
      simp only [sourceSamples, show prefLen + k + 1 = (L.flatMap f).length by omega,
        hfinish, L, f, List.getElem_concat_length]

include hF in
private theorem mapAtCuts_contains (p : Route)
    (j : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    F (p.eval j t) ∈ (mapAtCuts p S c F).support := by
  obtain ⟨k, hk, hlo, hhi⟩ := segmentCuts_cover (levels := S)
    (a := c (p.point j.castSucc)) (b := c (p.point j.succ)) ht
  let C := cuts S c (p.point j.castSucc) (p.point j.succ)
  have hstep : C[k]'(Nat.lt_of_succ_lt hk) < C[k + 1]'hk :=
    (segmentCuts_sorted S _ _).strictMono_get (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  let u := (t - C[k]'(Nat.lt_of_succ_lt hk)) / (C[k + 1]'hk - C[k]'(Nat.lt_of_succ_lt hk))
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hstep).le,
    (div_le_iff₀ (sub_pos.mpr hstep)).mpr (by linarith)⟩
  obtain ⟨q, hq, hfirst, hlast⟩ := sourceSamples_piece p S c j hk
  let q' : Fin (mapAtCuts p S c F).segments :=
    ⟨q, mapAtCuts_segments p S c F ▸ Nat.lt_sub_of_add_lt hq⟩
  refine (?_ : (mapAtCuts p S c F).eval q' u = F (p.eval j t)) ▸
    (mapAtCuts p S c F).at_mem_support q' hu
  rw [(mapAtCuts_adjacent p S c F q').1 u, hfirst, hlast]
  exact (segmentCuts_map_lineMap S c F hF _ _ hk hu).symm.trans (congrArg (F ∘ p.eval j) (by
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.mpr hstep.ne'),
      sub_add_cancel]))

include hF in
/-- The complete support is the image of the original support, including all cut points. -/
theorem support_mapAtCuts (p : Route) :
    (mapAtCuts p S c F).support = F '' p.support := Set.ext fun z =>
  ⟨fun hz =>
    let ⟨i, t, ht, heq⟩ := ((mapAtCuts p S c F).mem_support_iff z).mp hz
    let ⟨j, _, _, hα, hαβ, hβ, _, hj, _⟩ := mapAtCuts_parameter hF p i
    ⟨_, p.at_mem_support j (lineMap_mem_unit hα hαβ.le hβ ht), (hj t ht).symm.trans heq⟩,
  fun ⟨_, hw, h⟩ => h ▸ let ⟨j, _, ht, he⟩ := (p.mem_support_iff _).mp hw
    he ▸ mapAtCuts_contains hF p j ht⟩

end Interpolation
end Cslib.Polygonal.Route

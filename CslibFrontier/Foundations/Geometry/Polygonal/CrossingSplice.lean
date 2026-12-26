/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Splicing out an isolated crossing of a polygonal route

Cut the two crossing segments at the boundary of their disk. Reverse the intervening
portion and join the two entry points and the two exit points, so the result is one
route. Its exterior support, outer endpoints and outgoing directions are preserved,
and its support in the disk is exactly two disjoint chords without interior crossings.
The splice preserves intersection parity against any route avoiding the disk.
Every strict-interior crossing of the spliced route was already a crossing outside the disk.

Cut out each self-crossing in a disk avoiding a prescribed closed set. Reversing the
intervening portion joins the two chords into a single route. The set of crossing points
strictly shrinks, while traversal on the protected set retains its parity and contact data.
-/

public section

namespace Cslib.Polygonal.Route

private theorem intersectionParity_eq_sum_lines (p r : Route) :
    p.intersectionParity r = ∑ k : Fin p.segments,
      (line (p.eval k 0) (p.eval k 1)).intersectionParity r := by
  classical
  simp only [intersectionParity]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = ∑ i : Fin 1, _
  simp [line, eval_zero, eval_one]

open Classical in
private noncomputable def intervalParity (p : Route) (i j : Fin p.segments) (s t : ℝ)
    (r : Route) : Bool :=
  ∑ k : Fin p.segments, if k ∈ Set.Icc i j then
    (line (p.eval k (if k = i then s else 0))
      (p.eval k (if k = j then t else 1))).intersectionParity r else 0

private abbrev IntervalEvaluation (p q : Route) {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) : Prop :=
  ∀ k, let lo := if (e k).val = i then s else 0
       let hi := if (e k).val = j then t else 1
       0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ ∀ u : ℝ,
         q.eval k u = p.eval (e k).val (AffineMap.lineMap lo hi u)

private noncomputable abbrev intervalTime {p q : Route} {i j : Fin p.segments} (s t : ℝ)
    (e : Fin q.segments ≃o Set.Icc i j) (k : Fin q.segments) (u : ℝ) : ℝ :=
  AffineMap.lineMap (if (e k).val = i then s else 0) (if (e k).val = j then t else 1) u

private theorem exists_parameter_at_point (p : Route) (a : Fin (p.segments + 1)) :
    ∃ (k : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ u ∉ Set.Ioo 0 1 ∧
      p.eval k u = p.point a ∧ p.position k u = (a.val : ℝ) :=
  Fin.lastCases
    ⟨Fin.last p.bends, 1, ⟨zero_le_one, le_rfl⟩, fun h => lt_irrefl _ h.2,
      by simp [eval_one], by simp [position, segments]⟩
    (fun k => ⟨k, 0, ⟨le_rfl, zero_le_one⟩, fun h => lt_irrefl _ h.1,
      eval_zero p k, add_zero _⟩) a

private theorem interval_position_bounds {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (hs : s ≤ 1)
    (ht : 0 ≤ t) (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.position (e k).val (intervalTime s t e k u) ∈
      Set.Icc (p.position i s) (p.position j t) :=
  let ⟨hlo, hlt, hhi, _⟩ := hspec k
  have hv : intervalTime s t e k u ∈ Set.Icc _ _ :=
    segment_eq_Icc hlt.le ▸ lineMap_mem_segment ℝ _ _ hu
  have hle {a b : Fin p.segments} {x y : ℝ} (hab : a ≤ b) (hx : x ≤ 1) (hy : 0 ≤ y)
      (heq : a = b → x ≤ y) : p.position a x ≤ p.position b y :=
    (eq_or_lt_of_le hab).elim (fun h => h ▸ add_le_add_right (heq h) _) fun hlt =>
      (add_le_add_right hx _).trans
        ((mod_cast hlt : (a.val : ℝ) + 1 ≤ b.val).trans (le_add_of_nonneg_right hy))
  ⟨hle (e k).property.1 hs (hlo.trans hv.1) (fun h => by simpa [h] using hv.1),
    hle (e k).property.2 (hv.2.trans hhi) ht (fun h => by simpa [h] using hv.2)⟩

private theorem interval_first {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e 0).val = i :=
  le_antisymm (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨i, le_rfl, hij⟩ ▸ e.monotone (Fin.zero_le _))) (e 0).property.1

private theorem interval_last {n : ℕ} {i j : Fin n} (hij : i ≤ j) {m : ℕ}
    (e : Fin (m + 1) ≃o Set.Icc i j) : (e (Fin.last m)).val = j :=
  le_antisymm (e (Fin.last m)).property.2 (Subtype.mk_le_mk.mp
    (e.apply_symm_apply ⟨j, hij, le_rfl⟩ ▸ e.monotone (Fin.le_last _)))

/-- Segment `k` of `q` runs affinely along segment `l` of `p` from time `α` to time `β`,
with position mapped by `φ`. Its interior avoids `B`, and an end time in `(0, 1)` lies in `C`. -/
private structure Traces (q p : Route) (k : Fin q.segments) (l : Fin p.segments) (α β : ℝ)
    (B C : Set ℂ) (φ : ℝ → ℝ) : Prop where
  ne : α ≠ β
  left_mem : α ∈ Set.Icc (0 : ℝ) 1
  right_mem : β ∈ Set.Icc (0 : ℝ) 1
  eval_eq : ∀ u, q.eval k u = p.eval l (AffineMap.lineMap α β u)
  pos_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    q.position k u = φ (p.position l (AffineMap.lineMap α β u))
  interior : ∀ u ∈ Set.Ioo (0 : ℝ) 1, p.eval l (AffineMap.lineMap α β u) ∉ B
  ends : ∀ x, (x = α ∨ x = β) → x ∈ Set.Ioo (0 : ℝ) 1 → p.eval l x ∈ C

namespace Traces

variable {q p : Route} {k : Fin q.segments} {l : Fin p.segments} {α β : ℝ} {B C : Set ℂ}
  {φ : ℝ → ℝ}

private theorem shift (h : Traces q p k l α β B C φ) {r : Route} {m : Fin r.segments}
    {off : ℕ} (hm : m.val = off + k.val) (he : ∀ u, r.eval m u = q.eval k u)
    {ψ : ℝ → ℝ} (hψ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (off : ℝ) + φ (p.position l (AffineMap.lineMap α β u)) =
        ψ (p.position l (AffineMap.lineMap α β u))) :
    Traces r p m l α β B C ψ :=
  { h with
    eval_eq := fun u => (he u).trans (h.eval_eq u)
    pos_eq := fun u hu => by
      rw [← hψ u hu, ← h.pos_eq u hu]
      simp [position, hm, add_assoc] }

private theorem reverse {k : Fin q.reverse.segments} (h : Traces q p k.rev l α β B C φ) :
    Traces q.reverse p k l β α B C (fun x => (q.segments : ℝ) - φ x) :=
  ⟨h.ne.symm, h.right_mem, h.left_mem,
    fun u => by rw [eval_reverse, h.eval_eq, AffineMap.lineMap_apply_one_sub],
    fun u hu => by
      rw [position_reverse, h.pos_eq _ (Set.Icc.one_sub_mem hu), AffineMap.lineMap_apply_one_sub],
    fun u hu => by
      simpa only [AffineMap.lineMap_apply_one_sub] using h.interior _ (Set.Ioo.one_sub_mem hu),
    fun x hx => h.ends x hx.symm⟩

private theorem lineMap_mem_Icc (h : Traces q p k l α β B C φ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    AffineMap.lineMap α β u ∈ Set.Icc (0 : ℝ) 1 :=
  (convex_Icc (0 : ℝ) 1).segment_subset h.left_mem h.right_mem (lineMap_mem_segment ℝ α β hu)

private theorem lineMap_mem_Ioo (h : Traces q p k l α β B C φ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 :=
  have hv := openSegment_eq_Ioo' h.ne ▸ lineMap_mem_openSegment ℝ α β hu
  ⟨(le_min h.left_mem.1 h.right_mem.1).trans_lt hv.1,
    hv.2.trans_le (max_le h.left_mem.2 h.right_mem.2)⟩

/-- A closed-interval time that is not interior to `q`'s segment is one of its two ends. -/
private theorem eval_mem_of_not_mem_Ioo (h : Traces q p k l α β B C φ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hend : u ∉ Set.Ioo 0 1)
    (hv : AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1) :
    p.eval l (AffineMap.lineMap α β u) ∈ C := by
  rcases Set.mem_insert_iff.mp ((Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hu, hend⟩) with
    rfl | h₁
  · simpa using h.ends _ (.inl rfl) (by simpa using hv)
  · simpa [Set.mem_singleton_iff.mp h₁] using
      h.ends _ (.inr rfl) (by simpa [Set.mem_singleton_iff.mp h₁] using hv)

/-- If segment `l`'s endpoints avoid `B`, a traced segment meets `B` only at a cut point in `C`. -/
private theorem eval_mem_C_of_mem_B (h : Traces q p k l α β B C φ)
    (h₀ : p.point l.castSucc ∉ B) (h₁ : p.point l.succ ∉ B) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hw : q.eval k u ∈ B) : p.eval l (AffineMap.lineMap α β u) ∈ C :=
  h.eval_mem_of_not_mem_Ioo hu (fun hi => h.interior u hi (h.eval_eq u ▸ hw)) <| by_contra fun hv =>
    have hw' := h.eval_eq u ▸ hw
    ((Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨h.lineMap_mem_Icc hu, hv⟩).elim
      (fun h0 => h₀ (by rwa [h0, eval_zero] at hw'))
      (fun h1 => h₁ (by rwa [h1, eval_one] at hw'))

/-- Outside `C`, a traced parameter is interior iff its source parameter is interior. -/
private theorem mem_Ioo_iff_of_not_mem (h : Traces q p k l α β B C φ)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ C) :
    u ∈ Set.Ioo 0 1 ↔ AffineMap.lineMap α β u ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.lineMap_mem_Ioo, fun hv => by_contra fun hend =>
    hw (h.eval_eq u ▸ h.eval_mem_of_not_mem_Ioo hu hend hv)⟩

private theorem lift_visit (h : Traces q p k l α β B C φ) (hCB : C ⊆ B) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :
    let v := AffineMap.lineMap α β u
    v ∈ Set.Icc (0 : ℝ) 1 ∧ p.eval l v = q.eval k u ∧ (u ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1) ∧
      q.position k u = φ (p.position l v) :=
  ⟨h.lineMap_mem_Icc hu, (h.eval_eq u).symm,
    h.mem_Ioo_iff_of_not_mem hu (fun hc => hw (hCB hc)), h.pos_eq u hu⟩

/-- Without points of `C` inside segment `l`, the traced times are `0` and `1` in some order. -/
private theorem lineMap_half (h : Traces q p k l α β B C φ)
    (hC : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p.eval l x ∉ C) :
    AffineMap.lineMap α β (1 / 2 : ℝ) = 1 / 2 := by
  have hend {x : ℝ} (hx : x = α ∨ x = β) (hm : x ∈ Set.Icc (0 : ℝ) 1) : x = 0 ∨ x = 1 :=
    (Set.Icc_sdiff_Ioo_same (zero_le_one' ℝ)).subset ⟨hm, fun hx' => hC x hx' (h.ends x hx hx')⟩
  rcases hend (.inl rfl) h.left_mem with rfl | rfl <;>
    rcases hend (.inr rfl) h.right_mem with rfl | rfl <;>
    first | exact (h.ne rfl).elim | norm_num [AffineMap.lineMap_apply_ring']

private theorem affineSpan_eq (h : Traces q p k l α β B C φ) :
    affineSpan ℝ ({q.point k.castSucc, q.point k.succ} : Set ℂ) =
      affineSpan ℝ ({p.point l.castSucc, p.point l.succ} : Set ℂ) := by
  rw [← q.eval_zero k, ← q.eval_one k, h.eval_eq 0, h.eval_eq 1, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one]
  by_cases hp : p.point l.castSucc = p.point l.succ
  · simp [eval, hp]
  · exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      ((AffineMap.lineMap_injective ℝ hp).ne h.ne)

/-- Each segment of a subroute between two times traces its source segment. -/
private theorem of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} {φ : ℝ → ℝ} (hspec : IntervalEvaluation p q s t e)
    (k : Fin q.segments)
    (hpos : ∀ {u}, u ∈ Set.Icc (0 : ℝ) 1 →
      q.position k u = φ (p.position (e k).val (intervalTime s t e k u)))
    (hin : ∀ {v}, v ∈ Set.Icc 0 1 → ((e k).val = i → s < v) → ((e k).val = j → v < t) →
      p.eval (e k).val v ∉ B)
    (hs : s ∈ Set.Ioo 0 1 → p.eval i s ∈ C) (ht : t ∈ Set.Ioo 0 1 → p.eval j t ∈ C) :
    Traces q p k (e k).val (if (e k).val = i then s else 0) (if (e k).val = j then t else 1)
      B C φ :=
  let ⟨hlo, hlt, hhi, he⟩ := hspec k
  ⟨hlt.ne, ⟨hlo, hlt.le.trans hhi⟩, ⟨hlo.trans hlt.le, hhi⟩, he, fun _ => hpos, fun u hu =>
    let hv := openSegment_eq_Ioo hlt ▸ lineMap_mem_openSegment ℝ _ _ hu
    hin ⟨hlo.trans hv.1.le, hv.2.le.trans hhi⟩ (fun h => by simpa [h] using hv.1)
      (fun h => by simpa [h] using hv.2),
    by rintro x (rfl | rfl) hx <;> split_ifs at hx ⊢ with h
       exacts [h.symm ▸ hs hx, (hx.1.ne rfl).elim, h.symm ▸ ht hx, (hx.2.ne rfl).elim]⟩

end Traces

/-- A route `q` traced back to `p` outside `B` under a common position map `φ` (with cut ends in
`C ⊆ B`) preserves contacts on `Bᶜ`, given exterior cover and parity. -/
private theorem PreservesContactsOn.of_traces {p q : Route} {B C : Set ℂ} {φ : ℝ → ℝ} (hCB : C ⊆ B)
    (htrace : ∀ (k : Fin q.segments) {u : ℝ}, u ∈ Set.Icc 0 1 → q.eval k u ∉ B →
      ∃ (l : Fin p.segments) (α β : ℝ), Traces q p k l α β B C φ)
    (hcover : p.support \ B ⊆ q.support)
    (hparity : ∀ r : Route, r.support ⊆ Bᶜ → q.intersectionParity r = p.intersectionParity r) :
    PreservesContactsOn p q Bᶜ where
  support_eq := Set.ext fun w =>
    ⟨fun ⟨hw, hout⟩ =>
      let ⟨k, u, hu, hku⟩ := (q.mem_support_iff w).mp hw
      let ⟨l, _, _, ht⟩ := htrace k hu (hku.symm ▸ hout)
      ⟨hku ▸ ht.eval_eq u ▸ p.at_mem_support l (ht.lineMap_mem_Icc hu), hout⟩,
    fun ⟨hw, hout⟩ => ⟨hcover ⟨hw, hout⟩, hout⟩⟩
  parity_eq := hparity
  visits k _ hu hw :=
    let ⟨l, _, _, ht⟩ := htrace k hu hw
    let ⟨hv, he, hioo, _⟩ := ht.lift_visit hCB hu hw
    ⟨l, _, hv, he, hioo⟩
  open_segments w hw := by
    have hopen (k : q.OpenSegmentsThrough w) :
        ∃ (l : p.OpenSegmentsThrough w) (α β u : ℝ), u ∈ Set.Ioo 0 1 ∧
          AffineMap.lineMap (q.point k.val.castSucc) (q.point k.val.succ) u = w ∧
          Traces q p k.val l.val α β B C φ :=
      let ⟨u, hu, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset k.property
      let ⟨l, α, β, ht⟩ := htrace k.val (Set.Ioo_subset_Icc_self hu) (by rwa [eval, he])
      ⟨⟨l, (he.symm.trans (ht.eval_eq u)) ▸
        lineMap_mem_openSegment ℝ _ _ (ht.lineMap_mem_Ioo hu)⟩, α, β, u, hu, he, ht⟩
    choose f α β u hu he ht using hopen
    refine ⟨⟨f, fun k k' hkk => ?_⟩, fun k => (ht k).affineSpan_eq⟩
    have hl : (f k).val = (f k').val := congrArg Subtype.val hkk
    obtain ⟨x, x', hx, hx', hxx⟩ : ∃ x x' : ℝ, x ∈ Set.Ioo 0 1 ∧ x' ∈ Set.Ioo 0 1 ∧
        AffineMap.lineMap (α k) (β k) x = AffineMap.lineMap (α k') (β k') x' :=
      if hsame : p.point (f k).val.castSucc = p.point (f k).val.succ then
        have hC (y) (_ : y ∈ Set.Ioo (0 : ℝ) 1) : p.eval (f k).val y ∉ C := fun hs => hw <| by
          have h1 := ((ht k).eval_eq (u k)).symm.trans (he k)
          simp only [eval, hsame, AffineMap.lineMap_same_apply] at h1 hs
          exact h1 ▸ hCB hs
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
          ((ht k).lineMap_half hC).trans ((ht k').lineMap_half (hl ▸ hC)).symm⟩
      else ⟨u k, u k', hu k, hu k', AffineMap.lineMap_injective ℝ hsame
        (((ht k).eval_eq _).symm.trans <| (he k).trans <|
          (he k').symm.trans (hl ▸ (ht k').eval_eq _))⟩
    exact Subtype.ext (index_time_eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hx) hx'
      (by rw [(ht k).pos_eq x (Set.Ioo_subset_Icc_self hx),
        (ht k').pos_eq x' (Set.Ioo_subset_Icc_self hx'), hl, hxx])).1

private theorem intersectionParity_of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e) (r : Route) :
    q.intersectionParity r = intervalParity p i j s t r := by
  classical
  rw [intersectionParity_eq_sum_lines, intervalParity, ← Finset.sum_filter,
    Finset.sum_subtype (p := (· ∈ Set.Icc i j)) _ (fun _ => by simp)]
  exact Fintype.sum_equiv e.toEquiv _ _ fun k => by
    simp only [(hspec k).2.2.2, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      OrderIso.coe_toEquiv]

private theorem mem_support_of_interval {p q : Route} {i j : Fin p.segments} {s t : ℝ}
    {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e)
    {k : Fin p.segments} (hk : k ∈ Set.Icc i j) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hs : k = i → s ≤ u) (ht : k = j → u ≤ t) : p.eval k u ∈ q.support := by
  let l := e.symm ⟨k, hk⟩
  have hel : (e l).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
  obtain ⟨_, hlt, _, he⟩ := hspec l
  have hu' : u ∈ Set.Icc (if (e l).val = i then s else 0) (if (e l).val = j then t else 1) :=
    ⟨if h : (e l).val = i then by simp [h, hs (hel.symm.trans h)] else by simp [h, hu.1],
     if h : (e l).val = j then by simp [h, ht (hel.symm.trans h)] else by simp [h, hu.2]⟩
  obtain ⟨v, hv, rfl⟩ := by
    simpa only [← segment_eq_Icc hlt.le, segment_eq_image_lineMap] using hu'
  rw [← hel, ← he v]
  exact q.at_mem_support l hv

private theorem germ_of_interval {p q : Route} {i j : Fin p.segments} (hij : i ≤ j)
    {s t : ℝ} {e : Fin q.segments ≃o Set.Icc i j} (hspec : IntervalEvaluation p q s t e)
    (b : Bool) (heq : (if b then j else i) = p.endSegment b)
    (ht : if b then t = 1 else s = 0) :
    ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b := by
  obtain ⟨_, hlt, _, he⟩ := hspec (q.endSegment b)
  have hEnd : (e (q.endSegment b)).val = if b then j else i :=
    Bool.casesOn b (interval_first hij e) (interval_last hij e)
  simp only [hEnd] at hlt he
  set lo := if (if b then j else i) = i then s else 0
  set hi := if (if b then j else i) = j then t else 1
  have htime (u : ℝ) : AffineMap.lineMap lo hi (endTime b u) = endTime b ((hi - lo) * u) := by
    cases b <;> simp only [lo, hi, endTime, Bool.false_eq_true, ↓reduceIte,
      AffineMap.lineMap_apply_ring'] at ht ⊢ <;> rw [ht] <;> ring
  have h₀ := he (endTime b 0)
  simp only [htime, heq, eval_near_end, mul_zero, zero_smul, add_zero] at h₀
  exact ⟨hi - lo, sub_pos.mpr hlt, by
    simpa only [htime, heq, eval_near_end, mul_one, one_smul, h₀, add_right_inj] using
      he (endTime b 1)⟩

private theorem exists_interval_piece {p : Route} {i j : Fin p.segments} (hij : i ≤ j)
    {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ioc 0 1) (hst : i = j → s < t)
    {B C : Set ℂ}
    (hin : ∀ {l : Fin p.segments} {v : ℝ}, l ∈ Set.Icc i j → v ∈ Set.Icc 0 1 →
      (l = i → s < v) → (l = j → v < t) → p.eval l v ∉ B)
    (hsC : s ∈ Set.Ioo 0 1 → p.eval i s ∈ C) (htC : t ∈ Set.Ioo 0 1 → p.eval j t ∈ C) :
    ∃ (q : Route) (f : ℝ → ℝ), q.start = p.eval i s ∧ q.finish = p.eval j t ∧
      f (p.position i s) = 0 ∧ f (p.position j t) = q.segments ∧
      (∀ k, ∃ l α β, Traces q p k l α β B C f ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, p.position l (AffineMap.lineMap α β u) ∈
          Set.Icc (p.position i s) (p.position j t)) ∧
      (∀ (k : Fin p.segments) {u : ℝ}, k ∈ Set.Icc i j → u ∈ Set.Icc 0 1 →
        (k = i → s ≤ u) → (k = j → u ≤ t) → p.eval k u ∈ q.support) ∧
      (∀ r, q.intersectionParity r = intervalParity p i j s t r) ∧
      (∀ b, (if b then j else i) = p.endSegment b → (if b then t = 1 else s = 0) →
        ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) := by
  classical
  obtain ⟨q, e, hstart, hfinish, hspec, hpos⟩ := p.exists_subroute_between i j hij hs ht hst
  let P (x y : ℝ) := ∃ (k : Fin q.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧
    p.position (e k).val (intervalTime s t e k u) = x ∧ q.position k u = y
  let f (x : ℝ) := if h : ∃ y, P x y then h.choose else 0
  have hf (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
      q.position k u = f (p.position (e k).val (intervalTime s t e k u)) :=
    have h : ∃ y, P (p.position (e k).val (intervalTime s t e k u)) y := ⟨_, k, u, hu, rfl, rfl⟩
    let ⟨l, v, hv, hx, hy⟩ := h.choose_spec
    (hpos k l hu hv hx.symm).trans (hy.trans (dite_eq_left h).symm)
  exact ⟨q, f, hstart, hfinish,
    by simpa [intervalTime, interval_first hij e, position] using (hf 0 ⟨le_rfl, zero_le_one⟩).symm,
    by simpa [intervalTime, interval_last hij e, position, segments] using
      (hf (Fin.last q.bends) ⟨zero_le_one, le_rfl⟩).symm,
    fun k => ⟨_, _, _, Traces.of_interval hspec k (hf k) (hin (e k).property) hsC htC,
      fun _ => interval_position_bounds hspec hs.2.le ht.1.le k⟩,
    fun _ _ hk => mem_support_of_interval hspec hk, intersectionParity_of_interval hspec,
    germ_of_interval hij hspec⟩

private theorem intervalParity_splice {p A M S : Route} {i j : Fin p.segments} (hij : i < j)
    (r : Route) {li ui lj uj : ℝ} (hli : 0 < li) (hi : li < ui) (hui : ui < 1)
    (hlj : 0 < lj) (hj : lj < uj) (huj : uj < 1)
    (hJL : A.finish = (line (p.eval i li) (p.eval j lj)).start)
    (hJM : (A.concat (line (p.eval i li) (p.eval j lj))).finish = M.reverse.start)
    (hJR : ((A.concat (line (p.eval i li) (p.eval j lj))).concat M.reverse).finish =
      (line (p.eval i ui) (p.eval j uj)).start)
    (hJS : (((A.concat (line (p.eval i li) (p.eval j lj))).concat M.reverse).concat
      (line (p.eval i ui) (p.eval j uj))).finish = S.start)
    (hpA : A.intersectionParity r = intervalParity p 0 i 0 li r)
    (hpM : M.intersectionParity r = intervalParity p i j ui lj r)
    (hpS : S.intersectionParity r = intervalParity p j (Fin.last p.bends) uj 1 r)
    (hB₁ : Disjoint (segment ℝ (p.eval i li) (p.eval j lj)) r.support)
    (hB₂ : Disjoint (segment ℝ (p.eval i ui) (p.eval j uj)) r.support)
    (hcuti : Disjoint (segment ℝ (p.eval i li) (p.eval i ui)) r.support)
    (hcutj : Disjoint (segment ℝ (p.eval j lj) (p.eval j uj)) r.support) :
    ((((A.concat (line (p.eval i li) (p.eval j lj))).concat M.reverse).concat
      (line (p.eval i ui) (p.eval j uj))).concat S).intersectionParity r =
      p.intersectionParity r := by
  classical
  simp only [intersectionParity_concat_left _ _ _ hJS, intersectionParity_concat_left _ _ _ hJR,
    intersectionParity_concat_left _ _ _ hJM, intersectionParity_concat_left _ _ _ hJL,
    intersectionParity_reverse_left, hpA, hpM, hpS,
    intersectionParity_eq_false_of_disjoint (support_line _ _ ▸ hB₁),
    intersectionParity_eq_false_of_disjoint (support_line _ _ ▸ hB₂), ← Bool.zero_eq_false,
    add_zero]
  rw [intersectionParity_eq_sum_lines p r, intervalParity, intervalParity, intervalParity,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Set.mem_Icc, Fin.zero_le, Fin.le_last, true_and, and_true, ite_self]
  rcases lt_trichotomy k i with hki | rfl | hik
  · simp [hki.le, hki.ne, hki.not_ge, (hki.trans hij).not_ge]
  · simpa [hij.le, hij.not_ge, hij.ne, eval] using
      (intersectionParity_line_split_of_disjoint hli hi hui hcuti).symm
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · simp [hik.le, hik.ne', hik.not_ge, hkj.le, hkj.ne, hkj.not_ge]
    · simpa [hij.le, hij.not_ge, hij.ne', eval] using
        (intersectionParity_line_split_of_disjoint hlj hj huj hcutj).symm
    · simp [hjk.le, hjk.ne', hjk.not_ge, (hij.trans hjk).not_ge]

private theorem openSegment_embedding_ne {p q : Route} {w : ℂ}
    (f : q.OpenSegmentsThrough w ↪ p.OpenSegmentsThrough w) {a b : Fin q.segments}
    (hab : a ≠ b) (ha : w ∈ openSegment ℝ (q.point a.castSucc) (q.point a.succ))
    (hb : w ∈ openSegment ℝ (q.point b.castSucc) (q.point b.succ)) :
    (f ⟨a, ha⟩).val ≠ (f ⟨b, hb⟩).val :=
  fun h => hab (congrArg Subtype.val (f.injective (Subtype.ext h)))

/-- The geometry of a route obtained by splicing the isolated crossing of segments `i` and `j`
inside the closed disk of center `z` and radius `ρ`. -/
structure IsCrossingSplice (p q : Route) (i j : Fin p.segments) (z : ℂ) (ρ : ℝ) : Prop where
  /-- Splicing keeps the initial endpoint. -/
  start_eq : q.start = p.start
  /-- Splicing keeps the terminal endpoint. -/
  finish_eq : q.finish = p.finish
  /-- The replacement avoids the crossing center. -/
  center_not_mem : z ∉ q.support
  /-- The splice preserves the source route's contact data outside the closed disk. -/
  exterior : PreservesContactsOn p q (Metric.closedBall z ρ)ᶜ
  /-- Both outgoing germs retain their directions. -/
  germs : ∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b
  /-- Equal evaluations inside the closed disk have the same route position. -/
  position_eq_inside : ∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    q.eval k s ∈ Metric.closedBall z ρ → q.eval k s = q.eval l t → q.position k s = q.position l t
  /-- Two visits to the same point at distinct positions lift to distinct source positions,
  retaining each visit's endpoint or interior status. -/
  lift_distinct_positions : ∀ (k l : Fin q.segments) {s t : ℝ}, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    q.eval k s = q.eval l t → q.position k s ≠ q.position l t →
    ∃ (a b : Fin p.segments) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
      p.eval a u = q.eval k s ∧ p.eval b v = q.eval l t ∧ p.position a u ≠ p.position b v ∧
      (s ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1) ∧ (t ∈ Set.Ioo 0 1 ↔ v ∈ Set.Ioo 0 1)
  /-- Nondegenerate source segments give nondegenerate spliced segments. -/
  nondegenerate : (∀ k : Fin p.segments, p.point k.castSucc ≠ p.point k.succ) →
    ∀ k : Fin q.segments, q.point k.castSucc ≠ q.point k.succ
  /-- The support in the closed disk consists of the two disjoint chords joining the cuts. -/
  disk_chords : ∃ li ui lj uj : ℝ, 0 < li ∧ li < ui ∧ ui < 1 ∧ 0 < lj ∧ lj < uj ∧ uj < 1 ∧
    p.eval i li ∈ Metric.sphere z ρ ∧ p.eval i ui ∈ Metric.sphere z ρ ∧
    p.eval j lj ∈ Metric.sphere z ρ ∧ p.eval j uj ∈ Metric.sphere z ρ ∧
    q.support ∩ Metric.closedBall z ρ =
      segment ℝ (p.eval i li) (p.eval j lj) ∪ segment ℝ (p.eval i ui) (p.eval j uj) ∧
    Disjoint (segment ℝ (p.eval i li) (p.eval j lj)) (segment ℝ (p.eval i ui) (p.eval j uj))

namespace IsCrossingSplice

variable {p q : Route} {i j : Fin p.segments} {z : ℂ} {ρ : ℝ}

/-- Every crossing of the replacement is a source crossing outside the disk. -/
theorem crossings_subset (h : IsCrossingSplice p q i j z ρ) :
    openSegmentCrossings (fun k : Fin q.segments => q.point k.castSucc) (fun k => q.point k.succ) ⊆
      openSegmentCrossings (fun k : Fin p.segments => p.point k.castSucc)
        (fun k => p.point k.succ) \ Metric.closedBall z ρ := by
  rintro w ⟨k, l, hkl, hk, hl⟩
  have hw : w ∉ Metric.closedBall z ρ := fun hw =>
    let ⟨u, hu, hku⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hk
    let ⟨v, hv, hlv⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hl
    hkl (index_time_eq_of_position_eq_of_mem_Ioo (Set.Ioo_subset_Icc_self hu) hv
      (h.position_eq_inside k l (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hv)
        (by simpa only [eval, hku] using hw) (hku.trans hlv.symm))).1
  obtain ⟨f, _⟩ := h.exterior.open_segments w hw
  exact ⟨⟨(f ⟨k, hk⟩).val, (f ⟨l, hl⟩).val, openSegment_embedding_ne f hkl hk hl,
    (f ⟨k, hk⟩).property, (f ⟨l, hl⟩).property⟩, hw⟩

/-- Distinct listed points remain distinct. -/
theorem points_injective (h : IsCrossingSplice p q i j z ρ) (hp : Function.Injective p.point) :
    Function.Injective q.point := fun a b he => by_contra fun hab => by
  obtain ⟨k, s, hs, hsb, hqa, hsa⟩ := exists_parameter_at_point q a
  obtain ⟨l, t, ht, htb, hqb, htbPos⟩ := exists_parameter_at_point q b
  obtain ⟨i', j', u, v, hu, hv, hi, hj, hne, hsU, htV⟩ := h.lift_distinct_positions k l hs ht
    (hqa.trans (he.trans hqb.symm)) (hsa ▸ htbPos ▸ fun heq => hab (Fin.ext (mod_cast heq)))
  obtain ⟨a', hpa, huPos⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
  obtain ⟨b', hpb, hvPos⟩ := exists_point_at_end_parameter j' hv (htb ∘ htV.mpr)
  exact hne (by
    rw [huPos, hvPos,
      hp (hpa.symm.trans (hi.trans (hqa.trans (he.trans (hqb.symm.trans (hj.symm.trans hpb))))))])

/-- Listed points still avoid every open segment if they do so in the source. -/
theorem points_avoid_open (h : IsCrossingSplice p q i j z ρ)
    (hp : ∀ (a : Fin (p.segments + 1)) (k : Fin p.segments),
      p.point a ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ))
    (a : Fin (q.segments + 1)) (l : Fin q.segments) :
    q.point a ∉ openSegment ℝ (q.point l.castSucc) (q.point l.succ) := fun he => by
  obtain ⟨t, ht, hqb⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset he
  obtain ⟨k, s, hs, hsb, hqa, _⟩ := exists_parameter_at_point q a
  obtain ⟨i', j', u, v, hu, _, hi, hj, _, hsU, htV⟩ := h.lift_distinct_positions k l hs
    (Set.Ioo_subset_Icc_self ht) (hqa.trans hqb.symm)
    (fun heq => hsb ((index_time_eq_of_position_eq_of_mem_Ioo hs ht heq).2 ▸ ht))
  obtain ⟨a', hpa, _⟩ := exists_point_at_end_parameter i' hu (hsb ∘ hsU.mpr)
  exact hp a' j' ((hpa.symm.trans (hi.trans (hqa.trans (hqb.symm.trans hj.symm)))) ▸
    lineMap_mem_openSegment ℝ _ _ (htV.mp ht))

end IsCrossingSplice

/-- Replace an isolated double crossing by two disjoint chords and reverse the intervening
subroute. The resulting `IsCrossingSplice` keeps the outer endpoints and germ directions,
preserves contacts outside the closed disk, and has unique route positions inside it. -/
theorem exists_splice_of_isolated_crossing (p : Route) (i j : Fin p.segments) (hij : i < j)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hzi : z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ))
    (hzj : z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ))
    (hpair : (segment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      segment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton)
    (hends : ∀ k, p.point k ∉ Metric.closedBall z ρ)
    (honly : ∀ k : Fin p.segments, k ≠ i → k ≠ j →
      Disjoint (segment ℝ (p.point k.castSucc) (p.point k.succ)) (Metric.closedBall z ρ)) :
    ∃ q : Route, IsCrossingSplice p q i j z ρ := by
  classical
  obtain ⟨li, ui, hli, hi₀, hui, hiB, hiS, hiM⟩ :=
    exists_closedBall_lineMap_cuts hρ hzi (hends i.castSucc) (hends i.succ)
  obtain ⟨lj, uj, hlj, hj₀, huj, hjB, hjS, hjM⟩ :=
    exists_closedBall_lineMap_cuts hρ hzj (hends j.castSucc) (hends j.succ)
  let B := Metric.closedBall z ρ
  let C := Metric.sphere z ρ
  let cs : Bool → ℂ := fun t => p.eval i (cond t ui li)
  let ce : Bool → ℂ := fun t => p.eval j (cond t uj lj)
  have hSC (t : Bool) : cs t ∈ C ∧ ce t ∈ C := Bool.casesOn t
    ⟨(hiS li).mpr (.inl rfl), (hjS lj).mpr (.inl rfl)⟩
    ⟨(hiS ui).mpr (.inr rfl), (hjS uj).mpr (.inr rfl)⟩
  have hsegB {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) := (convex_closedBall z ρ).segment_subset
    (Metric.sphere_subset_closedBall hx) (Metric.sphere_subset_closedBall hy)
  have hne (s t : Bool) : cs s ≠ ce t := fun h => hρ.ne' <| by
    have hcs : cs s ∈ segment ℝ (p.point i.castSucc) (p.point i.succ) :=
      s.casesOn (lineMap_mem_segment ℝ _ _ ⟨hli.le, (hi₀.trans hui).le⟩)
        (lineMap_mem_segment ℝ _ _ ⟨(hli.trans hi₀).le, hui.le⟩)
    have hce : ce t ∈ segment ℝ (p.point j.castSucc) (p.point j.succ) :=
      t.casesOn (lineMap_mem_segment ℝ _ _ ⟨hlj.le, (hj₀.trans huj).le⟩)
        (lineMap_mem_segment ℝ _ _ ⟨(hlj.trans hj₀).le, huj.le⟩)
    have heq : cs s = z := hpair ⟨hcs, h ▸ hce⟩
      ⟨openSegment_subset_segment ℝ _ _ hzi, openSegment_subset_segment ℝ _ _ hzj⟩
    simpa [heq] using (Metric.mem_sphere.mp (hSC s).1).symm
  have hdisj : Disjoint (segment ℝ (cs false) (ce false)) (segment ℝ (cs true) (ce true)) :=
    disjoint_segments_of_antipodal_pairs (hSC false).1 (hSC false).2 (hne true false).symm hiM hjM
  have hmemB {k : Fin p.segments} {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : p.eval k u ∈ B) :
      (k = i ∧ u ∈ Set.Icc li ui) ∨ (k = j ∧ u ∈ Set.Icc lj uj) :=
    if hi : k = i then .inl ⟨hi, (hiB u).mp (hi ▸ hw)⟩
    else if hj : k = j then .inr ⟨hj, (hjB u).mp (hj ▸ hw)⟩
    else (Set.disjoint_left.mp (honly k hi hj) (lineMap_mem_segment ℝ _ _ hu) hw).elim
  have hspan : p.position i ui ≤ p.position j lj := (add_le_add_right hui.le _).trans
    ((mod_cast hij : (i.val : ℝ) + 1 ≤ j.val).trans (le_add_of_nonneg_right hlj.le))
  have hiGap : p.position i li < p.position i ui := add_lt_add_right hi₀ _
  have hjGap : p.position j lj < p.position j uj := add_lt_add_right hj₀ _
  obtain ⟨A, fA, hA₀, hA₁, _, hfA₁, htA, hcA, hpA, hgA⟩ := exists_interval_piece (B := B) (C := C)
    (Fin.zero_le i) ⟨le_rfl, zero_lt_one⟩ ⟨hli, by linarith⟩ (fun _ => hli)
    (fun hk hv _ hlt hw => (hmemB hv hw).elim (fun ⟨h, hiu⟩ => (hlt h).not_ge hiu.1)
      (fun ⟨h, _⟩ => hij.not_ge (h ▸ hk.2))) (fun h => (h.1.ne rfl).elim) fun _ => (hSC false).1
  obtain ⟨M, fM, hM₀, hM₁, hfM₀, hfM₁, htM, hcM, hpM, _⟩ := exists_interval_piece (B := B) (C := C)
    hij.le ⟨by linarith, hui⟩ ⟨hlj, by linarith⟩ (fun h => (hij.ne h).elim)
    (fun _ hv hgt hlt hw => (hmemB hv hw).elim (fun ⟨h, hiu⟩ => (hgt h).not_ge hiu.2)
      (fun ⟨h, hju⟩ => (hlt h).not_ge hju.1)) (fun _ => (hSC true).1) fun _ => (hSC false).2
  obtain ⟨S, fS, hS₀, hS₁, hfS₀, _, htS, hcS, hpS, hgS⟩ := exists_interval_piece (B := B) (C := C)
    (Fin.le_last j) ⟨by linarith, huj⟩ ⟨zero_lt_one, le_rfl⟩ (fun _ => huj)
    (fun hk hv hgt _ hw => (hmemB hv hw).elim (fun ⟨h, _⟩ => hij.not_ge (h ▸ hk.1))
      (fun ⟨h, hju⟩ => (hgt h).not_ge hju.2)) (fun _ => (hSC true).2) fun h => (h.2.ne rfl).elim
  let q₁ := A.concat (line (cs false) (ce false))
  let q₂ := q₁.concat M.reverse
  let q₃ := q₂.concat (line (cs true) (ce true))
  let q := q₃.concat S
  have hJL : A.finish = (line (cs false) (ce false)).start := hA₁
  have hJM : q₁.finish = M.reverse.start :=
    (finish_concat hJL).trans (hM₁.symm.trans (endpoint_reverse M false).symm)
  have hJR : q₂.finish = (line (cs true) (ce true)).start :=
    (finish_concat hJM).trans ((endpoint_reverse M true).trans hM₀)
  have hJS : q₃.finish = S.start := (finish_concat hJR).trans hS₀.symm
  let coff : Bool → ℕ := fun t => if t then q₂.segments else A.segments
  let φ (x : ℝ) : ℝ := if x ≤ p.position i li then fA x else
    if x ≤ p.position j lj then (q₁.segments : ℝ) + (M.segments - fM x)
    else (q₃.segments : ℝ) + fS x
  have hq : q.support = (A.support ∪ M.support ∪ S.support) ∪
      (segment ℝ (cs false) (ce false) ∪ segment ℝ (cs true) (ce true)) := by
    simp only [q, q₃, q₂, q₁, support_concat _ _ hJS, support_concat _ _ hJR,
      support_concat _ _ hJM, support_concat _ _ hJL, support_reverse, support_line]
    ac_rfl
  have hview (k : Fin q.segments) : (∃ l α β, Traces q p k l α β B C φ) ∨
      (∃ t : Bool, k.val = coff t ∧ ∀ u, q.eval k u = AffineMap.lineMap (cs t) (ce t) u) := by
    rcases concat_eval_cases q₃ S hJS k with ⟨k, h₄, he₄⟩ | ⟨l, hk, he⟩
    · rcases concat_eval_cases q₂ _ hJR k with ⟨k, h₃, he₃⟩ | ⟨kR, hR, heR⟩
      · rcases concat_eval_cases q₁ M.reverse hJM k with ⟨k, h₂, he₂⟩ | ⟨l, hk, he⟩
        · rcases concat_eval_cases A _ hJL k with ⟨l, hk, he⟩ | ⟨kL, hL, heL⟩
          · exact (htA l).elim fun _ ⟨_, _, ht, hb⟩ => .inl ⟨_, _, _, ht.shift (off := 0) (by omega)
              (fun u => (he₄ u).trans ((he₃ u).trans ((he₂ u).trans (he u)))) fun u hu => by
                simp [φ, (hb u hu).2]⟩
          · exact .inr ⟨false, by simp [coff, h₄, h₃, h₂, hL, Fin.val_eq_zero kL], fun u =>
              (he₄ u).trans ((he₃ u).trans ((he₂ u).trans ((heL u).trans (eval_line _ _ kL u))))⟩
        · exact (htM l.rev).elim fun _ ⟨α, β, ht, hb⟩ => .inl ⟨_, _, _,
            ht.reverse.shift (off := q₁.segments) (by omega)
              (fun u => (he₄ u).trans ((he₃ u).trans (he u))) fun u hu => by
                have hmb := AffineMap.lineMap_apply_one_sub α β u ▸ hb _ (Set.Icc.one_sub_mem hu)
                simp [φ, not_le.mpr (hiGap.trans_le hmb.1), hmb.2]⟩
      · exact .inr ⟨true, by simp [coff, h₄, hR, Fin.val_eq_zero kR],
          fun u => (he₄ u).trans ((heR u).trans (eval_line _ _ kR u))⟩
    · exact (htS l).elim fun _ ⟨_, _, ht, hb⟩ => .inl ⟨_, _, _, ht.shift hk he fun u hu => by
        simp [φ, not_le.mpr ((hiGap.trans_le hspan).trans (hjGap.trans_le (hb u hu).1)),
          not_le.mpr (hjGap.trans_le (hb u hu).1)]⟩
  have htrace (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∉ B) :=
    (hview k).elim id fun ⟨t, _, hc⟩ =>
      (hw (hsegB (hSC t).1 (hSC t).2 (hc u ▸ lineMap_mem_segment ℝ (cs t) (ce t) hu))).elim
  have hcontact (k : Fin q.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (hw : q.eval k u ∈ B) :
      ∃ (t : Bool) (v : ℝ), v ∈ Set.Icc 0 1 ∧ q.eval k u = AffineMap.lineMap (cs t) (ce t) v ∧
        q.position k u = (coff t : ℝ) + v := by
    rcases hview k with ⟨l, _, _, ht⟩ | ⟨t, hk, he⟩
    · have hs := ht.eval_mem_C_of_mem_B (hends _) (hends _) hu hw
      have hpos := ht.pos_eq u hu
      rw [ht.eval_eq] at hw ⊢
      rcases hmemB (ht.lineMap_mem_Icc hu) hw with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases (hiS _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [⟨false, 0, ⟨le_rfl, zero_le_one⟩, by simp [cs], by simp [hpos, φ, coff, hfA₁]⟩,
          ⟨true, 0, ⟨le_rfl, zero_le_one⟩, by simp [cs],
            by simp [hpos, φ, coff, hiGap.not_ge, hspan, hfM₀, q₂, reverse, segments]⟩]
      · rcases (hjS _).mp hs with h | h <;> rw [h] at hpos ⊢
        exacts [⟨false, 1, ⟨zero_le_one, le_rfl⟩, by simp [ce],
            by simp [hpos, φ, coff, (hiGap.trans_le hspan).not_ge, hfM₁, q₁, line, segments]⟩,
          ⟨true, 1, ⟨zero_le_one, le_rfl⟩, by simp [ce], by simp [hpos, φ, coff,
            ((hiGap.trans_le hspan).trans hjGap).not_ge, hjGap.not_ge, hfS₀, q₃, line, segments]⟩]
    · exact ⟨t, u, hu, he u, by simp [position, hk]⟩
  have hpositions (k l : Fin q.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
      (hw : q.eval k s ∈ B) (he : q.eval k s = q.eval l t) : q.position k s = q.position l t :=
    let ⟨tk, _, hx, hx₁, hx₂⟩ := hcontact k hs hw
    let ⟨tl, _, hy, hy₁, hy₂⟩ := hcontact l ht (he ▸ hw)
    have he' := hx₁.symm.trans (he.trans hy₁)
    if htk : tk = tl then by
      subst htk
      rw [hx₂, hy₂, AffineMap.lineMap_injective ℝ (hne _ _) he']
    else (Set.disjoint_left.mp (by
      cases tk <;> cases tl <;> first | exact (htk rfl).elim | exact hdisj | exact hdisj.symm)
      (lineMap_mem_segment ℝ _ _ hx) (he' ▸ lineMap_mem_segment ℝ _ _ hy)).elim
  have hDisk : q.support ∩ B = segment ℝ (cs false) (ce false) ∪ segment ℝ (cs true) (ce true) :=
    Set.Subset.antisymm (fun _ ⟨hw, hd⟩ =>
      let ⟨k, _, hu, hku⟩ := (q.mem_support_iff _).mp hw
      let ⟨t, _, hv, he, _⟩ := hcontact k hu (hku.symm ▸ hd)
      hku ▸ he.symm ▸ (by cases t <;> simp [lineMap_mem_segment ℝ _ _ hv]))
      fun _ hw => ⟨hq.symm ▸ .inr hw,
        Set.union_subset (hsegB (hSC false).1 (hSC false).2) (hsegB (hSC true).1 (hSC true).2) hw⟩
  refine ⟨q, {
    start_eq := (start_concat hJS).trans <| (start_concat hJR).trans <| (start_concat hJM).trans <|
      (start_concat hJL).trans (hA₀.trans (eval_zero p 0))
    finish_eq := (finish_concat hJS).trans (hS₁.trans (eval_one p _))
    center_not_mem := fun hz =>
      have himg : (AffineEquiv.pointReflection ℝ z) '' segment ℝ (cs false) (ce false) =
          segment ℝ (cs true) (ce true) :=
        (image_segment ℝ (AffineEquiv.pointReflection ℝ z).toAffineMap _ _).trans
          (congrArg₂ (segment ℝ) (midpoint_eq_iff.mp hiM) (midpoint_eq_iff.mp hjM))
      have hmem : z ∈ segment ℝ (cs true) (ce true) ↔ z ∈ segment ℝ (cs false) (ce false) := by
        simpa only [himg, AffineEquiv.pointReflection_self] using
          (AffineEquiv.pointReflection ℝ z).injective.mem_set_image
            (a := z) (s := segment ℝ (cs false) (ce false))
      (hDisk.subset ⟨hz, Metric.mem_closedBall_self hρ.le⟩).elim
        (fun h => Set.disjoint_left.mp hdisj h (hmem.mpr h))
        fun h => Set.disjoint_left.mp hdisj (hmem.mp h) h
    exterior := PreservesContactsOn.of_traces Metric.sphere_subset_closedBall htrace
      (fun w ⟨hw, hout⟩ => by
        obtain ⟨k, u, hu, rfl⟩ := (p.mem_support_iff w).mp hw
        rw [hq]
        exact .inl <|
          if hA : k < i ∨ k = i ∧ u ≤ li then
            .inl (.inl (hcA k ⟨Fin.zero_le _, hA.elim le_of_lt (·.1.le)⟩ hu (fun _ => hu.1)
              fun hk => hA.elim (absurd hk ∘ ne_of_lt) (·.2)))
          else if hS : j < k ∨ k = j ∧ uj ≤ u then
            .inr (hcS k ⟨hS.elim le_of_lt (·.1.symm.le), Fin.le_last _⟩ hu
              (fun hk => hS.elim (absurd hk ∘ ne_of_gt) (·.2)) fun _ => hu.2)
          else
            .inl (.inr (hcM k ⟨not_lt.mp fun h => hA (.inl h), not_lt.mp fun h => hS (.inl h)⟩ hu
              (fun hk => (not_le.mp fun h => (not_and_or.mp ((hiB u).not.mp (hk ▸ hout))).elim
                (fun hl => hA (.inr ⟨hk, (not_le.mp hl).le⟩)) (· h)).le)
              fun hk => (not_le.mp fun h => (not_and_or.mp ((hjB u).not.mp (hk ▸ hout))).elim
                (· h) fun hu' => hS (.inr ⟨hk, (not_le.mp hu').le⟩)).le)))
      fun r hr =>
        have hBd {a b} (ha : a ∈ C) (hb : b ∈ C) :=
          (Set.subset_compl_iff_disjoint_left.mp hr).mono_left (hsegB ha hb)
        intervalParity_splice hij r hli hi₀ hui hlj hj₀ huj hJL hJM hJR hJS (hpA r) (hpM r)
          (hpS r) (hBd (hSC false).1 (hSC false).2) (hBd (hSC true).1 (hSC true).2)
          (hBd (hSC false).1 (hSC true).1) (hBd (hSC false).2 (hSC true).2)
    germs := by
      rintro (_ | _) <;> simp only [q, q₃, q₂, q₁, germ_concat _ _ hJS, germ_concat _ _ hJR,
        germ_concat _ _ hJM, germ_concat _ _ hJL, Bool.false_eq_true, ↓reduceIte]
      exacts [hgA false rfl rfl, hgS true rfl rfl]
    position_eq_inside := hpositions
    lift_distinct_positions := fun k l _ _ hs ht he hpos =>
      have hw : q.eval k _ ∉ B := fun h => hpos (hpositions k l hs ht h he)
      let ⟨a', _, _, hta⟩ := htrace k hs hw
      let ⟨b', _, _, htb⟩ := htrace l ht (he ▸ hw)
      let ⟨hu, hea, hsU, hpa⟩ := hta.lift_visit Metric.sphere_subset_closedBall hs hw
      let ⟨hv, heb, htV, hpb⟩ := htb.lift_visit Metric.sphere_subset_closedBall ht (he ▸ hw)
      ⟨a', b', _, _, hu, hv, hea, heb, fun heq => hpos (by rw [hpa, hpb, heq]), hsU, htV⟩
    nondegenerate := fun hp k he =>
      have he' := (q.eval_zero k).trans (he.trans (q.eval_one k).symm)
      zero_ne_one <| (hview k).elim
        (fun ⟨l, _, _, ht⟩ => AffineMap.lineMap_injective ℝ ht.ne
          (AffineMap.lineMap_injective ℝ (hp l) ((ht.eval_eq 0).symm.trans
            (he'.trans (ht.eval_eq 1)))))
        fun ⟨t, _, hc⟩ => AffineMap.lineMap_injective ℝ (hne t t)
          ((hc 0).symm.trans (he'.trans (hc 1)))
    disk_chords := ⟨li, ui, lj, uj, hli, hi₀, hui, hlj, hj₀, huj,
      (hSC false).1, (hSC true).1, (hSC false).2, (hSC true).2, hDisk, hdisj⟩ }⟩

end Cslib.Polygonal.Route

/-! ### Simplifying polygonal routes with isolated double crossings -/

namespace Cslib.Polygonal.Route

/-- Regularity of one open route, allowing crossings only between two segment interiors
on different supporting lines. -/
structure HasRegularSelfContacts (p : Route) : Prop where
  /-- All listed points, including the outer endpoints, are distinct. -/
  points_injective : Function.Injective p.point
  /-- A listed point is never in an open segment of the route. -/
  points_avoid_open : ∀ (a : Fin (p.segments + 1)) (i : Fin p.segments),
    p.point a ∉ openSegment ℝ (p.point i.castSucc) (p.point i.succ)
  /-- Distinct open segments that meet have distinct supporting lines. -/
  lines_ne : ∀ (i j : Fin p.segments), i ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    affineSpan ℝ ({p.point i.castSucc, p.point i.succ} : Set ℂ) ≠
      affineSpan ℝ ({p.point j.castSucc, p.point j.succ} : Set ℂ)
  /-- No third open segment meets a crossing. -/
  no_open_triple : ∀ (i j k : Fin p.segments), i ≠ j → k ≠ i → k ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    z ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ)

private abbrev crossings (p : Route) : Set ℂ := openSegmentCrossings
  (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)

private theorem HasRegularSelfContacts.open_inter_subsingleton {p : Route}
    (h : p.HasRegularSelfContacts) (i j : Fin p.segments) (hij : i ≠ j) :
    (openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      openSegment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton := fun w hw _ hw' =>
  (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hij w hw.1 hw.2)).anti
    (Set.inter_subset_inter (openSegment_subset_segment ℝ _ _) (openSegment_subset_segment ℝ _ _))
    hw hw'

private theorem simple_of_no_crossings {p : Route} (h : p.HasRegularSelfContacts)
    (hcross : crossings p = ∅) : p.IsSimple := fun i j s t hs ht he => .inl <| by
  by_cases hsi : s ∈ Set.Ioo 0 1 <;> by_cases htj : t ∈ Set.Ioo 0 1
  · obtain rfl : i = j := by_contra fun hn => hcross.subset
      ⟨i, j, hn, lineMap_mem_openSegment ℝ _ _ hsi,
        Set.mem_of_eq_of_mem he (lineMap_mem_openSegment ℝ _ _ htj)⟩
    exact congrArg (p.position i) (AffineMap.lineMap_injective ℝ
      (fun hk => by simpa using congrArg Fin.val (h.points_injective hk)) he)
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter j ht htj
    exact (h.points_avoid_open a i ((he.trans ha) ▸ lineMap_mem_openSegment ℝ _ _ hsi)).elim
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter i hs hsi
    exact (h.points_avoid_open a j ((he.symm.trans ha) ▸ lineMap_mem_openSegment ℝ _ _ htj)).elim
  · obtain ⟨a, ha, hpa⟩ := exists_point_at_end_parameter i hs hsi
    obtain ⟨b, hb, hpb⟩ := exists_point_at_end_parameter j ht htj
    rw [hpa, hpb, h.points_injective (ha.symm.trans (he.trans hb))]

private theorem splice_smaller {p : Route} (h : p.HasRegularSelfContacts) {K : Set ℂ}
    (hK : IsClosed K) (havoid : Disjoint (crossings p) K) {z : ℂ} (hz : z ∈ crossings p) :
    ∃ q : Route, q.HasRegularSelfContacts ∧ crossings q ⊂ crossings p ∧
      q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  obtain ⟨_, R, hpos, _, hlocal⟩ := exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    (Set.finite_range p.point) (Set.disjoint_left.mpr fun _ ⟨i, _, _, hi, _⟩ ⟨a, ha⟩ =>
      h.points_avoid_open a i (ha ▸ hi)) h.open_inter_subsingleton
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z (Set.disjoint_left.mp havoid hz)
  have hmin : 0 < min (R z) δ := lt_min (hpos z hz) hδ
  have hB : Metric.closedBall z (min (R z) δ / 2) ⊆ Metric.closedBall z (R z) :=
    Metric.closedBall_subset_closedBall ((half_lt_self hmin).le.trans (min_le_left _ _))
  obtain ⟨i, j, hlt, hi, hj⟩ : ∃ i j : Fin p.segments, i < j ∧
      z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∧
      z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) :=
    let ⟨i, j, hij, hi, hj⟩ := hz
    (lt_or_gt_of_ne hij).elim (⟨i, j, ·, hi, hj⟩) (⟨j, i, ·, hj, hi⟩)
  obtain ⟨q, splice⟩ := p.exists_splice_of_isolated_crossing i j hlt (half_pos hmin) hi hj
    (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hlt.ne z hi hj))
    (fun a ha => Set.disjoint_left.mp (hlocal z hz).1 (hB ha) (Set.mem_range_self a))
    fun k hki hkj => ((hlocal z hz).2 k fun he => h.no_open_triple i j k hlt.ne hki hkj z hi hj
      (mem_openSegment_of_ne_left_right (fun hk => h.points_avoid_open k.castSucc i (hk ▸ hi))
        (fun hk => h.points_avoid_open k.succ i (hk ▸ hi)) he)).symm.mono_right hB
  exact ⟨q,
    ⟨splice.points_injective h.points_injective, splice.points_avoid_open h.points_avoid_open,
      fun a b hab w ha hb =>
        let ⟨f, hf⟩ :=
          splice.exterior.open_segments w (splice.crossings_subset ⟨a, b, hab, ha, hb⟩).2
        (hf ⟨a, ha⟩).symm ▸ (hf ⟨b, hb⟩).symm ▸ h.lines_ne _ _
          (openSegment_embedding_ne f hab ha hb) w (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property,
      fun a b c hab hca hcb w ha hb hc =>
        let ⟨f, _⟩ :=
          splice.exterior.open_segments w (splice.crossings_subset ⟨a, b, hab, ha, hb⟩).2
        h.no_open_triple _ _ _ (openSegment_embedding_ne f hab ha hb)
          (openSegment_embedding_ne f hca hc ha) (openSegment_embedding_ne f hcb hc hb) w
          (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property (f ⟨c, hc⟩).property⟩,
    Set.ssubset_iff_exists.mpr ⟨fun _ hw => (splice.crossings_subset hw).1, z, hz,
      fun hw => (splice.crossings_subset hw).2 (Metric.mem_closedBall_self (half_pos hmin).le)⟩,
    splice.start_eq, splice.finish_eq, splice.germs, splice.exterior.mono
      (Set.disjoint_left.mpr fun _ hw => hball
        (Metric.closedBall_subset_ball
          ((half_lt_self hmin).trans_le (min_le_right _ _)) hw)).subset_compl_left⟩

/-- A route with regular self-contacts has a simple replacement with the same ends and
outgoing directions. A closed set disjoint from the original crossing points retains its
continuous support, visit data and crossing parity with every observer route it contains. -/
theorem HasRegularSelfContacts.exists_simple_replacement {p : Route}
    (h : p.HasRegularSelfContacts) {K : Set ℂ} (hK : IsClosed K)
    (havoid : Disjoint (openSegmentCrossings (fun i : Fin p.segments => p.point i.castSucc)
      (fun i => p.point i.succ)) K) :
    ∃ q : Route, q.IsSimple ∧ q.HasRegularSelfContacts ∧ q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  by_cases hemp : crossings p = ∅
  · exact ⟨p, simple_of_no_crossings h hemp, h, rfl, rfl,
      fun b => ⟨1, zero_lt_one, (one_smul ℝ (p.germ b)).symm⟩,
      ⟨rfl, fun _ _ => rfl, fun i _ ht _ => ⟨i, _, ht, rfl, Iff.rfl⟩,
        fun _ _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩⟩⟩
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hemp
  obtain ⟨q, hq, hsubset, hstart, hfinish, hg, hpq⟩ := splice_smaller h hK havoid hz
  have hlt := Set.ncard_lt_ncard hsubset (exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    Set.finite_empty (Set.disjoint_empty _) h.open_inter_subsingleton).1
  obtain ⟨r, hr, hrreg, hrs, hrf, hrg, hqr⟩ :=
    hq.exists_simple_replacement hK (havoid.mono_left hsubset.subset)
  exact ⟨r, hr, hrreg, hrs.trans hstart, hrf.trans hfinish,
    fun b => (hrg b).elim fun c ⟨hc, hcr⟩ => (hg b).elim fun d ⟨hd, hdq⟩ =>
      ⟨c * d, mul_pos hc hd, hcr.trans (hdq ▸ (mul_smul c d _).symm)⟩,
    ⟨hqr.support_eq.trans hpq.support_eq,
      fun s hs => (hqr.parity_eq s hs).trans (hpq.parity_eq s hs),
      fun i _ ht hk => (hqr.visits i ht hk).elim fun j ⟨u, hu, huq, htu⟩ =>
        (hpq.visits j hu (huq ▸ hk)).elim fun k ⟨v, hv, hvp, huv⟩ =>
          ⟨k, v, hv, hvp.trans huq, htu.trans huv⟩,
      fun w hw => (hqr.open_segments w hw).elim fun f hf =>
        (hpq.open_segments w hw).elim fun g hg => ⟨f.trans g, fun i => (hf i).trans (hg (f i))⟩⟩⟩
termination_by (crossings p).ncard

end Cslib.Polygonal.Route

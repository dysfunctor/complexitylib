/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.PowerMidpoint
public import CslibFrontier.Foundations.Geometry.CAT0.TableSubclass
import CslibFrontier.Foundations.Geometry.CAT0.MidpointGrid

/-!
# Realizing power-realizable tables inside the power-realizable subclass

After Lemma 6.4 of [OpenAI2026HamiltonianPermanent], extend a table by successively adjoining
midpoints. Compactness of the tables on formal midpoint terms yields a single realization in
which every finite tuple of terms is power-realizable. Take the closure of the evaluated terms.
-/

public section

open Filter Topology Set

namespace Cslib.CAT0.HadamardClass

variable {A : Type*} {M : HadamardClass} {d : A → A → ℝ}

private structure Stage (M : HadamardClass) (d : A → A → ℝ) where
  labels : Finset (FreeMagma A)
  leaf : ∀ a, FreeMagma.of a ∈ labels
  children : ∀ p q, p * q ∈ labels → p ∈ labels ∧ q ∈ labels
  table : FreeMagma A → FreeMagma A → ℝ
  mem : table ∈ M.midpointTermTables {d}
  power : M.PowerRealizable fun x y : labels => table x y

private theorem initialStage [Finite A] (h : M.PowerRealizable d) :
    Nonempty (Stage M d) := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨t, ht, hleaf⟩ := (h.allowed).exists_midpointTermTable (Set.mem_singleton d)
  let S := Finset.univ.image (FreeMagma.of : A → FreeMagma A)
  have leaf (z : S) : ∃ a : A, FreeMagma.of a = z.val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp z.property
    exact ⟨a, ha⟩
  choose f hf using leaf
  refine ⟨⟨S, fun a => by simp [S], fun p q hpq => ?_, t, ht, ?_⟩⟩
  · obtain ⟨_, _, hh⟩ := Finset.mem_image.mp hpq
    cases hh
  · convert h.comp f using 1
    funext x y
    rw [← hf x, ← hf y, hleaf]

private theorem Stage.extend (s : Stage M d) {p q : FreeMagma A} (hp : p ∈ s.labels)
    (hq : q ∈ s.labels) : ∃ r : Stage M d, s.labels ⊆ r.labels ∧ p * q ∈ r.labels := by
  classical
  obtain ⟨Y, _, f, hY, hdist, hmid, hpow⟩ := s.power.exists_realized_midpoint
    ⟨p, hp⟩ ⟨q, hq⟩
  let := M.cat0 Y hY
  let leaves (a : A) := f (some ⟨.of a, s.leaf a⟩)
  let g := FreeMagma.rec (motive := fun _ : FreeMagma A => Y) leaves
    (fun _ _ x y => mid x y)
  have old (t : FreeMagma A) (ht : t ∈ s.labels) : g t = f (some ⟨t, ht⟩) := by
    induction t using FreeMagma.rec with
    | of a => rfl
    | mul u v hu hv =>
      obtain ⟨hu', hv'⟩ := s.children u v ht
      change mid (g u) (g v) = _
      rw [hu hu', hv hv']
      symm
      apply eq_mid_of_dist <;> simp only [hdist]
      · exact (s.mem.2.2 u v).1
      · exact (s.mem.2.2 u v).2
  have newpt : g (p * q) = f none := by
    change mid (g p) (g q) = _
    rw [old p hp, old q hq, hmid]
  let S := insert (p * q) s.labels
  let project (t : S) : Option s.labels := if h : t.val ∈ s.labels then some ⟨t.val, h⟩ else none
  have agree (t : S) : g t = f (project t) := by
    by_cases ht : t.val ∈ s.labels
    · simpa [project, ht] using old t.val ht
    · have eqn := (Finset.mem_insert.mp t.property).resolve_right ht
      simp only [project, dite_eq_right ht, eqn]
      exact newpt
  have sub : s.labels ⊆ S := Finset.subset_insert _ _
  refine ⟨⟨S, fun a => sub (s.leaf a), ?_, fun u v => dist (g u) (g v), ?_, ?_⟩, sub,
    Finset.mem_insert_self _ _⟩
  · intro u v huv
    rcases Finset.mem_insert.mp huv with eqn | hold
    · cases eqn
      exact ⟨sub hp, sub hq⟩
    · exact ⟨sub (s.children u v hold).1, sub (s.children u v hold).2⟩
  · refine ⟨allowed_dist hY g, ?_, fun u v => ⟨dist_mid_left _ _, dist_mid_right _ _⟩⟩
    apply Set.mem_singleton_iff.mpr
    funext u v
    exact (hdist _ _).trans (congrFun (congrFun s.mem.2.1 u) v)
  · simpa only [agree] using hpow.comp project

private theorem Stage.includeTerm (s : Stage M d) (t : FreeMagma A) :
    ∃ r : Stage M d, s.labels ⊆ r.labels ∧ t ∈ r.labels := by
  induction t using FreeMagma.rec generalizing s with
  | of a => exact ⟨s, fun _ h => h, s.leaf a⟩
  | mul p q ihp ihq =>
    obtain ⟨u, hsu, hp⟩ := ihp s
    obtain ⟨v, huv, hq⟩ := ihq u
    obtain ⟨w, hvw, hpq⟩ := v.extend (huv hp) hq
    exact ⟨w, fun _ h => hvw (huv (hsu h)), hpq⟩

private theorem Stage.includeFinset (s : Stage M d) (T : Finset (FreeMagma A)) :
    ∃ r : Stage M d, s.labels ⊆ r.labels ∧ T ⊆ r.labels := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨s, fun _ h => h, Finset.empty_subset _⟩
  | insert t T _ ih =>
    obtain ⟨u, hsu, hT⟩ := ih
    obtain ⟨v, huv, ht⟩ := u.includeTerm t
    exact ⟨v, fun _ h => huv (hsu h), Finset.insert_subset ht (fun _ h => huv (hT h))⟩

private theorem exists_term_table [Finite A] (h : M.PowerRealizable d)
    :
    ∃ t ∈ M.midpointTermTables {d}, ∀ S : Finset (FreeMagma A),
      M.PowerRealizable (fun x y : S => t x y) := by
  classical
  let P (S : Finset (FreeMagma A)) := {t : FreeMagma A → FreeMagma A → ℝ |
    M.PowerRealizable fun x y : S => t x y}
  have hc (S) : IsClosed (P S) := M.isClosed_powerRealizable.preimage
    (continuous_pi fun x => continuous_pi fun y =>
      (continuous_apply y.val).comp (continuous_apply x.val))
  have compact := M.isCompact_midpointTermTables (isCompact_singleton (x := d))
  obtain ⟨t, ht, hP⟩ := compact.inter_iInter_nonempty P hc (fun F => by
      obtain ⟨s⟩ := initialStage h
      obtain ⟨r, _, hsub⟩ := s.includeFinset (F.biUnion id)
      refine ⟨r.table, r.mem, Set.mem_iInter₂.mpr fun S hS => ?_⟩
      exact r.power.comp fun x : S => ⟨x.val, hsub (Finset.mem_biUnion.mpr ⟨S, hS, x.property⟩)⟩)
  exact ⟨t, ht, Set.mem_iInter.mp hP⟩

/-- Every finite nonnegative power-realizable table is realized by a member whose every
finite table is power-realizable (the paragraph following Lemma 6.4). -/
theorem PowerRealizable.allowed_powerSubclass [Finite A] (h : M.PowerRealizable d)
    : M.powerSubclass.Allowed d := by
  classical
  rcases isEmpty_or_nonempty A with hempty | ⟨⟨a⟩⟩
  · obtain ⟨Y, _, _, hY, _⟩ := h.allowed
    let S : Set Y := ∅
    refine ⟨S, _, fun x => isEmptyElim x, ⟨M.convex Y S hY isClosed_empty
      (fun _ hx => False.elim hx), fun n f => ?_⟩, fun x => isEmptyElim x⟩
    have g (i : Fin n) : A := False.elim (f i).property
    change M.PowerRealizable (fun i j => dist (f i) (f j))
    convert h.comp g using 1
    funext i
    exact False.elim (f i).property
  obtain ⟨t, ht, hp⟩ := exists_term_table h
  obtain ⟨Y, _, f, hY, hf⟩ := ht.1
  let := M.cat0 Y hY
  let S := closure (range f)
  have hm (p q) : f (p * q) = mid (f p) (f q) := by
    apply eq_mid_of_dist <;> simp only [hf]
    · exact (ht.2.2 p q).1
    · exact (ht.2.2 p q).2
  have cont : Continuous (Function.uncurry (mid : Y → Y → Y)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (mid u.1 u.2) (mid v.1 v.2) ≤ 1 * max (dist u.1 v.1) (dist u.2 v.2)
    have hmax := add_le_add (le_max_left (dist u.1 v.1) (dist u.2 v.2))
      (le_max_right (dist u.1 v.1) (dist u.2 v.2))
    linarith [dist_mid_mid_le_add u.1 u.2 v.1 v.2]
  have hS : M.Mem S := by
    apply M.convex Y S hY isClosed_closure
    intro x hx y hy
    refine ⟨mid x y, map_mem_closure₂ (s := range f) (t := range f) (u := range f) cont hx hy ?_,
      isPointAt_mid x y⟩
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨p * q, hm p q⟩
  refine ⟨S, _, fun i => ⟨f (.of i), subset_closure ⟨_, rfl⟩⟩, ⟨hS, ?_⟩, fun i j =>
    (hf _ _).trans (congrFun (congrFun ht.2.1 i) j)⟩
  intro n v
  choose xs hxs hv using fun i => mem_closure_iff_seq_limit.mp (v i).property
  choose terms heq using hxs
  apply powerRealizable_of_tendsto (d := fun k i j => t (terms i k) (terms j k))
  · intro k
    let T := Finset.univ.image (fun i => terms i k)
    exact (hp T).comp fun i => ⟨terms i k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  · intro i j
    change Tendsto _ atTop (𝓝 (dist (v i).val (v j).val))
    simpa only [← hf, heq] using (hv i).dist (hv j)

end Cslib.CAT0.HadamardClass

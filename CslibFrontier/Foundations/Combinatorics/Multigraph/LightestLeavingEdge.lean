/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Forests grown by lightest leaving edges

A set `B` of edges of a multigraph `ends : E → Sym2 V` partitions the vertices into
the classes of `Joins ends B`, which are trees when `B` is acyclic and are called trees
below. A Borůvka stage adds, for some of these trees, the lightest edge of `S` with
exactly one end in the tree (`Hooks`). With distinct weights all such edges may be added
at once: they lie in the minimum spanning forest, which is then acyclic.

The trees obtained this way have a property that arbitrary subtrees of the minimum
spanning forest lack (the last example of the file is one). If two vertices of one tree
each have an edge leaving the tree, they are joined by edges of `S` lighter than the
heavier of the two (`ExitBounded`). [ChongHanLam2001] state that every edge of the tree
path between the two vertices is that light (Appendix, Claim, p. 320).
`IsStaged.joins_lt` says the same without naming the path: the tree edges that light
join the two vertices. For distinct weights it follows from `ExitBounded` because the
tree lies in the minimum spanning forest, where paths are unique
(`Joins.lt_of_subset_msf`).

## Main definitions

* `Cslib.Multigraph.joined`: the vertices joined to a vertex by a set of edges.
* `Cslib.Multigraph.IsLightestLeaving`: the lightest edge of `S` leaving a vertex set.
* `Cslib.Multigraph.Hooks`: every new edge is the lightest edge leaving a current tree.
* `Cslib.Multigraph.ExitBounded`: the property of the Claim above.
* `Cslib.Multigraph.Grown`: every tree has at least `k` vertices or no leaving edge.
* `Cslib.Multigraph.IsStaged`: the first `n` of a sequence of Borůvka stages with
  doubling size bounds.

## Main results

* `Cslib.Multigraph.Hooks.subset_msf`: hooks are edges of the minimum spanning forest
  ([ChongHanLam2001], Lemma 2.1, p. 300).
* `Cslib.Multigraph.Grown.union`: hooking every tree with fewer than `2 * k` vertices
  that an edge leaves doubles the size bound (Lemma 2.2, p. 300).
* `Cslib.Multigraph.ExitBounded.union`: a stage of simultaneous hooks preserves
  `ExitBounded`, for distinct weights.
* `Cslib.Multigraph.IsLightestLeaving.mem_or_isLightestLeaving`: for distinct weights
  and a set of edges of the minimum spanning forest that is `ExitBounded`, the lightest
  edge leaving part of a tree is an edge of the tree or the lightest edge leaving the
  tree. The part need not be connected.
* `Cslib.Multigraph.IsAcyclic.joins_inter`: paths in an acyclic set are unique.
* `Cslib.Multigraph.Joins.lt_of_subset_msf`: edges of the minimum spanning forest that
  join two vertices do so below every threshold below which `S` joins them.
* `Cslib.Multigraph.exists_isStaged`: every graph has stages.
* `Cslib.Multigraph.IsStaged.subset_msf` and `Cslib.Multigraph.IsStaged.grown`: the
  stages select edges of the minimum spanning forest, and after `n` stages every tree
  has at least `2 ^ n` vertices or no leaving edge (the invariant of p. 301).
* `Cslib.Multigraph.IsStaged.le_ncard_joined`: on a connected graph, while `2 ^ n` is at
  most the number of vertices, every tree of the first `n` stages has at least `2 ^ n`
  vertices.
* `Cslib.Multigraph.IsStaged.joins_iff` and `Cslib.Multigraph.IsStaged.upTo_eq_msf`:
  once `2 ^ (n + 1)` exceeds the number of vertices, the first `n` stages join the
  vertices that `S` joins, and for distinct weights they are the minimum spanning forest
  of `S`.
* `Cslib.Multigraph.IsStaged.mem_or_isLightestLeaving`: Lemma 2.3 (p. 302) for the trees
  of the stages, for distinct weights.
* `Cslib.Multigraph.IsStaged.joins_lt`: the Claim (p. 320), for distinct weights.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §2 and Appendix.
-/

public section

namespace Cslib.Multigraph

open Finset

variable {V E W : Type*} {ends : E → Sym2 V}

/-- The vertices joined to `v` by the edges of `B`: the tree of `v` when `B` is a forest. -/
@[expose] def joined (ends : E → Sym2 V) (B : Set E) (v : V) : Set V :=
  {x | Joins ends B v x}

theorem mem_joined_self (B : Set E) (v : V) : v ∈ joined ends B v := Joins.refl v

/-- Two vertices of one tree are joined. -/
theorem joins_of_mem_joined {B : Set E} {v x y : V} (hx : x ∈ joined ends B v)
    (hy : y ∈ joined ends B v) : Joins ends B x y :=
  (Joins.symm hx).trans hy

/-- Joined vertices have the same tree. -/
theorem joined_eq_of_joins {B : Set E} {u v : V} (h : Joins ends B u v) :
    joined ends B u = joined ends B v :=
  Set.ext fun _ => ⟨fun hx => Joins.trans h.symm hx, fun hx => Joins.trans h hx⟩

/-- An edge of `B` does not leave a tree of `B`. -/
theorem notMem_edgeCut_joined {B : Set E} {e : E} (he : e ∈ B) (v : V) :
    e ∉ (toGraph ends).edgeCut (joined ends B v) := by
  intro hcut
  obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.1 hcut
  exact hy (Joins.trans hx (Joins.of_mem he hxy))

/-- More edges give larger trees. -/
theorem joined_mono {B C : Set E} (h : B ⊆ C) (v : V) :
    joined ends B v ⊆ joined ends C v :=
  fun _ hx => Joins.mono h hx

/-- With no edges every tree is a single vertex. -/
@[simp] theorem joined_empty (v : V) : joined ends (∅ : Set E) v = {v} :=
  Set.ext fun _ => by simp [joined, joins_empty_iff, eq_comm]

/-- A tree that no edge of `C` leaves does not grow when `C` is added. -/
theorem joined_union_eq {B C : Set E} {v : V}
    (h : ∀ e ∈ C, e ∉ (toGraph ends).edgeCut (joined ends B v)) :
    joined ends (B ∪ C) v = joined ends B v := by
  refine Set.Subset.antisymm (fun x hx => ?_) (joined_mono Set.subset_union_left v)
  by_contra hxv
  obtain ⟨e, he | he, hcut⟩ := Joins.exists_mem_edgeCut hx (mem_joined_self B v) hxv
  · exact notMem_edgeCut_joined he v hcut
  · exact h e he hcut

/-- An edge whose ends are not joined leaves the tree of its first end. -/
theorem mem_edgeCut_joined {B : Set E} {e : E} {x y : V} (hxy : ends e = s(x, y))
    (h : ¬Joins ends B x y) : e ∈ (toGraph ends).edgeCut (joined ends B x) :=
  Graph.mem_edgeCut_iff.2 ⟨x, y, hxy, mem_joined_self B x, h⟩

/-- An edge leaving a tree has an end in the tree that is not joined to its other end. -/
theorem exists_ends_of_mem_edgeCut_joined {B : Set E} {e : E} {v : V}
    (h : e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    ∃ a b, ends e = s(a, b) ∧ Joins ends B v a ∧ ¬Joins ends B a b := by
  obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.1 h
  exact ⟨a, b, hab, ha, fun hj => hb (Joins.trans ha hj)⟩

/-- Pairwise unjoined vertices whose trees have at least `g` vertices and lie in `P`
number at most `|P| / g`: their trees are disjoint subsets of `P`. -/
theorem card_mul_le_encard_of_not_joins {ι : Type*} (s : Finset ι) (r : ι → V) {B : Set E}
    {g : ℕ} {P : Set V} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬Joins ends B (r i) (r j))
    (hsize : ∀ i ∈ s, (g : ℕ∞) ≤ (joined ends B (r i)).encard)
    (hsub : ∀ i ∈ s, joined ends B (r i) ⊆ P) : ((#s * g : ℕ) : ℕ∞) ≤ P.encard := by
  have hdisj : (s : Set ι).PairwiseDisjoint fun i => joined ends B (r i) := fun i hi j hj hij =>
    Set.disjoint_left.2 fun _ hxi hxj => hsep i hi j hj hij (Joins.trans hxi (Joins.symm hxj))
  calc ((#s * g : ℕ) : ℕ∞) = ∑ _i ∈ s, (g : ℕ∞) := by simp
    _ ≤ ∑ i ∈ s, (joined ends B (r i)).encard := Finset.sum_le_sum hsize
    _ = (⋃ i ∈ (s : Set ι), joined ends B (r i)).encard := by
        rw [s.finite_toSet.encard_biUnion hdisj, finsum_mem_coe_finset]
    _ ≤ P.encard := Set.encard_le_encard (Set.iUnion₂_subset hsub)

variable [LinearOrder W] {w : E → W} {S : Finset E}

/-- `e` is the lightest edge of `S` with exactly one end in `P`. -/
structure IsLightestLeaving (ends : E → Sym2 V) (w : E → W) (S : Finset E) (P : Set V)
    (e : E) : Prop where
  /-- The edge is in `S`. -/
  mem : e ∈ S
  /-- Exactly one end of the edge is in `P`. -/
  mem_edgeCut : e ∈ (toGraph ends).edgeCut P
  /-- No edge of `S` that leaves `P` is lighter. -/
  le : ∀ f ∈ S, f ∈ (toGraph ends).edgeCut P → w e ≤ w f

/-- A vertex set that an edge of `S` leaves has a lightest leaving edge. -/
theorem exists_isLightestLeaving {P : Set V} {e : E} (he : e ∈ S)
    (hcut : e ∈ (toGraph ends).edgeCut P) : ∃ f, IsLightestLeaving ends w S P f := by
  classical
  obtain ⟨f, hf, hmin⟩ := (S.filter (· ∈ (toGraph ends).edgeCut P)).exists_min_image w
    ⟨e, mem_filter.2 ⟨he, hcut⟩⟩
  rw [mem_filter] at hf
  exact ⟨f, hf.1, hf.2, fun g hg hgcut => hmin g (mem_filter.2 ⟨hg, hgcut⟩)⟩

/-- The lightest edge leaving a vertex set is in the minimum spanning forest, by the
cut property. -/
theorem IsLightestLeaving.mem_msf {P : Set V} {e : E}
    (h : IsLightestLeaving ends w S P e) : e ∈ msf ends w S :=
  mem_msf_of_mem_edgeCut w h.mem h.mem_edgeCut h.le

/-- Every edge of `B'` is the lightest edge of `S` leaving the tree of `B` at one of
its ends. Different edges may hook different trees in the same stage. -/
@[expose] def Hooks (ends : E → Sym2 V) (w : E → W) (S : Finset E) (B B' : Set E) : Prop :=
  ∀ g ∈ B', ∃ v, IsLightestLeaving ends w S (joined ends B v) g

theorem Hooks.subset {B B' : Set E} (h : Hooks ends w S B B') : B' ⊆ S :=
  fun g hg => (h g hg).choose_spec.mem

/-- Hooks are edges of the minimum spanning forest ([ChongHanLam2001], Lemma 2.1, credited
there to JáJá). It needs neither a size bound on the trees nor distinct weights. -/
theorem Hooks.subset_msf {B B' : Set E} (h : Hooks ends w S B B') : B' ⊆ msf ends w S :=
  fun g hg => (h g hg).choose_spec.mem_msf

/-- A hook joins two different trees. -/
theorem Hooks.not_joins {B B' : Set E} (h : Hooks ends w S B B') {g : E} (hg : g ∈ B')
    {c d : V} (hcd : ends g = s(c, d)) : ¬Joins ends B c d := by
  obtain ⟨v, hmin⟩ := h g hg
  intro hj
  rcases (show (toGraph ends).IsLink g c d from hcd).mem_edgeCut_iff.1 hmin.mem_edgeCut with
    ⟨hc, hd⟩ | ⟨hd, hc⟩
  · exact hd (Joins.trans hc hj)
  · exact hc (Joins.trans hd hj.symm)

/-- Two vertices of one tree of `B`, each with an edge of `S` leaving the tree, are
joined by edges of `S` lighter than the heavier of the two leaving edges. -/
@[expose] def ExitBounded (ends : E → Sym2 V) (w : E → W) (S : Finset E) (B : Set E) : Prop :=
  ∀ ⦃e₁ e₂ : E⦄ ⦃a p b q : V⦄, e₁ ∈ S → e₂ ∈ S → ends e₁ = s(a, p) → ends e₂ = s(b, q) →
    Joins ends B a b → ¬Joins ends B a p → ¬Joins ends B b q →
    Joins ends {f | f ∈ S ∧ w f < max (w e₁) (w e₂)} a b

/-- With no edges every tree is a single vertex. -/
theorem exitBounded_empty : ExitBounded ends w S ∅ := by
  intro e₁ e₂ a p b q _ _ _ _ hab _ _
  rw [joins_empty_iff.1 hab]

/-- The two leaving edges may be bounded by any common threshold. -/
theorem ExitBounded.joins_lt {B : Set E} (h : ExitBounded ends w S B) {e₁ e₂ : E}
    {a p b q : V} {k : W} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (h₁ : ends e₁ = s(a, p))
    (h₂ : ends e₂ = s(b, q)) (hab : Joins ends B a b) (hp : ¬Joins ends B a p)
    (hq : ¬Joins ends B b q) (hk₁ : w e₁ ≤ k) (hk₂ : w e₂ ≤ k) :
    Joins ends {f | f ∈ S ∧ w f < k} a b :=
  (h he₁ he₂ h₁ h₂ hab hp hq).mono (by
    rintro f ⟨hf, hlt⟩
    exact ⟨hf, hlt.trans_le (max_le hk₁ hk₂)⟩)

-- Along old trees and hooks lighter than `k`, every vertex reached from `a` shares its
-- old tree with a vertex that has a leaving edge of weight at most `k` and is joined
-- to `a` below `k`.
private theorem exists_anchor {B B' : Set E} (hB : ExitBounded ends w S B)
    (hH : Hooks ends w S B B') {k : W} {e₁ : E} {a p c : V} (he₁ : e₁ ∈ S)
    (h₁ : ends e₁ = s(a, p)) (hp : ¬Joins ends B a p) (hk₁ : w e₁ ≤ k)
    (hac : Joins ends (B ∪ {g | g ∈ B' ∧ w g < k}) a c) :
    ∃ e₀ ∈ S, ∃ c₀ r, ends e₀ = s(c₀, r) ∧ ¬Joins ends B c₀ r ∧ w e₀ ≤ k ∧
      Joins ends B c₀ c ∧ Joins ends {f | f ∈ S ∧ w f < k} a c₀ := by
  induction hac with
  | refl => exact ⟨e₁, he₁, a, p, h₁, hp, hk₁, Joins.refl _, Joins.refl _⟩
  | @tail c d _ hstep ih =>
    obtain ⟨e₀, he₀, c₀, r, h₀, hr, hk₀, hc, ha⟩ := ih
    obtain ⟨g, hg | ⟨hg, hgk⟩, hcd⟩ := hstep
    · exact ⟨e₀, he₀, c₀, r, h₀, hr, hk₀, hc.trans (Joins.of_mem hg hcd), ha⟩
    · have hgS := hH.subset hg
      have hcd' := hH.not_joins hg hcd
      have step := hB.joins_lt he₀ hgS h₀ hcd hc hr hcd' hk₀ hgk.le
      refine ⟨g, hgS, d, c, hcd.trans Sym2.eq_swap, fun h => hcd' h.symm, hgk.le,
        Joins.refl _, ?_⟩
      exact (ha.trans step).trans (Joins.of_mem ⟨hgS, hgk⟩ hcd)

-- A connection through old trees and hooks lighter than `k` stays below `k`.
private theorem joins_lt_of_light {B B' : Set E} (hB : ExitBounded ends w S B)
    (hH : Hooks ends w S B B') {k : W} {e₁ e₂ : E} {a p b q : V} (he₁ : e₁ ∈ S)
    (he₂ : e₂ ∈ S) (h₁ : ends e₁ = s(a, p)) (h₂ : ends e₂ = s(b, q))
    (hp : ¬Joins ends B a p) (hq : ¬Joins ends B b q) (hk₁ : w e₁ ≤ k) (hk₂ : w e₂ ≤ k)
    (hab : Joins ends (B ∪ {g | g ∈ B' ∧ w g < k}) a b) :
    Joins ends {f | f ∈ S ∧ w f < k} a b := by
  obtain ⟨e₀, he₀, c₀, r, h₀, hr, hk₀, hc, ha⟩ := exists_anchor hB hH he₁ h₁ hp hk₁ hab
  exact ha.trans (hB.joins_lt he₀ he₂ h₀ h₂ hc hr hq hk₀ hk₂)

-- Hooks of weight at least `k` are not needed to join two vertices whose leaving
-- edges weigh at most `k`. The heaviest such hook is the only hook at its own old
-- tree, which contains neither vertex.
private theorem joins_light_of_joins {B B' : Set E} (hH : Hooks ends w S B B')
    (hw : Function.Injective w) {k : W} {e₁ e₂ : E} {a p b q : V} (he₁ : e₁ ∈ S)
    (he₂ : e₂ ∈ S) (h₁ : ends e₁ = s(a, p)) (h₂ : ends e₂ = s(b, q))
    (hp : ¬Joins ends (B ∪ B') a p) (hq : ¬Joins ends (B ∪ B') b q) (hk₁ : w e₁ ≤ k)
    (hk₂ : w e₂ ≤ k) (H : Finset E) (hHB : (H : Set E) ⊆ B')
    (hab : Joins ends (B ∪ {g | g ∈ B' ∧ w g < k} ∪ H) a b) :
    Joins ends (B ∪ {g | g ∈ B' ∧ w g < k}) a b := by
  classical
  induction H using Finset.strongInduction with
  | H H ih =>
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simpa using hab
  obtain ⟨h, hhH, hmax⟩ := H.exists_max_image w hne
  have hsplit : (B ∪ {g | g ∈ B' ∧ w g < k} ∪ (H : Set E)) =
      insert h (B ∪ {g | g ∈ B' ∧ w g < k} ∪ (H.erase h : Finset E)) := by
    rw [coe_erase, ← Set.union_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem
      (mem_coe.2 hhH)]
  have hsub : ((H.erase h : Finset E) : Set E) ⊆ B' :=
    fun g hg => hHB (mem_of_mem_erase hg)
  refine ih _ (erase_ssubset hhH) hsub ?_
  rw [hsplit] at hab
  by_cases hlight : w h < k
  · exact hab.mono (Set.insert_subset (.inl (.inr ⟨hHB hhH, hlight⟩)) fun _ hx => hx)
  obtain ⟨z, hzS, hzcut, hzmin⟩ := hH h (hHB hhH)
  have closed : ∀ f ∈ B ∪ {g | g ∈ B' ∧ w g < k} ∪ ((H.erase h : Finset E) : Set E),
      f ∉ (toGraph ends).edgeCut (joined ends B z) := by
    rintro f ((hf | ⟨hf, hfk⟩) | hf) hcut
    · exact notMem_edgeCut_joined hf z hcut
    · exact hlight ((hzmin f (hH.subset hf) hcut).trans_lt hfk)
    · have le := hmax f (mem_of_mem_erase (mem_coe.1 hf))
      exact ne_of_mem_erase (mem_coe.1 hf)
        (hw (le_antisymm le (hzmin f (hH.subset (hsub hf)) hcut)))
  have outside : ∀ {e : E} {c r : V}, e ∈ S → ends e = s(c, r) → ¬Joins ends (B ∪ B') c r →
      w e ≤ k → c ∉ joined ends B z := by
    intro e c r he hcr hr hek hc
    have leaves : e ∈ (toGraph ends).edgeCut (joined ends B z) :=
      Graph.mem_edgeCut_iff.2 ⟨c, r, hcr, hc,
        fun hrz => hr ((joins_of_mem_joined hc hrz).mono Set.subset_union_left)⟩
    have eq : e = h :=
      hw (le_antisymm (hek.trans (not_lt.1 hlight)) (hzmin e he leaves))
    exact hr (Joins.of_mem (.inr (eq ▸ hHB hhH)) hcr)
  have ha := outside he₁ h₁ hp hk₁
  have hb := outside he₂ h₂ hq hk₂
  rcases joins_insert_iff.1 hab with hab | ⟨x, y, hxy, hax, hyb⟩
  · exact hab
  · exfalso
    rcases (show (toGraph ends).IsLink h x y from hxy).mem_edgeCut_iff.1 hzcut with
      ⟨hx', -⟩ | ⟨hy', -⟩
    · obtain ⟨f, hf, hcut⟩ := hax.symm.exists_mem_edgeCut hx' ha
      exact closed f hf hcut
    · obtain ⟨f, hf, hcut⟩ := hyb.exists_mem_edgeCut hy' hb
      exact closed f hf hcut

/-- A stage of simultaneous hooks preserves `ExitBounded`. -/
theorem ExitBounded.union {B B' : Set E} (hB : ExitBounded ends w S B)
    (hH : Hooks ends w S B B') (hw : Function.Injective w) :
    ExitBounded ends w S (B ∪ B') := by
  classical
  intro e₁ e₂ a p b q he₁ he₂ h₁ h₂ hab hp hq
  have all : (B ∪ B') ⊆ B ∪ {g | g ∈ B' ∧ w g < max (w e₁) (w e₂)} ∪
      ((S.filter (· ∈ B') : Finset E) : Set E) := by
    rintro f (hf | hf)
    · exact .inl (.inl hf)
    · exact .inr (mem_coe.2 (mem_filter.2 ⟨hH.subset hf, hf⟩))
  have light := joins_light_of_joins hH hw he₁ he₂ h₁ h₂ hp hq (le_max_left _ _)
    (le_max_right _ _) (S.filter (· ∈ B')) (fun g hg => (mem_filter.1 (mem_coe.1 hg)).2)
    (hab.mono all)
  exact joins_lt_of_light hB hH he₁ he₂ h₁ h₂
    (fun h => hp (h.mono Set.subset_union_left)) (fun h => hq (h.mono Set.subset_union_left))
    (le_max_left _ _) (le_max_right _ _) light

/-- For distinct weights and a set `B` of edges of the minimum spanning forest that is
`ExitBounded`, the lightest edge leaving part of a tree of `B` is an edge of the tree or
the lightest edge leaving the whole tree. For the stages of [ChongHanLam2001] this is
their Lemma 2.3, `IsStaged.mem_or_isLightestLeaving`. -/
theorem IsLightestLeaving.mem_or_isLightestLeaving {B : Set E} (hB : ExitBounded ends w S B)
    (hw : Function.Injective w) (hBm : B ⊆ msf ends w S) {v : V} {P : Set V}
    (hP : P ⊆ joined ends B v) {e : E} (he : IsLightestLeaving ends w S P e) :
    e ∈ B ∨ IsLightestLeaving ends w S (joined ends B v) e := by
  obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.1 he.mem_edgeCut
  by_cases hyv : y ∈ joined ends B v
  · refine .inl (by_contra fun heB => ?_)
    refine isAcyclic_iff.1 (isAcyclic_msf w hw) e (mem_coe.2 he.mem_msf) x y hxy
      ((joins_of_mem_joined (hP hx) hyv).mono ?_)
    exact fun f hf => ⟨hBm hf, fun eq => heB (eq ▸ hf)⟩
  · obtain ⟨eT, heT⟩ := exists_isLightestLeaving (w := w) he.mem
      (Graph.mem_edgeCut_iff.2 ⟨x, y, hxy, hP hx, hyv⟩)
    have le := heT.le e he.mem (Graph.mem_edgeCut_iff.2 ⟨x, y, hxy, hP hx, hyv⟩)
    rcases le.eq_or_lt with eq | lt
    · exact .inr (hw eq ▸ heT)
    · exfalso
      obtain ⟨u, t, hut, hu, ht⟩ := Graph.mem_edgeCut_iff.1 heT.mem_edgeCut
      have huP : u ∉ P := fun huP => (he.le eT heT.mem
        (Graph.mem_edgeCut_iff.2 ⟨u, t, hut, huP, fun htP => ht (hP htP)⟩)).not_gt lt
      have join := hB he.mem heT.mem hxy hut (joins_of_mem_joined (hP hx) hu)
        (fun h => hyv (Joins.trans (hP hx) h)) (fun h => ht (Joins.trans hu h))
      rw [max_eq_left lt.le] at join
      obtain ⟨f, ⟨hf, hfe⟩, hcut⟩ := join.exists_mem_edgeCut hx huP
      exact (he.le f hf hcut).not_gt hfe

-- A connection uses finitely many edges.
private theorem Joins.exists_finset {A : Set E} {x y : V} (h : Joins ends A x y) :
    ∃ A₀ : Finset E, (A₀ : Set E) ⊆ A ∧ Joins ends (A₀ : Set E) x y := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, Joins.refl _⟩
  | @tail c d _ hstep ih =>
    obtain ⟨A₀, hA₀, hj⟩ := ih
    obtain ⟨g, hg, hcd⟩ := hstep
    refine ⟨insert g A₀, ?_, ?_⟩
    · rw [coe_insert]
      exact Set.insert_subset hg hA₀
    · rw [coe_insert]
      exact (hj.mono (Set.subset_insert _ _)).trans (Joins.of_mem (Set.mem_insert _ _) hcd)

-- The finite case, by removing an edge outside `A'`: the acyclic set would have a cycle
-- if the edge were needed.
private theorem IsAcyclic.joins_inter_finset {F : Set E} (hF : IsAcyclic ends F) {A' : Set E}
    (hA' : A' ⊆ F) {x y : V} (h' : Joins ends A' x y) (A : Finset E) :
    (A : Set E) ⊆ F → Joins ends (A : Set E) x y → Joins ends ((A : Set E) ∩ A') x y := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hA h
  by_cases hsub : (A : Set E) ⊆ A'
  · rwa [Set.inter_eq_left.2 hsub]
  obtain ⟨g, hgA, hgA'⟩ := Set.not_subset.1 hsub
  have hstep : Joins ends ((A.erase g : Finset E) : Set E) x y := by
    rw [← insert_erase (mem_coe.1 hgA), coe_insert, joins_insert_iff] at h
    refine h.resolve_right ?_
    rintro ⟨p, q, hpq, hxp, hqy⟩
    have hsub' : ((A.erase g : Finset E) : Set E) ⊆ F \ {g} := fun f hf =>
      ⟨hA (mem_of_mem_erase hf), ne_of_mem_erase hf⟩
    exact isAcyclic_iff.1 hF g (hA hgA) p q hpq (((hxp.mono hsub').symm.trans
      (h'.mono fun f hf => ⟨hA' hf, fun hfg => hgA' (hfg ▸ hf)⟩)).trans (hqy.mono hsub').symm)
  exact (ih _ (erase_ssubset (mem_coe.1 hgA)) (fun f hf => hA (mem_of_mem_erase hf)) hstep).mono
    (Set.inter_subset_inter_left _ fun f hf => mem_of_mem_erase hf)

/-- In an acyclic set of edges, two subsets that both join `x` and `y` do so through
their common edges: the path between two vertices is unique. -/
theorem IsAcyclic.joins_inter {F : Set E} (hF : IsAcyclic ends F) {A A' : Set E} (hA : A ⊆ F)
    (hA' : A' ⊆ F) {x y : V} (h : Joins ends A x y) (h' : Joins ends A' x y) :
    Joins ends (A ∩ A') x y := by
  obtain ⟨A₀, hA₀, h₀⟩ := h.exists_finset
  exact (hF.joins_inter_finset hA' h' A₀ (hA₀.trans hA) h₀).mono
    (Set.inter_subset_inter_left _ hA₀)

/-- For distinct weights, edges of the minimum spanning forest that join two vertices
join them below every threshold below which `S` joins them: the path in the forest is
the lightest connection. -/
theorem Joins.lt_of_subset_msf {C : Set E} {x y : V} {k : W} (h : Joins ends C x y)
    (hw : Function.Injective w) (hC : C ⊆ msf ends w S)
    (hlt : Joins ends {g | g ∈ S ∧ w g < k} x y) :
    Joins ends {g | g ∈ C ∧ w g < k} x y := by
  refine ((isAcyclic_msf w hw).joins_inter (A' := {g | g ∈ msf ends w S ∧ w g < k}) hC ?_ h
    ((joins_msf_lt_iff w).2 hlt)).mono ?_
  · exact fun _ hg => mem_coe.2 hg.1
  · rintro g ⟨hgC, -, hgk⟩
    exact ⟨hgC, hgk⟩

/-- Every tree of `B` has at least `k` vertices or no edge of `S` leaves it. An infinite
tree has at least `k` vertices. -/
@[expose] def Grown (ends : E → Sym2 V) (S : Finset E) (B : Set E) (k : ℕ) : Prop :=
  ∀ v, (k : ℕ∞) ≤ (joined ends B v).encard ∨
    ∀ e ∈ S, e ∉ (toGraph ends).edgeCut (joined ends B v)

/-- Single vertices are trees. -/
theorem grown_empty : Grown ends S ∅ 1 := fun v =>
  .inl (by rw [joined_empty, Set.encard_singleton, Nat.cast_one])

/-- A tree that an edge of `S` leaves has at least `k` vertices. -/
theorem Grown.le_encard {B : Set E} {k : ℕ} (h : Grown ends S B k) {v : V} {e : E}
    (he : e ∈ S) (hcut : e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    (k : ℕ∞) ≤ (joined ends B v).encard :=
  (h v).resolve_right fun hc => hc e he hcut

/-- The same bound as a natural number, when there are finitely many vertices. -/
theorem Grown.le_ncard [Finite V] {B : Set E} {k : ℕ} (h : Grown ends S B k) {v : V} {e : E}
    (he : e ∈ S) (hcut : e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    k ≤ (joined ends B v).ncard := by
  have hle := h.le_encard he hcut
  rwa [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le] at hle

/-- Hooking every tree with fewer than `2 * k` vertices that an edge leaves doubles
the size bound ([ChongHanLam2001], Lemma 2.2). -/
theorem Grown.union {B B' : Set E} {k : ℕ} (hB : Grown ends S B k) (hS : B' ⊆ S)
    (hook : ∀ v, (joined ends B v).encard < (2 * k : ℕ) →
      (∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends B v)) →
      ∃ g ∈ B', g ∈ (toGraph ends).edgeCut (joined ends B v)) :
    Grown ends S (B ∪ B') (2 * k) := by
  intro v
  by_cases closed : ∀ e ∈ S, e ∉ (toGraph ends).edgeCut (joined ends B v)
  · rw [joined_union_eq fun e he => closed e (hS he)]
    exact .inr closed
  left
  push Not at closed
  by_cases big : ((2 * k : ℕ) : ℕ∞) ≤ (joined ends B v).encard
  · exact big.trans (Set.encard_le_encard (joined_mono Set.subset_union_left v))
  obtain ⟨g, hg, hcut⟩ := hook v (not_le.1 big) closed
  obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.1 hcut
  obtain ⟨e, he, hecut⟩ := closed
  have sizeY : (k : ℕ∞) ≤ (joined ends B y).encard := hB.le_encard (hS hg)
    (mem_edgeCut_joined (hxy.trans Sym2.eq_swap) fun h => hy (Joins.trans hx (Joins.symm h)))
  have disjoint : Disjoint (joined ends B v) (joined ends B y) :=
    Set.disjoint_left.2 fun z hz hyz => hy (Joins.trans hz (Joins.symm hyz))
  have sub : joined ends B v ∪ joined ends B y ⊆ joined ends (B ∪ B') v := by
    rintro z (hz | hz)
    · exact joined_mono Set.subset_union_left v hz
    · exact ((Joins.mono Set.subset_union_left hx).trans
        (Joins.of_mem (.inr hg) hxy)).trans (Joins.mono Set.subset_union_left hz)
  calc ((2 * k : ℕ) : ℕ∞) = k + k := by rw [two_mul, Nat.cast_add]
    _ ≤ (joined ends B v).encard + (joined ends B y).encard :=
      add_le_add (hB.le_encard he hecut) sizeY
    _ = (joined ends B v ∪ joined ends B y).encard := (Set.encard_union_eq disjoint).symm
    _ ≤ (joined ends (B ∪ B') v).encard := Set.encard_le_encard sub

/-- Once twice the size bound exceeds the number of vertices, the trees of `B ⊆ S` are
the connected components of `S`: two trees joined by an edge would have too many
vertices together. -/
theorem Grown.joins_iff [Finite V] {B : Set E} {k : ℕ} (hB : Grown ends S B k)
    (hk : Nat.card V < 2 * k) (hBS : B ⊆ S) {u v : V} :
    Joins ends B u v ↔ Joins ends S u v := by
  refine ⟨fun h => h.mono hBS, fun h => by_contra fun huv => ?_⟩
  obtain ⟨e, he, hcut⟩ := h.exists_mem_edgeCut (mem_joined_self B u) huv
  obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.1 hcut
  have hu : k ≤ (joined ends B u).ncard := hB.le_ncard he hcut
  have hy' : k ≤ (joined ends B y).ncard := hB.le_ncard he
    (mem_edgeCut_joined (hxy.trans Sym2.eq_swap) fun h => hy (Joins.trans hx (Joins.symm h)))
  have hdisj : Disjoint (joined ends B u) (joined ends B y) :=
    Set.disjoint_left.2 fun z hz hyz => hy (Joins.trans hz (Joins.symm hyz))
  have hle := Set.ncard_le_card (joined ends B u ∪ joined ends B y)
  rw [Set.ncard_union_eq hdisj] at hle
  omega

/-- The edges of stages `1` to `k`. -/
@[expose] def upTo (B : ℕ → Set E) (k : ℕ) : Set E :=
  {e | ∃ j, 1 ≤ j ∧ j ≤ k ∧ e ∈ B j}

@[simp] theorem upTo_zero (B : ℕ → Set E) : upTo B 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, h₁, h₀, _⟩ => absurd (h₁.trans h₀) (by decide)

theorem upTo_succ (B : ℕ → Set E) (k : ℕ) : upTo B (k + 1) = upTo B k ∪ B (k + 1) := by
  ext e
  constructor
  · rintro ⟨j, h₁, hj, he⟩
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · exact .inl ⟨j, h₁, Nat.le_of_lt_succ lt, he⟩
    · exact .inr he
  · rintro (⟨j, h₁, hj, he⟩ | he)
    · exact ⟨j, h₁, hj.trans (Nat.le_succ k), he⟩
    · exact ⟨k + 1, Nat.succ_pos k, le_rfl, he⟩

/-- The first `n` stages of [ChongHanLam2001], procedure Iterative-MST (§2, p. 301).
Every edge of stage `i + 1` is the lightest edge leaving some tree of stages `1` to `i`,
and the lightest edge leaving a tree with fewer than `2 ^ (i + 1)` vertices is in the
stage whenever an edge of `S` leaves the tree. Larger trees may or may not be hooked. -/
structure IsStaged (ends : E → Sym2 V) (w : E → W) (S : Finset E) (B : ℕ → Set E) (n : ℕ) :
    Prop where
  /-- Each new edge is the lightest edge leaving a tree of the earlier stages. -/
  hooks (i : ℕ) : i < n → Hooks ends w S (upTo B i) (B (i + 1))
  /-- Every small tree with a leaving edge is hooked by its lightest leaving edge. -/
  covers (i : ℕ) (v : V) : i < n → (joined ends (upTo B i) v).encard < (2 ^ (i + 1) : ℕ) →
    (∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends (upTo B i) v)) →
    ∃ g ∈ B (i + 1), IsLightestLeaving ends w S (joined ends (upTo B i) v) g

/-- Every graph has stages: hook every tree that an edge leaves, at every stage. -/
theorem exists_isStaged (ends : E → Sym2 V) (w : E → W) (S : Finset E) :
    ∃ B : ℕ → Set E, ∀ n, IsStaged ends w S B n := by
  let F : ℕ → Set E := fun n =>
    n.rec ∅ fun _ F => F ∪ {g | ∃ v, IsLightestLeaving ends w S (joined ends F v) g}
  let B : ℕ → Set E := fun j =>
    {g | ∃ v, IsLightestLeaving ends w S (joined ends (F (j - 1)) v) g}
  have hF : ∀ i, upTo B i = F i := fun i => by
    induction i with
    | zero => exact upTo_zero B
    | succ i ih => rw [upTo_succ, ih]; rfl
  refine ⟨B, fun n => ⟨fun i _ g hg => ?_, fun i v _ _ ⟨e, he, hcut⟩ => ?_⟩⟩
  · rw [hF]
    exact hg
  · rw [hF] at hcut ⊢
    obtain ⟨f, hf⟩ := exists_isLightestLeaving (w := w) he hcut
    exact ⟨f, ⟨v, hf⟩, hf⟩

namespace IsStaged

variable {B : ℕ → Set E} {n : ℕ}

theorem mono (h : IsStaged ends w S B n) {k : ℕ} (hk : k ≤ n) : IsStaged ends w S B k :=
  ⟨fun i hi => h.hooks i (hi.trans_le hk), fun i v hi => h.covers i v (hi.trans_le hk)⟩

/-- The first `n` stages, with a set that hooks and covers as stage `n + 1`, are the first
`n + 1` stages. -/
theorem succ (h : IsStaged ends w S B n) (hooks : Hooks ends w S (upTo B n) (B (n + 1)))
    (covers : ∀ v, (joined ends (upTo B n) v).encard < (2 ^ (n + 1) : ℕ) →
      (∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends (upTo B n) v)) →
      ∃ g ∈ B (n + 1), IsLightestLeaving ends w S (joined ends (upTo B n) v) g) :
    IsStaged ends w S B (n + 1) where
  hooks i hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [h.hooks i hi, hooks]
  covers i v hi := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [h.covers i v hi, covers v]

/-- The stages select edges of the minimum spanning forest: the first half of the
invariant of [ChongHanLam2001], p. 301. -/
theorem subset_msf (h : IsStaged ends w S B n) : upTo B n ⊆ msf ends w S := by
  rintro e ⟨j, h₁, hj, he⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h₁)
  exact (h.hooks i hj).subset_msf he

/-- The trees after the stages satisfy the Claim of the appendix. -/
theorem exitBounded (h : IsStaged ends w S B n) (hw : Function.Injective w) :
    ExitBounded ends w S (upTo B n) := by
  induction n with
  | zero => rw [upTo_zero]; exact exitBounded_empty
  | succ n ih =>
    rw [upTo_succ]
    exact (ih (h.mono n.le_succ)).union (h.hooks n n.lt_succ_self) hw

/-- The Claim of the appendix of [ChongHanLam2001] (p. 320), for distinct weights: two
vertices of one tree, each with an edge leaving the tree, are joined by edges of the tree
lighter than the heavier of the two leaving edges. The paper says that every edge of the
tree path between them is that light, which is the same in a forest. -/
theorem joins_lt (h : IsStaged ends w S B n) (hw : Function.Injective w) {e₁ e₂ : E}
    {a p b q : V} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (h₁ : ends e₁ = s(a, p))
    (h₂ : ends e₂ = s(b, q)) (hab : Joins ends (upTo B n) a b)
    (hp : ¬Joins ends (upTo B n) a p) (hq : ¬Joins ends (upTo B n) b q) :
    Joins ends {g | g ∈ upTo B n ∧ w g < max (w e₁) (w e₂)} a b :=
  hab.lt_of_subset_msf hw h.subset_msf (h.exitBounded hw he₁ he₂ h₁ h₂ hab hp hq)

/-- [ChongHanLam2001], Lemma 2.3 (p. 302): for distinct weights, the lightest edge leaving
part of a tree of the stages is an edge of the tree or the lightest edge leaving the
whole tree. The paper takes a connected part of the tree; any set of its vertices will
do. -/
theorem mem_or_isLightestLeaving (h : IsStaged ends w S B n) (hw : Function.Injective w)
    {v : V} {P : Set V} (hP : P ⊆ joined ends (upTo B n) v) {e : E}
    (he : IsLightestLeaving ends w S P e) :
    e ∈ upTo B n ∨ IsLightestLeaving ends w S (joined ends (upTo B n) v) e :=
  he.mem_or_isLightestLeaving (h.exitBounded hw) hw h.subset_msf hP

/-- After `n` stages every tree has at least `2 ^ n` vertices or no leaving edge: the
size half of the invariant of [ChongHanLam2001], p. 301. -/
theorem grown (h : IsStaged ends w S B n) : Grown ends S (upTo B n) (2 ^ n) := by
  induction n with
  | zero => rw [upTo_zero]; exact grown_empty
  | succ n ih =>
    rw [upTo_succ, pow_succ, Nat.mul_comm]
    exact (ih (h.mono n.le_succ)).union (h.hooks n n.lt_succ_self).subset fun v hv hex => by
      obtain ⟨g, hg, hmin⟩ := h.covers n v n.lt_succ_self (by rwa [pow_succ, Nat.mul_comm]) hex
      exact ⟨g, hg, hmin.mem_edgeCut⟩

/-- The size part of the statement of [ChongHanLam2001] after procedure Iterative-MST
(p. 301) that the first `n` stages induce a `2 ^ n`-forest: on a connected graph, while
`2 ^ n` is at most the number of vertices, every tree has at least `2 ^ n` vertices. That
the stages are a forest needs distinct weights: it is `isAcyclic_msf` restricted along
`subset_msf`. -/
theorem le_ncard_joined [Finite V] (h : IsStaged ends w S B n) (hS : ∀ u v, Joins ends S u v)
    (hn : 2 ^ n ≤ Nat.card V) (v : V) : 2 ^ n ≤ (joined ends (upTo B n) v).ncard := by
  refine (h.grown v).elim (fun hle => ?_) fun hno => ?_
  · rwa [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le] at hle
  have huniv : joined ends (upTo B n) v = Set.univ := Set.eq_univ_of_forall fun u =>
    by_contra fun hu => by
      obtain ⟨e, he, hcut⟩ := (hS v u).exists_mem_edgeCut (mem_joined_self _ v) hu
      exact hno e he hcut
  rw [huniv, Set.ncard_univ]
  exact hn

/-- Once `2 ^ (n + 1)` exceeds the number of vertices, the first `n` stages join exactly
the vertices that `S` joins: one component on a connected graph, as in
[ChongHanLam2001], p. 301. -/
theorem joins_iff [Finite V] (h : IsStaged ends w S B n) (hn : Nat.card V < 2 ^ (n + 1))
    {u v : V} : Joins ends (upTo B n) u v ↔ Joins ends S u v :=
  h.grown.joins_iff (by rwa [pow_succ, Nat.mul_comm] at hn) fun _ he =>
    msf_subset w (h.subset_msf he)

/-- For distinct weights, once `2 ^ (n + 1)` exceeds the number of vertices, the first `n`
stages are the minimum spanning forest. -/
theorem upTo_eq_msf [Finite V] (h : IsStaged ends w S B n) (hw : Function.Injective w)
    (hn : Nat.card V < 2 ^ (n + 1)) : upTo B n = msf ends w S := by
  refine Set.Subset.antisymm h.subset_msf fun e he => by_contra fun heB => ?_
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.inductionOn (ends e) fun a b => ⟨a, b, rfl⟩
  refine isAcyclic_iff.1 (isAcyclic_msf w hw) e he a b hab
    (((h.joins_iff hn).2 (Joins.of_mem (mem_coe.2 (msf_subset w he)) hab)).mono ?_)
  exact fun f hf => ⟨h.subset_msf hf, fun hfe => heB (hfe ▸ hf)⟩

end IsStaged

-- Distinct weights are needed: two parallel edges of equal weight are both lightest edges
-- leaving a vertex of the empty forest, and together they are a cycle.
private example :
    Hooks (fun _ : Fin 2 => s((0 : Fin 2), 1)) (fun _ => (0 : ℕ)) Finset.univ ∅ Set.univ ∧
      ¬IsAcyclic (fun _ : Fin 2 => s((0 : Fin 2), 1)) Set.univ := by
  refine ⟨fun g _ => ⟨0, Finset.mem_univ g, ?_, fun _ _ _ => le_rfl⟩, fun h => ?_⟩
  · rw [joined_empty]
    exact Graph.mem_edgeCut_iff.2 ⟨0, 1, rfl, rfl, by decide⟩
  · exact isAcyclic_iff.1 h 0 trivial 0 1 rfl
      (Joins.of_mem (e := 1) ⟨trivial, by decide⟩ rfl)

-- Not every tree in the minimum spanning forest is `ExitBounded`. On the path
-- `0 - 1 - 2 - 3` with weights `0`, `5`, `2` the middle edge is in the forest. Its ends
-- have leaving edges of weights `0` and `2`, and only the middle edge joins them.
private example :
    (1 : Fin 3) ∈ msf (fun e : Fin 3 => s(e.castSucc, e.succ))
        (fun e => if e = 1 then 5 else e.val) Finset.univ ∧
      ¬ExitBounded (fun e : Fin 3 => s(e.castSucc, e.succ))
        (fun e => if e = 1 then 5 else e.val) Finset.univ {1} := by
  have link₀ : (toGraph fun e : Fin 3 => s(e.castSucc, e.succ)).IsLink 0 0 1 := rfl
  have link₁ : (toGraph fun e : Fin 3 => s(e.castSucc, e.succ)).IsLink 1 1 2 := rfl
  have link₂ : (toGraph fun e : Fin 3 => s(e.castSucc, e.succ)).IsLink 2 2 3 := rfl
  refine ⟨?_, fun h => ?_⟩
  · refine mem_msf_of_mem_edgeCut (P := {1, 0}) _ (mem_univ _)
      (link₁.mem_edgeCut_iff.2 (.inl ⟨by simp, by simp⟩)) fun f _ hcut => ?_
    match f, hcut with
    | 0, hcut =>
      have := link₀.mem_edgeCut_iff.1 hcut
      simp at this
    | 1, _ => exact le_rfl
    | 2, hcut =>
      have := link₂.mem_edgeCut_iff.1 hcut
      simp at this
  · have inside : ∀ {x y : Fin 4}, x ∈ ({1, 2} : Set (Fin 4)) → y ∉ ({1, 2} : Set (Fin 4)) →
        ¬Joins (fun e : Fin 3 => s(e.castSucc, e.succ)) {1} x y := by
      intro x y hx hy hj
      obtain ⟨f, rfl, hcut⟩ := hj.exists_mem_edgeCut hx hy
      have := link₁.mem_edgeCut_iff.1 hcut
      simp at this
    have hj := h (e₁ := 0) (e₂ := 2) (a := 1) (p := 0) (b := 2) (q := 3) (mem_univ _)
      (mem_univ _) Sym2.eq_swap rfl (Joins.of_mem (e := 1) rfl rfl)
      (inside (by simp) (by simp)) (inside (by simp) (by simp))
    obtain ⟨f, ⟨-, hf⟩, hcut⟩ := hj.exists_mem_edgeCut (P := {0, 1}) (by simp) (by simp)
    obtain rfl : f = 0 := by
      clear hcut
      revert f
      decide
    have := link₀.mem_edgeCut_iff.1 hcut
    simp at this

end Cslib.Multigraph

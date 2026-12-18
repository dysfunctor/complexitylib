/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Path
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Linear Cut-Matching Width and Path Decompositions

Given a finite simple graph `H` and a linear vertex ordering `π : Fin n ≃ V`, a *cut matching*
across prefix cut `t` is a vertex-disjoint collection `M : Finset (V × V)` of directed edges
crossing from `{π i | i < t}` to `{π j | t ≤ j}`. Maintaining a maximal cut matching incrementally
across all prefix cuts yields a `Cslib.SimpleGraph.PathDecomposition` of `H` of width at most
`2 * M.card` for the largest matching `M` encountered, and hence bounds `SimpleGraph.treewidth H`
by `2 * M.card`.

This is a self-contained combinatorial construction built directly on the shared
`Cslib.SimpleGraph.PathDecomposition` interface.

## Main definitions

* `Cslib.SimpleGraph.IsCutMatching`: crossing matching of a graph across a prefix of a vertex
  ordering.

## Main results

* `Cslib.SimpleGraph.exists_pathDecomposition_and_cutMatching`: for every finite graph `H` and
  linear vertex ordering `π : Fin n ≃ V`, there exist a prefix cut `t ≤ n`, a crossing matching `M`,
  and a `PathDecomposition` of `H` of width at most `2 * M.card`.
* `Cslib.SimpleGraph.exists_cutMatching_treewidth_le`: corollary bounding `SimpleGraph.treewidth H`
  by `2 * M.card` for some prefix cut matching `M`.
-/

public section

namespace Cslib.SimpleGraph

open _root_.SimpleGraph

section LinearMatchingWidth

universe uV

variable {V : Type uV}

/-- A finset of directed vertex pairs `M : Finset (V × V)` is a *cut matching* of `H` across
prefix `t` of linear ordering `π : Fin n ≃ V` if every `(u, v) ∈ M` is an edge of `H` with
`(π.symm u).val < t ≤ (π.symm v).val`, and left and right endpoints are each pairwise distinct. -/
structure IsCutMatching {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) (t : ℕ)
    (M : Finset (V × V)) : Prop where
  /-- Every `(u, v) ∈ M` is an edge of `H` crossing from `< t` to `≥ t`. -/
  mem_edge_crossing : ∀ e ∈ M, H.Adj e.1 e.2 ∧ (π.symm e.1).val < t ∧ t ≤ (π.symm e.2).val
  /-- Left endpoints are pairwise distinct. -/
  fst_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂
  /-- Right endpoints are pairwise distinct. -/
  snd_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂

private structure IsMaximalCutMatching {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : ℕ) (M : Finset (V × V)) : Prop where
  isCutMatching : IsCutMatching H π t M
  maximal : ∀ u v : V, H.Adj u v → (π.symm u).val < t → t ≤ (π.symm v).val →
    u ∈ M.image Prod.fst ∨ v ∈ M.image Prod.snd

private lemma inj_insert_of_notMem_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → β} {a : α}
    (hs : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) (ha : f a ∉ s.image f) :
    ∀ x ∈ insert a s, ∀ y ∈ insert a s, f x = f y → x = y := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
  · rfl
  · exact (ha (Finset.mem_image.mpr ⟨y, hy', hxy.symm⟩)).elim
  · exact (ha (Finset.mem_image.mpr ⟨x, hx', hxy⟩)).elim
  · exact hs x hx' y hy' hxy

private lemma IsCutMatching.insert {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : ℕ} {M : Finset (V × V)} (hM : IsCutMatching H π t M)
    {u w : V} (hadj : H.Adj u w) (hu_lt : (π.symm u).val < t) (hw_ge : t ≤ (π.symm w).val)
    (hu_not : u ∉ M.image Prod.fst) (hw_not : w ∉ M.image Prod.snd) :
    IsCutMatching H π t (insert (u, w) M) where
  mem_edge_crossing e he := by
    rcases Finset.mem_insert.mp he with rfl | heM
    · exact ⟨hadj, hu_lt, hw_ge⟩
    · exact hM.mem_edge_crossing e heM
  fst_inj := inj_insert_of_notMem_image hM.fst_inj hu_not
  snd_inj := inj_insert_of_notMem_image hM.snd_inj hw_not

private lemma isCutMatching_empty {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) (t : ℕ) :
    IsCutMatching H π t ∅ where
  mem_edge_crossing _ h := (Finset.notMem_empty _ h).elim
  fst_inj _ h := (Finset.notMem_empty _ h).elim
  snd_inj _ h := (Finset.notMem_empty _ h).elim

private lemma isCutMatching_card_verts {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : ℕ} {M : Finset (V × V)} (hM : IsCutMatching H π t M) :
    (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card := by
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e₂, he₂, h2⟩ := Finset.mem_image.mp hx₂
    have hlt := (hM.mem_edge_crossing e₁ he₁).2.1
    have hge := (hM.mem_edge_crossing e₂ he₂).2.2
    rw [h2] at hge
    omega
  have h1 : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ hM.fst_inj e₁ he₁ e₂ he₂ heq
  have h2 : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ hM.snd_inj e₁ he₁ e₂ he₂ heq
  rw [Finset.card_union_of_disjoint hdisj, h1, h2, two_mul]

open Classical in
private noncomputable def cutStepMid {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) :=
  let v := π t
  let M₁ := M.filter fun e ↦ e.2 ≠ v
  if hu : ∃ u : V, (u, v) ∈ M then
    if hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj hu.choose w ∧ w ∉ M₁.image Prod.snd then
      insert (hu.choose, hw.choose) M₁
    else M₁
  else M₁

open Classical in
private noncomputable def cutStepNext {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (t : Fin n) (M : Finset (V × V)) : Finset (V × V) :=
  let v := π t
  let M₂ := cutStepMid H π t M
  if hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj v w ∧ w ∉ M₂.image Prod.snd then
    insert (v, hw.choose) M₂
  else M₂

private lemma filter_subset_cutStepMid {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (M.filter fun e ↦ e.2 ≠ π t) ⊆ cutStepMid H π t M := by
  classical
  unfold cutStepMid
  dsimp only
  split_ifs <;> first | exact Finset.subset_insert _ _ | exact Finset.Subset.rfl

private lemma cutStepMid_subset_cutStepNext {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    cutStepMid H π t M ⊆ cutStepNext H π t M := by
  classical
  unfold cutStepNext
  dsimp only
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private lemma cutStepMid_isCutMatching {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} (hM : IsCutMatching H π t.val M) :
    IsCutMatching H π (t.val + 1) (cutStepMid H π t M) := by
  classical
  let v := π t
  let M₁ := M.filter fun e ↦ e.2 ≠ v
  have hM₁ : IsCutMatching H π (t.val + 1) M₁ :=
    { mem_edge_crossing := fun e he ↦ by
        obtain ⟨heM, hne⟩ := Finset.mem_filter.mp he
        obtain ⟨hadj, hlt, hge⟩ := hM.mem_edge_crossing e heM
        have hne_val : (π.symm e.2).val ≠ t.val := fun h ↦
          hne (by have : π.symm e.2 = t := Fin.ext h; exact π.symm_apply_eq.mp this)
        exact ⟨hadj, Nat.lt_succ_of_lt hlt, by omega⟩
      fst_inj := fun e₁ he₁ e₂ he₂ ↦
        hM.fst_inj e₁ (Finset.mem_of_mem_filter _ he₁) e₂ (Finset.mem_of_mem_filter _ he₂)
      snd_inj := fun e₁ he₁ e₂ he₂ ↦
        hM.snd_inj e₁ (Finset.mem_of_mem_filter _ he₁) e₂ (Finset.mem_of_mem_filter _ he₂) }
  unfold cutStepMid
  dsimp only
  split_ifs with hu hw
  · have hu_in : (hu.choose, v) ∈ M := hu.choose_spec
    have hu_not_M₁ : hu.choose ∉ M₁.image Prod.fst := by
      intro hmem
      obtain ⟨e, heM₁, he1⟩ := Finset.mem_image.mp hmem
      obtain ⟨heM, hne⟩ := Finset.mem_filter.mp heM₁
      have heq : e = (hu.choose, v) := hM.fst_inj e heM (hu.choose, v) hu_in he1
      exact hne (congrArg Prod.snd heq)
    obtain ⟨hw_ge, hw_adj, hw_not⟩ := hw.choose_spec
    have hu_lt : (π.symm hu.choose).val < t.val + 1 :=
      Nat.lt_succ_of_lt (hM.mem_edge_crossing (hu.choose, v) hu_in).2.1
    exact hM₁.insert hw_adj hu_lt hw_ge hu_not_M₁ hw_not
  · exact hM₁
  · exact hM₁

private lemma cutStepMid_left_subset {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (cutStepMid H π t M).image Prod.fst ⊆ M.image Prod.fst := by
  classical
  intro x hx
  unfold cutStepMid at hx
  dsimp only at hx
  split_ifs at hx with hu hw
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp he with rfl | h1
    · exact Finset.mem_image.mpr ⟨(hu.choose, π t), hu.choose_spec, rfl⟩
    · exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ h1, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨e, Finset.mem_of_mem_filter _ he, rfl⟩

private lemma cutStepMid_right_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} {y : V} (hy : y ≠ π t)
    (hmem : y ∈ M.image Prod.snd) : y ∈ (cutStepMid H π t M).image Prod.snd := by
  classical
  obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hmem
  exact Finset.mem_image.mpr ⟨e, filter_subset_cutStepMid (Finset.mem_filter.mpr ⟨heM, hy⟩), rfl⟩

/-- If `x` is matched on the left in `M` and has an available neighbor `y` across cut `t + 1`
unused on the right in `M \ {(_, π t)}`, then `x` stays matched on the left in `cutStepMid`. -/
private lemma cutStepMid_left_mem_of_adj {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} (hM : IsCutMatching H π t.val M)
    {x y : V} (hxM : x ∈ M.image Prod.fst) (hxy : H.Adj x y) (hy_ge : t.val + 1 ≤ (π.symm y).val)
    (hy_not : y ∉ (M.filter fun e' ↦ e'.2 ≠ π t).image Prod.snd) :
    x ∈ (cutStepMid H π t M).image Prod.fst := by
  classical
  obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hxM
  by_cases he2 : e.2 = π t
  · have hxvM : (x, π t) ∈ M := by
      have : e = (x, π t) := Prod.ext he1 he2
      rwa [← this]
    have hu : ∃ u : V, (u, π t) ∈ M := ⟨x, hxvM⟩
    have hux : hu.choose = x :=
      congrArg Prod.fst (hM.snd_inj (hu.choose, π t) hu.choose_spec (x, π t) hxvM rfl)
    have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj hu.choose w ∧
        w ∉ (M.filter fun e' ↦ e'.2 ≠ π t).image Prod.snd := ⟨y, hy_ge, hux.symm ▸ hxy, hy_not⟩
    unfold cutStepMid
    dsimp only
    simp only [hu, hw, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(hu.choose, hw.choose), Finset.mem_insert_self _ _, hux⟩
  · exact Finset.mem_image.mpr
      ⟨e, filter_subset_cutStepMid (Finset.mem_filter.mpr ⟨heM, he2⟩), he1⟩

private lemma cutStepNext_isMaximalCutMatching {n : ℕ} [DecidableEq V]
    {H : SimpleGraph V} {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)}
    (hM : IsMaximalCutMatching H π t.val M) :
    IsMaximalCutMatching H π (t.val + 1) (cutStepNext H π t M) := by
  classical
  have hM₂ := cutStepMid_isCutMatching hM.isCutMatching
  let v := π t
  let M₂ := cutStepMid H π t M
  have hv_not_M₂ : v ∉ M₂.image Prod.fst := by
    intro hmem
    have hvM : v ∈ M.image Prod.fst := cutStepMid_left_subset hmem
    obtain ⟨e, heM, he1⟩ := Finset.mem_image.mp hvM
    have hlt := (hM.isCutMatching.mem_edge_crossing e heM).2.1
    rw [he1, Equiv.symm_apply_apply] at hlt
    omega
  have hcut : IsCutMatching H π (t.val + 1) (cutStepNext H π t M) := by
    unfold cutStepNext
    dsimp only
    split_ifs with hw
    · obtain ⟨hw_ge, hw_adj, hw_not⟩ := hw.choose_spec
      exact hM₂.insert hw_adj (by simp) hw_ge hv_not_M₂ hw_not
    · exact hM₂
  have hsub_M₂ : M₂ ⊆ cutStepNext H π t M := cutStepMid_subset_cutStepNext
  refine ⟨hcut, fun x y hxy hx_lt hy_ge ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    by_cases hy2 : y ∈ M₂.image Prod.snd
    · right; exact Finset.image_subset_image hsub_M₂ hy2
    · left
      have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj v w ∧ w ∉ M₂.image Prod.snd :=
        ⟨y, hy_ge, hxy, hy2⟩
      unfold cutStepNext
      dsimp only
      simp only [v, M₂] at hw ⊢
      simp only [hw, ↓reduceDIte]
      exact Finset.mem_image.mpr ⟨(π t, hw.choose), Finset.mem_insert_self _ _, rfl⟩
  · have hx_lt' : (π.symm x).val < t.val := by
      have hne : (π.symm x).val ≠ t.val := fun h ↦
        hxv (π.symm.injective (Fin.ext (by simpa [v] using h)))
      omega
    have hy_ne : y ≠ v := fun h ↦ by
      rw [h, Equiv.symm_apply_apply] at hy_ge; omega
    rcases hM.maximal x y hxy hx_lt' (by omega) with hxM | hyM
    · by_cases hy1 : y ∈ (M.filter fun e' ↦ e'.2 ≠ v).image Prod.snd
      · right
        exact Finset.image_subset_image (filter_subset_cutStepMid.trans hsub_M₂) hy1
      · left
        exact Finset.image_subset_image hsub_M₂
          (cutStepMid_left_mem_of_adj hM.isCutMatching hxM hxy hy_ge hy1)
    · right
      exact Finset.image_subset_image hsub_M₂ (cutStepMid_right_mono hy_ne hyM)

private lemma cutStepNext_left_subset {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} {x : V} (hx : x ≠ π t)
    (hmem : x ∈ (cutStepNext H π t M).image Prod.fst) :
    x ∈ (cutStepMid H π t M).image Prod.fst := by
  classical
  unfold cutStepNext at hmem
  dsimp only at hmem
  split_ifs at hmem
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact (hx rfl).elim
    · exact Finset.mem_image.mpr ⟨e, h2, rfl⟩
  · exact hmem

private lemma cutStepNext_right_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {t : Fin n} {M : Finset (V × V)} :
    (cutStepMid H π t M).image Prod.snd ⊆ (cutStepNext H π t M).image Prod.snd :=
  Finset.image_subset_image cutStepMid_subset_cutStepNext

private noncomputable def cutSeq {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ℕ → Finset (V × V)
  | 0 => ∅
  | t + 1 =>
    if h : t < n then cutStepNext H π ⟨t, h⟩ (cutSeq H π t) else ∅

private lemma cutSeq_succ {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) {t : ℕ} (ht : t < n) :
    cutSeq H π (t + 1) = cutStepNext H π ⟨t, ht⟩ (cutSeq H π t) := by
  simp only [cutSeq, ht, ↓reduceDIte]

private lemma cutSeq_isMaximal {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) : ∀ t : ℕ, t ≤ n → IsMaximalCutMatching H π t (cutSeq H π t)
  | 0, _ => ⟨isCutMatching_empty H π 0, fun _ _ _ hlt _ ↦ by omega⟩
  | t + 1, hle => by
    have ht : t < n := Nat.lt_of_succ_le hle
    rw [cutSeq_succ H π ht]
    exact cutStepNext_isMaximalCutMatching (t := ⟨t, ht⟩) (cutSeq_isMaximal H π t (Nat.le_of_lt ht))

/-- Interleaved sequence of `2n` cut matchings: even index `2s` is `cutSeq H π s` and odd index
`2t + 1` is `cutStepMid H π t (cutSeq H π t)`. -/
private noncomputable def halfM {n : ℕ} [DecidableEq V] (H : SimpleGraph V)
    (π : Fin n ≃ V) (idx : ℕ) : Finset (V × V) :=
  if h : idx / 2 < n then
    if idx % 2 = 0 then cutSeq H π (idx / 2)
    else cutStepMid H π ⟨idx / 2, h⟩ (cutSeq H π (idx / 2))
  else ∅

/-- Prefix cut position for half-step `idx`: `s` at `2s` and `s + 1` at `2s + 1`. -/
private def halfCut (idx : ℕ) : ℕ :=
  if idx % 2 = 0 then idx / 2 else idx / 2 + 1

private lemma halfM_two_mul {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    {s : ℕ} (hs : s < n) : halfM H π (2 * s) = cutSeq H π s := by
  have hdiv : (2 * s) / 2 = s := by omega
  have hmod : (2 * s) % 2 = 0 := by omega
  simp [halfM, hdiv, hs, hmod]

private lemma halfM_two_mul_add_one {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    (t : Fin n) : halfM H π (2 * t.val + 1) = cutStepMid H π t (cutSeq H π t.val) := by
  have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
  simp [halfM, hdiv, t.isLt]

private lemma halfCut_mono {a b : ℕ} (hab : a ≤ b) : halfCut a ≤ halfCut b := by
  unfold halfCut; split_ifs <;> omega

private lemma halfCut_le {n idx : ℕ} (hidx : idx < 2 * n) : halfCut idx ≤ n := by
  unfold halfCut; split_ifs <;> omega

private lemma halfM_isCutMatching {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) :
    IsCutMatching H π (halfCut idx) (halfM H π idx) := by
  have hdiv : idx / 2 < n := by omega
  unfold halfM halfCut
  simp only [hdiv, ↓reduceDIte]
  split_ifs
  · exact (cutSeq_isMaximal H π (idx / 2) (by omega)).isCutMatching
  · exact cutStepMid_isCutMatching (t := ⟨idx / 2, hdiv⟩)
      (cutSeq_isMaximal H π (idx / 2) (by omega)).isCutMatching

private lemma halfM_right_step {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a : ℕ} (ha : a + 1 < 2 * n) {z : V} (hz : halfCut (a + 1) ≤ (π.symm z).val)
    (hmem : z ∈ (halfM H π a).image Prod.snd) :
    z ∈ (halfM H π (a + 1)).image Prod.snd := by
  rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
  · have hq : q < n := by omega
    have hne : z ≠ π ⟨q, hq⟩ := by
      intro heq
      unfold halfCut at hz
      have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, heq, Equiv.symm_apply_apply] at hz
      omega
    rw [halfM_two_mul H π hq] at hmem
    rw [show 2 * q + 1 = 2 * (⟨q, hq⟩ : Fin n).val + 1 from rfl, halfM_two_mul_add_one]
    exact cutStepMid_right_mono hne hmem
  · have hq1 : q + 1 < n := by omega
    rw [show 2 * q + 1 = 2 * (⟨q, by omega⟩ : Fin n).val + 1 from rfl,
      halfM_two_mul_add_one] at hmem
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, halfM_two_mul H π hq1,
      cutSeq_succ H π (by omega : q < n)]
    exact cutStepNext_right_mono hmem

private lemma halfM_left_step {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a : ℕ} (ha : a + 1 < 2 * n) {z : V} (hz : (π.symm z).val < a / 2)
    (hmem : z ∈ (halfM H π (a + 1)).image Prod.fst) :
    z ∈ (halfM H π a).image Prod.fst := by
  rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
  · have hq : q < n := by omega
    rw [show 2 * q + 1 = 2 * (⟨q, hq⟩ : Fin n).val + 1 from rfl,
      halfM_two_mul_add_one] at hmem
    rw [halfM_two_mul H π hq]
    exact cutStepMid_left_subset hmem
  · have hq1 : q + 1 < n := by omega
    have hne : z ≠ π ⟨q, by omega⟩ := fun heq => by
      rw [heq, Equiv.symm_apply_apply] at hz
      dsimp only at hz
      omega
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, halfM_two_mul H π hq1,
      cutSeq_succ H π (by omega : q < n)] at hmem
    rw [show 2 * q + 1 = 2 * (⟨q, by omega⟩ : Fin n).val + 1 from rfl, halfM_two_mul_add_one]
    exact cutStepNext_left_subset hne hmem

private lemma halfM_right_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * n) {z : V} (hz : halfCut b ≤ (π.symm z).val)
    (hmem : z ∈ (halfM H π a).image Prod.snd) :
    z ∈ (halfM H π b).image Prod.snd := by
  induction b, hab using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih =>
    exact halfM_right_step hb hz
      (ih (by omega) ((halfCut_mono (Nat.le_succ m)).trans hz))

private lemma halfM_left_mono {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {a b : ℕ} (hab : a ≤ b) (hb : b < 2 * n) {z : V} (hz : (π.symm z).val < a / 2)
    (hmem : z ∈ (halfM H π b).image Prod.fst) :
    z ∈ (halfM H π a).image Prod.fst := by
  induction b, hab using Nat.le_induction with
  | base => exact hmem
  | succ m hm ih =>
    exact ih (by omega) (halfM_left_step hb (by omega) hmem)

/-- The bag at half-step `idx`: vertex `π (idx / 2)` together with all matched endpoints in
`halfM H π idx`. -/
private noncomputable def cutBag {n : ℕ} [DecidableEq V] (H : SimpleGraph V) (π : Fin n ≃ V)
    (idx : ℕ) : Finset V :=
  if h : idx / 2 < n then
    insert (π ⟨idx / 2, h⟩) ((halfM H π idx).image Prod.fst ∪ (halfM H π idx).image Prod.snd)
  else ∅

private lemma mem_cutBag_of_div {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} {i : Fin n} (hdiv : idx / 2 = i.val) :
    π i ∈ cutBag H π idx := by
  have h : idx / 2 < n := hdiv.symm ▸ i.isLt
  have hi : (⟨idx / 2, h⟩ : Fin n) = i := Fin.ext hdiv
  simp [cutBag, h, hi]

private lemma mem_cutBag_of_fst {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) {z : V} (hz : z ∈ (halfM H π idx).image Prod.fst) :
    z ∈ cutBag H π idx := by
  have h : idx / 2 < n := by omega
  simp [cutBag, h, hz]

private lemma mem_cutBag_of_snd {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {idx : ℕ} (hidx : idx < 2 * n) {z : V} (hz : z ∈ (halfM H π idx).image Prod.snd) :
    z ∈ cutBag H π idx := by
  have h : idx / 2 < n := by omega
  simp [cutBag, h, hz]

private lemma cutBag_cover_ordered {n : ℕ} [DecidableEq V] {H : SimpleGraph V}
    {π : Fin n ≃ V} {i j : Fin n} (hij : i < j) (hadj : H.Adj (π i) (π j)) :
    ∃ idx < 2 * n, π i ∈ cutBag H π idx ∧ π j ∈ cutBag H π idx := by
  by_cases hji : π j ∈ (cutSeq H π i.val).image Prod.snd
  · exact ⟨2 * i.val, by omega, mem_cutBag_of_div (by omega),
      mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul H π i.isLt])⟩
  · by_cases hjj : π j ∈ (cutSeq H π j.val).image Prod.snd
    · let S := Finset.univ.filter fun s : Fin (n + 1) ↦
        π j ∈ (cutSeq H π s.val).image Prod.snd
      have hjS : (⟨j.val, by omega⟩ : Fin (n + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjj⟩
      obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image Fin.val ⟨_, hjS⟩
      have hs_mem : π j ∈ (cutSeq H π s.val).image Prod.snd := (Finset.mem_filter.mp hsS).2
      have hs_le_j : s.val ≤ j.val := hsmin ⟨j.val, by omega⟩ hjS
      have hs_gt_i : i.val < s.val := by
        by_contra hle
        have hcut_i : halfCut (2 * i.val) ≤ (π.symm (π j)).val := by
          unfold halfCut
          have hp : (2 * i.val) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte, Equiv.symm_apply_apply]
          have : i.val < j.val := hij
          omega
        have h2i_mem := halfM_right_mono (by omega : 2 * s.val ≤ 2 * i.val) (by omega) hcut_i
          (by rwa [halfM_two_mul H π (by omega)])
        rw [halfM_two_mul H π i.isLt] at h2i_mem
        exact hji h2i_mem
      let t : Fin n := ⟨s.val - 1, by omega⟩
      have hts : t.val + 1 = s.val := by dsimp only [t]; omega
      have ht_not : π j ∉ (cutSeq H π t.val).image Prod.snd := fun hmem ↦ by
        have := hsmin ⟨t.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        dsimp only [t] at this
        omega
      have hcs_eq : cutSeq H π s.val = cutStepNext H π t (cutSeq H π t.val) := by
        rw [← hts]; exact cutSeq_succ H π t.isLt
      by_cases hti : t = i
      · have hpi : π i = π t := congrArg π hti.symm
        by_cases hjmid : π j ∈ (cutStepMid H π t (cutSeq H π t.val)).image Prod.snd
        · exact ⟨2 * t.val + 1, by omega, hpi ▸ mem_cutBag_of_div (by omega),
            mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul_add_one])⟩
        · have hw : ∃ w : V, t.val + 1 ≤ (π.symm w).val ∧ H.Adj (π t) w ∧
              w ∉ (cutStepMid H π t (cutSeq H π t.val)).image Prod.snd :=
            ⟨π j, by rw [Equiv.symm_apply_apply]; omega, hti.symm ▸ hadj, hjmid⟩
          have hti_in : π t ∈ (cutSeq H π s.val).image Prod.fst := by
            rw [hcs_eq]
            unfold cutStepNext; dsimp only
            simp only [hw, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨(π t, hw.choose), Finset.mem_insert_self _ _, rfl⟩
          exact ⟨2 * s.val, by omega,
            mem_cutBag_of_fst (by omega) (by rw [hpi, halfM_two_mul H π (by omega)]; exact hti_in),
            mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul H π (by omega)])⟩
      · have hit : i.val < t.val := by
          have hne : t.val ≠ i.val := fun h ↦ hti (Fin.ext h)
          omega
        have hmax_t := cutSeq_isMaximal H π t.val (le_of_lt t.isLt)
        have hi_in_t : π i ∈ (cutSeq H π t.val).image Prod.fst :=
          (hmax_t.maximal (π i) (π j) hadj (by simpa using hit)
            (by rw [Equiv.symm_apply_apply]; omega)).resolve_right ht_not
        have hj_not_M₁ :
            π j ∉ ((cutSeq H π t.val).filter fun e' ↦ e'.2 ≠ π t).image Prod.snd :=
          fun hm ↦ ht_not (Finset.image_subset_image (Finset.filter_subset _ _) hm)
        have hi_in_mid : π i ∈ (cutStepMid H π t (cutSeq H π t.val)).image Prod.fst :=
          cutStepMid_left_mem_of_adj hmax_t.isCutMatching hi_in_t hadj
            (by rw [Equiv.symm_apply_apply]; omega) hj_not_M₁
        have hi_in_s : π i ∈ (cutSeq H π s.val).image Prod.fst := by
          rw [hcs_eq]
          exact Finset.image_subset_image cutStepMid_subset_cutStepNext hi_in_mid
        exact ⟨2 * s.val, by omega,
          mem_cutBag_of_fst (by omega) (by rwa [halfM_two_mul H π (by omega)]),
          mem_cutBag_of_snd (by omega) (by rwa [halfM_two_mul H π (by omega)])⟩
    · have hmax_j := cutSeq_isMaximal H π j.val (le_of_lt j.isLt)
      have hi_in_j : π i ∈ (cutSeq H π j.val).image Prod.fst :=
        (hmax_j.maximal (π i) (π j) hadj (by simpa using hij) (by simp)).resolve_right hjj
      exact ⟨2 * j.val, by omega,
        mem_cutBag_of_fst (by omega) (by rwa [halfM_two_mul H π j.isLt]),
        mem_cutBag_of_div (by omega)⟩

private lemma cutBag_mem_of_le {n : ℕ} [DecidableEq V] {H : SimpleGraph V} {π : Fin n ≃ V}
    {z : V} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 2 * n)
    (hza : z ∈ cutBag H π a) (hzc : z ∈ cutBag H π c) :
    z ∈ cutBag H π b := by
  set j := π.symm z
  rcases lt_trichotomy (b / 2) j.val with hlt | heq | hgt
  · have ha_lt : a / 2 < j.val := by omega
    have hza_snd : z ∈ (halfM H π a).image Prod.snd := by
      have ha' : a / 2 < n := by omega
      simp only [cutBag, ha', ↓reduceDIte, Finset.mem_insert, Finset.mem_union] at hza
      rcases hza with h1 | hfst | hsnd
      · have h1' := congrArg (fun x => (π.symm x).val) h1
        simp only [Equiv.symm_apply_apply] at h1'
        omega
      · obtain ⟨e, he, he1⟩ := Finset.mem_image.mp hfst
        have hlt_e := ((halfM_isCutMatching (by omega : a < 2 * n)).mem_edge_crossing e he).2.1
        rw [he1] at hlt_e
        unfold halfCut at hlt_e; split_ifs at hlt_e <;> omega
      · exact hsnd
    have hcut_b : halfCut b ≤ (π.symm z).val := by unfold halfCut; split_ifs <;> omega
    exact mem_cutBag_of_snd (by omega) (halfM_right_mono hab (by omega) hcut_b hza_snd)
  · have hz_eq : z = π j := (π.apply_symm_apply z).symm
    rw [hz_eq]
    exact mem_cutBag_of_div heq
  · have hjc : j.val < c / 2 := by omega
    have hzc_fst : z ∈ (halfM H π c).image Prod.fst := by
      have hc' : c / 2 < n := by omega
      simp only [cutBag, hc', ↓reduceDIte, Finset.mem_insert, Finset.mem_union] at hzc
      rcases hzc with h1 | hfst | hsnd
      · have h1' := congrArg (fun x => (π.symm x).val) h1
        simp only [Equiv.symm_apply_apply] at h1'
        omega
      · exact hfst
      · obtain ⟨e, he, he2⟩ := Finset.mem_image.mp hsnd
        have hge_e := ((halfM_isCutMatching hc).mem_edge_crossing e he).2.2
        rw [he2] at hge_e
        unfold halfCut at hge_e; split_ifs at hge_e <;> omega
    exact mem_cutBag_of_fst (by omega) (halfM_left_mono hbc hc hgt hzc_fst)

/-- For every finite graph `H` and linear vertex ordering `π : Fin n ≃ V`, there exist a prefix
cut `t ≤ n`, a crossing matching `M` across `(P_t, Q_t)`, and a `PathDecomposition` of `H` of
width at most `2 * M.card`. -/
theorem exists_pathDecomposition_and_cutMatching {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧
      ∃ (m : ℕ) (P : PathDecomposition H m), P.width ≤ 2 * M.card := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) π
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, le_rfl, ∅, isCutMatching_empty H π 0, 0, PathDecomposition.singleBag H, ?_⟩
    rw [PathDecomposition.width_singleBag, Fintype.card_congr π.symm, Fintype.card_fin]
    simp
  · let k : ℕ := 2 * n - 1
    have hk1 : k + 1 = 2 * n := by omega
    obtain ⟨idx_max, _, hidx_max⟩ :=
      Finset.univ.exists_max_image (fun idx : Fin (k + 1) ↦ (halfM H π idx.val).card)
        ⟨0, Finset.mem_univ _⟩
    let P : PathDecomposition H k :=
      { bag := fun idx ↦ cutBag H π idx.val
        exists_mem_bag := fun v ↦
          ⟨⟨2 * (π.symm v).val, by omega⟩, by
            simpa using mem_cutBag_of_div (H := H) (π := π) (idx := 2 * (π.symm v).val)
              (i := π.symm v) (by omega)⟩
        exists_adj_mem_bag := fun u v huv ↦ by
          have hne_uv : π.symm u ≠ π.symm v := fun h ↦ H.ne_of_adj huv (π.symm.injective h)
          rcases lt_or_gt_of_ne hne_uv with hlt | hgt
          · obtain ⟨idx, hidx, hu, hv⟩ :=
              cutBag_cover_ordered (H := H) (π := π) hlt (by simpa using huv)
            exact ⟨⟨idx, by omega⟩, by simpa using hu, by simpa using hv⟩
          · obtain ⟨idx, hidx, hv, hu⟩ :=
              cutBag_cover_ordered (H := H) (π := π) hgt (by simpa using huv.symm)
            exact ⟨⟨idx, by omega⟩, by simpa using hu, by simpa using hv⟩
        mem_bag_of_le := fun hab hbc hza hzc ↦ cutBag_mem_of_le hab hbc (by omega) hza hzc }
    refine ⟨halfCut idx_max.val, halfCut_le (by omega), halfM H π idx_max.val,
      halfM_isCutMatching (by omega), k, P, ?_⟩
    rw [PathDecomposition.width_le_iff]
    intro idx
    have hdiv : idx.val / 2 < n := by omega
    calc (P.bag idx).card
        ≤ ((halfM H π idx.val).image Prod.fst ∪ (halfM H π idx.val).image Prod.snd).card + 1 := by
          simpa [P, cutBag, hdiv] using Finset.card_insert_le (π ⟨idx.val / 2, hdiv⟩) _
      _ = 2 * (halfM H π idx.val).card + 1 :=
          by rw [isCutMatching_card_verts (halfM_isCutMatching (by omega))]
      _ ≤ 2 * (halfM H π idx_max.val).card + 1 := by
          have hle := hidx_max idx (Finset.mem_univ idx)
          omega

/-- Corollary for `SimpleGraph.treewidth`: for every finite graph `H` and linear vertex ordering
`π : Fin n ≃ V`, there exist a prefix cut `t ≤ n` and a crossing matching `M` with
`H.treewidth ≤ 2 * M.card`. -/
theorem exists_cutMatching_treewidth_le {n : ℕ} (H : SimpleGraph V) (π : Fin n ≃ V) :
    ∃ (t : ℕ) (_ : t ≤ n) (M : Finset (V × V)),
      IsCutMatching H π t M ∧ H.treewidth ≤ 2 * M.card := by
  obtain ⟨t, ht, M, hM, m, P, hP⟩ := exists_pathDecomposition_and_cutMatching H π
  exact ⟨t, ht, M, hM, P.treewidth_le_width.trans hP⟩

end LinearMatchingWidth

end Cslib.SimpleGraph

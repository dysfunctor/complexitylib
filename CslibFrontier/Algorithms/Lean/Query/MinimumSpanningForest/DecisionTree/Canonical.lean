/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Canonical MSF Decision-Tree Complexity `T*(m, n)` and Lower Bound

A step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), formalizing the canonical
worst-case complexity function `T*(m, n)` and Propositions 5.1–5.2 (§5.1, p. 25):
isomorphism invariance (`optDepth_reindex`) and embedding monotonicity (`optDepth_le_of_inj`,
`optDepth_le_of_submask`), equivalence of the `≤ m` and exact-`m` definitions of `optDepthMN` for
`m ≤ n.choose 2` (`optDepthMN_eq_exact`), the generic query-program upper bound
(`optDepthMN_le_of_freeM`), the cycle-cover lower bound `m ≤ 2 * optDepthMN m n`
(`le_two_mul_optDepthMN`), and monotonicity (`optDepthMN_mono_m`, `optDepthMN_mono_n`).

## Main definitions

* `Cslib.Query.MinimumSpanningForest.optDepthMN`: worst-case optimal comparison depth `T*(m, n)`
  over simple graphs on `n` vertices with at most `m` edges (equal to the exact-`m` maximum when
  `m ≤ n.choose 2` by `optDepthMN_eq_exact`).

## Main results

* `Cslib.Query.MinimumSpanningForest.msf_reindex_perm`,
  `Cslib.Query.MinimumSpanningForest.optDepth_reindex`,
  `Cslib.Query.MinimumSpanningForest.optDepth_le_of_inj`: isomorphism invariance and supergraph /
  embedding monotonicity of `optDepth`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_eq_exact`: equivalence with the exact-`m`-edge
  maximum for `m ≤ n.choose 2`.
* `Cslib.Query.MinimumSpanningForest.optDepth_le_optDepthMN_of_isSimple`: any `e`-edge `n`-vertex
  simple graph with `e ≤ m` satisfies `optDepth ends ≤ optDepthMN m n`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_le_of_freeM`: uniform upper bound from any
  monotone comparison-query MSF family.
* `Cslib.Query.MinimumSpanningForest.le_two_mul_optDepthMN`: Proposition 5.1 of
  [PettieRamachandran2002], `m ≤ 2 * optDepthMN m n` for `3 ≤ m`, `3 ≤ n`, `m ≤ n.choose 2`.
* `Cslib.Query.MinimumSpanningForest.optDepthMN_mono_m`,
  `Cslib.Query.MinimumSpanningForest.optDepthMN_mono_n`: Proposition 5.2 of
  [PettieRamachandran2002] (`optDepthMN m₁ n ≤ optDepthMN m₂ n` and vertex monotonicity).
-/

public section

namespace Cslib.Query.MinimumSpanningForest

/-! ## Reindexing and Canonical Reduction of Simple Graphs -/

theorem joins_reindex {E₁ E₂ V₁ V₂ : Type*} (ends₁ : E₁ → Sym2 V₁) (ends₂ : E₂ → Sym2 V₂)
    (ι : E₁ ↪ E₂) (φ : V₁ ↪ V₂)
    (hEnds : ∀ i : E₁, Sym2.map φ (ends₁ i) = ends₂ (ι i))
    (S : Finset E₁) (u v : V₁) :
    Cslib.Multigraph.Joins ends₁ (S : Set E₁) u v ↔
      Cslib.Multigraph.Joins ends₂ ((S.map ι : Finset E₂) : Set E₂) (φ u) (φ v) := by
  constructor
  · refine Cslib.Multigraph.Joins.lift φ fun e he a b hab => ?_
    exact Cslib.Multigraph.Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e, he, rfl⟩))
      (by simpa [hab] using (hEnds e).symm)
  · intro hc
    let pull : V₂ → V₁ := Function.extend φ id (fun _ => u)
    have hpull : ∀ a : V₁, pull (φ a) = a := fun a => φ.injective.extend_apply id _ a
    have hmap : Cslib.Multigraph.Joins ends₁ (S : Set E₁) (pull (φ u)) (pull (φ v)) := by
      refine Cslib.Multigraph.Joins.lift pull (fun g hg a b hab => ?_) hc
      rw [Finset.mem_coe, Finset.mem_map] at hg
      obtain ⟨e, heS, rfl⟩ := hg
      induction he : ends₁ e using Sym2.ind with
      | _ a₁ b₁ =>
        have hsym : s(φ a₁, φ b₁) = s(a, b) := by
          rw [← Sym2.map_mk (f := φ), ← he, hEnds e]
          simpa using hab
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, hpull, hpull]
          exact Cslib.Multigraph.Joins.of_mem heS he
        · rw [← h2, ← h1, hpull, hpull]
          exact (Cslib.Multigraph.Joins.of_mem heS he).symm
    rwa [hpull u, hpull v] at hmap

/-- Transport `Cslib.Multigraph.msf` along an edge/vertex embedding equivalence preserving order. -/
theorem msf_reindex_perm {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (σ : Fin e₁ ≃ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (σ i))
    (p₁ : Equiv.Perm (Fin e₁)) (p₂ : Equiv.Perm (Fin e₂))
    (hp : ∀ a b : Fin e₁, (p₁ a).val < (p₁ b).val ↔ (p₂ (σ a)).val < (p₂ (σ b)).val) :
    Cslib.Multigraph.msf ends₂ p₂ Finset.univ =
      (Cslib.Multigraph.msf ends₁ p₁ Finset.univ).map σ.toEmbedding := by
  have hj_iff : ∀ (i : Fin e₁) (a₁ b₁ : Fin n₁),
      Cslib.Multigraph.Joins ends₁
          {f | f ∈ (Finset.univ : Finset (Fin e₁)) ∧ p₁ f < p₁ i} a₁ b₁ ↔
        Cslib.Multigraph.Joins ends₂
          {f | f ∈ (Finset.univ : Finset (Fin e₂)) ∧ p₂ f < p₂ (σ i)} (φ a₁) (φ b₁) := by
    intro i a₁ b₁
    have hflt : ((Finset.univ.filter fun e => (p₁ e).val < (p₁ i).val).map
        σ.toEmbedding : Finset (Fin e₂)) =
        Finset.univ.filter fun f => (p₂ f).val < (p₂ (σ i)).val := by
      ext f
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨e, he, hfe⟩ => hfe ▸ (hp e i).mp he,
        fun hf => ⟨σ.symm f, (hp _ _).mpr (by simpa using hf), σ.apply_symm_apply f⟩⟩
    have hs1 : {f | f ∈ (Finset.univ : Finset (Fin e₁)) ∧ p₁ f < p₁ i} =
        ↑(Finset.univ.filter fun e => (p₁ e).val < (p₁ i).val) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hs2 : {f | f ∈ (Finset.univ : Finset (Fin e₂)) ∧ p₂ f < p₂ (σ i)} =
        ↑(Finset.univ.filter fun f => (p₂ f).val < (p₂ (σ i)).val) := by
      ext f
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hs1, hs2, ← hflt]
    exact joins_reindex ends₁ ends₂ σ.toEmbedding φ hEnds _ a₁ b₁
  ext g
  rw [Finset.mem_map]
  constructor
  · intro hg
    let i := σ.symm g
    have hgi : σ i = g := σ.apply_symm_apply g
    refine ⟨i, ?_, hgi⟩
    obtain ⟨a₁, b₁, hab₁⟩ : ∃ a₁ b₁, ends₁ i = s(a₁, b₁) :=
      Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends₁ i)
    have hab₂ : ends₂ g = s(φ a₁, φ b₁) := by rw [← hgi, ← hEnds i, hab₁]; rfl
    rw [Cslib.Multigraph.mem_msf_iff p₂ hab₂] at hg
    rw [Cslib.Multigraph.mem_msf_iff p₁ hab₁]
    exact ⟨Finset.mem_univ _, fun hj => hg.2 (hgi ▸ (hj_iff i a₁ b₁).mp hj)⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨a₁, b₁, hab₁⟩ : ∃ a₁ b₁, ends₁ i = s(a₁, b₁) :=
      Sym2.ind (fun x y => ⟨x, y, rfl⟩) (ends₁ i)
    have hab₂ : ends₂ (σ.toEmbedding i) = s(φ a₁, φ b₁) := by
      change ends₂ (σ i) = s(φ a₁, φ b₁)
      rw [← hEnds i, hab₁]
      rfl
    rw [Cslib.Multigraph.mem_msf_iff p₁ hab₁] at hi
    rw [Cslib.Multigraph.mem_msf_iff p₂ hab₂]
    exact ⟨Finset.mem_univ _, fun hj => hi.2 ((hj_iff i a₁ b₁).mpr hj)⟩

private theorem optDepth_reindex_le {n₁ n₂ e₁ e₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (σ : Fin e₁ ≃ Fin e₂) (heq : e₁ = e₂)
    (hunique : ∀ p : Equiv.Perm (Fin e₂),
      Cslib.Multigraph.msf ends₂ p Finset.univ =
        (Cslib.Multigraph.msf ends₁
          (σ.trans (p.trans (Fin.castOrderIso heq.symm).toEquiv)) Finset.univ).map
          σ.toEmbedding) :
    optDepth ends₂ ≤ optDepth ends₁ := by
  obtain ⟨T₁, hcorr₁, hd₁⟩ := exists_opt_msfDT ends₁
  rw [MSFDT.correct_iff] at hcorr₁
  let T₂ : MSFDT e₂ := (T₁.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ
  refine (optDepth_le_of_correct (T := T₂) ((MSFDT.correct_iff _ _).mpr fun p => ?_)).trans ?_
  · let c : Equiv.Perm (Fin e₁) := σ.trans (p.trans (Fin.castOrderIso heq.symm).toEquiv)
    have heval : T₂.eval p = (T₁.eval c).map σ.toEmbedding := by
      rw [← MSFTree.mapLeaves_eval (Finset.map σ.toEmbedding) T₁ c]
      refine MSFTree.liftEmb_eval σ (T₁.mapLeaves _) c p fun a b => ?_
      dsimp only [c]
      simp [Fin.castOrderIso]
    rw [heval, hcorr₁ c, hunique p]
  · simp [T₂, hd₁]

theorem optDepth_reindex {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (σ : Fin e₁ ≃ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (σ i)) :
    optDepth ends₁ = optDepth ends₂ := by
  have heq : e₁ = e₂ := by simpa using Fintype.card_congr σ
  have hunique : ∀ p : Equiv.Perm (Fin e₂),
      let c : Equiv.Perm (Fin e₁) := σ.trans (p.trans (Fin.castOrderIso heq.symm).toEquiv)
      Cslib.Multigraph.msf ends₂ p Finset.univ =
        (Cslib.Multigraph.msf ends₁ c Finset.univ).map σ.toEmbedding := by
    intro p c
    refine msf_reindex_perm ends₁ ends₂ σ φ hEnds c p fun a b => ?_
    simp [c, Fin.castOrderIso]
  have hle1 : optDepth ends₂ ≤ optDepth ends₁ :=
    optDepth_reindex_le ends₁ ends₂ σ heq hunique
  have hle2 : optDepth ends₁ ≤ optDepth ends₂ :=
    optDepth_reindex_le ends₂ ends₁ σ.symm heq.symm fun q => by
      let p : Equiv.Perm (Fin e₂) := σ.symm.trans (q.trans (Fin.castOrderIso heq).toEquiv)
      have hqp : σ.trans (p.trans (Fin.castOrderIso heq.symm).toEquiv) = q := by
        ext x; simp [p, Fin.castOrderIso]
      have hu := hunique p
      dsimp only at hu
      rw [hqp] at hu
      rw [hu, Finset.map_map]
      ext x
      simp
  exact le_antisymm hle2 hle1

theorem optDepth_endsOfMask_le {r₁ r₂ mask : ℕ} (hrr : r₁ ≤ r₂)
    (hmask : mask < 2 ^ r₁.choose 2) :
    optDepth (endsOfMask r₁ mask) = optDepth (endsOfMask r₂ mask) := by
  have hmap := maskEdgePairs_cast hrr hmask
  have hlen : (maskEdgePairs r₂ mask).length = (maskEdgePairs r₁ mask).length := by
    rw [hmap, List.length_map]
  let σ : Fin (maskEdgePairs r₁ mask).length ≃ Fin (maskEdgePairs r₂ mask).length :=
    (Fin.castOrderIso hlen.symm).toEquiv
  let φ : Fin r₁ ↪ Fin r₂ := Fin.castLEEmb hrr
  refine optDepth_reindex (endsOfMask r₁ mask) (endsOfMask r₂ mask) σ φ fun i => ?_
  have hget : (maskEdgePairs r₂ mask)[(σ i).val] =
      Prod.map (Fin.castLE hrr) (Fin.castLE hrr) (maskEdgePairs r₁ mask)[i.val] := by
    rw [List.getElem_of_eq hmap, List.getElem_map]
    rfl
  dsimp only [endsOfMask, φ]
  simp only [Fin.getElem_fin] at *
  rw [hget]
  rfl

private theorem length_maskEdgePairs_maskOfFinset {n : ℕ} (S : Finset (Fin (n.choose 2))) :
    (maskEdgePairs n (maskOfFinset S)).length = S.card := by
  rw [length_maskEdgePairs]
  have hfilt : ((Finset.range (n.choose 2)).filter fun j => (maskOfFinset S).testBit j) =
      S.map ⟨Fin.val, Fin.val_injective⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk, testBit_maskOfFinset, decide_eq_true_eq]
    exact ⟨fun ⟨_, hj, hmem⟩ => ⟨⟨j, hj⟩, hmem, rfl⟩,
      fun ⟨x, hx, hxj⟩ => hxj ▸ ⟨x.isLt, x.isLt, hx⟩⟩
  rw [hfilt, Finset.card_map]

private theorem exists_ordered_pair_of_not_isDiag {n : ℕ} {s : Sym2 (Fin n)} (hnd : ¬ s.IsDiag) :
    ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧ s = s(p.1, p.2) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hnd
    have hne : a.val ≠ b.val := fun h => hnd (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), hlt, rfl⟩
    · exact ⟨(b, a), hgt, Sym2.eq_swap⟩

theorem optDepth_eq_endsOfMask_of_isSimple {e n : ℕ} (ends : Fin e → Sym2 (Fin n))
    (hG : IsSimple ends) :
    ∃ mask < 2 ^ n.choose 2, (maskEdgePairs n mask).length = e ∧
      optDepth ends = optDepth (endsOfMask n mask) := by
  classical
  have hG' := (isSimple_iff ends).mp hG
  let pairOf : Fin e → Fin n × Fin n := fun i =>
    Classical.choose (exists_ordered_pair_of_not_isDiag (hG'.1 i))
  have hpair_lt : ∀ i : Fin e, (pairOf i).1.val < (pairOf i).2.val := fun i =>
    (Classical.choose_spec (exists_ordered_pair_of_not_isDiag (hG'.1 i))).1
  have hpair_sym2 : ∀ i : Fin e, ends i = s((pairOf i).1, (pairOf i).2) := fun i =>
    (Classical.choose_spec (exists_ordered_pair_of_not_isDiag (hG'.1 i))).2
  let idxFun : Fin e ↪ Fin (n.choose 2) :=
    ⟨fun i => ⟨Nat.pairIdx (pairOf i).1.val (pairOf i).2.val,
        Nat.pairIdx_lt_choose_two (hpair_lt i) (pairOf i).2.isLt⟩,
     fun i₁ i₂ heq => by
       have ⟨h1, h2⟩ := Nat.pairIdx_inj (hpair_lt i₁) (hpair_lt i₂) (congrArg Fin.val heq)
       refine hG'.2 ?_
       rw [hpair_sym2 i₁, hpair_sym2 i₂, Prod.ext (Fin.ext h1) (Fin.ext h2)]⟩
  let mask := maskOfFinset (Finset.univ.map idxFun)
  have hmem_iff : ∀ k : ℕ, (mask.testBit k = true) ↔ ∃ i : Fin e, (idxFun i).val = k := fun k => by
    simp only [mask, testBit_maskOfFinset, decide_eq_true_eq, Finset.mem_map, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨_, i, hi⟩ => ⟨i, congrArg Fin.val hi⟩,
      fun ⟨i, hi⟩ => ⟨hi ▸ (idxFun i).isLt, i, Fin.ext hi⟩⟩
  have hmem_pairs : ∀ i : Fin e, pairOf i ∈ maskEdgePairs n mask := fun i =>
    mem_maskEdgePairs_iff.mpr ⟨hpair_lt i, (hmem_iff _).mpr ⟨i, rfl⟩⟩
  have hpairs_mem : ∀ p ∈ maskEdgePairs n mask, ∃ i : Fin e, pairOf i = p := by
    intro p hp
    obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp hp
    obtain ⟨i, hi⟩ := (hmem_iff _).mp htb
    have ⟨h1, h2⟩ := Nat.pairIdx_inj (hpair_lt i) hlt hi
    exact ⟨i, Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  let f : Fin e → Fin (maskEdgePairs n mask).length := fun i =>
    ⟨(maskEdgePairs n mask).idxOf (pairOf i), List.idxOf_lt_length_of_mem (hmem_pairs i)⟩
  have hf_get : ∀ i : Fin e, (maskEdgePairs n mask)[(f i).val] = pairOf i := fun i =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem_pairs i))
  have hf_inj : Function.Injective f := fun i₁ i₂ he => by
    have hpeq : pairOf i₁ = pairOf i₂ := by
      rw [← hf_get i₁, ← hf_get i₂]
      exact congrArg
        (fun k : Fin (maskEdgePairs n mask).length => (maskEdgePairs n mask)[k.val]) he
    refine hG'.2 ?_
    rw [hpair_sym2 i₁, hpair_sym2 i₂, hpeq]
  have hf_surj : Function.Surjective f := fun k => by
    obtain ⟨i, hi⟩ := hpairs_mem _ (List.getElem_mem k.isLt)
    exact ⟨i, Fin.ext ((maskEdgePairs_nodup n mask).getElem_inj_iff.mp ((hf_get i).trans hi))⟩
  let σ : Fin e ≃ Fin (maskEdgePairs n mask).length := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨mask, maskOfFinset_lt _, by simpa using Fintype.card_congr σ.symm, ?_⟩
  refine optDepth_reindex ends (endsOfMask n mask) σ (Equiv.refl (Fin n)).toEmbedding fun i => ?_
  have hget : (maskEdgePairs n mask)[(σ i).val] = pairOf i := hf_get i
  change Sym2.map id (ends i) = endsOfMask n mask (σ i)
  rw [Sym2.map_id, hpair_sym2 i]
  dsimp only [endsOfMask]
  simp only [Fin.getElem_fin, hget]
  rfl

private def findPre {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (x : Fin e₂) : Option (Fin e₁) :=
  (List.finRange e₁).find? fun a => decide (ι a = x)

private theorem findPre_some {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) {x : Fin e₂} {a : Fin e₁}
    (h : findPre ι x = some a) : ι a = x :=
  of_decide_eq_true (List.find?_some (p := fun b => decide (ι b = x)) h)

private theorem findPre_eq_some {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (a : Fin e₁) :
    findPre ι (ι a) = some a := by
  cases h : findPre ι (ι a) with
  | none =>
    have hnone := List.find?_eq_none.mp h a (List.mem_finRange a)
    simp at hnone
  | some b => exact congrArg some (ι.injective (findPre_some ι h))

private noncomputable def MSFTree.restrictEmb {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) :
    MSFDT e₂ → MSFDT e₁
  | .leaf ans => .leaf (ans.preimage ι ι.injective.injOn)
  | .node x y l r =>
    match findPre ι x, findPre ι y with
    | some a, some b => .node a b (l.restrictEmb ι) (r.restrictEmb ι)
    | some _, none => l.restrictEmb ι
    | none, some _ => r.restrictEmb ι
    | none, none => if x.val < y.val then l.restrictEmb ι else r.restrictEmb ι

private theorem MSFTree.restrictEmb_depth_le {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂) (T : MSFDT e₂) :
    (T.restrictEmb ι).depth ≤ T.depth := by
  induction T with
  | leaf _ => simp [restrictEmb, depth]
  | node x y l r ihl ihr =>
    dsimp only [restrictEmb]
    cases findPre ι x <;> cases findPre ι y <;> dsimp only
    · split_ifs <;> simp only [depth] <;> omega
    · simp only [depth]; omega
    · simp only [depth]; omega
    · simp only [depth]; omega

private theorem MSFTree.restrictEmb_eval {e₁ e₂ : ℕ} (ι : Fin e₁ ↪ Fin e₂)
    (p₁ : Equiv.Perm (Fin e₁)) (w₂ : Fin e₂ → ℕ) (p₂ : Equiv.Perm (Fin e₂))
    (hw₂ : ∀ x y, (p₂ x).val < (p₂ y).val ↔ w₂ x < w₂ y)
    (hmatch : ∀ x, match findPre ι x with | some a => w₂ x = (p₁ a).val | none => w₂ x = e₁ + x.val)
    (T : MSFDT e₂) :
    (T.restrictEmb ι).eval p₁ = (T.eval p₂).preimage ι ι.injective.injOn := by
  induction T with
  | leaf ans => rfl
  | node x y l r ihl ihr =>
    dsimp only [restrictEmb, eval]
    have hxy := hw₂ x y
    have hx_spec := hmatch x
    have hy_spec := hmatch y
    cases hx : findPre ι x with
    | none =>
      rw [hx] at hx_spec
      cases hy : findPre ι y with
      | none =>
        rw [hy] at hy_spec
        dsimp only
        have hiff : (p₂ x).val < (p₂ y).val ↔ x.val < y.val := by
          rw [hxy, hx_spec, hy_spec]
          omega
        simp only [hiff]
        split_ifs <;> assumption
      | some b =>
        rw [hy] at hy_spec
        dsimp only
        have hp2 : ¬ (p₂ x).val < (p₂ y).val := by
          rw [hxy, hx_spec, hy_spec]
          have := (p₁ b).isLt
          omega
        simp only [hp2, ↓reduceIte, ihr]
    | some a =>
      rw [hx] at hx_spec
      cases hy : findPre ι y with
      | none =>
        rw [hy] at hy_spec
        dsimp only
        have hp2 : (p₂ x).val < (p₂ y).val := by
          rw [hxy, hx_spec, hy_spec]
          have := (p₁ a).isLt
          omega
        simp only [hp2, ↓reduceIte, ihl]
      | some b =>
        rw [hy] at hy_spec
        dsimp only [eval]
        have hiff : (p₂ x).val < (p₂ y).val ↔ (p₁ a).val < (p₁ b).val := by
          rw [hxy, hx_spec, hy_spec]
        simp only [hiff]
        split_ifs <;> assumption

/-- Embedding monotonicity of optimal decision-tree depth: adding edges and embedding vertices
cannot decrease `optDepth`. -/
theorem optDepth_le_of_inj {e₁ e₂ n₁ n₂ : ℕ}
    (ends₁ : Fin e₁ → Sym2 (Fin n₁)) (ends₂ : Fin e₂ → Sym2 (Fin n₂))
    (ι : Fin e₁ ↪ Fin e₂) (φ : Fin n₁ ↪ Fin n₂)
    (hEnds : ∀ i : Fin e₁, Sym2.map φ (ends₁ i) = ends₂ (ι i)) :
    optDepth ends₁ ≤ optDepth ends₂ := by
  obtain ⟨T₂, hcorr₂, hd₂⟩ := exists_opt_msfDT ends₂
  rw [MSFDT.correct_iff] at hcorr₂
  have hcorr₁ : (T₂.restrictEmb ι).Correct ends₁ := (MSFDT.correct_iff _ _).mpr fun p₁ => by
    let w₂ : Fin e₂ → ℕ := fun x =>
      match findPre ι x with
      | some a => (p₁ a).val
      | none => e₁ + x.val
    have hw₂ : Function.Injective w₂ := fun x y h => by
      dsimp only [w₂] at h
      cases hx : findPre ι x with
      | none =>
        cases hy : findPre ι y with
        | none =>
          simp only [hx, hy] at h
          exact Fin.ext (by omega)
        | some b =>
          simp only [hx, hy] at h
          have hb := (p₁ b).isLt
          omega
      | some a =>
        cases hy : findPre ι y with
        | none =>
          simp only [hx, hy] at h
          have ha := (p₁ a).isLt
          omega
        | some b =>
          simp only [hx, hy] at h
          have hab : a = b := p₁.injective (Fin.ext h)
          subst hab
          exact (findPre_some ι hx).symm.trans (findPre_some ι hy)
    let p₂ : Equiv.Perm (Fin e₂) := orderPerm w₂ hw₂
    have heval : (T₂.restrictEmb ι).eval p₁ =
        (T₂.eval p₂).preimage ι ι.injective.injOn :=
      T₂.restrictEmb_eval ι p₁ w₂ p₂ (orderPerm_lt_iff w₂ hw₂)
        (fun x => by cases hx : findPre ι x <;> simp [w₂, hx])
    have hmsf : (Cslib.Multigraph.msf ends₂ p₂ Finset.univ).preimage ι ι.injective.injOn =
        Cslib.Multigraph.msf ends₁ p₁ Finset.univ := by
      ext i
      rw [Finset.mem_preimage]
      rw [msf_congr_lt ends₂ p₂ w₂ Finset.univ (orderPerm_lt_iff w₂ hw₂)]
      induction hi : ends₁ i using Sym2.ind with
      | _ u v =>
        have hi₂ : ends₂ (ι i) = s(φ u, φ v) := by
          rw [← hEnds i, hi, Sym2.map_mk]
        rw [Cslib.Multigraph.mem_msf_iff w₂ hi₂, Cslib.Multigraph.mem_msf_iff p₁ hi]
        simp only [Finset.mem_univ, true_and]
        have hset : {f : Fin e₂ | w₂ f < w₂ (ι i)} =
            (((Finset.univ.filter fun j : Fin e₁ => p₁ j < p₁ i).map ι :
              Finset (Fin e₂)) : Set (Fin e₂)) := by
          ext f
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · intro hlt
            cases hf : findPre ι f with
            | none =>
              exfalso
              dsimp only [w₂] at hlt
              rw [hf, findPre_eq_some] at hlt
              dsimp only at hlt
              have hi_lt := (p₁ i).isLt
              omega
            | some j =>
              dsimp only [w₂] at hlt
              rw [hf, findPre_eq_some] at hlt
              dsimp only at hlt
              exact ⟨j, Fin.lt_def.mpr hlt, findPre_some ι hf⟩
          · rintro ⟨j, hj, rfl⟩
            dsimp only [w₂]
            rw [findPre_eq_some, findPre_eq_some]
            exact Fin.lt_def.mp hj
        have hset₁ : {f : Fin e₁ | p₁ f < p₁ i} =
            ((Finset.univ.filter fun j : Fin e₁ => p₁ j < p₁ i : Finset (Fin e₁)) :
              Set (Fin e₁)) := by
          ext f; simp
        rw [hset, hset₁]
        exact not_congr (joins_reindex ends₁ ends₂ ι φ hEnds _ u v).symm
    rw [heval, hcorr₂ p₂, hmsf]
  exact (optDepth_le_of_correct hcorr₁).trans ((T₂.restrictEmb_depth_le ι).trans hd₂.le)

/-- Bitmask supergraph monotonicity: turning on additional edge bits in `mask` cannot decrease
`optDepth (endsOfMask r mask)`. -/
theorem optDepth_le_of_submask {r mask₁ mask₂ : ℕ}
    (hsub : ∀ k : ℕ, mask₁.testBit k = true → mask₂.testBit k = true) :
    optDepth (endsOfMask r mask₁) ≤ optDepth (endsOfMask r mask₂) := by
  have hmem : ∀ p ∈ maskEdgePairs r mask₁, p ∈ maskEdgePairs r mask₂ := fun p hp => by
    obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp hp
    exact mem_maskEdgePairs_iff.mpr ⟨hlt, hsub _ htb⟩
  let ι : Fin (maskEdgePairs r mask₁).length ↪ Fin (maskEdgePairs r mask₂).length :=
    ⟨fun i => ⟨(maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i.val],
        List.idxOf_lt_length_of_mem (hmem _ (List.getElem_mem i.isLt))⟩,
     fun i₁ i₂ he => by
       have hget₁ : (maskEdgePairs r mask₂)[(maskEdgePairs r mask₂).idxOf
           (maskEdgePairs r mask₁)[i₁.val]]'(List.idxOf_lt_length_of_mem
             (hmem _ (List.getElem_mem i₁.isLt))) = (maskEdgePairs r mask₁)[i₁.val] :=
         List.getElem_idxOf _
       have hget₂ : (maskEdgePairs r mask₂)[(maskEdgePairs r mask₂).idxOf
           (maskEdgePairs r mask₁)[i₂.val]]'(List.idxOf_lt_length_of_mem
             (hmem _ (List.getElem_mem i₂.isLt))) = (maskEdgePairs r mask₁)[i₂.val] :=
         List.getElem_idxOf _
       have hidx : (maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i₁.val] =
           (maskEdgePairs r mask₂).idxOf (maskEdgePairs r mask₁)[i₂.val] := congrArg Fin.val he
       have hpeq : (maskEdgePairs r mask₁)[i₁.val] = (maskEdgePairs r mask₁)[i₂.val] := by
         rw [← hget₁, ← hget₂]
         simp only [hidx]
       exact Fin.ext ((maskEdgePairs_nodup r mask₁).getElem_inj_iff.mp hpeq)⟩
  refine optDepth_le_of_inj (endsOfMask r mask₁) (endsOfMask r mask₂)
    ι (Equiv.refl (Fin r)).toEmbedding fun i => ?_
  have hget : (maskEdgePairs r mask₂)[(ι i).val] = (maskEdgePairs r mask₁)[i.val] :=
    List.getElem_idxOf _
  change Sym2.map id (endsOfMask r mask₁ i) = endsOfMask r mask₂ (ι i)
  rw [Sym2.map_id]
  dsimp only [endsOfMask]
  simp only [Fin.getElem_fin, hget]
  rfl

/-! ## Worst-Case Optimal Depth `T*(m, n)` -/

/-- Worst-case optimal decision-tree depth `T*(m, n)` over all simple graphs on `n` vertices with
at most `m` edges (equal to the exact-`m` maximum for `m ≤ n.choose 2` by `optDepthMN_eq_exact`). -/
noncomputable def optDepthMN (m n : ℕ) : ℕ :=
  ((Finset.range (2 ^ n.choose 2)).filter fun mask =>
    (maskEdgePairs n mask).length ≤ m).sup fun mask => optDepth (endsOfMask n mask)

theorem optDepth_endsOfMask_le_optDepthMN {m n mask : ℕ}
    (hmask : mask < 2 ^ n.choose 2) (hlen : (maskEdgePairs n mask).length ≤ m) :
    optDepth (endsOfMask n mask) ≤ optDepthMN m n := by
  refine Finset.le_sup (f := fun k => optDepth (endsOfMask n k)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmask, hlen⟩

theorem exists_endsOfMask_eq_optDepthMN (m n : ℕ) :
    ∃ mask < 2 ^ n.choose 2, (maskEdgePairs n mask).length ≤ m ∧
      optDepth (endsOfMask n mask) = optDepthMN m n := by
  let S := (Finset.range (2 ^ n.choose 2)).filter fun mask =>
    (maskEdgePairs n mask).length ≤ m
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.two_pow_pos _), by simp [maskEdgePairs_zero]⟩⟩
  obtain ⟨mask, hmem, hsup⟩ := Finset.exists_mem_eq_sup S hne (fun k => optDepth (endsOfMask n k))
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  exact ⟨mask, hmem.1, hmem.2, hsup.symm⟩

/-- For `m ≤ n.choose 2`, `optDepthMN m n` agrees with the exact-`m`-edge maximum `T*(m, n)` of
[PettieRamachandran2002], Section 5.1. -/
theorem optDepthMN_eq_exact {m n : ℕ} (hm : m ≤ n.choose 2) :
    optDepthMN m n = ((Finset.range (2 ^ n.choose 2)).filter fun mask =>
      (maskEdgePairs n mask).length = m).sup fun mask => optDepth (endsOfMask n mask) := by
  apply le_antisymm
  · obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n
    rw [← heq]
    let S₁ : Finset (Fin (n.choose 2)) :=
      Finset.univ.filter fun j => mask.testBit j.val = true
    have hmask_eq : maskOfFinset S₁ = mask := Nat.eq_of_testBit_eq fun k => by
      rw [testBit_maskOfFinset]
      by_cases hk : k < n.choose 2
      · simp [S₁, hk]
      · have hpow : mask < 2 ^ k :=
          hmask.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk))
        simp [hk, Nat.testBit_eq_false_of_lt hpow]
    have hS₁_le : S₁.card ≤ m := by
      rwa [← length_maskEdgePairs_maskOfFinset, hmask_eq]
    obtain ⟨S₂, hsubS, _, hS₂_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S₁)
      hS₁_le (by simpa using hm)
    have hsub : ∀ k : ℕ, mask.testBit k = true → (maskOfFinset S₂).testBit k = true := by
      intro k hk
      rw [← hmask_eq, testBit_maskOfFinset, decide_eq_true_eq] at hk
      rw [testBit_maskOfFinset, decide_eq_true_eq]
      exact ⟨hk.1, hsubS hk.2⟩
    exact (optDepth_le_of_submask hsub).trans (Finset.le_sup
      (f := fun k => optDepth (endsOfMask n k))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maskOfFinset_lt S₂),
        (length_maskEdgePairs_maskOfFinset S₂).trans hS₂_card⟩))
  · refine Finset.sup_mono fun mask hmask => ?_
    rw [Finset.mem_filter] at hmask ⊢
    exact ⟨hmask.1, hmask.2.le⟩

theorem optDepth_le_optDepthMN_of_isSimple {e n m : ℕ} (ends : Fin e → Sym2 (Fin n))
    (hG : IsSimple ends) (hle : e ≤ m) :
    optDepth ends ≤ optDepthMN m n := by
  obtain ⟨mask, hmask, hlen, heq⟩ := optDepth_eq_endsOfMask_of_isSimple ends hG
  rw [heq]
  exact optDepth_endsOfMask_le_optDepthMN hmask (hlen ▸ hle)

/-- Uniform decision-tree upper bound `T*(m, n) ≤ f m` from any monotone comparison-query MSF
algorithm family solving simple graphs on `r` vertices with `e` edges in at most `f e` queries. -/
theorem optDepthMN_le_of_freeM (m n : ℕ) (f : ℕ → ℕ) (hf_mono : Monotone f)
    (alg : ∀ {e r : ℕ}, (Fin e → Sym2 (Fin r)) → FreeM (LEQuery (Fin e)) (Finset (Fin e)))
    (hcorr : ∀ {e r : ℕ} (ends : Fin e → Sym2 (Fin r)), IsSimple ends →
      ∀ p : Equiv.Perm (Fin e),
        (alg ends).eval (LEQuery.keyOracle p) = Cslib.Multigraph.msf ends p Finset.univ)
    (hdepth : ∀ {e r : ℕ} (ends : Fin e → Sym2 (Fin r)), IsSimple ends →
      ∀ p : Equiv.Perm (Fin e),
        (alg ends).countQueries (LEQuery.keyOracle p) ≤ f e) :
    optDepthMN m n ≤ f m := by
  obtain ⟨mask, _, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n
  rw [← heq]
  have hs := endsOfMask_isSimple n mask
  exact (optDepth_le_of_freeM (endsOfMask n mask) (alg (endsOfMask n mask))
    (f (maskEdgePairs n mask).length) (hcorr _ hs) (hdepth _ hs)).trans (hf_mono hlen)

/-! ## Propositions 5.1 and 5.2 ([PettieRamachandran2002]) -/

/-- Path variables inspected along decision tree `T` when following permutation `p`. -/
def MSFTree.traceVars {e : ℕ} {α : Type} :
    MSFTree e α → Equiv.Perm (Fin e) → Finset (Fin e)
  | .leaf _, _ => ∅
  | .node i j l r, p => {i, j} ∪ if (p i).val < (p j).val then l.traceVars p else r.traceVars p

theorem MSFTree.card_traceVars_le {e : ℕ} {α : Type} (T : MSFTree e α)
    (p : Equiv.Perm (Fin e)) : (T.traceVars p).card ≤ 2 * T.depth := by
  induction T with
  | leaf _ => simp [MSFTree.traceVars, MSFTree.depth]
  | node i j l r ihl ihr =>
    dsimp only [MSFTree.traceVars, MSFTree.depth]
    have hpair : ({i, j} : Finset (Fin e)).card ≤ 2 := Finset.card_insert_le _ _
    have hu := Finset.card_union_le ({i, j} : Finset (Fin e))
      (if (p i).val < (p j).val then l.traceVars p else r.traceVars p)
    split_ifs at hu ⊢
    · omega
    · omega

theorem MSFTree.eval_eq_of_not_mem_traceVars {e : ℕ} {α : Type} (T : MSFTree e α)
    (p q : Equiv.Perm (Fin e)) (iStar : Fin e) (hnot : iStar ∉ T.traceVars p)
    (hagree : ∀ a b : Fin e, a ≠ iStar → b ≠ iStar →
      ((q a).val < (q b).val ↔ (p a).val < (p b).val)) :
    T.eval q = T.eval p := by
  induction T with
  | leaf _ => rfl
  | node a b l r ihl ihr =>
    dsimp only [MSFTree.traceVars] at hnot
    have han : a ≠ iStar := fun h => hnot (Finset.mem_union_left _ (by simp [h]))
    have hbn : b ≠ iStar := fun h => hnot (Finset.mem_union_left _ (by simp [h]))
    have hsub : iStar ∉ if (p a).val < (p b).val then l.traceVars p else r.traceVars p :=
      fun h => hnot (Finset.mem_union_right _ h)
    dsimp only [MSFTree.eval]
    by_cases hlt : (p a).val < (p b).val
    · have hltq : (q a).val < (q b).val := (hagree a b han hbn).mpr hlt
      simp only [hlt, ↓reduceIte] at hsub ⊢
      simp only [hltq, ↓reduceIte]
      exact ihl hsub
    · have hltq : ¬ ((q a).val < (q b).val) := fun h => hlt ((hagree a b han hbn).mp h)
      simp only [hlt, ↓reduceIte] at hsub ⊢
      simp only [hltq, ↓reduceIte]
      exact ihr hsub

private theorem exists_perm_min_and_max {e : ℕ} (iStar : Fin e) :
    (∃ pMin : Equiv.Perm (Fin e), (∀ f, ¬ pMin f < pMin iStar) ∧
      ∀ a b : Fin e, a ≠ iStar → b ≠ iStar → ((pMin a).val < (pMin b).val ↔ a.val < b.val)) ∧
    (∃ pMax : Equiv.Perm (Fin e), (∀ f, f ≠ iStar → pMax f < pMax iStar) ∧
      ∀ a b : Fin e, a ≠ iStar → b ≠ iStar → ((pMax a).val < (pMax b).val ↔ a.val < b.val)) := by
  let w : ℕ → Fin e → ℕ := fun v j => if j = iStar then v else j.val + 1
  have hw : ∀ v, v = 0 ∨ e < v → Function.Injective (w v) := fun v hv a b h => by
    dsimp only [w] at h
    have := a.isLt
    have := b.isLt
    by_cases ha : a = iStar <;> by_cases hb : b = iStar <;> simp only [ha, hb, ↓reduceIte] at h
    · exact ha.trans hb.symm
    · omega
    · omega
    · exact Fin.ext (by omega)
  have hord : ∀ v hv a b, a ≠ iStar → b ≠ iStar →
      ((orderPerm (w v) (hw v hv) a).val < (orderPerm (w v) (hw v hv) b).val ↔ a.val < b.val) :=
    fun v hv a b ha hb => by
      rw [← Fin.lt_def, orderPerm_lt_iff]
      simp only [w, ha, hb, ↓reduceIte]
      omega
  refine ⟨⟨orderPerm (w 0) (hw 0 (.inl rfl)), fun f => ?_, hord 0 (.inl rfl)⟩,
    ⟨orderPerm (w (e + 1)) (hw (e + 1) (.inr (Nat.lt_succ_self e))), fun f hf => ?_,
      hord (e + 1) (.inr (Nat.lt_succ_self e))⟩⟩
  · rw [orderPerm_lt_iff]
    dsimp only [w]
    split_ifs <;> omega
  · rw [orderPerm_lt_iff]
    simp only [w, hf, ↓reduceIte]
    exact Nat.succ_lt_succ f.isLt

/-- General cycle-cover lower bound: if every edge of `ends : Fin e → Sym2 (Fin n)` has
distinct endpoints and lies on a simple cycle, then `e ≤ 2 * optDepth ends`. -/
theorem edges_le_two_mul_optDepth_of_all_on_cycle {e n : ℕ}
    (ends : Fin e → Sym2 (Fin n)) (hnoloop : ∀ i : Fin e, ¬ (ends i).IsDiag)
    (hcyc : ∀ i : Fin e, ∀ a b : Fin n, ends i = s(a, b) →
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e)) a b) :
    e ≤ 2 * optDepth ends := by
  by_contra hlt
  have hcard : 2 * optDepth ends < e := by omega
  obtain ⟨T, hcorr, hd⟩ := exists_opt_msfDT ends
  rw [MSFDT.correct_iff] at hcorr
  let p0 : Equiv.Perm (Fin e) := Equiv.refl _
  have htv_lt : (T.traceVars p0).card < Finset.univ.card (α := Fin e) := by
    have := T.card_traceVars_le p0
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_notMem_of_card_lt_card htv_lt
  obtain ⟨⟨pMin, hpMin0, hpMin_ord⟩, ⟨pMax, hpMaxE, hpMax_ord⟩⟩ :=
    exists_perm_min_and_max iStar
  have hevMin : T.eval pMin = T.eval p0 :=
    T.eval_eq_of_not_mem_traceVars p0 pMin iStar hiStar fun a b ha hb => by
      simpa [p0] using hpMin_ord a b ha hb
  have hevMax : T.eval pMax = T.eval p0 :=
    T.eval_eq_of_not_mem_traceVars p0 pMax iStar hiStar fun a b ha hb => by
      simpa [p0] using hpMax_ord a b ha hb
  have huEq : Cslib.Multigraph.msf ends pMin Finset.univ =
      Cslib.Multigraph.msf ends pMax Finset.univ := by
    rw [← hcorr pMin, ← hcorr pMax, hevMin, hevMax]
  induction hi : ends iStar using Sym2.ind with
  | _ a b =>
    have hin : iStar ∈ Cslib.Multigraph.msf ends pMin Finset.univ := by
      rw [Cslib.Multigraph.mem_msf_iff pMin hi]
      refine ⟨Finset.mem_univ _, fun hc => ?_⟩
      have hemp : {f | f ∈ (Finset.univ : Finset (Fin e)) ∧ pMin f < pMin iStar} = ∅ := by
        ext x
        simp [hpMin0 x]
      rw [hemp, Cslib.Multigraph.joins_empty_iff] at hc
      subst hc
      exact hnoloop iStar (by simp [hi])
    have hout : iStar ∉ Cslib.Multigraph.msf ends pMax Finset.univ := by
      refine Cslib.Multigraph.notMem_msf_of_joins (w := pMax)
        (X := (Finset.univ.erase iStar : Finset (Fin e))) (by simp) (fun f hf => ?_) hi
        (hcyc iStar a b hi)
      rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hf
      exact hpMaxE f hf.2
    exact hout (huEq ▸ hin)

private theorem nat_cycle_edge_on_cycle {e n : ℕ} (ends : Fin e → Sym2 (Fin n))
    (k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hcyc : ∀ t : Fin k, ∃ i : Fin e,
      ends i = s(⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩,
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩))
    (hother : ∀ i : Fin e, ∀ v ∈ ends i, v.val < k) :
    ∀ i : Fin e, ∀ a b : Fin n, ends i = s(a, b) →
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e)) a b := by
  classical
  let cEdge : Fin k → Fin e := fun t => (hcyc t).choose
  have hcEdge_sym : ∀ t : Fin k,
      ends (cEdge t) = s(⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩,
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩) :=
    fun t => (hcyc t).choose_spec
  have hmod : ∀ u < 2 * k, u % k = if u < k then u else u - k := fun u hu => by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcEdge_inj : Function.Injective cEdge := fun s t h => by
    have hseq : s((⟨s.val, Nat.lt_of_lt_of_le s.isLt hkn⟩ : Fin n),
          ⟨(s.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩) =
        s((⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩ : Fin n),
          ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩) :=
      (hcEdge_sym s).symm.trans (h ▸ hcEdge_sym t)
    rcases Sym2.eq_iff.mp hseq with ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact Fin.ext (Fin.mk.inj e1)
    · have v1 : s.val = (t.val + 1) % k := congrArg Fin.val e1
      have v2 : (s.val + 1) % k = t.val := congrArg Fin.val e2
      rw [hmod (t.val + 1) (by omega)] at v1
      rw [hmod (s.val + 1) (by omega)] at v2
      split_ifs at v1 v2 <;> omega
  have conn_steps : ∀ (i : Fin e) (start len : ℕ),
      (∀ r < len, cEdge ⟨(start + r) % k, Nat.mod_lt _ (by omega)⟩ ≠ i) →
      Cslib.Multigraph.Joins ends (Finset.univ.erase i : Finset (Fin e))
        ⟨start % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩
        ⟨(start + len) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩ := by
    intro i start len havoid
    induction len with
    | zero => simpa using Cslib.Multigraph.Joins.refl _
    | succ len ih =>
      have he_mem : cEdge ⟨(start + len) % k, Nat.mod_lt _ (by omega)⟩ ∈
          ((Finset.univ.erase i : Finset (Fin e)) : Set (Fin e)) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨havoid len (Nat.lt_succ_self len), Finset.mem_univ _⟩)
      have hstep := Cslib.Multigraph.Joins.of_mem he_mem
        (hcEdge_sym ⟨(start + len) % k, Nat.mod_lt _ (by omega)⟩)
      have hmod_step : ((start + len) % k + 1) % k = (start + (len + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact (ih fun r hr => havoid r (Nat.lt_succ_of_lt hr)).trans
        (by simpa [hmod_step] using hstep)
  intro i a b hab
  by_cases hcy : ∃ t : Fin k, cEdge t = i
  · obtain ⟨t, rfl⟩ := hcy
    have hp := conn_steps (cEdge t) (t.val + 1) (k - 1) fun r hr heq => by
      have hv : (t.val + 1 + r) % k = t.val := congrArg Fin.val (hcEdge_inj heq)
      rw [hmod (t.val + 1 + r) (by omega)] at hv
      split_ifs at hv <;> omega
    have hend : (t.val + 1 + (k - 1)) % k = t.val := by
      rw [show t.val + 1 + (k - 1) = t.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt t.isLt]
    have hconn : Cslib.Multigraph.Joins ends (Finset.univ.erase (cEdge t) : Finset (Fin e))
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩ := by
      simpa [hend] using hp.symm
    rcases Sym2.eq_iff.mp ((hcEdge_sym t).symm.trans hab) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]
      exact hconn
    · rw [← e1, ← e2]
      exact hconn.symm
  · have h1 : a.val < k := hother i a (hab ▸ Sym2.mem_mk_left a b)
    have h2 : b.val < k := hother i b (hab ▸ Sym2.mem_mk_right a b)
    have p1 := conn_steps i 0 a.val fun r _ h => hcy ⟨_, h⟩
    have p2 := conn_steps i 0 b.val fun r _ h => hcy ⟨_, h⟩
    simp only [Nat.zero_add, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Fin.eta] at p1 p2
    exact p1.symm.trans p2

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.1 (§5.1, p. 25):
for `3 ≤ m`, `3 ≤ n`, and `m ≤ n.choose 2`, `m ≤ 2 * optDepthMN m n`. -/
theorem le_two_mul_optDepthMN {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hle : m ≤ n.choose 2) :
    m ≤ 2 * optDepthMN m n := by
  classical
  let k := min m n
  have hk3 : 3 ≤ k := le_min hm hn
  have hkm : k ≤ m := min_le_left m n
  have hkn : k ≤ n := min_le_right m n
  let cycIdx : Fin k → Fin (n.choose 2) := fun t =>
    if ht : t.val + 1 < k then
      ⟨Nat.pairIdx t.val (t.val + 1),
        Nat.pairIdx_lt_choose_two (Nat.lt_succ_self _) (by omega)⟩
    else
      ⟨Nat.pairIdx 0 (k - 1), Nat.pairIdx_lt_choose_two (by omega) (by omega)⟩
  have hcycIdx_inj : Function.Injective cycIdx := fun t₁ t₂ h => by
    dsimp only [cycIdx] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext
        (Nat.pairIdx_inj (Nat.lt_succ_self _) (Nat.lt_succ_self _) (congrArg Fin.val h)).1
    · have := Nat.pairIdx_inj (Nat.lt_succ_self _) (by omega) (congrArg Fin.val h)
      omega
    · have := Nat.pairIdx_inj (by omega) (Nat.lt_succ_self _) (congrArg Fin.val h)
      omega
    · exact Fin.ext (by omega)
  let cycSet : Finset (Fin (n.choose 2)) := Finset.univ.image cycIdx
  have hcyc_card : cycSet.card = k := by
    rw [Finset.card_image_of_injective _ hcycIdx_inj, Finset.card_fin]
  obtain ⟨S, hcyc_sub, _, hS_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ cycSet)
    (hcyc_card ▸ hkm) (by simpa using hle)
  let mask := maskOfFinset S
  have hlen_mask : (maskEdgePairs n mask).length = m :=
    (length_maskEdgePairs_maskOfFinset S).trans hS_card
  let ends := endsOfMask n mask
  have hmem_ends : ∀ {a b : Fin n} (hab : a.val < b.val),
      (⟨Nat.pairIdx a.val b.val, Nat.pairIdx_lt_choose_two hab b.isLt⟩ : Fin (n.choose 2)) ∈ S →
      ∃ i : Fin (maskEdgePairs n mask).length, ends i = s(a, b) := by
    intro a b hab hmemS
    have hp : (a, b) ∈ maskEdgePairs n mask :=
      mem_maskEdgePairs_iff.mpr ⟨hab, by
        simp only [mask, testBit_maskOfFinset, decide_eq_true_eq]
        exact ⟨Nat.pairIdx_lt_choose_two hab b.isLt, hmemS⟩⟩
    obtain ⟨pos, hpos, hget⟩ := List.mem_iff_getElem.mp hp
    exact ⟨⟨pos, hpos⟩, by simp [ends, endsOfMask, hget]⟩
  have hcyc : ∀ t : Fin k, ∃ i : Fin (maskEdgePairs n mask).length,
      ends i = s(⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩,
        ⟨(t.val + 1) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩) := by
    intro t
    have hmem : cycIdx t ∈ S := hcyc_sub (Finset.mem_image_of_mem cycIdx (Finset.mem_univ t))
    dsimp only [cycIdx] at hmem
    split_ifs at hmem with ht
    · obtain ⟨i, hi⟩ := hmem_ends (a := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩)
        (b := ⟨t.val + 1, by omega⟩) (Nat.lt_succ_self _) hmem
      exact ⟨i, by simpa [Nat.mod_eq_of_lt ht] using hi⟩
    · obtain ⟨i, hi⟩ := hmem_ends (a := ⟨0, by omega⟩)
        (b := ⟨k - 1, by omega⟩) (by dsimp only; omega) hmem
      have htk : t.val = k - 1 := by omega
      have hmod : (t.val + 1) % k = 0 := by
        rw [show t.val + 1 = k by omega, Nat.mod_self]
      exact ⟨i, hi.trans (Sym2.eq_swap.trans
        (congrArg₂ (s(·, ·)) (Fin.ext htk.symm) (Fin.ext hmod.symm)))⟩
  have hother : ∀ i : Fin (maskEdgePairs n mask).length, ∀ v ∈ ends i, v.val < k := by
    intro i v hv
    by_cases hmn : m ≤ n
    · have hS_eq : S = cycSet :=
        (Finset.eq_of_subset_of_card_le hcyc_sub
          (le_of_eq ((hS_card.trans (min_eq_left hmn).symm).trans hcyc_card.symm))).symm
      obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp (List.getElem_mem i.isLt)
      rw [testBit_maskOfFinset, decide_eq_true_eq, hS_eq] at htb
      obtain ⟨_, hmem⟩ := htb
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
      dsimp only [ends, endsOfMask] at hv
      simp only [Fin.getElem_fin] at hv
      dsimp only [cycIdx] at ht
      split_ifs at ht with ht1
      · have heq := Nat.pairIdx_inj (Nat.lt_succ_self _) hlt (congrArg Fin.val ht)
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> omega
      · have heq := Nat.pairIdx_inj (by omega) hlt (congrArg Fin.val ht)
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> omega
    · exact lt_of_lt_of_eq v.isLt (min_eq_right (by omega : n ≤ m)).symm
  have hcyc_G := nat_cycle_edge_on_cycle ends k hk3 hkn hcyc hother
  have hlb := edges_le_two_mul_optDepth_of_all_on_cycle ends
    ((isSimple_iff _).mp (endsOfMask_isSimple n mask)).1 hcyc_G
  rw [← hlen_mask]
  exact hlb.trans (Nat.mul_le_mul_left 2
    (optDepth_endsOfMask_le_optDepthMN (maskOfFinset_lt S) le_rfl))

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.2 (§5.1, p. 25):
`optDepthMN m₁ n ≤ optDepthMN m₂ n` when `m₁ ≤ m₂` (coupled with `optDepthMN_eq_exact` and
`optDepth_le_of_submask` for supergraph monotonicity when `m₂ ≤ n.choose 2`). -/
theorem optDepthMN_mono_m {m₁ m₂ n : ℕ} (h : m₁ ≤ m₂) : optDepthMN m₁ n ≤ optDepthMN m₂ n := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m₁ n
  rw [← heq]
  exact optDepth_endsOfMask_le_optDepthMN hmask (hlen.trans h)

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), Proposition 5.2 (§5.1, p. 25):
`optDepthMN m n₁ ≤ optDepthMN m n₂` when `n₁ ≤ n₂`. -/
theorem optDepthMN_mono_n {m n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : optDepthMN m n₁ ≤ optDepthMN m n₂ := by
  obtain ⟨mask, hmask, hlen, heq⟩ := exists_endsOfMask_eq_optDepthMN m n₁
  rw [← heq, optDepth_endsOfMask_le h hmask]
  have hpow : 2 ^ n₁.choose 2 ≤ 2 ^ n₂.choose 2 :=
    Nat.pow_le_pow_right (by omega) (Nat.choose_le_choose 2 h)
  have hlen2 : (maskEdgePairs n₂ mask).length = (maskEdgePairs n₁ mask).length := by
    rw [maskEdgePairs_cast h hmask, List.length_map]
  exact optDepth_endsOfMask_le_optDepthMN (hmask.trans_le hpow) (hlen2 ▸ hlen)

end Cslib.Query.MinimumSpanningForest

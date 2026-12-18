/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.CutRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plotkin–Centroid Branch-Width Lower Bound

Proves that any binary systematic matroid `M([-I_m | M])` over `ZMod 2` with `1 ≤ m + n` and
primal girth `g(M_M)` and dual girth `g*(M_M)` satisfying `d = min(g, g*) ≥ 3` (which implies
`2 ≤ m`, `2 ≤ n`, and finite girths) has branch-width at least
`min(⌈(m + n) / 3⌉, d - 2 + (d mod 2)) + 1`.

The proof combines:
1. A centroid-rotation and subtree-descent argument on any optimal valid `BranchTree`
   (following [RobertsonSeymour1991] and [Oum2005]), locating a subtree `S_e` whose leaf set `A`
   lies either below `d - 1` or in `[d - 1, 2d - 2]`.
2. Code orthogonality between `primalCode M` and `dualCode M` (handling the parity bonus at
   `|A| = d` when `d` is odd).
3. The binary linear Plotkin bound [Plotkin1960] applied to the subcodes of `primalCode M` and
   `dualCode M` supported on `A`, together with the cut-rank identity from
   `CslibFrontier/Computability/Circuit/Linear/MatroidGirthLB/CutRank.lean`.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.plotkin_centroid_branchwidth_bound`: Theorem 5.1,
  establishing `min ((m + n + 2) / 3) (d - 2 + d % 2) + 1 ≤ matroidBranchWidth M`.

## References

* [M. Plotkin, *Binary Codes with Specified Minimum Distance*][Plotkin1960]
* [S. Oum, *Rank-width and Vertex-minors*][Oum2005]
* [N. Robertson and P. D. Seymour, *Graph Minors. X. Obstructions to Tree-Decomposition*]
  [RobertsonSeymour1991]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Basic Leaf, Connectivity, and `ZMod 2` Lemmas -/

/-- The leaf set of an internal `BranchTree` node is the union of its children's leaf sets. -/
theorem BranchTree.leaves_node {α : Type*} [DecidableEq α] (l r : BranchTree α) :
    (BranchTree.node l r).leaves = l.leaves ∪ r.leaves := by
  simp only [BranchTree.leaves, BranchTree.leavesList, List.toFinset_append]

/-- The leaf set of a single-element `BranchTree.leaf` is the corresponding singleton. -/
theorem BranchTree.leaves_leaf {α : Type*} [DecidableEq α] (a : α) :
    (BranchTree.leaf a).leaves = {a} := by
  simp only [BranchTree.leaves, BranchTree.leavesList, List.toFinset_cons, List.toFinset_nil]
  rfl

/-- Matroid connectivity of any subset `A` is at most its cardinality `|A|`. -/
theorem matroidConnectivity_le_card {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    matroidConnectivity M A ≤ A.card := by
  have h := (matroid_cut_rank_identities M A).2.2
  omega

/-- Matroid connectivity of the full ground set `Finset.univ` is `0`. -/
theorem matroidConnectivity_univ {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    matroidConnectivity M Finset.univ = 0 := by
  have hsym := (matroid_cut_rank_identities M Finset.univ).1
  have hle := matroidConnectivity_le_card M (∅ : Finset (Fin m ⊕ Fin n))
  rw [Finset.compl_univ] at hsym
  rw [Finset.card_empty] at hle
  omega

/-- A nonzero element of `ZMod 2` equals `1`. -/
theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · change (0 : ZMod 2) ≠ 0 ↔ (0 : ZMod 2) = 1
    decide
  · change (1 : ZMod 2) ≠ 0 ↔ (1 : ZMod 2) = 1
    decide

/-! ## BranchTree Centroid and Descent Lemmas -/

private lemma branchTree_conn_le_width {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (t : BranchTree α) :
    conn t.leaves + 1 ≤ t.width conn := by
  cases t with
  | leaf a => simp only [BranchTree.width, BranchTree.leaves_leaf, le_refl]
  | node l r => simp only [BranchTree.width, le_max_iff, le_refl, true_or]

private lemma branchTree_leaves_card_pos {α : Type*} [DecidableEq α] (t : BranchTree α) :
    1 ≤ t.leaves.card := by
  induction t with
  | leaf a => simp only [BranchTree.leaves_leaf, Finset.card_singleton, le_refl]
  | node l r ihl _ =>
    rw [BranchTree.leaves_node]
    exact le_trans ihl (Finset.card_le_card Finset.subset_union_left)

private lemma branchTree_nodup_node_iff {α : Type*} [DecidableEq α] (l r : BranchTree α) :
    (BranchTree.node l r).leavesList.Nodup ↔
      l.leavesList.Nodup ∧ r.leavesList.Nodup ∧ Disjoint l.leaves r.leaves := by
  simp only [BranchTree.leavesList, List.nodup_append, BranchTree.leaves, Finset.disjoint_left,
    List.mem_toFinset]
  constructor
  · rintro ⟨hl, hr, hdisj⟩
    exact ⟨hl, hr, fun x hx hxr => hdisj x hx x hxr rfl⟩
  · rintro ⟨hl, hr, hdisj⟩
    exact ⟨hl, hr, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩

private lemma branchTree_card_node_of_nodup {α : Type*} [DecidableEq α] {l r : BranchTree α}
    (h : (BranchTree.node l r).leavesList.Nodup) :
    (BranchTree.node l r).leaves.card = l.leaves.card + r.leaves.card := by
  have hdisj := ((branchTree_nodup_node_iff l r).mp h).2.2
  rw [BranchTree.leaves_node, Finset.card_union_of_disjoint hdisj]

private lemma branchTree_valid_card_sum {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    l.leaves.card + r.leaves.card = Fintype.card α := by
  have h1 := branchTree_card_node_of_nodup h.1
  have h2 : (BranchTree.node l r).leaves = Finset.univ := h.2
  rw [h2, Finset.card_univ] at h1
  omega

private lemma branchTree_swap_valid {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    (BranchTree.node r l).IsValid := by
  rcases h with ⟨hnodup, hset⟩
  have h1 := (branchTree_nodup_node_iff l r).mp hnodup
  refine ⟨(branchTree_nodup_node_iff r l).mpr ⟨h1.2.1, h1.1, h1.2.2.symm⟩, ?_⟩
  simp only [BranchTree.leavesList, List.toFinset_append] at hset ⊢
  rw [Finset.union_comm]
  exact hset

private lemma branchTree_swap_width {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (l r : BranchTree α) :
    (BranchTree.node r l).width conn = (BranchTree.node l r).width conn := by
  simp only [BranchTree.width, BranchTree.leaves_node, Finset.union_comm, max_comm (r.width conn)]

private lemma branchTree_leaves_left_eq_compl {α : Type*} [Fintype α] [DecidableEq α]
    {l r : BranchTree α} (h : (BranchTree.node l r).IsValid) :
    l.leaves = r.leavesᶜ := by
  have h1 := (branchTree_nodup_node_iff l r).mp h.1
  have h2 : l.leaves ∪ r.leaves = Finset.univ := by
    have hv := h.2
    simp only [BranchTree.leaves, BranchTree.leavesList, List.toFinset_append] at hv ⊢
    exact hv
  ext x
  simp only [Finset.mem_compl]
  constructor
  · intro hx hxr
    exact Finset.disjoint_left.mp h1.2.2 hx hxr
  · intro hxr
    have hx : x ∈ l.leaves ∪ r.leaves := by
      rw [h2]
      exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hl | hr
    · exact hl
    · exact absurd hr hxr

private lemma branchTree_rotateRight_valid {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : BranchTree α} (h : (BranchTree.node (BranchTree.node a b) c).IsValid) :
    (BranchTree.node a (BranchTree.node b c)).IsValid := by
  rcases h with ⟨hnodup, hset⟩
  have hlist : (BranchTree.node a (BranchTree.node b c)).leavesList =
      (BranchTree.node (BranchTree.node a b) c).leavesList := by
    simp only [BranchTree.leavesList, List.append_assoc]
  exact ⟨hlist ▸ hnodup, hlist ▸ hset⟩

private lemma branchTree_rotateRight_width {α : Type*} [Fintype α] [DecidableEq α]
    (conn : Finset α → ℕ) (hconn_symm : ∀ A, conn A = conn Aᶜ)
    {a b c : BranchTree α} (hvalid : (BranchTree.node (BranchTree.node a b) c).IsValid) :
    (BranchTree.node a (BranchTree.node b c)).width conn =
      (BranchTree.node (BranchTree.node a b) c).width conn := by
  have hvalid' := branchTree_rotateRight_valid hvalid
  have hleaves_eq : (BranchTree.node a (BranchTree.node b c)).leaves =
      (BranchTree.node (BranchTree.node a b) c).leaves := by
    simp only [BranchTree.leaves, BranchTree.leavesList, List.append_assoc]
  have hle_c : conn (BranchTree.node a b).leaves + 1 ≤ c.width conn := by
    rw [branchTree_leaves_left_eq_compl hvalid, ← hconn_symm]
    exact branchTree_conn_le_width conn c
  have hle_a : conn (BranchTree.node b c).leaves + 1 ≤ a.width conn := by
    rw [branchTree_leaves_left_eq_compl (branchTree_swap_valid hvalid'), ← hconn_symm]
    exact branchTree_conn_le_width conn a
  simp only [BranchTree.width]
  rw [hleaves_eq]
  omega

private def branchTreeMeasure {α : Type*} [DecidableEq α] : BranchTree α → ℕ
  | .leaf _ => 1
  | .node l r => max l.leaves.card r.leaves.card

private lemma exists_centroid_subtree_aux {α : Type*} [Fintype α] [DecidableEq α]
    (conn : Finset α → ℕ) (hconn_symm : ∀ A, conn A = conn Aᶜ)
    (hN : 3 ≤ Fintype.card α) :
    ∀ k : ℕ, ∀ t : BranchTree α, t.IsValid →
      branchTreeMeasure t ≤ k →
      ∃ S : BranchTree α, S.leavesList.Nodup ∧ S.width conn ≤ t.width conn ∧
        (Fintype.card α + 2) / 3 ≤ S.leaves.card ∧ S.leaves.card ≤ Fintype.card α / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t hvalid hmeas
    cases t with
    | leaf a =>
      have hcard : (BranchTree.leaf a).leaves.card = Fintype.card α := by
        simpa only [BranchTree.leaves, Finset.card_univ] using congrArg Finset.card hvalid.2
      rw [BranchTree.leaves_leaf, Finset.card_singleton] at hcard
      omega
    | node l r =>
      have hcard_sum := branchTree_valid_card_sum hvalid
      have hl_nodup := ((branchTree_nodup_node_iff l r).mp hvalid.1).1
      by_cases hbal : max l.leaves.card r.leaves.card ≤ Fintype.card α / 2
      · exact ⟨l, hl_nodup, le_trans (le_max_left _ _) (le_max_right _ _), by omega, by omega⟩
      · have hstep : ∀ (L R : BranchTree α), (BranchTree.node L R).IsValid →
            (BranchTree.node L R).width conn = (BranchTree.node l r).width conn →
            max L.leaves.card R.leaves.card ≤ k → Fintype.card α / 2 < L.leaves.card →
            ∃ S : BranchTree α, S.leavesList.Nodup ∧
              S.width conn ≤ (BranchTree.node l r).width conn ∧
              (Fintype.card α + 2) / 3 ≤ S.leaves.card ∧ S.leaves.card ≤ Fintype.card α / 2 := by
          intro L R hLR_valid hLR_w hLR_meas hL_big
          have hLR_sum := branchTree_valid_card_sum hLR_valid
          have hLR_nd := (branchTree_nodup_node_iff L R).mp hLR_valid.1
          cases L with
          | leaf a =>
            simp only [BranchTree.leaves_leaf, Finset.card_singleton] at hL_big
            omega
          | node l₁ l₂ =>
            have hl_sum := (branchTree_card_node_of_nodup hLR_nd.1).symm
            have hnd_l := (branchTree_nodup_node_iff l₁ l₂).mp hLR_nd.1
            by_cases hsub :
                l₁.leaves.card ≤ Fintype.card α / 2 ∧ l₂.leaves.card ≤ Fintype.card α / 2
            · have hL_w : (BranchTree.node l₁ l₂).width conn ≤ (BranchTree.node l r).width conn :=
                hLR_w ▸ le_trans (le_max_left _ _) (le_max_right _ _)
              by_cases h1 : (Fintype.card α + 2) / 3 ≤ l₁.leaves.card
              · exact ⟨l₁, hnd_l.1,
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_w, h1, hsub.1⟩
              · by_cases h2 : (Fintype.card α + 2) / 3 ≤ l₂.leaves.card
                · exact ⟨l₂, hnd_l.2.1,
                    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_w, h2, hsub.2⟩
                · exact ⟨R, hLR_nd.2.1,
                    hLR_w ▸ le_trans (le_max_right _ _) (le_max_right _ _), by omega, by omega⟩
            · have hrot : ∀ (A B : BranchTree α),
                  (BranchTree.node (BranchTree.node A B) R).IsValid →
                  (BranchTree.node (BranchTree.node A B) R).width conn =
                    (BranchTree.node l r).width conn →
                  (BranchTree.node A B).leaves.card = (BranchTree.node l₁ l₂).leaves.card →
                  Fintype.card α / 2 < A.leaves.card →
                  ∃ S : BranchTree α, S.leavesList.Nodup ∧
                    S.width conn ≤ (BranchTree.node l r).width conn ∧
                    (Fintype.card α + 2) / 3 ≤ S.leaves.card ∧
                    S.leaves.card ≤ Fintype.card α / 2 := by
                intro A B hAB_valid hAB_w hAB_card hA_big
                let t' := BranchTree.node A (BranchTree.node B R)
                have ht'_valid : t'.IsValid := branchTree_rotateRight_valid hAB_valid
                have ht'_w : t'.width conn = (BranchTree.node l r).width conn := by
                  rw [branchTree_rotateRight_width conn hconn_symm hAB_valid, hAB_w]
                have hAB_nd := (branchTree_nodup_node_iff (BranchTree.node A B) R).mp hAB_valid.1
                have hAB_sum := (branchTree_card_node_of_nodup hAB_nd.1).symm
                have hB_pos := branchTree_leaves_card_pos B
                have ht'_sum := branchTree_valid_card_sum ht'_valid
                have hlt : max A.leaves.card (BranchTree.node B R).leaves.card < k := by
                  have hL_le_k : (BranchTree.node l₁ l₂).leaves.card ≤ k :=
                    le_trans (le_max_left _ _) hLR_meas
                  omega
                rcases ih (max A.leaves.card (BranchTree.node B R).leaves.card) hlt t' ht'_valid
                  (le_refl _) with ⟨S, hS1, hS2, hS3, hS4⟩
                exact ⟨S, hS1, ht'_w ▸ hS2, hS3, hS4⟩
              by_cases h1 : Fintype.card α / 2 < l₁.leaves.card
              · exact hrot l₁ l₂ hLR_valid hLR_w rfl h1
              · have hle_eq : (BranchTree.node l₂ l₁).leaves = (BranchTree.node l₁ l₂).leaves := by
                  simp only [BranchTree.leaves_node, Finset.union_comm]
                have hswap_valid : (BranchTree.node (BranchTree.node l₂ l₁) R).IsValid := by
                  have hnd_ba := (branchTree_nodup_node_iff l₂ l₁).mpr
                    ⟨hnd_l.2.1, hnd_l.1, hnd_l.2.2.symm⟩
                  refine ⟨(branchTree_nodup_node_iff _ _).mpr
                    ⟨hnd_ba, hLR_nd.2.1, hle_eq ▸ hLR_nd.2.2⟩, ?_⟩
                  change (BranchTree.node (BranchTree.node l₂ l₁) R).leaves = Finset.univ
                  rw [BranchTree.leaves_node, hle_eq, ← BranchTree.leaves_node]
                  exact hLR_valid.2
                have hswap_w : (BranchTree.node (BranchTree.node l₂ l₁) R).width conn =
                    (BranchTree.node l r).width conn := by
                  rw [← hLR_w]
                  simp only [BranchTree.width, BranchTree.leaves_node]
                  rw [Finset.union_comm l₂.leaves l₁.leaves, max_comm (l₂.width conn)]
                exact hrot l₂ l₁ hswap_valid hswap_w (congrArg Finset.card hle_eq) (by omega)
        by_cases hl_big : Fintype.card α / 2 < l.leaves.card
        · exact hstep l r hvalid rfl hmeas hl_big
        · exact hstep r l (branchTree_swap_valid hvalid) (branchTree_swap_width conn l r)
            (max_comm r.leaves.card l.leaves.card ▸ hmeas) (by omega)

private lemma exists_bounded_subtree {α : Type*} [DecidableEq α]
    (conn : Finset α → ℕ) (d : ℕ) (hd : 2 ≤ d) :
    ∀ S : BranchTree α, S.leavesList.Nodup → d - 1 ≤ S.leaves.card →
      ∃ Se : BranchTree α, Se.leavesList.Nodup ∧ Se.width conn ≤ S.width conn ∧
        d - 1 ≤ Se.leaves.card ∧ Se.leaves.card ≤ 2 * d - 2 := by
  intro S
  induction S with
  | leaf a =>
    intro hnd hcard
    have hc : (BranchTree.leaf a).leaves.card = 1 := by
      simp only [BranchTree.leaves_leaf, Finset.card_singleton]
    exact ⟨.leaf a, hnd, le_refl _, hcard, by omega⟩
  | node l r ihl ihr =>
    intro hnd hcard
    by_cases hle : (BranchTree.node l r).leaves.card ≤ 2 * d - 2
    · exact ⟨.node l r, hnd, le_refl _, hcard, hle⟩
    · have hsum := branchTree_card_node_of_nodup hnd
      have hnd' := (branchTree_nodup_node_iff l r).mp hnd
      by_cases hl : d - 1 ≤ l.leaves.card
      · rcases ihl hnd'.1 hl with ⟨Se, h1, h2, h3, h4⟩
        exact ⟨Se, h1, le_trans h2 (le_trans (le_max_left _ _) (le_max_right _ _)), h3, h4⟩
      · rcases ihr hnd'.2.1 (by omega) with ⟨Se, h1, h2, h3, h4⟩
        exact ⟨Se, h1, le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _)), h3, h4⟩

/-! ## Code Weights, Orthogonality, and Linear Plotkin Bound Over `ZMod 2` -/

open scoped Classical in
private noncomputable def codeWeight {α : Type*} [Fintype α] {F : Type*} [Zero F]
    (v : α → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

private lemma codeWeight_sum_elim {m n : ℕ} {F : Type*} [Zero F]
    (u : Fin m → F) (x : Fin n → F) :
    codeWeight (Sum.elim u x) = hammingWeight u + hammingWeight x := by
  classical
  unfold codeWeight hammingWeight
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m => u i ≠ 0) |>.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Finset.univ.filter (fun j : Fin n => x j ≠ 0) |>.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, _, hj⟩
    cases hj
  have hunion : Finset.univ.filter (fun k : Fin m ⊕ Fin n => Sum.elim u x k ≠ 0) =
      (Finset.univ.filter (fun i : Fin m => u i ≠ 0) |>.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      (Finset.univ.filter (fun j : Fin n => x j ≠ 0) |>.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext k
    cases k <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma hammingWeight_neg {m : ℕ} {F : Type*} [Ring F] (c : Fin m → F) :
    hammingWeight (-c) = hammingWeight c := by
  classical
  unfold hammingWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, ne_eq, neg_eq_zero]

private lemma primalCode_minWeight {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v : Fin m ⊕ Fin n → F}
    (hv : v ∈ primalCode M) (hne : v ≠ 0) :
    matroidGirth M ≤ (codeWeight v : ℕ∞) := by
  rcases hv with ⟨x, rfl⟩
  have hx : x ≠ 0 := by
    intro h0
    apply hne
    ext k
    cases k <;> simp [h0]
  have hw : codeWeight (Sum.elim (M.mulVec x) x) =
      hammingWeight x + hammingWeight (M.mulVec x) := by
    rw [codeWeight_sum_elim, add_comm]
  change matroidGirth M ≤ (codeWeight (Sum.elim (M.mulVec x) x) : ℕ∞)
  rw [hw]
  exact matroidGirth_le M hx

private lemma dualCode_minWeight {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v : Fin m ⊕ Fin n → F}
    (hv : v ∈ dualCode M) (hne : v ≠ 0) :
    matroidCogirth M ≤ (codeWeight v : ℕ∞) := by
  rcases hv with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro h0
    apply hne
    ext k
    cases k <;> simp [h0]
  have hw : codeWeight (Sum.elim (-c) (M.transpose.mulVec c)) =
      hammingWeight c + hammingWeight (M.transpose.mulVec c) := by
    rw [codeWeight_sum_elim, hammingWeight_neg]
  change matroidCogirth M ≤ (codeWeight (Sum.elim (-c) (M.transpose.mulVec c)) : ℕ∞)
  rw [hw]
  exact matroidGirth_le M.transpose hc

private lemma primalCode_dualCode_orthogonal {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {v w : Fin m ⊕ Fin n → F}
    (hv : v ∈ primalCode M) (hw : w ∈ dualCode M) :
    dotProduct v w = 0 := by
  rcases hv with ⟨x, rfl⟩
  rcases hw with ⟨c, rfl⟩
  change dotProduct (Sum.elim (M.mulVec x) x) (Sum.elim (-c) (M.transpose.mulVec c)) = 0
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ i : Fin m, (M.mulVec x) i * (-c) i = -(dotProduct c (M.mulVec x)) := by
    simp only [dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ j : Fin n, x j * (M.transpose.mulVec c) j = dotProduct c (M.mulVec x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, neg_add_cancel]

private lemma finrank_eq_zero_of_card_lt_minWeight {α : Type*} [Fintype α]
    {F : Type*} [Field F] (A : Finset α) (d : ℕ) (V : Submodule F (α → F))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → d ≤ codeWeight v)
    (hcard : A.card < d) :
    Module.finrank F ↥V = 0 := by
  have hbot : V = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have h1 := hmin v hv hne
    have h2 : codeWeight v ≤ A.card := by
      classical
      unfold codeWeight
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hni
      exact hi (hsupp hv i hni)
    omega
  rw [hbot, finrank_bot]

private lemma card_submodule_zmod2 {α : Type*}
    (V : Submodule (ZMod 2) (α → ZMod 2)) [Fintype ↥V] :
    Fintype.card ↥V = 2 ^ Module.finrank (ZMod 2) ↥V := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥V)
  simpa only [ZMod.card] using h

private lemma codeWeight_eq_card_filter {α : Type*} [Fintype α] {F : Type*} [Zero F]
    (v : α → F) [DecidablePred (fun i => v i ≠ 0)] :
    codeWeight v = (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  unfold codeWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma finrank_le_one_and_ind_of_card_eq_minWeight {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (V : Submodule (ZMod 2) (α → ZMod 2))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → A.card ≤ codeWeight v) :
    Module.finrank (ZMod 2) ↥V ≤ 1 ∧
      (Module.finrank (ZMod 2) ↥V = 1 →
        (fun i => if i ∈ A then (1 : ZMod 2) else 0) ∈ V) := by
  classical
  let indA : α → ZMod 2 := fun i => if i ∈ A then 1 else 0
  have heq_ind : ∀ v ∈ V, v ≠ 0 → v = indA := by
    intro v hv hne
    have hsub : Finset.univ.filter (fun i => v i ≠ 0) ⊆ A := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hni
      exact hi (hsupp hv i hni)
    have hcard_ge : A.card ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card := by
      rw [← codeWeight_eq_card_filter v]
      exact hmin v hv hne
    have hfilt_eq : Finset.univ.filter (fun i => v i ≠ 0) = A :=
      Finset.eq_of_subset_of_card_le hsub hcard_ge
    ext i
    by_cases hi : i ∈ A
    · have hv_ne : v i ≠ 0 := by
        have hmem : i ∈ Finset.univ.filter (fun i => v i ≠ 0) := hfilt_eq ▸ hi
        exact (Finset.mem_filter.mp hmem).2
      simp only [indA, hi, ↓reduceIte, (zmod2_ne_zero_iff (v i)).mp hv_ne]
    · simp only [indA, hi, ↓reduceIte, hsupp hv i hi]
  have hcard_le : Fintype.card ↥V ≤ 2 := by
    have hinj : Function.Injective (fun v : ↥V => decide (v.val = 0)) := by
      intro u w h
      by_cases hu : u.val = 0 <;> by_cases hw : w.val = 0
      · exact Subtype.ext (hu.trans hw.symm)
      · simp only [hu, hw, decide_true, decide_false, Bool.true_eq_false] at h
      · simp only [hu, hw, decide_true, decide_false, Bool.false_eq_true] at h
      · exact Subtype.ext ((heq_ind u.val u.property hu).trans (heq_ind w.val w.property hw).symm)
    calc Fintype.card ↥V ≤ Fintype.card Bool := Fintype.card_le_of_injective _ hinj
      _ = 2 := Fintype.card_bool
  have hfr_le : Module.finrank (ZMod 2) ↥V ≤ 1 := by
    have hcardV := card_submodule_zmod2 V
    by_contra hgt
    have hpow : 2 ^ 2 ≤ 2 ^ Module.finrank (ZMod 2) ↥V :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hfr_le, fun h1 => ?_⟩
  have hne_bot : V ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  change indA ∈ V
  rwa [← heq_ind v hv hvne]

private lemma linear_plotkin_bound_zmod2 {α : Type*} [Fintype α]
    (A : Finset α) (d : ℕ) (V : Submodule (ZMod 2) (α → ZMod 2))
    (hsupp : V ≤ supportedOn A)
    (hmin : ∀ v ∈ V, v ≠ 0 → d ≤ codeWeight v)
    (hL : A.card ≤ 2 * d) :
    2 ^ Module.finrank (ZMod 2) ↥V * (2 * d - A.card) ≤ 2 * d := by
  classical
  set k := Module.finrank (ZMod 2) ↥V
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, one_mul]
    omega
  have hcardV : Fintype.card ↥V = 2 ^ k := card_submodule_zmod2 V
  have hcoord : ∀ i ∈ A, 2 * (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card ≤ 2 ^ k := by
    intro i _
    by_cases hex : ∃ v₀ : ↥V, v₀.val i ≠ 0
    · rcases hex with ⟨v₀, hv₀⟩
      have hv₀_one : v₀.val i = 1 := (zmod2_ne_zero_iff (v₀.val i)).mp hv₀
      have hbij : (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card =
          (Finset.univ.filter (fun v : ↥V => v.val i = 0)).card := by
        refine Finset.card_bij (fun v _ => v + v₀) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          have hv1 : v.val i = 1 := (zmod2_ne_zero_iff (v.val i)).mp hv
          change v.val i + v₀.val i = 0
          rw [hv1, hv₀_one]
          decide
        · intro w hw
          refine ⟨w + v₀, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            change w.val i + v₀.val i ≠ 0
            rw [hw, zero_add]
            exact hv₀
          · ext j
            change w.val j + v₀.val j + v₀.val j = w.val j
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ↥V)) (p := fun v => v.val i = 0)
      rw [Finset.card_univ] at hpart
      change (Finset.univ.filter (fun v : ↥V => v.val i = 0)).card +
        (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card = Fintype.card ↥V at hpart
      omega
    · push Not at hex
      have hempty : Finset.univ.filter (fun v : ↥V => v.val i ≠ 0) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_not]
        exact hex v
      rw [hempty, Finset.card_empty]
      omega
  have hsum_le : 2 * ∑ i ∈ A, (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card ≤
      A.card * 2 ^ k := by
    calc 2 * ∑ i ∈ A, (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card
        = ∑ i ∈ A, 2 * (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card := Finset.mul_sum ..
      _ ≤ ∑ _i ∈ A, 2 ^ k := Finset.sum_le_sum hcoord
      _ = A.card * 2 ^ k := by simp only [Finset.sum_const, smul_eq_mul]
  have hswap : ∑ i ∈ A, (Finset.univ.filter (fun v : ↥V => v.val i ≠ 0)).card =
      ∑ v : ↥V, codeWeight v.val := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [codeWeight_eq_card_filter v.val, Finset.card_filter]
    apply Finset.sum_subset (Finset.subset_univ A)
    intro i _ hi
    simp only [hsupp v.property i hi, ne_eq, not_true_eq_false, ↓reduceIte]
  have hsum_ge : (2 ^ k - 1) * d ≤ ∑ v : ↥V, codeWeight v.val := by
    have hsplit : ∑ v : ↥V, codeWeight v.val =
        codeWeight (0 : ↥V).val + ∑ v ∈ (Finset.univ : Finset ↥V).erase 0, codeWeight v.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ↥V))]
    have hge : ∑ v ∈ (Finset.univ : Finset ↥V).erase 0, d ≤
        ∑ v ∈ (Finset.univ : Finset ↥V).erase 0, codeWeight v.val :=
      Finset.sum_le_sum fun v hv =>
        hmin v.val v.property (fun h0 => (Finset.mem_erase.mp hv).1 (Subtype.ext h0))
    have hcard_erase : ((Finset.univ : Finset ↥V).erase 0).card = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV]
    simp only [Finset.sum_const, smul_eq_mul, hcard_erase] at hge
    omega
  rw [hswap] at hsum_le
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hsub : 2 * ((2 ^ k - 1) * d) + 2 * d = 2 ^ k * (2 * d) := by
    have h1 : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel h2k_pos
    calc 2 * ((2 ^ k - 1) * d) + 2 * d = ((2 ^ k - 1) + 1) * (2 * d) := by ring
      _ = 2 ^ k * (2 * d) := by rw [h1]
  have hmul_sub : 2 ^ k * (2 * d - A.card) + 2 ^ k * A.card = 2 ^ k * (2 * d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]
  have hcomm : A.card * 2 ^ k = 2 ^ k * A.card := Nat.mul_comm _ _
  omega

private lemma two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma plotkin_nat_arith (d L k : ℕ) (hd : 3 ≤ d) (hL1 : d + 1 ≤ L) (hL2 : L ≤ 2 * d - 2)
    (hk : 2 ^ k * (2 * d - L) ≤ 2 * d) :
    2 * k + (d - 2 + d % 2) ≤ L := by
  match k with
  | 0 | 1 => omega
  | 2 =>
    norm_num at hk
    omega
  | k' + 3 =>
    set t := 2 * d - L
    have hpow : 2 * (k' + 3) < 2 ^ (k' + 3) := two_mul_lt_two_pow (by omega)
    by_contra hbad
    by_cases h2k : d ≤ 2 * (k' + 3)
    · have := Nat.mul_le_mul_left (2 ^ (k' + 3)) (show 2 ≤ t by omega)
      omega
    · set x := d - 2 * (k' + 3)
      have h1 := Nat.mul_le_mul_left (2 ^ (k' + 3)) (show x + 2 ≤ t by omega)
      have h2 := Nat.mul_le_mul_right x (show 2 ≤ 2 ^ (k' + 3) by omega)
      have h3 : 2 ^ (k' + 3) * (x + 2) = 2 ^ (k' + 3) * x + 2 * 2 ^ (k' + 3) := by ring
      omega

/-! ## Main Theorem -/

/-- **Theorem 5.1 (Plotkin–Centroid Branch-Width Lower Bound):** For any binary matrix
`M ∈ (ZMod 2)^{m × n}` with `1 ≤ m + n` and `d = min(g(M_M), g*(M_M)) ≥ 3` (which implies
`2 ≤ m`, `2 ≤ n`, and finite primal and dual girths), the branch-width of the systematic
matroid `M([-I_m | M])` obeys `min(⌈(m + n) / 3⌉, d - 2 + (d mod 2)) + 1 ≤ bw(M_M)`. -/
theorem plotkin_centroid_branchwidth_bound {m n : ℕ}
    (hmn : 1 ≤ m + n) (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (hd : 3 ≤ min (matroidGirth M) (matroidCogirth M)) :
    let d := (min (matroidGirth M) (matroidCogirth M)).toNat
    min ((m + n + 2) / 3) (d - 2 + d % 2) + 1 ≤ matroidBranchWidth M := by
  dsimp only
  have hge_g : (3 : ℕ∞) ≤ matroidGirth M := hd.trans (min_le_left _ _)
  have hge_gs : (3 : ℕ∞) ≤ matroidCogirth M := hd.trans (min_le_right _ _)
  have hm1 : 1 ≤ m := by
    by_contra h
    have : 3 ≤ m + 1 := Nat.cast_le.mp (hge_g.trans (matroidGirth_le_add_one (by omega) M))
    omega
  have hn : 2 ≤ n := by
    have : 3 ≤ n + 1 :=
      Nat.cast_le.mp (hge_gs.trans (matroidGirth_le_add_one hm1 M.transpose))
    omega
  have hm : 2 ≤ m := by
    have : 3 ≤ m + 1 := Nat.cast_le.mp (hge_g.trans (matroidGirth_le_add_one (by omega) M))
    omega
  have hfin : min (matroidGirth M) (matroidCogirth M) ≠ ⊤ :=
    ne_top_of_le_ne_top (mt (matroidGirth_eq_top_iff M).mp (by omega)) (min_le_left _ _)
  set d := (min (matroidGirth M) (matroidCogirth M)).toNat
  have hd_eq : (d : ℕ∞) = min (matroidGirth M) (matroidCogirth M) := ENat.natCast_toNat hfin
  have hd3 : 3 ≤ d := Nat.cast_le.mp (hd_eq.symm ▸ hd)
  obtain ⟨t, ht_valid, ht_w⟩ := matroidBranchWidth_exists (by omega : 2 ≤ m + n) M
  have hcardE : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  obtain ⟨S, hS_nd, hS_w, hS_lo, _⟩ :=
    exists_centroid_subtree_aux (matroidConnectivity M)
      (fun A => (matroid_cut_rank_identities M A).1) (by omega)
      (branchTreeMeasure t) t ht_valid (le_refl _)
  rw [hcardE] at hS_lo
  have hmin_primal : ∀ A (v : Fin m ⊕ Fin n → ZMod 2),
      v ∈ primalCode M ⊓ supportedOn A → v ≠ 0 → d ≤ codeWeight v :=
    fun _ v hv hne =>
      Nat.cast_le.mp ((hd_eq ▸ min_le_left _ _).trans (primalCode_minWeight M hv.1 hne))
  have hmin_dual : ∀ A (v : Fin m ⊕ Fin n → ZMod 2),
      v ∈ dualCode M ⊓ supportedOn A → v ≠ 0 → d ≤ codeWeight v :=
    fun _ v hv hne =>
      Nat.cast_le.mp ((hd_eq ▸ min_le_right _ _).trans (dualCode_minWeight M hv.1 hne))
  have hconn_eq_card : ∀ B : Finset (Fin m ⊕ Fin n), B.card < d →
      matroidConnectivity M B = B.card := fun B hB => by
    have := finrank_eq_zero_of_card_lt_minWeight B d _ inf_le_right (hmin_primal B) hB
    have := finrank_eq_zero_of_card_lt_minWeight B d _ inf_le_right (hmin_dual B) hB
    have := (matroid_cut_rank_identities M B).2.2
    omega
  rw [← ht_w]
  by_cases hsmall : S.leaves.card ≤ d - 2
  · have := hconn_eq_card S.leaves (by omega)
    have := branchTree_conn_le_width (matroidConnectivity M) S
    omega
  · obtain ⟨Se, _, hSe_w, hSe_lo, hSe_hi⟩ :=
      exists_bounded_subtree (matroidConnectivity M) d (by omega) S hS_nd (by omega)
    set A := Se.leaves with hA_eq
    set L := A.card with hL_eq
    have hcr := (matroid_cut_rank_identities M A).2.2
    rw [← hL_eq] at hcr
    have hconn_ge : d - 2 + d % 2 ≤ matroidConnectivity M A := by
      by_cases hL1 : L = d - 1
      · have := hconn_eq_card A (by omega)
        omega
      · by_cases hL2 : L = d
        · have hAd : d = A.card := hL2.symm.trans hL_eq
          have h1 := finrank_le_one_and_ind_of_card_eq_minWeight A (primalCode M ⊓ supportedOn A)
            inf_le_right (fun v hv hne => hAd ▸ hmin_primal A v hv hne)
          have h2 := finrank_le_one_and_ind_of_card_eq_minWeight A (dualCode M ⊓ supportedOn A)
            inf_le_right (fun v hv hne => hAd ▸ hmin_dual A v hv hne)
          by_cases hodd : d % 2 = 1
          · have hnotboth : ¬ (Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A) = 1 ∧
                Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A) = 1) := by
              rintro ⟨hf1, hf2⟩
              have horth := primalCode_dualCode_orthogonal M (h1.2 hf1).1 (h2.2 hf2).1
              have hdot : dotProduct (fun i => if i ∈ A then (1 : ZMod 2) else 0)
                  (fun i => if i ∈ A then (1 : ZMod 2) else 0) = (d : ZMod 2) := by
                simp only [dotProduct, mul_boole, ← ite_and, and_self, Finset.sum_boole,
                  Finset.filter_mem_eq_inter, Finset.univ_inter, ← hL_eq, hL2]
              exact mt (ZMod.natCast_eq_zero_iff d 2).mp (by omega) (hdot ▸ horth)
            omega
          · omega
        · have hp1 := linear_plotkin_bound_zmod2 A d (primalCode M ⊓ supportedOn A)
            inf_le_right (hmin_primal A) (by omega)
          have hp2 := linear_plotkin_bound_zmod2 A d (dualCode M ⊓ supportedOn A)
            inf_le_right (hmin_dual A) (by omega)
          rw [← hL_eq] at hp1 hp2
          set k₁ := Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A)
          set k₂ := Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A)
          have hpk : 2 ^ max k₁ k₂ * (2 * d - L) ≤ 2 * d := by
            rcases le_total k₁ k₂ with h | h
            · rwa [max_eq_right h]
            · rwa [max_eq_left h]
          have := plotkin_nat_arith d L (max k₁ k₂) hd3 (by omega) hSe_hi hpk
          omega
    have := hA_eq ▸ branchTree_conn_le_width (matroidConnectivity M) Se
    omega

end Cslib.Circuits.Linear.MatroidGirthLB

end

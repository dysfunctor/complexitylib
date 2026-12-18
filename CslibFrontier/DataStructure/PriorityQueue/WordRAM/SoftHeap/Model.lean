/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Params
public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Positivity

/-!
# Algebraic Model, Representation Invariants, and Pool Specs for Soft Heaps

Algebraic tree representation `SHTree`, heap/rank/corruption invariant `SHTree.Valid`,
in-memory linked item and root-list predicates (`ItemListRep`, `TreeMemRep`, `RootListRep`),
the full soft-heap invariant `SHInv`, pool initialization/allocation specifications
(`shInit_inv`, `allocPool_spec`), and the global corruption bounds
(`shInv_corrupted_le`, `shInv_corrupted_le_eps`).

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHItem`, `SHTree`, `SHTree.Valid`:
  algebraic soft-heap items (`(id, val, origKey)`) and valid multi-item binary trees.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.totalPhi`, `popDeficit`, `rootCredit`:
  exact rational potential function over the root list parameterized by rank threshold `rt`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHInv`: full pool, structural, and
  amortized rank-birth invariant.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.forestEntries`, `forestItems`,
  `forestNodeIds`, `forestItemIds`: the entries, items and pool ids of a root list, with `@[simp]`
  equations for `[]`, `::` and `++`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shInit_inv`: empty `SHInv` initialization.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.allocPool_spec`: pool allocator correctness
  at exact memory cost `2`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.SHInv.origKey_le_ckey`: surviving entries
  never have keys lowered below `origKey`.
* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shInv_corrupted_le`,
  `shInv_corrupted_le_eps`: global corruption bounds for arbitrary threshold `h.rankThreshold` and
  rational `ε > 0`.
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

/-- Item stored inside a soft-heap node: slot index `id`, payload `val`, and key `origKey`. -/
structure SHItem where
  /-- 1-based slot index in the item pool. -/
  id : ℕ
  /-- Payload value stored with the item. -/
  val : ℕ
  /-- Original key of the item. -/
  origKey : ℕ
  deriving DecidableEq

/-- Algebraic soft-heap binary tree with explicit corrupted key `ckey`, item list, and optional
left/right children. -/
inductive SHTree where
  /-- Internal or leaf soft-heap node. -/
  | node (id rank ckey : ℕ) (items : List SHItem) (left right : Option SHTree) : SHTree

/-- Structural induction principle for `SHTree` across optional left/right subtrees. -/
theorem SHTree.ind {motive : SHTree → Prop}
    (node : ∀ id r ck items l r',
      (∀ c, l = some c → motive c) → (∀ c, r' = some c → motive c) →
      motive (.node id r ck items l r')) : ∀ t, motive t
  | .node id r ck items l r' =>
      node id r ck items l r'
        (fun c hc => match l, hc with | some _, rfl => SHTree.ind node c)
        (fun c hc => match r', hc with | some _, rfl => SHTree.ind node c)

/-- 1-based node pool slot index of the root of `t`. -/
@[expose] def SHTree.rootId : SHTree → ℕ
  | .node id _ _ _ _ _ => id

/-- Projection equation for `SHTree.rootId`. -/
@[simp] theorem SHTree.rootId_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').rootId = id := rfl

/-- Rank of the root of `t`. -/
@[expose] def SHTree.rank : SHTree → ℕ
  | .node _ r _ _ _ _ => r

/-- Projection equation for `SHTree.rank`. -/
@[simp] theorem SHTree.rank_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').rank = r := rfl

/-- Corrupted upper-bound key stored at the root of `t`. -/
@[expose] def SHTree.ckey : SHTree → ℕ
  | .node _ _ ck _ _ _ => ck

/-- Projection equation for `SHTree.ckey`. -/
@[simp] theorem SHTree.ckey_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').ckey = ck := rfl

/-- Item list stored directly at the root of `t`. -/
@[expose] def SHTree.items : SHTree → List SHItem
  | .node _ _ _ items _ _ => items

/-- Projection equation for `SHTree.items`. -/
@[simp] theorem SHTree.items_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').items = items := rfl

/-- Left child subtree of the root of `t`. -/
@[expose] def SHTree.left : SHTree → Option SHTree
  | .node _ _ _ _ l _ => l

/-- Projection equation for `SHTree.left`. -/
@[simp] theorem SHTree.left_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').left = l := rfl

/-- Right child subtree of the root of `t`. -/
@[expose] def SHTree.right : SHTree → Option SHTree
  | .node _ _ _ _ _ r => r

/-- Projection equation for `SHTree.right`. -/
@[simp] theorem SHTree.right_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) : (SHTree.node id r ck items l r').right = r' := rfl

/-- All 1-based node pool indices appearing in `t`. -/
@[expose] def SHTree.nodeIds : SHTree → List ℕ
  | .node id _ _ _ l r =>
      id :: (match l with | none => [] | some c => c.nodeIds) ++
        (match r with | none => [] | some c => c.nodeIds)

/-- Reduction equation for `SHTree.nodeIds` in terms of `Option.elim`. -/
@[simp] theorem SHTree.nodeIds_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').nodeIds =
      id :: l.elim [] SHTree.nodeIds ++ r'.elim [] SHTree.nodeIds := by
  cases l <;> cases r' <;> rfl

/-- All `(item, ckey)` entries appearing in `t`. -/
@[expose] def SHTree.allEntries : SHTree → List (SHItem × ℕ)
  | .node _ _ ck items l r =>
      items.map (fun it => (it, ck)) ++
        (match l with | none => [] | some c => c.allEntries) ++
        (match r with | none => [] | some c => c.allEntries)

/-- Reduction equation for `SHTree.allEntries` in terms of `Option.elim`. -/
@[simp] theorem SHTree.allEntries_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').allEntries =
      items.map (fun it => (it, ck)) ++
        l.elim [] SHTree.allEntries ++ r'.elim [] SHTree.allEntries := by
  cases l <;> cases r' <;> rfl

/-- All items appearing anywhere in `t`. -/
@[expose] def SHTree.allItems (t : SHTree) : List SHItem :=
  t.allEntries.map Prod.fst

/-- All 1-based item pool indices appearing in `t`. -/
@[expose] def SHTree.itemIds (t : SHTree) : List ℕ :=
  t.allItems.map SHItem.id

/-- Reduction equation for `SHTree.allItems` in terms of `Option.elim`. -/
@[simp] theorem SHTree.allItems_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').allItems =
      items ++ l.elim [] SHTree.allItems ++ r'.elim [] SHTree.allItems := by
  simp only [SHTree.allItems, SHTree.allEntries_node, List.map_append, List.map_map]
  cases l <;> cases r' <;> simp [SHTree.allItems, Function.comp_def]

/-- Reduction equation for `SHTree.itemIds` in terms of `Option.elim`. -/
@[simp] theorem SHTree.itemIds_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').itemIds =
      items.map SHItem.id ++ l.elim [] SHTree.itemIds ++ r'.elim [] SHTree.itemIds := by
  simp only [SHTree.itemIds, SHTree.allItems_node, List.map_append]
  cases l <;> cases r' <;> simp [SHTree.itemIds]

/-- Total number of nodes in `t`. -/
@[expose] def SHTree.nodeCount : SHTree → ℕ
  | .node _ _ _ _ l r =>
      1 + (match l with | none => 0 | some c => c.nodeCount) +
        (match r with | none => 0 | some c => c.nodeCount)

/-- Reduction equation for `SHTree.nodeCount` in terms of `Option.elim`. -/
@[simp] theorem SHTree.nodeCount_node (id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').nodeCount =
      1 + l.elim 0 SHTree.nodeCount + r'.elim 0 SHTree.nodeCount := by
  cases l <;> cases r' <;> rfl

/-- Number of nodes of rank `k` in `t`. -/
@[expose] def SHTree.countRank (k : ℕ) : SHTree → ℕ
  | .node _ r _ _ l r' =>
      (if r = k then 1 else 0) +
        (match l with | none => 0 | some c => c.countRank k) +
        (match r' with | none => 0 | some c => c.countRank k)

/-- Reduction equation for `SHTree.countRank` in terms of `Option.elim`. -/
@[simp] theorem SHTree.countRank_node (k id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').countRank k =
      (if r = k then 1 else 0) +
        l.elim 0 (SHTree.countRank k) + r'.elim 0 (SHTree.countRank k) := by
  cases l <;> cases r' <;> rfl

/-- Sum of `itemPhi rt` across all items in `t`. -/
@[expose] def SHTree.itemPhiSum (rt : ℕ) : SHTree → ℚ
  | .node _ r _ items l r' =>
      (items.length : ℚ) * itemPhi rt r +
        (match l with | none => 0 | some c => c.itemPhiSum rt) +
        (match r' with | none => 0 | some c => c.itemPhiSum rt)

/-- Reduction equation for `SHTree.itemPhiSum` in terms of `Option.elim`. -/
@[simp] theorem SHTree.itemPhiSum_node (rt id r ck : ℕ) (items : List SHItem)
    (l r' : Option SHTree) :
    (SHTree.node id r ck items l r').itemPhiSum rt =
      (items.length : ℚ) * itemPhi rt r +
        l.elim 0 (SHTree.itemPhiSum rt) + r'.elim 0 (SHTree.itemPhiSum rt) := by
  cases l <;> cases r' <;> rfl

/-- Amortized tree potential combining item potential (`120`) and node credit (`30`). -/
@[expose] def SHTree.phi (rt : ℕ) (t : SHTree) : ℚ :=
  120 * t.itemPhiSum rt + 30 * (t.nodeCount : ℚ)

/-- Structural, heap-order, rank, and corruption invariants of a soft-heap tree relative to
rank threshold `rt` and parent lower bound `lb`. -/
inductive SHTree.Valid (rt : ℕ) : ℕ → SHTree → Prop where
  /-- Valid soft-heap tree node relative to lower bound `lb`. -/
  | node {lb id r ck : ℕ} {items : List SHItem} {l r' : Option SHTree} :
      items ≠ [] →
      items.length ≤ sizeCap rt r →
      lb ≤ ck →
      (∀ it ∈ items, it.origKey ≤ ck) →
      (r ≤ rt → ∀ it ∈ items, it.origKey = ck) →
      ((l.isSome ∨ r'.isSome) → targetSize rt r ≤ 2 * items.length) →
      (∀ c, l = some c → c.rank + 1 = r) →
      (∀ c, l = some c → SHTree.Valid rt ck c) →
      (∀ c, r' = some c → c.rank + 1 = r) →
      (∀ c, r' = some c → SHTree.Valid rt ck c) →
      SHTree.Valid rt lb (.node id r ck items l r')

theorem SHTree.Valid.items_ne {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    t.items ≠ [] :=
  match h with | .node h .. => h

theorem SHTree.Valid.cap {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    t.items.length ≤ sizeCap rt t.rank :=
  match h with | .node _ h .. => h

theorem SHTree.Valid.lb_le {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    lb ≤ t.ckey :=
  match h with | .node _ _ h .. => h

theorem SHTree.Valid.origKey_le {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    ∀ it ∈ t.items, it.origKey ≤ t.ckey :=
  match h with | .node _ _ _ h .. => h

theorem SHTree.Valid.rank_le_threshold {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    t.rank ≤ rt → ∀ it ∈ t.items, it.origKey = t.ckey :=
  match h with | .node _ _ _ _ h .. => h

theorem SHTree.Valid.half_full {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    (t.left.isSome ∨ t.right.isSome) → targetSize rt t.rank ≤ 2 * t.items.length :=
  match h with | .node _ _ _ _ _ h .. => h

theorem SHTree.Valid.left_valid {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    ∀ c, t.left = some c → c.rank + 1 = t.rank ∧ c.Valid rt t.ckey := by
  cases h with
  | node _ _ _ _ _ _ hl_rk hl_v _ _ => exact fun c hc => ⟨hl_rk c hc, hl_v c hc⟩

theorem SHTree.Valid.right_valid {rt lb : ℕ} {t : SHTree} (h : t.Valid rt lb) :
    ∀ c, t.right = some c → c.rank + 1 = t.rank ∧ c.Valid rt t.ckey := by
  cases h with
  | node _ _ _ _ _ _ _ _ hr_rk hr_v => exact fun c hc => ⟨hr_rk c hc, hr_v c hc⟩

/-- `rootId` is the head of `nodeIds`. -/
@[simp] theorem SHTree.rootId_mem_nodeIds : ∀ t : SHTree, t.rootId ∈ t.nodeIds
  | .node .. => by simp

/-- `itemPhiSum` is always non-negative. -/
theorem SHTree.itemPhiSum_nonneg (rt : ℕ) (t : SHTree) : 0 ≤ t.itemPhiSum rt := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    simp only [SHTree.itemPhiSum_node]
    have hL : 0 ≤ l.elim 0 (SHTree.itemPhiSum rt) := by
      cases l <;> [exact le_rfl; exact ihL _ rfl]
    have hR : 0 ≤ r'.elim 0 (SHTree.itemPhiSum rt) := by
      cases r' <;> [exact le_rfl; exact ihR _ rfl]
    have := itemPhi_nonneg rt r
    positivity

/-- `phi` is always non-negative. -/
theorem SHTree.phi_nonneg (rt : ℕ) (t : SHTree) : 0 ≤ t.phi rt := by
  have := t.itemPhiSum_nonneg rt
  dsimp only [SHTree.phi]
  positivity

private theorem SHTree.Valid.origKey_le_allEntries {rt lb : ℕ} {t : SHTree} (ht : t.Valid rt lb) :
    ∀ p ∈ t.allEntries, p.1.origKey ≤ p.2 := by
  induction t using SHTree.ind generalizing lb with
  | node id r ck items l r' ihL ihR =>
    rcases ht with ⟨_, _, _, hle, _, _, _, hl, _, hr⟩
    intro p hp
    simp only [SHTree.allEntries_node, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨it, hit, rfl⟩ | hL) | hR
    · exact hle it hit
    · cases l with | none => simp at hL | some c => exact ihL c rfl (hl c rfl) p hL
    · cases r' with | none => simp at hR | some c => exact ihR c rfl (hr c rfl) p hR

/-- Number of corrupted items in a valid tree is bounded by the rank-`> rt` node capacities. -/
private theorem SHTree.corrupted_le_sum_countRank {rt lb K : ℕ} {t : SHTree} (ht : t.Valid rt lb)
    (hK : ∀ r, 0 < t.countRank r → r ≤ K) :
    (t.allEntries.filter (fun p => decide (p.1.origKey < p.2))).length ≤
      ∑ k ∈ Finset.Icc (rt + 1) K, t.countRank k * sizeCap rt k := by
  induction t using SHTree.ind generalizing lb with
  | node id r ck items l r' ihL ihR =>
    rcases ht with ⟨_, hcap, _, _, hrt, _, _, hl, _, hr⟩
    have hrK : r ≤ K := hK r (by simp)
    have hroot : ((items.map (fun it => (it, ck))).filter
        (fun p => decide (p.1.origKey < p.2))).length ≤
        if rt + 1 ≤ r then sizeCap rt r else 0 := by
      split_ifs with hgt
      · exact Nat.le_trans (List.length_filter_le _ _) (by simpa using hcap)
      · simpa [List.filter_eq_nil_iff] using fun it hit => (hrt (by omega) it hit).ge
    have hchild (o : Option SHTree) (hv : ∀ c, o = some c → c.Valid rt ck)
        (ih : ∀ c, o = some c → c.Valid rt ck → (∀ k, 0 < c.countRank k → k ≤ K) →
          (c.allEntries.filter (fun p => decide (p.1.origKey < p.2))).length ≤
            ∑ k ∈ Finset.Icc (rt + 1) K, c.countRank k * sizeCap rt k)
        (hcnt : ∀ c, o = some c → ∀ k, 0 < c.countRank k → k ≤ K) :
        ((o.elim [] SHTree.allEntries).filter (fun p => decide (p.1.origKey < p.2))).length ≤
          ∑ k ∈ Finset.Icc (rt + 1) K, (o.elim 0 (SHTree.countRank k)) * sizeCap rt k := by
      cases o with
      | none => simp
      | some c => exact ih c rfl (hv c rfl) (hcnt c rfl)
    have hL_bound := hchild l hl (fun c hc => ihL c hc) fun c hc k hk =>
      hK k (by simp only [SHTree.countRank_node, hc, Option.elim_some]; omega)
    have hR_bound := hchild r' hr (fun c hc => ihR c hc) fun c hc k hk =>
      hK k (by simp only [SHTree.countRank_node, hc, Option.elim_some]; omega)
    have hsum_eq : ∑ k ∈ Finset.Icc (rt + 1) K,
        SHTree.countRank k (.node id r ck items l r') * sizeCap rt k =
        (if rt + 1 ≤ r then sizeCap rt r else 0) +
          (∑ k ∈ Finset.Icc (rt + 1) K, l.elim 0 (SHTree.countRank k) * sizeCap rt k) +
          (∑ k ∈ Finset.Icc (rt + 1) K, r'.elim 0 (SHTree.countRank k) * sizeCap rt k) := by
      simp only [SHTree.countRank_node, Nat.add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_Icc, hrK, and_true]
    simp only [SHTree.allEntries_node, List.filter_append, List.length_append]
    omega

/-- Credit carried by each root of rank `r` in the doubly-linked root list. -/
@[expose] def rootCredit (r : ℕ) : ℚ :=
  86 + 6 * (r : ℚ)

/-- Deficit potential stored on a non-leaf root whose item list dropped below `targetSize`. -/
@[expose] def popDeficit (rt : ℕ) (t : SHTree) : ℚ :=
  if t.left.isSome ∨ t.right.isSome then
    12 * ((targetSize rt t.rank - min t.items.length (targetSize rt t.rank) : ℕ) : ℚ)
  else 0

/-- Total soft-heap potential over the list of root trees under rank threshold `rt`. -/
@[expose] def totalPhi (rt : ℕ) (roots : List SHTree) : ℚ :=
  (roots.map (fun t => t.phi rt + rootCredit t.rank + popDeficit rt t)).sum

/-- `popDeficit` is always non-negative. -/
theorem popDeficit_nonneg (rt : ℕ) (t : SHTree) : 0 ≤ popDeficit rt t := by
  dsimp only [popDeficit]
  split_ifs <;> positivity

/-- `totalPhi` is always non-negative. -/
theorem totalPhi_nonneg (rt : ℕ) (roots : List SHTree) : 0 ≤ totalPhi rt roots := by
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
  have h2 : (0 : ℚ) ≤ rootCredit t.rank := by
    dsimp only [rootCredit]
    positivity
  linarith [t.phi_nonneg rt, popDeficit_nonneg rt t]

/-- All `(item, ckey)` pairs across all roots in `roots`. -/
@[expose] def forestEntries (roots : List SHTree) : List (SHItem × ℕ) :=
  roots.flatMap SHTree.allEntries

/-- All items across all roots in `roots`. -/
@[expose] def forestItems (roots : List SHTree) : List SHItem :=
  (forestEntries roots).map Prod.fst

/-- All 1-based node pool indices across all roots in `roots`. -/
@[expose] def forestNodeIds (roots : List SHTree) : List ℕ :=
  roots.flatMap SHTree.nodeIds

/-- All 1-based item pool indices across all roots in `roots`. -/
@[expose] def forestItemIds (roots : List SHTree) : List ℕ :=
  roots.flatMap SHTree.itemIds

/-- `forestEntries` of the empty forest is empty. -/
@[simp] theorem forestEntries_nil : forestEntries [] = [] := rfl

/-- `forestEntries` of `t :: ts` splits into `t` and `ts`. -/
@[simp] theorem forestEntries_cons (t : SHTree) (ts : List SHTree) :
    forestEntries (t :: ts) = t.allEntries ++ forestEntries ts := List.flatMap_cons ..

/-- `forestEntries` distributes over list append. -/
@[simp] theorem forestEntries_append (xs ys : List SHTree) :
    forestEntries (xs ++ ys) = forestEntries xs ++ forestEntries ys := List.flatMap_append ..

/-- `forestItems` of the empty forest is empty. -/
@[simp] theorem forestItems_nil : forestItems [] = [] := rfl

/-- `forestItems` of `t :: ts` splits into `t` and `ts`. -/
@[simp] theorem forestItems_cons (t : SHTree) (ts : List SHTree) :
    forestItems (t :: ts) = t.allItems ++ forestItems ts := by
  simp [forestItems, SHTree.allItems]

/-- `forestItems` distributes over list append. -/
@[simp] theorem forestItems_append (xs ys : List SHTree) :
    forestItems (xs ++ ys) = forestItems xs ++ forestItems ys := by
  simp [forestItems]

/-- `forestNodeIds` of the empty forest is empty. -/
@[simp] theorem forestNodeIds_nil : forestNodeIds [] = [] := rfl

/-- `forestNodeIds` of `t :: ts` splits into `t` and `ts`. -/
@[simp] theorem forestNodeIds_cons (t : SHTree) (ts : List SHTree) :
    forestNodeIds (t :: ts) = t.nodeIds ++ forestNodeIds ts := List.flatMap_cons ..

/-- `forestNodeIds` distributes over list append. -/
@[simp] theorem forestNodeIds_append (xs ys : List SHTree) :
    forestNodeIds (xs ++ ys) = forestNodeIds xs ++ forestNodeIds ys := List.flatMap_append ..

/-- `forestItemIds` of the empty forest is empty. -/
@[simp] theorem forestItemIds_nil : forestItemIds [] = [] := rfl

/-- `forestItemIds` of `t :: ts` splits into `t` and `ts`. -/
@[simp] theorem forestItemIds_cons (t : SHTree) (ts : List SHTree) :
    forestItemIds (t :: ts) = t.itemIds ++ forestItemIds ts := List.flatMap_cons ..

/-- `forestItemIds` distributes over list append. -/
@[simp] theorem forestItemIds_append (xs ys : List SHTree) :
    forestItemIds (xs ++ ys) = forestItemIds xs ++ forestItemIds ys := List.flatMap_append ..

/-- Cells belonging to the soft-heap pool slice anchored at `(ic₀, nc₀)` with capacities
`(maxItems, maxNodes)`. -/
@[expose] def InSHPool (ic₀ nc₀ maxItems maxNodes : ℕ) (h : SHHandle) (a : ℕ) :
    Prop :=
  (h.itemBase + 3 * (ic₀ + 1) ≤ a ∧ a < h.itemBase + 3 * (maxItems + 1)) ∨
  (h.nodeBase + 12 * (nc₀ + 1) ≤ a ∧ a < h.nodeBase + 12 * (maxNodes + 1))

/-- Singly-linked item-pool list representation from `head` to `tail`. -/
@[expose] def ItemListRep (itemBase : ℕ) (mem : ℕ → ℕ) (head tail : ℕ) : List SHItem → Prop
  | [] => head = 0 ∧ tail = 0
  | [it] =>
      head = it.id ∧ tail = it.id ∧ it.id ≠ 0 ∧
      mem (itemBase + 3 * it.id) = it.val ∧
      mem (itemBase + 3 * it.id + 1) = it.origKey ∧
      mem (itemBase + 3 * it.id + 2) = 0
  | it :: it2 :: rest =>
      head = it.id ∧ it.id ≠ 0 ∧
      mem (itemBase + 3 * it.id) = it.val ∧
      mem (itemBase + 3 * it.id + 1) = it.origKey ∧
      mem (itemBase + 3 * it.id + 2) = it2.id ∧
      ItemListRep itemBase mem it2.id tail (it2 :: rest)

/-- Item list representation depends only on cells `itemBase + 3 * it.id + {0, 1, 2}` for
`it ∈ items`. -/
theorem ItemListRep.congr {itemBase : ℕ} {mem₁ mem₂ : ℕ → ℕ} {head tail : ℕ}
    {items : List SHItem}
    (hagree : ∀ it ∈ items, ∀ j < 3, mem₁ (itemBase + 3 * it.id + j) =
      mem₂ (itemBase + 3 * it.id + j))
    (hrep : ItemListRep itemBase mem₁ head tail items) :
    ItemListRep itemBase mem₂ head tail items := by
  induction items generalizing head with
  | nil => exact hrep
  | cons it rest ih =>
    have h0 := hagree it List.mem_cons_self
    cases rest with
    | nil =>
      rcases hrep with ⟨hh, ht, hid, r0, r1, r2⟩
      exact ⟨hh, ht, hid, (Nat.add_zero _ ▸ h0 0 (by decide)).symm.trans r0,
        (h0 1 (by decide)).symm.trans r1, (h0 2 (by decide)).symm.trans r2⟩
    | cons it2 rest2 =>
      rcases hrep with ⟨hh, hid, r0, r1, r2, htail⟩
      exact ⟨hh, hid, (Nat.add_zero _ ▸ h0 0 (by decide)).symm.trans r0,
        (h0 1 (by decide)).symm.trans r1, (h0 2 (by decide)).symm.trans r2,
        ih (fun x hx => hagree x (List.mem_cons_of_mem _ hx)) htail⟩

/-- If `xs ≠ []`, `tail` equals `it.id` for some `it ∈ xs`. -/
theorem ItemListRep.tail_mem {itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ}
    {xs : List SHItem} (hne : xs ≠ []) (h : ItemListRep itemBase mem head tail xs) :
    ∃ it ∈ xs, tail = it.id ∧ it.id ≠ 0 := by
  induction xs generalizing head with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      rcases h with ⟨_, ht, hid, _⟩
      exact ⟨x, List.mem_cons_self, ht, hid⟩
    | cons x2 rest2 =>
      rcases h with ⟨_, _, _, _, _, hrest⟩
      rcases ih (List.cons_ne_nil _ _) hrest with ⟨it, hit, htail, hid⟩
      exact ⟨it, List.mem_cons_of_mem _ hit, htail, hid⟩

/-- Head of a non-empty `ItemListRep` cannot be `0`. -/
theorem ItemListRep.head_ne_zero {itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ}
    {xs : List SHItem} (hne : xs ≠ []) (h : ItemListRep itemBase mem head tail xs) :
    head ≠ 0 := by
  rcases xs with _ | ⟨x, _ | ⟨x2, rest2⟩⟩
  · contradiction
  · exact h.1 ▸ h.2.2.1
  · exact h.1 ▸ h.2.1

/-- Empty list iff `head = 0` in `ItemListRep`. -/
theorem ItemListRep.head_eq_zero_iff {itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ}
    {xs : List SHItem} (h : ItemListRep itemBase mem head tail xs) :
    head = 0 ↔ xs = [] :=
  ⟨fun hz => by_contra fun hne => h.head_ne_zero hne hz, fun h0 => (h0 ▸ h).1⟩

/-- Appending a non-empty list onto `ItemListRep` updates either `head` (if empty) or
`curTail.nextItem` (`+2`), provided item IDs do not alias. -/
theorem ItemListRep.append {itemBase : ℕ} {mem : ℕ → ℕ} {h₁ t₁ h₂ t₂ : ℕ}
    {xs ys : List SHItem} (hy : ys ≠ [])
    (hnodup : (xs.map SHItem.id).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, x.id ≠ y.id)
    (hx_rep : ItemListRep itemBase mem h₁ t₁ xs)
    (hy_rep : ItemListRep itemBase mem h₂ t₂ ys) :
    let mem' := if h₁ = 0 then mem else Function.update mem (itemBase + 3 * t₁ + 2) h₂
    let h' := if h₁ = 0 then h₂ else h₁
    ItemListRep itemBase mem' h' t₂ (xs ++ ys) := by
  induction xs generalizing h₁ with
  | nil =>
    rcases hx_rep with ⟨rfl, _⟩
    simp [hy_rep]
  | cons x rest ih =>
    cases rest with
    | nil =>
      rcases hx_rep with ⟨rfl, rfl, hx_id, h0, h1, _⟩
      simp only [hx_id, ↓reduceIte, List.cons_append, List.nil_append]
      cases ys with
      | nil => contradiction
      | cons y ys' =>
        have hhd_y : h₂ = y.id := by cases ys' <;> exact hy_rep.1
        refine ⟨rfl, hx_id, (Function.update_of_ne (by omega) _ _).trans h0,
          (Function.update_of_ne (by omega) _ _).trans h1,
          (Function.update_self _ _ _).trans hhd_y, hhd_y ▸ ItemListRep.congr (fun z hz j hj => ?_)
            hy_rep⟩
        have hzx : x.id ≠ z.id := hdisj x List.mem_cons_self z hz
        exact (Function.update_of_ne (by omega) _ _).symm
    | cons x2 rest2 =>
      rcases hx_rep with ⟨rfl, hx_id, h0, h1, h2, hrest⟩
      have hx2_ne : x2.id ≠ 0 := hrest.head_ne_zero (List.cons_ne_nil _ _)
      obtain ⟨it_t, hit_t, htail_eq, _⟩ := ItemListRep.tail_mem (List.cons_ne_nil _ _) hrest
      obtain ⟨hx_not, hnd'⟩ := List.nodup_cons.mp (List.map_cons ▸ hnodup)
      have hx_ne_t₁ : x.id ≠ t₁ := fun heq =>
        hx_not (heq ▸ htail_eq ▸ List.mem_map_of_mem hit_t)
      have hih := ih hnd' (fun a ha => hdisj a (List.mem_cons_of_mem _ ha)) hrest
      simp only [hx_id, hx2_ne, ↓reduceIte, List.cons_append] at hih ⊢
      exact ⟨rfl, hx_id, (Function.update_of_ne (by omega) _ _).trans h0,
        (Function.update_of_ne (by omega) _ _).trans h1,
        (Function.update_of_ne (by omega) _ _).trans h2, hih⟩

/-- Popping the head of a non-empty `ItemListRep` matches `extractPopItem`. -/
theorem ItemListRep.pop {itemBase : ℕ} {mem : ℕ → ℕ} {head tail : ℕ} {it : SHItem}
    {rest : List SHItem} (h : ItemListRep itemBase mem head tail (it :: rest)) :
    head = it.id ∧
    mem (itemBase + 3 * it.id) = it.val ∧
    mem (itemBase + 3 * it.id + 1) = it.origKey ∧
    let nxt := mem (itemBase + 3 * it.id + 2)
    ItemListRep itemBase mem nxt (if nxt = 0 then 0 else tail) rest := by
  cases rest with
  | nil =>
    rcases h with ⟨hh, ht, hid, h0, h1, h2⟩
    exact ⟨hh, h0, h1, by simp [ItemListRep, h2]⟩
  | cons it2 rest2 =>
    rcases h with ⟨hh, hid, h0, h1, h2, htail⟩
    have h2_ne : it2.id ≠ 0 := htail.head_ne_zero (List.cons_ne_nil _ _)
    exact ⟨hh, h0, h1, by simpa [h2, h2_ne] using htail⟩

/-- Soft-heap node and subtree fields in memory (offsets `+0..+7` plus item pool; offsets `+8..+11`
are managed separately for parent links during `defill` and root links in `RootListRep`). -/
inductive TreeMemRep (rt itemBase nodeBase : ℕ) (mem : ℕ → ℕ) : SHTree → Prop where
  /-- Valid in-memory node representation (`+0..+7` and linked item list). -/
  | node {id r ck : ℕ} {items : List SHItem} {l r' : Option SHTree} :
      id ≠ 0 →
      mem (nodeBase + 12 * id) = ck →
      mem (nodeBase + 12 * id + 1) = r →
      mem (nodeBase + 12 * id + 2) = targetSize rt r →
      mem (nodeBase + 12 * id + 3) = items.length →
      ItemListRep itemBase mem (mem (nodeBase + 12 * id + 4)) (mem (nodeBase + 12 * id + 5))
        items →
      mem (nodeBase + 12 * id + 6) = l.elim 0 SHTree.rootId →
      mem (nodeBase + 12 * id + 7) = r'.elim 0 SHTree.rootId →
      (∀ c, l = some c → TreeMemRep rt itemBase nodeBase mem c) →
      (∀ c, r' = some c → TreeMemRep rt itemBase nodeBase mem c) →
      TreeMemRep rt itemBase nodeBase mem (.node id r ck items l r')

theorem TreeMemRep.rootId_ne {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) : t.rootId ≠ 0 :=
  match h with | .node h .. => h

theorem TreeMemRep.ckey_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId) = t.ckey :=
  match h with | .node _ h .. => h

theorem TreeMemRep.rank_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId + 1) = t.rank :=
  match h with | .node _ _ h .. => h

theorem TreeMemRep.target_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId + 2) = targetSize rt t.rank :=
  match h with | .node _ _ _ h .. => h

theorem TreeMemRep.size_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId + 3) = t.items.length :=
  match h with | .node _ _ _ _ h .. => h

theorem TreeMemRep.items_rep {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    ItemListRep itemBase mem (mem (nodeBase + 12 * t.rootId + 4))
      (mem (nodeBase + 12 * t.rootId + 5)) t.items :=
  match h with | .node _ _ _ _ _ h .. => h

theorem TreeMemRep.left_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId + 6) = t.left.elim 0 SHTree.rootId :=
  match h with | .node _ _ _ _ _ _ h .. => h

theorem TreeMemRep.right_eq {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    mem (nodeBase + 12 * t.rootId + 7) = t.right.elim 0 SHTree.rootId :=
  match h with | .node _ _ _ _ _ _ _ h .. => h

theorem TreeMemRep.left_mem {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    ∀ c, t.left = some c → TreeMemRep rt itemBase nodeBase mem c :=
  match h with | .node _ _ _ _ _ _ _ _ h _ => h

theorem TreeMemRep.right_mem {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (h : TreeMemRep rt itemBase nodeBase mem t) :
    ∀ c, t.right = some c → TreeMemRep rt itemBase nodeBase mem c :=
  match h with | .node _ _ _ _ _ _ _ _ _ h => h

/-- `TreeMemRep` depends only on node offsets `+0..+7` for `id ∈ t.nodeIds` and item offsets
`+0..+2` for `it ∈ t.allItems`. -/
theorem TreeMemRep.congr {rt itemBase nodeBase : ℕ} {mem₁ mem₂ : ℕ → ℕ} {t : SHTree}
    (hnode : ∀ id ∈ t.nodeIds, ∀ j < 8, mem₁ (nodeBase + 12 * id + j) =
      mem₂ (nodeBase + 12 * id + j))
    (hitem : ∀ it ∈ t.allItems, ∀ j < 3, mem₁ (itemBase + 3 * it.id + j) =
      mem₂ (itemBase + 3 * it.id + j))
    (hrep : TreeMemRep rt itemBase nodeBase mem₁ t) :
    TreeMemRep rt itemBase nodeBase mem₂ t := by
  induction t using SHTree.ind with
  | node id r ck items l r' ihL ihR =>
    rcases hrep with ⟨hid, h0, h1, h2, h3, h45, h6, h7, hl, hr⟩
    have hn := hnode id (by simp)
    have hi : ItemListRep itemBase mem₂ (mem₂ (nodeBase + 12 * id + 4))
        (mem₂ (nodeBase + 12 * id + 5)) items := by
      rw [← hn 4 (by decide), ← hn 5 (by decide)]
      exact ItemListRep.congr (fun it hit => hitem it (by simp [hit])) h45
    exact .node hid ((Nat.add_zero _ ▸ hn 0 (by decide)).symm.trans h0)
      ((hn 1 (by decide)).symm.trans h1) ((hn 2 (by decide)).symm.trans h2)
      ((hn 3 (by decide)).symm.trans h3) hi ((hn 6 (by decide)).symm.trans h6)
      ((hn 7 (by decide)).symm.trans h7)
      (fun c hc => ihL c hc (fun nid hnid => hnode nid (by simp [hc, hnid]))
        (fun it hit => hitem it (by simp [hc, hit])) (hl c hc))
      (fun c hc => ihR c hc (fun nid hnid => hnode nid (by simp [hc, hnid]))
        (fun it hit => hitem it (by simp [hc, hit])) (hr c hc))

/-- Suffix-minimum root selector breaking ties to the front (`t.ckey ≤ sm.ckey`), matching
`updateSuffixMinStep` and `shInsertLinkRoot`. -/
@[expose] def suffixMinTree : List SHTree → Option SHTree
  | [] => none
  | [t] => some t
  | t :: rest =>
      match suffixMinTree rest with
      | none => some t
      | some sm => if t.ckey ≤ sm.ckey then some t else some sm

/-- `suffixMinTree` returns a member of `roots` with minimum `ckey` whenever `roots ≠ []`. -/
theorem suffixMinTree_spec (roots : List SHTree) :
    match suffixMinTree roots with
    | none => roots = []
    | some sm => sm ∈ roots ∧ ∀ t ∈ roots, sm.ckey ≤ t.ckey := by
  induction roots with
  | nil => simp [suffixMinTree]
  | cons t rest ih =>
    cases rest with
    | nil => simp [suffixMinTree]
    | cons t2 rest2 =>
      simp only [suffixMinTree]
      cases hsm : suffixMinTree (t2 :: rest2) with
      | none => simp [hsm] at ih
      | some sm =>
        rw [hsm] at ih
        rcases ih with ⟨hmem, hmin⟩
        dsimp only
        split_ifs with hle
        · exact ⟨by simp, fun u hu =>
            (List.mem_cons.mp hu).elim (fun h => h ▸ le_rfl) fun hu' => hle.trans (hmin u hu')⟩
        · exact ⟨by simp [hmem], fun u hu =>
            (List.mem_cons.mp hu).elim (fun h => h ▸ Nat.le_of_not_ge hle) (hmin u)⟩

/-- On any non-empty root list `t :: rest`, `suffixMinTree` selects a minimum-`ckey` member. -/
theorem suffixMinTree_cons_exists (t : SHTree) (rest : List SHTree) :
    ∃ sm, suffixMinTree (t :: rest) = some sm ∧ sm ∈ t :: rest ∧
      ∀ u ∈ t :: rest, sm.ckey ≤ u.ckey := by
  have h := suffixMinTree_spec (t :: rest)
  cases hs : suffixMinTree (t :: rest) with
  | none => simp [hs] at h
  | some sm => exact ⟨sm, rfl, by simpa [hs] using h⟩

/-- Doubly-linked root-list links (`+9 prevRoot`, `+10 nextRoot`, `+11 suffixMin`) with strictly
increasing ranks. -/
@[expose] def RootListRep (nodeBase : ℕ) (mem : ℕ → ℕ) (prev : ℕ) : List SHTree → Prop
  | [] => True
  | t :: rest =>
      (∀ u ∈ rest, t.rank < u.rank) ∧
      mem (nodeBase + 12 * t.rootId + 9) = prev ∧
      mem (nodeBase + 12 * t.rootId + 10) = rest.head?.elim 0 SHTree.rootId ∧
      mem (nodeBase + 12 * t.rootId + 11) =
        (suffixMinTree (t :: rest)).elim 0 SHTree.rootId ∧
      RootListRep nodeBase mem t.rootId rest

/-- Framing lemma for `RootListRep`: if `mem₁` and `mem₂` agree on `{9, 10, 11}` of every root
in `roots`, then `RootListRep` is preserved. -/
theorem RootListRep.congr {nodeBase : ℕ} {mem₁ mem₂ : ℕ → ℕ} {prev : ℕ}
    {roots : List SHTree}
    (hagree : ∀ t ∈ roots, ∀ j, j = 9 ∨ j = 10 ∨ j = 11 →
      mem₁ (nodeBase + 12 * t.rootId + j) = mem₂ (nodeBase + 12 * t.rootId + j))
    (hrep : RootListRep nodeBase mem₁ prev roots) :
    RootListRep nodeBase mem₂ prev roots := by
  induction roots generalizing prev with
  | nil => trivial
  | cons t rest ih =>
    rcases hrep with ⟨hrank, h9, h10, h11, hrest⟩
    exact ⟨hrank, (hagree t List.mem_cons_self 9 (.inl rfl)).symm.trans h9,
      (hagree t List.mem_cons_self 10 (.inr (.inl rfl))).symm.trans h10,
      (hagree t List.mem_cons_self 11 (.inr (.inr rfl))).symm.trans h11,
      ih (fun u hu => hagree u (List.mem_cons_of_mem _ hu)) hrest⟩

private theorem option_rootId_ne_zero_iff {o : Option SHTree}
    (h : ∀ c, o = some c → c.rootId ≠ 0) : o.elim 0 SHTree.rootId ≠ 0 ↔ o.isSome := by
  cases o with
  | none => simp
  | some c => simp [h c rfl]

theorem TreeMemRep.hasChild_iff {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (ht : TreeMemRep rt itemBase nodeBase mem t) :
    (t.left.elim 0 SHTree.rootId ≠ 0 ∨ t.right.elim 0 SHTree.rootId ≠ 0) ↔
      (t.left.isSome ∨ t.right.isSome) :=
  or_congr (option_rootId_ne_zero_iff fun c hc => (ht.left_mem c hc).rootId_ne)
    (option_rootId_ne_zero_iff fun c hc => (ht.right_mem c hc).rootId_ne)

/-- Both child pointer slots of `t` are zero iff `t` is a leaf. -/
theorem TreeMemRep.isLeaf_iff {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (ht : TreeMemRep rt itemBase nodeBase mem t) :
    (t.left.elim 0 SHTree.rootId = 0 ∧ t.right.elim 0 SHTree.rootId = 0) ↔
      ¬ (t.left.isSome ∨ t.right.isSome) := by
  rw [← ht.hasChild_iff, not_or, not_ne_iff, not_ne_iff]

/-- A node cell `(id, j)` (`j < 12`) is unchanged across any node-only write frame `P` that
avoids `(id, j)`. -/
theorem node_cell_eq_of_mod {nodeBase id j : ℕ} {m₁ m₂ : ℕ → ℕ} {P : ℕ → ℕ → Prop}
    (hmod : ∀ a, m₂ a ≠ m₁ a → ∃ id' j', P id' j' ∧ j' < 12 ∧ a = nodeBase + 12 * id' + j')
    (hj : j < 12) (hnot : ¬ P id j) :
    m₂ (nodeBase + 12 * id + j) = m₁ (nodeBase + 12 * id + j) := by
  by_contra hne
  obtain ⟨id', j', hP, hj', heq⟩ := hmod _ hne
  obtain ⟨rfl, rfl⟩ : id = id' ∧ j = j' := by omega
  exact hnot hP

/-- Lift `TreeMemRep` across a write frame `S` disjoint from `t`'s node cells (`+0..+7`) and
item cells (`+0..+2`). -/
theorem TreeMemRep.of_mod_disjoint {rt itemBase nodeBase : ℕ} {m₁ m₂ : ℕ → ℕ}
    {t : SHTree} {S : Set ℕ}
    (hmod : ∀ a, m₂ a ≠ m₁ a → a ∈ S)
    (hnode : ∀ id ∈ t.nodeIds, ∀ j < 8, nodeBase + 12 * id + j ∉ S)
    (hitem : ∀ it ∈ t.allItems, ∀ k < 3, itemBase + 3 * it.id + k ∉ S)
    (hrep : TreeMemRep rt itemBase nodeBase m₁ t) :
    TreeMemRep rt itemBase nodeBase m₂ t :=
  TreeMemRep.congr
    (fun id hid j hj => by_contra fun h => hnode id hid j hj (hmod _ (Ne.symm h)))
    (fun it hit k hk => by_contra fun h => hitem it hit k hk (hmod _ (Ne.symm h))) hrep

/-- Lift `TreeMemRep` across node-only writes in the disjoint node pool avoiding `t`'s `+0..+7`
fields. -/
theorem TreeMemRep.of_mod_nodes {rt itemBase nodeBase maxItems maxNodes : ℕ}
    {m₁ m₂ : ℕ → ℕ} {t : SHTree} {P : ℕ → ℕ → Prop}
    (hdisj : itemBase + 3 * (maxItems + 1) ≤ nodeBase ∨
      nodeBase + 12 * (maxNodes + 1) ≤ itemBase)
    (hmod : ∀ a, m₂ a ≠ m₁ a →
      ∃ id' j', P id' j' ∧ id' ≤ maxNodes ∧ j' < 12 ∧ a = nodeBase + 12 * id' + j')
    (hnode : ∀ id ∈ t.nodeIds, ∀ j < 8, ¬ P id j)
    (hitem : ∀ it ∈ t.allItems, it.id ≤ maxItems)
    (hrep : TreeMemRep rt itemBase nodeBase m₁ t) :
    TreeMemRep rt itemBase nodeBase m₂ t :=
  TreeMemRep.congr
    (fun id hid j hj =>
      (node_cell_eq_of_mod
        (fun a ha => match hmod a ha with | ⟨id', j', hP, _, hj', he⟩ => ⟨id', j', hP, hj', he⟩)
        (by omega) (hnode id hid j hj)).symm)
    (fun it hit k hk => by_contra fun hne => by
      obtain ⟨id', j', _, hid', hj', heq⟩ := hmod _ (Ne.symm hne)
      have := hitem it hit
      rcases hdisj with hd | hd <;> omega) hrep

/-- Lift `RootListRep` across writes preserving root-list link offsets (`+9..+11`). -/
theorem RootListRep.of_nonLinks {nodeBase maxNodes prev : ℕ} {m₁ m₂ : ℕ → ℕ}
    {roots : List SHTree}
    (hlink : ∀ id ≤ maxNodes, ∀ j, 9 ≤ j → j < 12 →
      m₂ (nodeBase + 12 * id + j) = m₁ (nodeBase + 12 * id + j))
    (hrng : ∀ t ∈ roots, t.rootId ≤ maxNodes)
    (hrep : RootListRep nodeBase m₁ prev roots) :
    RootListRep nodeBase m₂ prev roots :=
  RootListRep.congr (fun t ht j hj =>
    (hlink t.rootId (hrng t ht) j (by omega) (by omega)).symm) hrep

/-- Lift `RootListRep` across node-only writes avoiding `{9, 10, 11}` of every root in `roots`. -/
theorem RootListRep.of_mod_nodes {nodeBase prev : ℕ} {m₁ m₂ : ℕ → ℕ}
    {roots : List SHTree} {P : ℕ → ℕ → Prop}
    (hmod : ∀ a, m₂ a ≠ m₁ a → ∃ id' j', P id' j' ∧ j' < 12 ∧ a = nodeBase + 12 * id' + j')
    (hnot : ∀ t ∈ roots, ∀ j, 9 ≤ j → j < 12 → ¬ P t.rootId j)
    (hrep : RootListRep nodeBase m₁ prev roots) :
    RootListRep nodeBase m₂ prev roots :=
  RootListRep.congr (fun t ht j hj =>
    (node_cell_eq_of_mod hmod (by omega) (hnot t ht j (by omega) (by omega))).symm) hrep

/-- Complete invariant for a dynamic soft heap operating in a pool slice `(ic₀, nc₀)` up to
capacities `(maxItems, maxNodes)` with amortized root list `roots` and rank birth counts
`created`. -/
structure SHInv (w ic₀ nc₀ maxItems maxNodes : ℕ) (h : SHHandle)
    (roots : List SHTree) (created : ℕ → ℕ) (s : Memory.State) : Prop where
  /-- Word size at least 17 bits (`Fits w 16`). -/
  fits16 : Fits w 16
  /-- Well-formed memory state. -/
  wf : Memory.WellFormed w s
  /-- Initial item floor. -/
  ic_le : ic₀ ≤ h.itemCount
  /-- Item capacity bound. -/
  ic_max : h.itemCount ≤ maxItems
  /-- Initial node floor. -/
  nc_le : nc₀ ≤ h.nodeCount
  /-- Node capacity bound. -/
  nc_max : h.nodeCount ≤ maxNodes
  /-- Guaranteed node pool headroom for `2 * (maxItems - ic₀)` allocated nodes. -/
  pool_cap : nc₀ + 2 * (maxItems - ic₀) ≤ maxNodes
  /-- Binomial forest bound `(nodeCount - nc₀) + roots.length ≤ 2 * (itemCount - ic₀)`. -/
  nc_roots_le : (h.nodeCount - nc₀) + roots.length ≤ 2 * (h.itemCount - ic₀)
  /-- Item pool lies below `s.frontier`. -/
  item_pool_lt : h.itemBase + 3 * (maxItems + 1) ≤ s.frontier
  /-- Node pool lies below `s.frontier`. -/
  node_pool_lt : h.nodeBase + 12 * (maxNodes + 1) ≤ s.frontier
  /-- Item and node pools are disjoint. -/
  pools_disj : h.itemBase + 3 * (maxItems + 1) ≤ h.nodeBase ∨
    h.nodeBase + 12 * (maxNodes + 1) ≤ h.itemBase
  /-- `defill` fuel fits in a machine word. -/
  fits_fuel : Fits w (shFuelBound h.rankThreshold maxItems)
  /-- All live node IDs are distinct. -/
  nodeIds_nodup : (forestNodeIds roots).Nodup
  /-- All live node IDs lie in `(nc₀, h.nodeCount]`. -/
  nodeIds_range : ∀ id ∈ forestNodeIds roots, nc₀ < id ∧ id ≤ h.nodeCount
  /-- All live item IDs are distinct. -/
  itemIds_nodup : (forestItemIds roots).Nodup
  /-- All live item IDs lie in `(ic₀, h.itemCount]`. -/
  itemIds_range : ∀ id ∈ forestItemIds roots, ic₀ < id ∧ id ≤ h.itemCount
  /-- Deallocated nodes in `(nc₀, h.nodeCount]` have `head = 0` so `shCollectCorrupted`
  skips them. -/
  dead_nodes_empty : ∀ idx, nc₀ < idx → idx ≤ h.nodeCount →
    idx ∉ forestNodeIds roots → s.mem (h.nodeBase + 12 * idx + 4) = 0
  /-- All root trees satisfy `SHTree.Valid h.rankThreshold 0`. -/
  trees_valid : ∀ t ∈ roots, t.Valid h.rankThreshold 0
  /-- All root trees match memory offsets `+0..+7`. -/
  trees_mem : ∀ t ∈ roots, TreeMemRep h.rankThreshold h.itemBase h.nodeBase s.mem t
  /-- Root list pointers and suffix minima match `roots`. -/
  rootList : RootListRep h.nodeBase s.mem 0 roots
  /-- Handle `firstRoot` equals head of `roots` (or `0` when empty). -/
  firstRoot_eq : h.firstRoot = roots.head?.elim 0 SHTree.rootId
  /-- `created 0` equals total items inserted since `ic₀`. -/
  created_zero : created 0 = h.itemCount - ic₀
  /-- Amortized birth inequality across ranks. -/
  created_step : ∀ k, 2 * created (k + 1) +
    roots.countP (fun t => decide (t.rank = k)) ≤ created k
  /-- Total live nodes at rank `k` are bounded by `created k`. -/
  live_rank_le : ∀ k, (roots.map (SHTree.countRank k)).sum ≤ created k
  /-- Root ranks are bounded by `h.nodeCount - nc₀`. -/
  rank_le : ∀ t ∈ roots, t.rank ≤ h.nodeCount - nc₀

/-- Potential of an empty soft-heap root list is `0`. -/
@[simp] theorem totalPhi_nil (rt : ℕ) : totalPhi rt [] = 0 := by
  simp [totalPhi]

/-- Potential of `t :: ts` splits into root `t` and tail `ts`. -/
@[simp] theorem totalPhi_cons (rt : ℕ) (t : SHTree) (ts : List SHTree) :
    totalPhi rt (t :: ts) = t.phi rt + rootCredit t.rank + popDeficit rt t + totalPhi rt ts := by
  simp [totalPhi]

/-- Potential distributes over list append. -/
@[simp] theorem totalPhi_append (rt : ℕ) (xs ys : List SHTree) :
    totalPhi rt (xs ++ ys) = totalPhi rt xs + totalPhi rt ys := by
  simp [totalPhi, List.map_append, List.sum_append]

/-- Empty initial Soft Heap invariant at handle
`⟨itemBase, nodeBase, 0, ic₀, nc₀, rankThreshold⟩`. -/
theorem shInit_inv {w itemBase nodeBase ic₀ nc₀ maxItems maxNodes rankThreshold : ℕ}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hic : ic₀ ≤ maxItems) (hcap : nc₀ + 2 * (maxItems - ic₀) ≤ maxNodes)
    (hi_lt : itemBase + 3 * (maxItems + 1) ≤ s.frontier)
    (hn_lt : nodeBase + 12 * (maxNodes + 1) ≤ s.frontier)
    (hdisj : itemBase + 3 * (maxItems + 1) ≤ nodeBase ∨
      nodeBase + 12 * (maxNodes + 1) ≤ itemBase)
    (hfuel : Fits w (shFuelBound rankThreshold maxItems)) :
    SHInv w ic₀ nc₀ maxItems maxNodes
      ⟨itemBase, nodeBase, 0, ic₀, nc₀, rankThreshold⟩ [] (fun _ => 0) s := by
  refine ⟨h16, hwf, le_rfl, hic, le_rfl, by dsimp; omega, hcap, by simp, hi_lt, hn_lt, hdisj,
    hfuel, by simp [forestNodeIds], fun _ h => by simp [forestNodeIds] at h,
    by simp [forestItemIds], fun _ h => by simp [forestItemIds] at h,
    fun idx h1 h2 => absurd h1 (by dsimp at h2; omega),
    fun _ h => by simp at h, fun _ h => by simp at h, trivial, rfl,
    by simp, fun _ => by simp, fun _ => by simp, fun _ h => by simp at h⟩

/-- Pool allocator specification returning disjoint `(itemBase, nodeBase)` blocks below the
updated frontier at exact cost `2`. -/
theorem allocPool_spec {w maxItems maxNodes : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 3 * (maxItems + 1) + 12 * (maxNodes + 1) + 16)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (allocPool maxItems maxNodes)) ∧
    memoryCost (allocPool maxItems maxNodes) s = 2 ∧
    let res := (Memory.spec 0).clientResult s (allocPool maxItems maxNodes)
    let s' := (Memory.spec 0).clientState s (allocPool maxItems maxNodes)
    res.1 = s.frontier ∧
    res.2 = s.frontier + 3 * (maxItems + 1) ∧
    s'.frontier = s.frontier + 3 * (maxItems + 1) + 12 * (maxNodes + 1) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    Memory.WellFormed w s' := by
  have hm : memoryCost (allocPool maxItems maxNodes) s = 2 := by
    rw [allocPool_eq]
    prog_cost
  have hft : Memory.FramedTriple w s (allocPool maxItems maxNodes) 2 ∅
      fun res s' =>
        res.1 = s.frontier ∧ res.2 = s.frontier + 3 * (maxItems + 1) ∧
        s'.frontier = s.frontier + 3 * (maxItems + 1) + 12 * (maxNodes + 1) ∧
        ∀ a < s.frontier, s'.mem a = s.mem a := by
    rw [allocPool_eq]
    framed_triple
  obtain ⟨hv, -, -, h1, h2, hfr, hmem⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hm, h1, h2, hfr, hmem, wellFormed_clientState hwf hv⟩

theorem mem_forestNodeIds {t : SHTree} {roots : List SHTree} (ht : t ∈ roots)
    {id : ℕ} (hid : id ∈ t.nodeIds) : id ∈ forestNodeIds roots :=
  List.mem_flatMap.mpr ⟨t, ht, hid⟩

theorem mem_forestItemIds {t : SHTree} {roots : List SHTree} (ht : t ∈ roots)
    {it : SHItem} (hit : it ∈ t.allItems) : it.id ∈ forestItemIds roots :=
  List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hit⟩

theorem nodeIds_sub_mid (pre : List SHTree) (t : SHTree) (suf : List SHTree) :
    t.nodeIds.Sublist (forestNodeIds (pre ++ [t] ++ suf)) := by
  simp only [forestNodeIds_append, forestNodeIds_cons, forestNodeIds_nil, List.append_nil]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem itemIds_sub_mid (pre : List SHTree) (t : SHTree) (suf : List SHTree) :
    t.itemIds.Sublist (forestItemIds (pre ++ [t] ++ suf)) := by
  simp only [forestItemIds_append, forestItemIds_cons, forestItemIds_nil, List.append_nil]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

/-- Replacing the middle tree `x` of a forest by a tree `x'` whose ids are among those of `x`
only removes ids. -/
theorem flatMap_replace_mid_mem {β : Type} {f : SHTree → List β}
    {pre suf : List SHTree} {x x' : SHTree} (hsub : ∀ a ∈ f x', a ∈ f x) {a : β}
    (ha : a ∈ (pre ++ [x'] ++ suf).flatMap f) : a ∈ (pre ++ [x] ++ suf).flatMap f := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append] at ha ⊢
  rcases ha with (h | h) | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr (hsub a h)), Or.inr h]

/-- The root ids of a forest occur, in order, among its node ids. -/
theorem map_rootId_sublist_forestNodeIds (roots : List SHTree) :
    (roots.map SHTree.rootId).Sublist (forestNodeIds roots) := by
  induction roots with
  | nil => simp
  | cons t ts ih =>
    cases t with
    | node id _ _ _ l r =>
      simp only [List.map_cons, forestNodeIds_cons, SHTree.nodeIds_node, SHTree.rootId,
        List.cons_append]
      exact (ih.trans (List.sublist_append_right _ _)).cons_cons id

/-- In a forest with distinct ids, the ids of a tree beside the middle tree `x` are not ids
of `x`. -/
theorem flatMap_mid_disjoint {β : Type} {f : SHTree → List β} {pre suf : List SHTree}
    {x t : SHTree} (h : ((pre ++ [x] ++ suf).flatMap f).Nodup) (ht : t ∈ pre ++ suf) {a : β}
    (ha : a ∈ f t) : a ∉ f x := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nodup_append, List.mem_append] at h
  intro hx
  rcases List.mem_append.mp ht with ht | ht
  · exact h.1.2.2 a (List.mem_flatMap.mpr ⟨t, ht, ha⟩) a hx rfl
  · exact h.2.2 a (Or.inr hx) a (List.mem_flatMap.mpr ⟨t, ht, ha⟩) rfl

/-- The node and item ids of `roots` are distinct and lie in the pool slices `(nc₀, B]` and
`(ic₀, I]`, and every other node of `(nc₀, B]` has an empty item list in `mem`. -/
structure ForestPoolIds (nc₀ B ic₀ I nodeBase : ℕ) (roots : List SHTree)
    (mem : ℕ → ℕ) : Prop where
  /-- All live node IDs are distinct. -/
  nodeIds_nodup : (forestNodeIds roots).Nodup
  /-- All live node IDs lie in `(nc₀, B]`. -/
  nodeIds_range : ∀ id ∈ forestNodeIds roots, nc₀ < id ∧ id ≤ B
  /-- All live item IDs are distinct. -/
  itemIds_nodup : (forestItemIds roots).Nodup
  /-- All live item IDs lie in `(ic₀, I]`. -/
  itemIds_range : ∀ id ∈ forestItemIds roots, ic₀ < id ∧ id ≤ I
  /-- Deallocated nodes in `(nc₀, B]` have `head = 0`. -/
  dead_nodes_empty : ∀ idx, nc₀ < idx → idx ≤ B → idx ∉ forestNodeIds roots →
    mem (nodeBase + 12 * idx + 4) = 0

/-- A root of a soft heap has an id in `(nc₀, maxNodes]` whose node slot lies below the
frontier. -/
theorem SHInv.root_slot {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots) :
    nc₀ < t.rootId ∧ t.rootId ≤ maxNodes ∧ h.nodeBase + 12 * t.rootId + 11 < s.frontier :=
  have := hinv.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
  have := hinv.nc_max
  have := hinv.node_pool_lt
  ⟨by omega, by omega, by omega⟩

/-- The cells of the node of a root of a soft heap lie in its node pool. -/
theorem SHInv.root_cell_inPool {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots)
    {j : ℕ} (hj : j < 12) :
    InSHPool ic₀ nc₀ maxItems maxNodes h (h.nodeBase + 12 * t.rootId + j) :=
  have := hinv.root_slot ht
  .inr ⟨by omega, by omega⟩

/-- Total surviving forest entries are bounded by `h.itemCount - ic₀`. -/
theorem SHInv.forestEntries_length_le {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    (forestEntries roots).length ≤ h.itemCount - ic₀ :=
  have hlen : (forestItemIds roots).length = (forestEntries roots).length := by
    simp [forestItemIds, forestEntries, SHTree.itemIds, SHTree.allItems]
  hlen ▸ List.length_le_of_nodup_Ioc hinv.itemIds_nodup hinv.itemIds_range

private theorem SHTree.Valid.rank_le_of_countRank_pos {rt lb r : ℕ} {t : SHTree}
    (ht : t.Valid rt lb) (hpos : 0 < t.countRank r) : r ≤ t.rank := by
  induction t using SHTree.ind generalizing lb with
  | node id rk ck items l r' ihL ihR =>
    rcases ht with ⟨_, _, _, _, _, _, hlr, hlv, hrr, hrv⟩
    simp only [SHTree.countRank_node, SHTree.rank_node] at hpos ⊢
    split_ifs at hpos with heq
    · omega
    · rcases (by omega : 0 < l.elim 0 (SHTree.countRank r) ∨
          0 < r'.elim 0 (SHTree.countRank r)) with hl | hr
      · cases l with
        | none => simp at hl
        | some c => exact (ihL c rfl (hlv c rfl) hl).trans (hlr c rfl ▸ Nat.le_succ c.rank)
      · cases r' with
        | none => simp at hr
        | some c => exact (ihR c rfl (hrv c rfl) hr).trans (hrr c rfl ▸ Nat.le_succ c.rank)

private theorem forest_corrupted_le {rt K : ℕ} {roots : List SHTree}
    (hval : ∀ t ∈ roots, t.Valid rt 0) (hrk : ∀ t ∈ roots, t.rank ≤ K) :
    ((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).length ≤
      ∑ k ∈ Finset.Icc (rt + 1) K, (roots.map (SHTree.countRank k)).sum * sizeCap rt k := by
  induction roots with
  | nil => simp [forestEntries]
  | cons t rest ih =>
    have ht_val := hval t List.mem_cons_self
    have ht_bd := SHTree.corrupted_le_sum_countRank (K := K) ht_val
      fun r hr => (ht_val.rank_le_of_countRank_pos hr).trans (hrk t List.mem_cons_self)
    have hrest := ih (fun u hu => hval u (List.mem_cons_of_mem _ hu))
      fun u hu => hrk u (List.mem_cons_of_mem _ hu)
    dsimp only [forestEntries] at hrest
    simp only [forestEntries, List.flatMap_cons, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, Nat.add_mul, Finset.sum_add_distrib]
    omega

/-- Every surviving entry in a valid soft heap has `origKey ≤ ckey` (keys are only ever
increased by corruption, never lowered). -/
theorem SHInv.origKey_le_ckey {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    ∀ p ∈ forestEntries roots, p.1.origKey ≤ p.2 := by
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨t, ht, hpt⟩
  exact (hinv.trees_valid t ht).origKey_le_allEntries p hpt

/-- Global corruption bound under `SHInv` (from this module's `12 / 2 ^ r` `sizeCap`
recurrence): `2 ^ h.rankThreshold * #corrupted ≤ 12 * (h.itemCount - ic₀)` for any threshold. -/
theorem shInv_corrupted_le {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) :
    2 ^ h.rankThreshold *
      ((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).length ≤
      12 * (h.itemCount - ic₀) := by
  have h1 := forest_corrupted_le hinv.trees_valid hinv.rank_le
  have hmono := Finset.sum_le_sum (s := Finset.Icc (h.rankThreshold + 1) (h.nodeCount - nc₀))
    fun k _ => Nat.mul_le_mul_right (sizeCap h.rankThreshold k) (hinv.live_rank_le k)
  have hc := corrupt_sum_bound h.rankThreshold created (h.nodeCount - nc₀)
    fun k => Nat.le_of_add_right_le (hinv.created_step k)
  rw [hinv.created_zero] at hc
  exact (Nat.mul_le_mul_left (2 ^ h.rankThreshold) (h1.trans hmono)).trans hc

/-- Rational error-rate specialization under `SHInv`: when `h.rankThreshold = rankThresholdForEps ε`
with `0 < ε`, at most `ε * (h.itemCount - ic₀)` surviving items are corrupted. -/
theorem shInv_corrupted_le_eps {ε : ℚ} (hε : 0 < ε)
    {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hrt : h.rankThreshold = rankThresholdForEps ε) :
    (((forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))).length : ℚ) ≤
      ε * ((h.itemCount - ic₀ : ℕ) : ℚ) :=
  rat_le_eps_mul_of_pow_mul_le hε (hrt ▸ shInv_corrupted_le hinv)

/-- `SHInv` is preserved under memory updates outside `InSHPool` that keep `WellFormed` and
`frontier`. -/
theorem SHInv.congr_outside {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s s' : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hwf' : Memory.WellFormed w s') (hfr' : s'.frontier = s.frontier)
    (hagree : ∀ a, InSHPool ic₀ nc₀ maxItems maxNodes h a → s'.mem a = s.mem a) :
    SHInv w ic₀ nc₀ maxItems maxNodes h roots created s' := by
  have hnc := hinv.nc_max
  have hic := hinv.ic_max
  refine ⟨hinv.fits16, hwf', hinv.ic_le, hic, hinv.nc_le, hnc, hinv.pool_cap,
    hinv.nc_roots_le, hfr' ▸ hinv.item_pool_lt, hfr' ▸ hinv.node_pool_lt, hinv.pools_disj,
    hinv.fits_fuel, hinv.nodeIds_nodup, hinv.nodeIds_range, hinv.itemIds_nodup,
    hinv.itemIds_range, ?_, hinv.trees_valid, ?_, ?_, hinv.firstRoot_eq, hinv.created_zero,
    hinv.created_step, hinv.live_rank_le, hinv.rank_le⟩
  · intro idx h1 h2 hnot
    exact (hagree _ (.inr ⟨by omega, by omega⟩)).trans (hinv.dead_nodes_empty idx h1 h2 hnot)
  · intro t ht
    refine TreeMemRep.congr
      (fun id hid j hj =>
        have := hinv.nodeIds_range id (mem_forestNodeIds ht hid)
        (hagree _ (.inr ⟨by omega, by omega⟩)).symm)
      (fun it hit k hk =>
        have := hinv.itemIds_range it.id (mem_forestItemIds ht hit)
        (hagree _ (.inl ⟨by omega, by omega⟩)).symm)
      (hinv.trees_mem t ht)
  · exact RootListRep.congr (fun t ht j hj =>
      (hagree _ (hinv.root_cell_inPool ht (by omega))).symm) hinv.rootList

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

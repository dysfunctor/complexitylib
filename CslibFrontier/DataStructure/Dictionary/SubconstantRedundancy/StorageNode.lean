/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.NodeSeeds
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.WramOmega

/-!
# Subconstant-Redundancy Pure Storage Nodes and Metadata Separation

This file formalizes the pure node-level storage structures and Section 5.6 metadata-versus-payload
separation for the multi-level dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and
Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Sections 5.2 and 5.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 27–30 and 35–36 /
printed pp. 26–29 and 34–35), re-exporting the regime-switched hash-seed spaces and concentration
theorems from `NodeSeeds`.

## Main definitions

* `Cslib.DataStructure.Dictionary.SubconstantRedundancy.WaitingList`: bounded waiting list of pairs
  `(x_id^[ℓ], x_id^[ℓ - 1])` (`Section 5.2`, capacity `waitCap ℓ = 2 * delta ℓ`).
* `StorageTableMeta`, `StorageTable`: inner and root storage tables separating `StorageTableMeta`
  (`Section 5.6` ID-only slot locator `locateSlot`, corresponding to the bit budget
  `succinctTableMetaBits`, though modeled here as an unpacked injective partial slot map
  `Fin m → Option (Fin (2 ^ I))` with `∑_{k=0}^m C(m, k) · k! · C(2^I, k)` states rather than
  packed to that bit budget by an explicit encoding) from `(quot, val)` payload slots.
* `TreeSchedule.LeafMeta`, `TreeSchedule.LeafNode`, `TreeSchedule.InnerMeta`,
  `TreeSchedule.InnerNode`, `TreeSchedule.RootMeta`, `TreeSchedule.RootNode`: leaf
  (`Minimap.FixedEncoded`), inner, and root node representations with explicit metadata projections
  (`toMeta`, `LeafMeta.locateSlot`) for DFS metadata packing.

## Main results

* `WaitingList.lookup_push`, `WaitingList.lookup_remove`, `WaitingList.lookup_pop_snd`: exact
  `Function.update` equations for waiting-list operations (`Algorithm 3`).
* `StorageTable.query_overwrite`, `StorageTable.query_insert`, `StorageTable.query_delete`,
  `StorageTable.query_replace`, `StorageTable.query_ofFinset`: exact `Function.update` equations for
  storage-table operations.
* `TreeSchedule.rootKeys_le_rootValPoolCap`: active root values across all `N_1` roots never exceed
  `rootValPoolCap` (`TreeState.rootKeyCount_le_rootValPoolCap`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure.Dictionary
open Finset

/-! ## Section 3: Pure waiting lists, storage tables, and Section 5.6 metadata separation -/

/-- Bounded waiting list storing up to `cap` pairs `(x_id^[ℓ], x_id^[ℓ - 1])` with distinct first
components ([LiLiangYuZhou2024, Section 5.2];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 28 / printed p. 27). -/
structure WaitingList (I_cur I_prev cap : ℕ) where
  /-- Ordered `(currentId, parentId)` pairs currently held in the waiting list. -/
  entries : List (Fin (2 ^ I_cur) × Fin (2 ^ I_prev))
  len_le : entries.length ≤ cap
  nodup_fst : (entries.map Prod.fst).Nodup
  deriving DecidableEq

namespace WaitingList

variable {I_cur I_prev cap : ℕ}

/-- Active level-`ℓ` ID set present in `w`. -/
def dom (w : WaitingList I_cur I_prev cap) : Finset (Fin (2 ^ I_cur)) :=
  (w.entries.map Prod.fst).toFinset

theorem mem_dom_iff (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    k ∈ w.dom ↔ k ∈ w.entries.map Prod.fst :=
  List.mem_toFinset

theorem card_dom (w : WaitingList I_cur I_prev cap) :
    w.dom.card = w.entries.length := by
  rw [dom, List.toFinset_card_of_nodup w.nodup_fst, List.length_map]

theorem card_dom_le (w : WaitingList I_cur I_prev cap) :
    w.dom.card ≤ cap :=
  w.card_dom ▸ w.len_le

/-- Empty waiting list. -/
def empty (I_cur I_prev cap : ℕ) : WaitingList I_cur I_prev cap where
  entries := []
  len_le := Nat.zero_le cap
  nodup_fst := List.nodup_nil

@[simp]
theorem dom_empty : (empty I_cur I_prev cap).dom = ∅ := by rfl

/-- Look up the parent ID `x_id^[ℓ - 1]` associated with `k : Fin (2 ^ I_cur)`. -/
def lookup (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    Option (Fin (2 ^ I_prev)) :=
  (w.entries.find? fun p => p.1 == k).map Prod.snd

/-- Unfold `WaitingList.lookup` in terms of `List.find?`. -/
theorem lookup_eq_find? (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    w.lookup k = (w.entries.find? fun p => p.1 == k).map Prod.snd := by
  rfl

@[simp]
theorem lookup_empty (k : Fin (2 ^ I_cur)) :
    (empty I_cur I_prev cap).lookup k = none := by rfl

theorem lookup_eq_some_iff (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur))
    (v : Fin (2 ^ I_prev)) :
    w.lookup k = some v ↔ (k, v) ∈ w.entries := by
  simp only [lookup, BEq.comm (b := k), ← List.lookup_eq_map_find?]
  exact List.lookup_eq_some_iff_mem w.nodup_fst

theorem isSome_lookup_iff (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    (w.lookup k).isSome ↔ k ∈ w.dom := by
  simp only [mem_dom_iff, List.mem_map, Option.isSome_iff_exists, lookup_eq_some_iff, Prod.exists]
  exact ⟨fun ⟨v, h⟩ => ⟨k, v, h, rfl⟩, fun ⟨_, v, h, hk⟩ => ⟨v, hk ▸ h⟩⟩

/-- Push a fresh `(k, prev)` pair onto `w`. -/
def push (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) (prev : Fin (2 ^ I_prev))
    (hlen : w.entries.length + 1 ≤ cap) (hk : k ∉ w.dom) :
    WaitingList I_cur I_prev cap where
  entries := (k, prev) :: w.entries
  len_le := by simpa only [List.length_cons] using hlen
  nodup_fst := by
    rw [List.map_cons, List.nodup_cons]
    exact ⟨mt (w.mem_dom_iff k).mpr hk, w.nodup_fst⟩

/-- `WaitingList.push` prepends `(k, prev)` to `entries`. -/
theorem entries_push (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur))
    (prev : Fin (2 ^ I_prev)) (hlen : w.entries.length + 1 ≤ cap) (hk : k ∉ w.dom) :
    (w.push k prev hlen hk).entries = (k, prev) :: w.entries := by
  rfl

@[simp]
theorem dom_push (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur))
    (prev : Fin (2 ^ I_prev)) (hlen : w.entries.length + 1 ≤ cap) (hk : k ∉ w.dom) :
    (w.push k prev hlen hk).dom = insert k w.dom := by
  simp [dom, push]

@[simp]
theorem lookup_push (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur))
    (prev : Fin (2 ^ I_prev)) (hlen : w.entries.length + 1 ≤ cap) (hk : k ∉ w.dom)
    (k' : Fin (2 ^ I_cur)) :
    (w.push k prev hlen hk).lookup k' = Function.update w.lookup k (some prev) k' := by
  by_cases hkk : k' = k <;> simp [lookup, push, hkk, Ne.symm]

/-- Remove `k` (if present) from `w` (`Algorithm 3`, Branch 1). -/
def remove (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    WaitingList I_cur I_prev cap where
  entries := w.entries.filter fun p => p.1 != k
  len_le := (List.length_filter_le _ _).trans w.len_le
  nodup_fst := w.nodup_fst.sublist (List.filter_sublist.map Prod.fst)

/-- `WaitingList.remove` filters out entries with first component `k`. -/
theorem entries_remove (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    (w.remove k).entries = w.entries.filter fun p => p.1 != k := by
  rfl

@[simp]
theorem dom_remove (w : WaitingList I_cur I_prev cap) (k : Fin (2 ^ I_cur)) :
    (w.remove k).dom = w.dom.erase k := by
  ext k'
  simp only [mem_dom_iff, remove, List.mem_map, List.mem_filter, bne_iff_ne, mem_erase]
  grind

@[simp]
theorem lookup_remove (w : WaitingList I_cur I_prev cap) (k k' : Fin (2 ^ I_cur)) :
    (w.remove k).lookup k' = Function.update w.lookup k none k' := by
  refine Option.ext fun v => ?_
  by_cases hkk : k' = k <;> simp [lookup_eq_some_iff, remove, hkk]

/-- Pop the head entry `(y_id^[ℓ], y_id^[ℓ - 1])` of a nonempty waiting list (`Algorithm 3`,
Branch 2). -/
def pop (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    (Fin (2 ^ I_cur) × Fin (2 ^ I_prev)) × WaitingList I_cur I_prev cap :=
  have hlen : w.entries ≠ [] := by
    intro hemp
    rcases hne with ⟨x, hx⟩
    rw [w.mem_dom_iff, hemp] at hx
    cases hx
  let hd := w.entries.head hlen
  (hd, w.remove hd.1)

/-- A waiting list has empty `entries` iff its domain `dom` is empty. -/
theorem entries_eq_nil_iff_dom_empty (w : WaitingList I_cur I_prev cap) :
    w.entries = [] ↔ w.dom = ∅ := by
  rw [← Finset.card_eq_zero, w.card_dom, List.length_eq_zero_iff]

/-- `WaitingList.pop` returns the head entry and removes its key. -/
theorem pop_eq_head_remove (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    w.pop hne =
      let hd := w.entries.head (mt w.entries_eq_nil_iff_dom_empty.mp hne.ne_empty)
      (hd, w.remove hd.1) := by
  rfl

/-- Popped `(currentId, parentId)` pair returned by `w.pop hne`. -/
abbrev popEntry (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    Fin (2 ^ I_cur) × Fin (2 ^ I_prev) :=
  (w.pop hne).1

theorem pop_fst_mem_dom (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    (w.popEntry hne).1 ∈ w.dom :=
  (w.mem_dom_iff _).mpr
    (List.mem_map_of_mem (List.head_mem (mt w.entries_eq_nil_iff_dom_empty.mp hne.ne_empty)))

theorem lookup_pop_fst (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    w.lookup (w.popEntry hne).1 = some (w.popEntry hne).2 :=
  (w.lookup_eq_some_iff _ _).mpr (List.head_mem (mt w.entries_eq_nil_iff_dom_empty.mp hne.ne_empty))

@[simp]
theorem dom_pop_snd (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty) :
    (w.pop hne).2.dom = w.dom.erase (w.popEntry hne).1 :=
  w.dom_remove _

@[simp]
theorem lookup_pop_snd (w : WaitingList I_cur I_prev cap) (hne : w.dom.Nonempty)
    (k : Fin (2 ^ I_cur)) :
    (w.pop hne).2.lookup k = Function.update w.lookup (w.popEntry hne).1 none k :=
  w.lookup_remove _ k

/-- Build a waiting list from a finite set `S` (`#S ≤ cap`) and parent-ID map `f`. -/
noncomputable def ofFinset (S : Finset (Fin (2 ^ I_cur))) (hS : S.card ≤ cap)
    (f : Fin (2 ^ I_cur) → Fin (2 ^ I_prev)) : WaitingList I_cur I_prev cap where
  entries := (S.sort (· ≤ ·)).map fun k => (k, f k)
  len_le := by rw [List.length_map, Finset.length_sort]; exact hS
  nodup_fst := by
    rw [List.map_map, Function.comp_def]
    simpa only [List.map_id'] using S.sort_nodup (· ≤ ·)

@[simp]
theorem dom_ofFinset (S : Finset (Fin (2 ^ I_cur))) (hS : S.card ≤ cap)
    (f : Fin (2 ^ I_cur) → Fin (2 ^ I_prev)) :
    (ofFinset S hS f).dom = S := by
  ext k
  simp [dom, ofFinset]

@[simp]
theorem lookup_ofFinset (S : Finset (Fin (2 ^ I_cur))) (hS : S.card ≤ cap)
    (f : Fin (2 ^ I_cur) → Fin (2 ^ I_prev)) (k : Fin (2 ^ I_cur)) :
    (ofFinset S hS f).lookup k = if k ∈ S then some (f k) else none := by
  refine Option.ext fun v => ?_
  by_cases hk : k ∈ S <;> simp [lookup_eq_some_iff, ofFinset, hk]

end WaitingList

/-- Pure storage-table ID metadata on `Fin (2 ^ I)` with `m` slots (`Section 5.6` metadata
component of `SuccinctBucket`, corresponding to the bit budget `succinctTableMetaBits I m`,
though modeled here as an unpacked injective partial slot assignment
`Fin m → Option (Fin (2 ^ I))` with `∑_{k=0}^m C(m, k) · k! · C(2^I, k)` states rather than
packed to that bit budget by an explicit encoding). -/
structure StorageTableMeta (I m : ℕ) where
  /-- Slot-to-active-ID assignment across the `m` table slots. -/
  slots : Fin m → Option (Fin (2 ^ I))
  inj_slots : ∀ i j k, slots i = some k → slots j = some k → i = j
  deriving DecidableEq

namespace StorageTableMeta

variable {I m : ℕ}

/-- Metadata-only slot locator (`Section 5.6`): returns `some i` iff key `k` occupies slot `i`,
without inspecting quotient or value payloads. -/
def locateSlot (tm : StorageTableMeta I m) (k : Fin (2 ^ I)) : Option (Fin m) :=
  Fin.find? fun i => tm.slots i == some k

theorem locateSlot_eq_some_iff (tm : StorageTableMeta I m) (k : Fin (2 ^ I)) (i : Fin m) :
    tm.locateSlot k = some i ↔ tm.slots i = some k := by
  dsimp only [locateSlot]
  refine ⟨fun h => eq_of_beq (Fin.eq_true_of_find?_eq_some h), fun hi => ?_⟩
  cases hfind : Fin.find? (fun j => tm.slots j == some k) with
  | some j =>
    exact congrArg some
      (tm.inj_slots j i k (eq_of_beq (Fin.eq_true_of_find?_eq_some hfind)) hi)
  | none =>
    exact absurd (beq_iff_eq.mpr hi) (by simpa using Fin.find?_eq_none_iff.mp hfind i)

/-- Active ID set represented in `tm`. -/
def dom (tm : StorageTableMeta I m) : Finset (Fin (2 ^ I)) :=
  univ.filter fun k => (tm.locateSlot k).isSome

theorem mem_dom_iff (tm : StorageTableMeta I m) (k : Fin (2 ^ I)) :
    k ∈ tm.dom ↔ ∃ i : Fin m, tm.slots i = some k := by
  simp only [dom, mem_filter, mem_univ, true_and, Option.isSome_iff_exists,
    tm.locateSlot_eq_some_iff]

theorem isSome_locateSlot_iff (tm : StorageTableMeta I m) (k : Fin (2 ^ I)) :
    (tm.locateSlot k).isSome ↔ k ∈ tm.dom := by
  simp [dom]

theorem card_dom_le (tm : StorageTableMeta I m) : tm.dom.card ≤ m :=
  (card_le_card_mul_of_forall_exists (t := (univ : Finset (Fin m))) (n := 1)
    (fun i => (tm.slots i).toFinset)
    (fun k hk =>
      let ⟨i, hi⟩ := (tm.mem_dom_iff k).mp hk
      ⟨i, mem_univ i, Option.mem_toFinset.mpr hi⟩)
    fun i _ => by cases tm.slots i <;> simp).trans_eq (by simp)

theorem exists_free_slot (tm : StorageTableMeta I m) (hlt : tm.dom.card < m) :
    ∃ i : Fin m, tm.slots i = none := by
  by_contra! hno
  choose f hf using fun i => Option.ne_none_iff_exists'.mp (hno i)
  have hinj : Function.Injective f := fun i j hij => tm.inj_slots i j (f j) (hij ▸ hf i) (hf j)
  have hle : m ≤ tm.dom.card := by
    simpa only [card_map, card_univ, Fintype.card_fin] using
      card_le_card (s := univ.map ⟨f, hinj⟩) fun _ hk => by
        rcases mem_map.mp hk with ⟨i, _, rfl⟩
        exact (tm.mem_dom_iff (f i)).mpr ⟨i, hf i⟩
  omega

/-- Empty storage-table metadata. -/
def empty (I m : ℕ) : StorageTableMeta I m where
  slots := fun _ => none
  inj_slots := fun _ _ _ h => nomatch h

/-- Every slot of `StorageTableMeta.empty` is `none`. -/
@[simp]
theorem slots_empty (i : Fin m) : (empty I m).slots i = none := by rfl

@[simp]
theorem dom_empty : (empty I m).dom = ∅ := by
  ext k; simp [mem_dom_iff, empty]

@[simp]
theorem locateSlot_empty (k : Fin (2 ^ I)) : (empty I m).locateSlot k = none := by
  rcases h : (empty I m).locateSlot k with _ | i
  · rfl
  · exact nomatch ((empty I m).locateSlot_eq_some_iff k i |>.mp h)

end StorageTableMeta

/-- Inner or root storage table separating `tableMeta : StorageTableMeta I m` (`Section 5.6`
metadata) from `payload : Fin m → Fin Q × Fin V` (`(quot, val)` payload slots). -/
structure StorageTable (I m Q V : ℕ) where
  /-- Active-ID slot metadata separated from payload values (`Section 5.6`). -/
  tableMeta : StorageTableMeta I m
  /-- Per-slot `(quotient, value)` payload array. -/
  payload : Fin m → Fin Q × Fin V
  deriving DecidableEq

namespace StorageTable

variable {I m Q V : ℕ}

/-- Look up `(quot, val)` for `k : Fin (2 ^ I)` via metadata-only `locateSlot` followed by a single
payload-slot read. -/
def query (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) : Option (Fin Q × Fin V) :=
  (tbl.tableMeta.locateSlot k).map tbl.payload

/-- Unfold `StorageTable.query` in terms of `locateSlot` and `payload`. -/
theorem query_eq_map_payload (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) :
    tbl.query k = (tbl.tableMeta.locateSlot k).map tbl.payload := by
  rfl

@[scoped grind =]
theorem isSome_query_iff (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) :
    (tbl.query k).isSome ↔ k ∈ tbl.tableMeta.dom := by
  simp [query, tbl.tableMeta.isSome_locateSlot_iff]

/-- Empty storage table (given `1 ≤ Q` and `1 ≤ V`). -/
def empty (I m : ℕ) {Q V : ℕ} (hQ : 1 ≤ Q) (hV : 1 ≤ V) : StorageTable I m Q V where
  tableMeta := StorageTableMeta.empty I m
  payload := fun _ => (⟨0, hQ⟩, ⟨0, hV⟩)

@[simp]
theorem dom_empty {Q V : ℕ} (hQ : 1 ≤ Q) (hV : 1 ≤ V) :
    (empty I m hQ hV).tableMeta.dom = ∅ :=
  StorageTableMeta.dom_empty

@[simp]
theorem query_empty {Q V : ℕ} (hQ : 1 ≤ Q) (hV : 1 ≤ V) (k : Fin (2 ^ I)) :
    (empty I m hQ hV).query k = none := by
  simp [query, empty]

/-- Overwrite the `(quot, val)` payload of an existing key `k ∈ tbl.tableMeta.dom` in place,
leaving `tableMeta` unchanged. -/
def overwrite (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) (qv : Fin Q × Fin V)
    (hk : k ∈ tbl.tableMeta.dom) : StorageTable I m Q V :=
  let i₀ := (tbl.tableMeta.locateSlot k).get (tbl.tableMeta.isSome_locateSlot_iff k |>.mpr hk)
  { tableMeta := tbl.tableMeta
    payload := Function.update tbl.payload i₀ qv }

@[simp]
theorem tableMeta_overwrite (tbl : StorageTable I m Q V) (k : Fin (2 ^ I))
    (qv : Fin Q × Fin V) (hk : k ∈ tbl.tableMeta.dom) :
    (tbl.overwrite k qv hk).tableMeta = tbl.tableMeta := by rfl

/-- `StorageTable.overwrite` updates `payload` only at `locateSlot k`. -/
theorem payload_overwrite (tbl : StorageTable I m Q V) (k : Fin (2 ^ I))
    (qv : Fin Q × Fin V) (hk : k ∈ tbl.tableMeta.dom) :
    (tbl.overwrite k qv hk).payload =
      Function.update tbl.payload
        ((tbl.tableMeta.locateSlot k).get (tbl.tableMeta.isSome_locateSlot_iff k |>.mpr hk))
        qv := by
  rfl

private theorem storageTable_query_eq_some_iff (tbl : StorageTable I m Q V) (k : Fin (2 ^ I))
    (qv : Fin Q × Fin V) :
    tbl.query k = some qv ↔ ∃ i : Fin m, tbl.tableMeta.slots i = some k ∧ tbl.payload i = qv := by
  simp [query, Option.map_eq_some_iff, tbl.tableMeta.locateSlot_eq_some_iff]

private theorem query_update_slot (tbl tbl' : StorageTable I m Q V) (i₀ : Fin m)
    (k_new : Fin (2 ^ I)) (qv_new : Fin Q × Fin V)
    (hslots : tbl'.tableMeta.slots = Function.update tbl.tableMeta.slots i₀ (some k_new))
    (hpay : tbl'.payload = Function.update tbl.payload i₀ qv_new)
    (k' : Fin (2 ^ I)) (hne : k' ≠ k_new → tbl.tableMeta.slots i₀ ≠ some k') :
    tbl'.query k' = Function.update tbl.query k_new (some qv_new) k' := by
  refine Option.ext fun qv' => ?_
  have hinj' := tbl'.tableMeta.inj_slots
  by_cases hkn : k' = k_new
  · subst hkn
    simp only [storageTable_query_eq_some_iff, hslots, hpay, Function.update_self,
      Option.some.injEq]
    refine ⟨fun ⟨j, hj, hp⟩ => ?_, fun h => ⟨i₀, by simp, by simp [h]⟩⟩
    have hji : j = i₀ := hinj' j i₀ k' (by simpa [hslots] using hj) (by simp [hslots])
    grind
  · have := hne hkn
    simp only [Function.update_of_ne hkn, storageTable_query_eq_some_iff, hslots, hpay]
    refine exists_congr fun j => ?_
    by_cases hji : j = i₀ <;> grind

@[simp]
theorem query_overwrite (tbl : StorageTable I m Q V) (k : Fin (2 ^ I))
    (qv : Fin Q × Fin V) (hk : k ∈ tbl.tableMeta.dom) (k' : Fin (2 ^ I)) :
    (tbl.overwrite k qv hk).query k' = Function.update tbl.query k (some qv) k' := by
  have hsome := (tbl.tableMeta.isSome_locateSlot_iff k).mpr hk
  let i₀ := (tbl.tableMeta.locateSlot k).get hsome
  have hsl₀ : tbl.tableMeta.slots i₀ = some k :=
    (tbl.tableMeta.locateSlot_eq_some_iff k i₀).mp (Option.some_get hsome).symm
  exact query_update_slot tbl (tbl.overwrite k qv hk) i₀ k qv
    (Function.update_eq_self_iff.mpr hsl₀.symm).symm rfl k'
    (fun hne => by simp [hsl₀, Ne.symm hne])

private def freeSlot (tm : StorageTableMeta I m) (hlt : tm.dom.card < m) : Fin m :=
  match h : Fin.find? (fun i => (tm.slots i).isNone) with
  | some i => i
  | none =>
    False.elim <| by
      obtain ⟨j, hj⟩ := tm.exists_free_slot hlt
      have := Fin.find?_eq_none_iff.mp h j
      simp [hj] at this

private theorem slots_freeSlot (tm : StorageTableMeta I m) (hlt : tm.dom.card < m) :
    tm.slots (freeSlot tm hlt) = none := by
  dsimp only [freeSlot]
  split
  · next i h =>
    exact Option.isNone_iff_eq_none.mp
      (Fin.eq_true_of_find?_eq_some (p := fun j => (tm.slots j).isNone) h)
  · contradiction

/-- Insert a fresh key `k ∉ tbl.tableMeta.dom` when `tbl.tableMeta.dom.card < m` (used at root
nodes `ℓ = 1`). -/
def insert (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) (qv : Fin Q × Fin V)
    (hlt : tbl.tableMeta.dom.card < m) (hk : k ∉ tbl.tableMeta.dom) :
    StorageTable I m Q V :=
  let i₀ := freeSlot tbl.tableMeta hlt
  { tableMeta :=
      { slots := Function.update tbl.tableMeta.slots i₀ (some k)
        inj_slots := fun i j k' hi hj => by
          have := tbl.tableMeta.inj_slots
          grind [StorageTableMeta.mem_dom_iff] }
    payload := Function.update tbl.payload i₀ qv }

@[simp]
theorem dom_insert (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) (qv : Fin Q × Fin V)
    (hlt : tbl.tableMeta.dom.card < m) (hk : k ∉ tbl.tableMeta.dom) :
    (tbl.insert k qv hlt hk).tableMeta.dom = Insert.insert k tbl.tableMeta.dom := by
  have hi₀_none := slots_freeSlot tbl.tableMeta hlt
  ext k'
  simp only [StorageTableMeta.mem_dom_iff, mem_insert, insert]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
  · by_cases hji : j = freeSlot tbl.tableMeta hlt <;> [left; right] <;> grind
  · rcases h with rfl | ⟨j, hj⟩
    · exact ⟨freeSlot tbl.tableMeta hlt, by simp⟩
    · exact ⟨j, by grind⟩

@[simp]
theorem query_insert (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) (qv : Fin Q × Fin V)
    (hlt : tbl.tableMeta.dom.card < m) (hk : k ∉ tbl.tableMeta.dom) (k' : Fin (2 ^ I)) :
    (tbl.insert k qv hlt hk).query k' = Function.update tbl.query k (some qv) k' :=
  query_update_slot tbl (tbl.insert k qv hlt hk) (freeSlot tbl.tableMeta hlt) k qv rfl rfl k'
    (fun _ => by simp [slots_freeSlot])

/-- Delete `k` from `tbl` (used at root nodes `ℓ = 1`). -/
def delete (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) : StorageTable I m Q V where
  tableMeta :=
    { slots := fun i => if tbl.tableMeta.slots i == some k then none else tbl.tableMeta.slots i
      inj_slots := fun i j k' hi hj => by
        split_ifs at hi with h1
        split_ifs at hj with h2
        exact tbl.tableMeta.inj_slots i j k' hi hj }
  payload := tbl.payload

@[simp]
theorem dom_delete (tbl : StorageTable I m Q V) (k : Fin (2 ^ I)) :
    (tbl.delete k).tableMeta.dom = tbl.tableMeta.dom.erase k := by
  ext k'
  simp only [StorageTableMeta.mem_dom_iff, delete, mem_erase]
  exact ⟨fun ⟨i, hi⟩ => by split_ifs at hi with h; exact ⟨by grind, i, hi⟩,
    fun ⟨hne, i, hi⟩ => ⟨i, by simp [hi, hne]⟩⟩

@[simp]
theorem query_delete (tbl : StorageTable I m Q V) (k k' : Fin (2 ^ I)) :
    (tbl.delete k).query k' = Function.update tbl.query k none k' := by
  refine Option.ext fun qv' => ?_
  by_cases hkk : k' = k
  · subst k'; simp [storageTable_query_eq_some_iff, delete]
  · simp only [Function.update_of_ne hkk, storageTable_query_eq_some_iff, delete]
    exact exists_congr fun i => and_congr_left fun _ => by split_ifs <;> grind

/-- Replace an active key `k_old ∈ tbl.tableMeta.dom` with `(k_new, qv_new)` in the freed slot
(`Algorithm 3`, Branch 2 at inner nodes `2 ≤ ℓ < depth`). -/
def replace (tbl : StorageTable I m Q V) (k_old k_new : Fin (2 ^ I)) (qv_new : Fin Q × Fin V)
    (hold : k_old ∈ tbl.tableMeta.dom) (hnew : k_new ∉ tbl.tableMeta.dom.erase k_old) :
    StorageTable I m Q V :=
  let hsome := (tbl.tableMeta.isSome_locateSlot_iff k_old).mpr hold
  let i₀ := (tbl.tableMeta.locateSlot k_old).get hsome
  { tableMeta :=
      { slots := Function.update tbl.tableMeta.slots i₀ (some k_new)
        inj_slots := fun i j k' hi hj => by
          have hsl₀ : tbl.tableMeta.slots i₀ = some k_old :=
            (tbl.tableMeta.locateSlot_eq_some_iff k_old i₀).mp (Option.some_get hsome).symm
          have := tbl.tableMeta.inj_slots
          grind [StorageTableMeta.mem_dom_iff] }
    payload := Function.update tbl.payload i₀ qv_new }

/-- `StorageTable.replace` updates `tableMeta.slots` only at `locateSlot k_old`. -/
theorem slots_replace (tbl : StorageTable I m Q V) (k_old k_new : Fin (2 ^ I))
    (qv_new : Fin Q × Fin V) (hold : k_old ∈ tbl.tableMeta.dom)
    (hnew : k_new ∉ tbl.tableMeta.dom.erase k_old) :
    (tbl.replace k_old k_new qv_new hold hnew).tableMeta.slots =
      Function.update tbl.tableMeta.slots
        ((tbl.tableMeta.locateSlot k_old).get
          (tbl.tableMeta.isSome_locateSlot_iff k_old |>.mpr hold))
        (some k_new) := by
  rfl

/-- `StorageTable.replace` updates `payload` only at `locateSlot k_old`. -/
theorem payload_replace (tbl : StorageTable I m Q V) (k_old k_new : Fin (2 ^ I))
    (qv_new : Fin Q × Fin V) (hold : k_old ∈ tbl.tableMeta.dom)
    (hnew : k_new ∉ tbl.tableMeta.dom.erase k_old) :
    (tbl.replace k_old k_new qv_new hold hnew).payload =
      Function.update tbl.payload
        ((tbl.tableMeta.locateSlot k_old).get
          (tbl.tableMeta.isSome_locateSlot_iff k_old |>.mpr hold))
        qv_new := by
  rfl

@[simp]
theorem dom_replace (tbl : StorageTable I m Q V) (k_old k_new : Fin (2 ^ I))
    (qv_new : Fin Q × Fin V) (hold : k_old ∈ tbl.tableMeta.dom)
    (hnew : k_new ∉ tbl.tableMeta.dom.erase k_old) :
    (tbl.replace k_old k_new qv_new hold hnew).tableMeta.dom =
      Insert.insert k_new (tbl.tableMeta.dom.erase k_old) := by
  have hsome := (tbl.tableMeta.isSome_locateSlot_iff k_old).mpr hold
  let i₀ := (tbl.tableMeta.locateSlot k_old).get hsome
  have hsl₀ : tbl.tableMeta.slots i₀ = some k_old :=
    (tbl.tableMeta.locateSlot_eq_some_iff k_old i₀).mp (Option.some_get hsome).symm
  have hinj := tbl.tableMeta.inj_slots
  ext k'
  simp only [StorageTableMeta.mem_dom_iff, replace, mem_insert, mem_erase]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
  · by_cases hji : j = i₀
    · exact .inl (by grind)
    · exact .inr ⟨fun hk => hji (hinj j i₀ k_old (by grind) hsl₀), j, by grind⟩
  · rcases h with rfl | ⟨hne, j, hj⟩
    · exact ⟨i₀, by simp [i₀]⟩
    · exact ⟨j, by grind⟩

@[simp]
theorem query_replace (tbl : StorageTable I m Q V) (k_old k_new : Fin (2 ^ I))
    (qv_new : Fin Q × Fin V) (hold : k_old ∈ tbl.tableMeta.dom)
    (hnew : k_new ∉ tbl.tableMeta.dom.erase k_old) (k' : Fin (2 ^ I)) :
    (tbl.replace k_old k_new qv_new hold hnew).query k' =
      Function.update (Function.update tbl.query k_old none) k_new (some qv_new) k' := by
  have hsome := (tbl.tableMeta.isSome_locateSlot_iff k_old).mpr hold
  let i₀ := (tbl.tableMeta.locateSlot k_old).get hsome
  have hsl₀ : tbl.tableMeta.slots i₀ = some k_old :=
    (tbl.tableMeta.locateSlot_eq_some_iff k_old i₀).mp (Option.some_get hsome).symm
  by_cases hold_eq : k' = k_old
  · subst k'
    by_cases hnew_eq : k_old = k_new
    · subst hnew_eq
      simpa using query_update_slot tbl (tbl.replace k_old k_old qv_new hold hnew) i₀ k_old qv_new
        rfl rfl k_old (fun h => absurd rfl h)
    · rw [Function.update_of_ne hnew_eq, Function.update_self]
      have hk'' : k_old ∉ (tbl.replace k_old k_new qv_new hold hnew).tableMeta.dom := by
        simp [hnew_eq]
      exact Option.not_isSome_iff_eq_none.mp (mt ((tbl.replace ..).isSome_query_iff k_old).mp hk'')
  · have hupd : Function.update (Function.update tbl.query k_old none) k_new (some qv_new) k' =
        Function.update tbl.query k_new (some qv_new) k' := by
      by_cases hkn : k' = k_new <;> simp [hkn, hold_eq]
    rw [hupd]
    exact query_update_slot tbl (tbl.replace k_old k_new qv_new hold hnew) i₀ k_new qv_new rfl rfl
      k' (fun _ => by simp [hsl₀, Ne.symm hold_eq])

/-- Bulk-initialize a storage table from `S : Finset (Fin (2 ^ I))` and payload map `f` (used in
tree construction and subtree reconstruction), materializing the first `min #S m` elements of `S`
in ascending order (`#S ≤ m` recovers all of `S`). -/
noncomputable def ofFinset (S : Finset (Fin (2 ^ I)))
    (hQ : 1 ≤ Q) (hV : 1 ≤ V) (f : Fin (2 ^ I) → Fin Q × Fin V) : StorageTable I m Q V :=
  let iso := S.orderIsoOfFin rfl
  { tableMeta :=
      { slots := fun i => if hi : i.val < S.card then some (iso ⟨i.val, hi⟩).val else none
        inj_slots := fun i j k hi hj => by
          split_ifs at hi with hlt_i
          split_ifs at hj with hlt_j
          have hk_eq := (Option.some.inj hi).trans (Option.some.inj hj).symm
          have heq := iso.injective (Subtype.ext hk_eq)
          exact Fin.ext (congrArg (fun x : Fin S.card => x.val) heq) }
    payload := fun i =>
      if hi : i.val < S.card then f (iso ⟨i.val, hi⟩).val else (⟨0, hQ⟩, ⟨0, hV⟩) }

@[simp]
theorem dom_ofFinset (S : Finset (Fin (2 ^ I))) (hS : S.card ≤ m)
    (hQ : 1 ≤ Q) (hV : 1 ≤ V) (f : Fin (2 ^ I) → Fin Q × Fin V) :
    (ofFinset (m := m) S hQ hV f).tableMeta.dom = S := by
  ext k
  rw [StorageTableMeta.mem_dom_iff]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun hk => ?_⟩
  · dsimp only [ofFinset] at hi
    split_ifs at hi with hlt
    exact (Option.some.inj hi) ▸ ((S.orderIsoOfFin rfl) ⟨i.val, hlt⟩).property
  · let idx := (S.orderIsoOfFin rfl).symm ⟨k, hk⟩
    exact ⟨⟨idx.val, idx.isLt.trans_le hS⟩, by dsimp only [ofFinset]; simp [idx.isLt, idx]⟩

@[simp]
theorem query_ofFinset (S : Finset (Fin (2 ^ I))) (hS : S.card ≤ m)
    (hQ : 1 ≤ Q) (hV : 1 ≤ V) (f : Fin (2 ^ I) → Fin Q × Fin V) (k : Fin (2 ^ I)) :
    (ofFinset (m := m) S hQ hV f).query k = if k ∈ S then some (f k) else none := by
  by_cases hk : k ∈ S
  · let idx := (S.orderIsoOfFin rfl).symm ⟨k, hk⟩
    refine Option.ext fun qv' => ?_
    simp only [ite_eq_left hk, storageTable_query_eq_some_iff, ofFinset, Option.some.injEq]
    exact ⟨fun ⟨j, hj, hp⟩ => by split_ifs at hj hp; rw [← hp, Option.some.inj hj],
      fun h => ⟨⟨idx.val, idx.isLt.trans_le hS⟩, by simp [idx.isLt, idx],
        by simp [idx.isLt, idx, h]⟩⟩
  · rw [ite_eq_right hk]
    exact Option.not_isSome_iff_eq_none.mp (by simp [isSome_query_iff, dom_ofFinset, hS, hk])

end StorageTable

namespace TreeSchedule

variable (P : TreeSchedule)

/-- Leaf metadata (`Section 5.6`): hash seed `g_u`, waiting list, and `Minimap` subset/spillover
header, decoupled from `nLow depth` payload slots. -/
structure LeafMeta where
  /-- Per-node hash seed at `ℓ = depth`. -/
  seed : P.NodeSeed P.depth
  /-- Leaf waiting list of capacity `waitCap depth`. -/
  wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth)
  /-- `Minimap` subset, spillover, and round header index. -/
  header : Fin (Minimap.headerUniv (2 ^ P.idBits P.depth) (P.nLow P.depth)
    (P.quotUniv P.depth * P.valBound) (P.nLow P.depth))
  deriving DecidableEq

/-- Metadata-only leaf slot locator (`Section 5.6` & `Lemma 3.7`): returns `some (spill, slotIdx)`
without inspecting leaf payload slots. -/
def LeafMeta.locateSlot
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (lm : P.LeafMeta) (k : Fin (2 ^ P.idBits P.depth)) :
    Option (Fin (Spillover.spillUniv (P.quotUniv P.depth * P.valBound) (P.nLow P.depth)) ×
      Fin (P.nLow P.depth)) :=
  Minimap.lookupHeader scheme lm.header k

/-- Leaf node (`ℓ = depth`) combining `LeafMeta` with `nLow depth` spillover memory slots
(`Minimap.FixedEncoded`). -/
structure LeafNode where
  /-- Leaf metadata (`seed`, `wait`, and `Minimap` header). -/
  leafMeta : P.LeafMeta
  /-- Fixed-capacity `nLow depth` spillover memory slots. -/
  slots : Fin (P.nLow P.depth) →
    Fin (2 ^ Spillover.memBits (P.quotUniv P.depth * P.valBound) (P.nLow P.depth))
  deriving DecidableEq

/-- Underlying `Minimap.FixedEncoded` representation of a `LeafNode`. -/
@[expose]
def LeafNode.toFixedEncoded (ln : P.LeafNode) :
    Minimap.FixedEncoded (2 ^ P.idBits P.depth) (P.nLow P.depth)
      (P.quotUniv P.depth * P.valBound) where
  header := ln.leafMeta.header
  slots := ln.slots

/-- Construct a `LeafNode` from `seed`, `wait`, and a `Minimap.FixedEncoded` state. -/
@[expose]
def LeafNode.ofFixedEncoded (seed : P.NodeSeed P.depth)
    (wait : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (enc : Minimap.FixedEncoded (2 ^ P.idBits P.depth) (P.nLow P.depth)
      (P.quotUniv P.depth * P.valBound)) : P.LeafNode where
  leafMeta := { seed := seed, wait := wait, header := enc.header }
  slots := enc.slots

/-- Inner-node metadata (`2 ≤ ℓ < depth`, `Section 5.6`): hash seed, waiting list, and
`StorageTableMeta` (independent of `quotUniv ℓ` and `valBound`). -/
structure InnerMeta (ℓ : ℕ) where
  /-- Per-node hash seed at level `ℓ`. -/
  seed : P.NodeSeed ℓ
  /-- Waiting list of capacity `waitCap ℓ`. -/
  wait : WaitingList (P.idBits ℓ) (P.idBits (ℓ - 1)) (P.waitCap ℓ)
  /-- Active-ID slot metadata of the node's storage table. -/
  tableMeta : StorageTableMeta (P.idBits ℓ) (P.tableCap ℓ)
  deriving DecidableEq

/-- Inner node (`2 ≤ ℓ < depth`) combining `InnerMeta` with `tableCap ℓ` `(quot, val)` payload
slots. -/
structure InnerNode (ℓ : ℕ) where
  /-- Per-node hash seed at level `ℓ`. -/
  seed : P.NodeSeed ℓ
  /-- Waiting list of capacity `waitCap ℓ`. -/
  wait : WaitingList (P.idBits ℓ) (P.idBits (ℓ - 1)) (P.waitCap ℓ)
  /-- Full storage table (`tableMeta` + `(quot, val)` payload). -/
  table : StorageTable (P.idBits ℓ) (P.tableCap ℓ) (P.quotUniv ℓ) P.valBound
  deriving DecidableEq

/-- Project `InnerNode` to its Section 5.6 metadata `InnerMeta`. -/
def InnerNode.toMeta {ℓ : ℕ} (nd : P.InnerNode ℓ) : P.InnerMeta ℓ where
  seed := nd.seed
  wait := nd.wait
  tableMeta := nd.table.tableMeta

/-- Root-node metadata (`ℓ = 1`, `Section 5.6`): hash seed and `StorageTableMeta` (no waiting list
at `ℓ = 1`). -/
structure RootMeta where
  /-- Per-node hash seed at `ℓ = 1`. -/
  seed : P.NodeSeed 1
  /-- Active-ID slot metadata of the root storage table. -/
  tableMeta : StorageTableMeta (P.idBits 1) (P.tableCap 1)
  deriving DecidableEq

/-- Root node (`ℓ = 1`), storing `(quot, val)` inline via `StorageTable` in the pure tree model
(while the Section 5 layout bit budget arithmetic in `BitBudget.lean` accounts for a shared root
value pool). -/
structure RootNode where
  /-- Per-node hash seed at `ℓ = 1`. -/
  seed : P.NodeSeed 1
  /-- Full root storage table (`tableMeta` + `(quot, val)` payload). -/
  table : StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound
  deriving DecidableEq

/-- Project `RootNode` to its Section 5.6 metadata `RootMeta`. -/
def RootNode.toMeta (nd : P.RootNode) : P.RootMeta where
  seed := nd.seed
  tableMeta := nd.table.tableMeta

/-- When all leaf minimaps (`nLow depth` keys each) and inner storage tables (`tableCap ℓ` keys
each) are at full capacity and total active keys `totalActive ≤ cap`, total keys stored across all
`N_1` root tables never exceed `P.rootValPoolCap`. -/
theorem rootKeys_le_rootValPoolCap {rootKeys totalActive : ℕ}
    (hpart : P.numNodes P.depth * P.nLow P.depth +
      (∑ ℓ ∈ Finset.Ico 2 P.depth, P.numNodes ℓ * P.tableCap ℓ) + rootKeys = totalActive)
    (hcap : totalActive ≤ P.cap) :
    rootKeys ≤ P.rootValPoolCap := by
  rw [P.leaf_add_inner_slots_eq] at hpart
  wram_omega

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy

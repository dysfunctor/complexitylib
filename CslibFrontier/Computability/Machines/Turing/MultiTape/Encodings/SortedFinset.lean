/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Tactic.RealizePPT

/-!
# Canonical Sorted-List Binary Encoding for `Finset`

Defines an injective, order-independent binary word encoding and total polynomial-time decoder for
`Finset α` over an arbitrary injective element encoding `enc : α ↪ List Bool`, without fixing a
finite element domain. Each finite set is listed via `Finset.sort` under `LinearOrder.lift' enc`
and framed with `encList`.

## Main definitions

* `Turing.MultiTapeTM.sortedFinsetList`: lexicographically sorted, duplicate-free listing of a
  `Finset α` pulled back along `enc : α ↪ List Bool`.
* `Turing.MultiTapeTM.encSortedFinset`: canonical binary word encoding of `Finset α` via
  `encList` on `Turing.MultiTapeTM.sortedFinsetList`.
* `Turing.MultiTapeTM.sortedFinsetDecoder`: total polynomial-time decoder for
  `Turing.MultiTapeTM.encSortedFinset` built from `Turing.MultiTapeTM.Decoder.list`.

## Main results

* `Turing.MultiTapeTM.mem_sortedFinsetList`: membership lemma for the canonical listing.
* `Turing.MultiTapeTM.length_encSortedFinset`, `Turing.MultiTapeTM.length_encSortedFinset_empty`,
  `Turing.MultiTapeTM.length_encSortedFinset_subset`,
  `Turing.MultiTapeTM.length_encSortedFinset_union_le`,
  `Turing.MultiTapeTM.length_encSortedFinset_insert_le`,
  `Turing.MultiTapeTM.length_encSortedFinset_image_le`,
  `Turing.MultiTapeTM.length_encSortedFinset_biUnion_le`: exact and structural encoded bit-length
  bounds.
* `Turing.MultiTapeTM.computable_sortedFinset_sort`,
  `Turing.MultiTapeTM.computable_sortedFinset_ofList`,
  `Turing.MultiTapeTM.computable_sortedFinset_mem`,
  `Turing.MultiTapeTM.computable_sortedFinset_insert`,
  `Turing.MultiTapeTM.computable_sortedFinset_union`,
  `Turing.MultiTapeTM.computable_sortedFinset_filter`,
  `Turing.MultiTapeTM.computable_sortedFinset_image`: polynomial-time combinators over
  `Turing.MultiTapeTM.encSortedFinset`.
-/

public section

namespace Turing.MultiTapeTM

/-- Lexicographically sorted, duplicate-free listing of a `Finset α` under the linear order pulled
back along an injective word encoding `enc : α ↪ List Bool`. -/
@[expose] def sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) : List α :=
  letI : LinearOrder α := LinearOrder.lift' enc enc.injective
  s.sort (· ≤ ·)

/-- Membership in `sortedFinsetList enc s` agrees with membership in `s`. -/
@[simp] theorem mem_sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) (a : α) :
    a ∈ sortedFinsetList enc s ↔ a ∈ s := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  exact Finset.mem_sort (· ≤ ·)

private theorem nodup_sortedFinsetList {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (sortedFinsetList enc s).Nodup := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  exact Finset.sort_nodup s (· ≤ ·)

private theorem sortedFinsetList_toFinset {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (s : Finset α) : (sortedFinsetList enc s).toFinset = s := by
  ext a
  simp only [List.mem_toFinset, mem_sortedFinsetList]

private theorem sortedFinsetList_ofList {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (l : List α) :
    letI : LinearOrder α := LinearOrder.lift' enc enc.injective
    sortedFinsetList enc l.toFinset = l.dedup.insertionSort (· ≤ ·) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_insertionSort _ _) ?_
  refine ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_dedup l)).2
    fun a => ?_).trans (List.perm_insertionSort _ _).symm
  simp only [Finset.mem_sort, List.mem_toFinset, List.mem_dedup]

/-- Canonical binary encoding of `Finset α` via `encList enc` on `sortedFinsetList enc s`
(lexicographically sorted by `enc`, duplicate-free). -/
@[expose] def encSortedFinset {α : Type} (enc : α ↪ List Bool) :
    Finset α ↪ List Bool where
  toFun s := encList enc (sortedFinsetList enc s)
  inj' s₁ s₂ h := Finset.ext fun a => by
    rw [← mem_sortedFinsetList enc s₁, ← mem_sortedFinsetList enc s₂, (encList enc).injective h]

/-- Unfolding lemma for `encSortedFinset`. -/
@[simp] theorem encSortedFinset_apply {α : Type} (enc : α ↪ List Bool)
    (s : Finset α) : encSortedFinset enc s = encList enc (sortedFinsetList enc s) := rfl

@[local fun_prop] private theorem computable_enc_toBits {α γ : Type} {encIn : γ ↪ List Bool}
    (enc : α ↪ List Bool) {f : γ → α} (hf : ComputableInPolyTime f encIn enc) :
    ComputableInPolyTime (fun x => enc (f x)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

private theorem computable_encWordLe {α γ : Type} {encIn : γ ↪ List Bool}
    (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (γ × α) × α => decide (enc p.1.2 ≤ enc p.2))
      (encCapturedComparison encIn enc) encBool := by
  have h : ComputableInPolyTime (fun p : (γ × α) × α => (enc p.1.2, enc p.2))
      (encProd (encProd encIn enc) enc) (encProd encBits encBits) := by
    realize_ppt
  exact ComputableInPolyTime.bits_lex_le.comp h

/-- Reading the canonical sorted listing of an `encSortedFinset`-encoded set is the identity on wire
bits and hence polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_sort {α γ : Type}
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s : γ → Finset α}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => sortedFinsetList enc (s x)) encIn (encList enc) :=
  hs.of_enc_eq fun _ => rfl

/-- Converting a framed list to `Finset α` under `encSortedFinset` is polynomial time (via
`List.dedup` followed by `List.insertionSort` along `enc`). -/
@[fun_prop] theorem computable_sortedFinset_ofList {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList enc)) :
    ComputableInPolyTime (fun x => (l x).toFinset) encIn (encSortedFinset enc) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  have hsort : ComputableInPolyTime (fun x => (l x).dedup.insertionSort (· ≤ ·))
      encIn (encList enc) :=
    ComputableInPolyTime.insertionSortWithInput (ComputableInPolyTime.dedup hl)
      (computable_encWordLe enc)
  exact hsort.of_enc_eq fun x => congrArg (encList enc) (sortedFinsetList_ofList enc (l x))

/-- Total polynomial-time decoder for `encSortedFinset enc`: splits the word with `Decoder.list D`
and converts to a `Finset`. -/
@[expose] def sortedFinsetDecoder {α : Type} [DecidableEq α] {enc : α ↪ List Bool}
    (D : Decoder enc) : Decoder (encSortedFinset enc) where
  decode w := ((Decoder.list D).decode w).toFinset
  decode_enc s := by
    change ((Decoder.list D).decode (encList enc (sortedFinsetList enc s))).toFinset = s
    rw [(Decoder.list D).decode_enc, sortedFinsetList_toFinset]
  computable :=
    (computable_sortedFinset_ofList (Decoder.list D).computableInPolyTime).exists_degree

/-- Exact encoded bit length of `encSortedFinset enc s`. -/
theorem length_encSortedFinset {α : Type} (enc : α ↪ List Bool) (s : Finset α) :
    (encSortedFinset enc s).length = ∑ x ∈ s, (2 * (enc x).length + 1) := by
  let _ : LinearOrder α := LinearOrder.lift' enc enc.injective
  rw [encSortedFinset_apply, Cslib.Encoding.length_encList,
    ← List.sum_toFinset _ (nodup_sortedFinsetList enc s), sortedFinsetList_toFinset,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one,
    sortedFinsetList, Finset.length_sort]

/-- The empty `Finset` encodes to the empty bit string. -/
theorem length_encSortedFinset_empty {α : Type} (enc : α ↪ List Bool) :
    (encSortedFinset enc ∅).length = 0 := by
  simp only [length_encSortedFinset, Finset.sum_empty]

/-- Subset monotonicity for `encSortedFinset` encoded length. -/
theorem length_encSortedFinset_subset {α : Type} (enc : α ↪ List Bool)
    {s t : Finset α} (h : s ⊆ t) :
    (encSortedFinset enc s).length ≤ (encSortedFinset enc t).length := by
  rw [length_encSortedFinset, length_encSortedFinset]
  exact Finset.sum_le_sum_of_subset h

/-- Subadditivity of `encSortedFinset` encoded length under union. -/
theorem length_encSortedFinset_union_le {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (s t : Finset α) :
    (encSortedFinset enc (s ∪ t)).length ≤
      (encSortedFinset enc s).length + (encSortedFinset enc t).length := by
  rw [length_encSortedFinset, length_encSortedFinset, length_encSortedFinset]
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun x => 2 * (enc x).length + 1)
  omega

/-- Inserting one element `a` increases `encSortedFinset` length by at most
`2 * (enc a).length + 1`. -/
theorem length_encSortedFinset_insert_le {α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (a : α) (s : Finset α) :
    (encSortedFinset enc (insert a s)).length ≤
      (encSortedFinset enc s).length + (2 * (enc a).length + 1) := by
  rw [length_encSortedFinset, length_encSortedFinset]
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact Nat.le_add_right _ _
  · rw [Finset.sum_insert ha, Nat.add_comm]

/-- Image along a non-expanding map does not increase `encSortedFinset` encoded length. -/
theorem length_encSortedFinset_image_le {α β : Type} [DecidableEq β]
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) {f : α → β}
    (hf : ∀ a, (encB (f a)).length ≤ (encA a).length) (s : Finset α) :
    (encSortedFinset encB (s.image f)).length ≤ (encSortedFinset encA s).length := by
  rw [length_encSortedFinset, length_encSortedFinset]
  refine (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
  exact Finset.sum_le_sum fun a _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hf a)) 1

/-- Subadditivity of `encSortedFinset` encoded length under `Finset.biUnion`. -/
theorem length_encSortedFinset_biUnion_le {ι α : Type} [DecidableEq α] (enc : α ↪ List Bool)
    (I : Finset ι) (f : ι → Finset α) :
    (encSortedFinset enc (I.biUnion f)).length ≤ ∑ i ∈ I, (encSortedFinset enc (f i)).length := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, length_encSortedFinset_empty, Finset.sum_empty, le_rfl]
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (length_encSortedFinset_union_le enc _ _).trans (Nat.add_le_add_left ih _)

/-- Membership in a computed `encSortedFinset` is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_mem {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {a : γ → α} {s : γ → Finset α}
    (ha : ComputableInPolyTime a encIn enc)
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => decide (a x ∈ s x)) encIn encBool :=
  (ComputableInPolyTime.decide_mem (computable_sortedFinset_sort hs) ha).of_enc_eq fun x =>
    congrArg encBool (by simp only [mem_sortedFinsetList])

/-- Inserting a computed element into a computed `encSortedFinset` is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_insert {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {a : γ → α} {s : γ → Finset α}
    (ha : ComputableInPolyTime a encIn enc)
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => insert (a x) (s x)) encIn (encSortedFinset enc) :=
  (computable_sortedFinset_ofList (ha.cons' (computable_sortedFinset_sort hs))).of_enc_eq fun x =>
    congrArg (encSortedFinset enc) (by simp only [List.toFinset_cons, sortedFinsetList_toFinset])

/-- Union of two computed `encSortedFinset`s is polynomial time. -/
@[fun_prop] theorem computable_sortedFinset_union {α γ : Type} [DecidableEq α]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s t : γ → Finset α}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc))
    (ht : ComputableInPolyTime t encIn (encSortedFinset enc)) :
    ComputableInPolyTime (fun x => s x ∪ t x) encIn (encSortedFinset enc) :=
  (computable_sortedFinset_ofList
    ((computable_sortedFinset_sort hs).listAppend' (computable_sortedFinset_sort ht))).of_enc_eq
    fun x => congrArg (encSortedFinset enc)
      (by simp only [List.toFinset_append, sortedFinsetList_toFinset])

/-- Filtering a computed `encSortedFinset` by a polynomial-time captured predicate is polynomial
time. -/
theorem computable_sortedFinset_filter {α γ : Type}
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} {s : γ → Finset α}
    {p : γ → α → Bool}
    (hs : ComputableInPolyTime s encIn (encSortedFinset enc))
    (hp : ComputableInPolyTime (fun q : γ × α => p q.1 q.2) (encProd encIn enc) encBool) :
    ComputableInPolyTime (fun x => (s x).filter fun a => p x a = true)
      encIn (encSortedFinset enc) :=
  letI : LinearOrder α := LinearOrder.lift' enc enc.injective
  (computable_sortedFinset_ofList
    (ComputableInPolyTime.filterWithInput (computable_sortedFinset_sort hs) hp)).of_enc_eq fun x =>
    congrArg (encSortedFinset enc) <| Finset.ext fun a => by
      simp only [List.mem_toFinset, List.mem_filter, mem_sortedFinsetList, Finset.mem_filter]

/-- Image of a computed `encSortedFinset` under a polynomial-time map is polynomial time. -/
theorem computable_sortedFinset_image {α β γ : Type} [DecidableEq β]
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {s : γ → Finset α} {f : γ → α → β}
    (hs : ComputableInPolyTime s encIn (encSortedFinset encA))
    (hf : ComputableInPolyTime (fun q : γ × α => f q.1 q.2) (encProd encIn encA) encB) :
    ComputableInPolyTime (fun x => (s x).image (f x)) encIn (encSortedFinset encB) :=
  (computable_sortedFinset_ofList
    (ComputableInPolyTime.mapWithInput (computable_sortedFinset_sort hs) hf)).of_enc_eq fun x =>
    congrArg (encSortedFinset encB) <| Finset.ext fun b => by
      simp only [List.mem_toFinset, List.mem_map, mem_sortedFinsetList, Finset.mem_image]

end Turing.MultiTapeTM

end

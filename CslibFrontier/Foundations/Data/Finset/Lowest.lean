/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Rank
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

/-!
# Initial segments of finite linearly ordered sets

`Finset.lowest k s` retains the elements with fewer than `k` predecessors in `s`.
Its members precede every omitted member, and its cardinality is `min k s.card`.
This finite rank specification avoids choosing an enumeration in the clients.

The proofs generalize the ordered-level argument in
[AlmanWilliams2026, Section 4.2], primary formal source
[Boxes.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/Boxes.lean) at `anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
The concrete consumer is the canonical tensor-box construction. No execution bound is asserted.

These initial-subset facts identify the highest starred coordinate of a canonical
tensor box and the remaining star set after replacing it. They use the existing
rank-filter initial subset rather than adding a second ordering or rank convention.

`Finset.lowest k S` keeps the `k` smallest elements of `S`. This file shows that it can be
maintained online: inserting a new element into the current selection and selecting again gives the
selection of the enlarged set (`Finset.lowest_insert_lowest`). A one-pass algorithm can therefore
keep only `k` elements, as the k-minimum-values sketch for distinct elements does
(`CslibFrontier.Computability.Streaming.DistinctElements`). It also characterizes when all selected
elements satisfy a property closed downwards (`Finset.forall_mem_lowest_iff`); for the property
`· < x`, this says that the `k`-th smallest element is below `x` exactly when at least `k` elements
are.

## Main results

* `Finset.lowest_eq_self`: a set of at most `k` elements is its own selection.
* `Finset.lowest_eq_lowest_of_subset`: the selection from `S` is also the selection from any
  intermediate set.
* `Finset.lowest_insert_lowest`: inserting into the selection and selecting again is selecting
  from the enlarged set.
* `Finset.forall_mem_lowest_iff`: the selected elements all satisfy a downward-closed property
  exactly when at least `k` elements do.
* `Cslib.ForMathlib.Finset.card_filter_card_lt_le`: under a key injective on a finite set, at
  most `k` elements have fewer than `k` elements below them.
-/

public section

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- The elements having fewer than `k` predecessors in the finite set. -/
@[expose] def lowest (k : ℕ) (s : Finset α) : Finset α :=
  s.filter fun x => orderedRank s x < k

/-- The selected elements belong to the original set. -/
theorem lowest_subset (k : ℕ) (S : Finset α) : lowest k S ⊆ S :=
  filter_subset _ _

/-- Membership is determined by the number of strictly smaller elements in the set. -/
@[simp] theorem mem_lowest {k : ℕ} {S : Finset α} {ℓ : α} :
    ℓ ∈ lowest k S ↔ ℓ ∈ S ∧ (S.filter fun ℓ' => ℓ' < ℓ).card < k := by
  rw [lowest, mem_filter]
  simp only [orderedRank]

/-- Every selected element precedes every unselected element of the set. -/
theorem lowest_lt {k : ℕ} {S : Finset α} {ℓ ℓ' : α} (hℓ : ℓ ∈ lowest k S)
    (hℓ' : ℓ' ∈ S \ lowest k S) : ℓ < ℓ' := by
  obtain ⟨hS, hbelow⟩ := mem_lowest.1 hℓ
  obtain ⟨hS', hnot⟩ := mem_sdiff.1 hℓ'
  by_contra hlt
  exact hnot (mem_lowest.2
    ⟨hS', ((orderedRank_strictMonoOn S).monotoneOn hS' hS (not_lt.1 hlt)).trans_lt hbelow⟩)

/-- An initial subset is determined by its cardinality. -/
theorem eq_lowest_of_lt {S T : Finset α} (hT : T ⊆ S)
    (h : ∀ ℓ ∈ T, ∀ ℓ' ∈ S \ T, ℓ < ℓ') : T = lowest T.card S := by
  ext ℓ
  rw [mem_lowest]
  constructor
  · -- Predecessors of a selected element belong to the initial subset.
    refine fun hℓ => ⟨hT hℓ, card_lt_card ⟨fun x hx => ?_,
      fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2⟩⟩
    exact Classical.byContradiction fun hxT =>
      lt_asymm (mem_filter.1 hx).2 (h ℓ hℓ x (mem_sdiff.2 ⟨(mem_filter.1 hx).1, hxT⟩))
  · -- All selected elements precede an omitted element.
    exact fun ⟨hℓS, hcard⟩ => Classical.byContradiction fun hℓT => hcard.not_ge
      (card_le_card fun x hx => mem_filter.2 ⟨hT hx, h x hx ℓ (mem_sdiff.2 ⟨hℓS, hℓT⟩)⟩)

/-- Selection saturates at the size of the original set. -/
theorem card_lowest (k : ℕ) (S : Finset α) : (lowest k S).card = min k S.card := by
  have hinj := (orderedRank_strictMonoOn S).injOn.mono (coe_subset.2 (lowest_subset k S))
  have hrange : ((range S.card).filter fun n => n < k) = range (min k S.card) :=
    Finset.ext fun _ => by simp [lt_min_iff, and_comm]
  rw [← card_image_of_injOn hinj, ← card_range (min k S.card), ← hrange, ← image_orderedRank,
    filter_image]
  rfl

end Finset

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- Membership of a finite initial subset is downward closed inside the original set. -/
theorem mem_lowest_of_le {S : Finset α} {k : ℕ} {x y : α}
    (hy : y ∈ lowest k S) (hx : x ∈ S) (hxy : x ≤ y) : x ∈ lowest k S :=
  mem_lowest.mpr ⟨hx, (card_le_card fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans_le hxy⟩).trans_lt
    (mem_lowest.mp hy).2⟩

/-- The last of the first `k` elements has precisely `k - 1` predecessors in the original set. -/
theorem card_filter_lt_max_lowest {S : Finset α} {k : ℕ} (hk : k ≤ S.card)
    (hne : (lowest k S).Nonempty) :
    (S.filter fun x => x < (lowest k S).max' hne).card + 1 = k := by
  have hc : (lowest k S).card = k := by rw [card_lowest, min_eq_left hk]
  have hf : (S.filter fun x => x < (lowest k S).max' hne) =
      (lowest k S).erase ((lowest k S).max' hne) := by
    ext x
    exact ⟨fun hx => let ⟨hxs, hlt⟩ := mem_filter.mp hx
        mem_erase.mpr ⟨hlt.ne, mem_lowest_of_le (max'_mem _ hne) hxs hlt.le⟩,
      fun hx => let ⟨hne', hx⟩ := mem_erase.mp hx
        mem_filter.mpr ⟨lowest_subset _ _ hx, lt_of_le_of_ne (le_max' _ x hx) hne'⟩⟩
  rw [hf, card_erase_of_mem (max'_mem _ hne), hc]
  have : 0 < k := hc ▸ hne.card_pos
  omega

/-- Removing the last selected element leaves the shorter initial subset. -/
theorem erase_max_lowest {S : Finset α} {k : ℕ} (hk : k ≤ S.card)
    (hne : (lowest k S).Nonempty) :
    (lowest k S).erase ((lowest k S).max' hne) = lowest (k - 1) S := by
  have hsub : (lowest k S).erase ((lowest k S).max' hne) ⊆ S :=
    (erase_subset _ _).trans (lowest_subset _ _)
  have hinit := eq_lowest_of_lt hsub fun x hx y hy => by
    obtain ⟨hxn, hx⟩ := mem_erase.mp hx
    by_cases hyq : y ∈ lowest k S
    · exact (by_contradiction fun hn => (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨hn, hyq⟩)) ▸
        lt_of_le_of_ne (le_max' _ x hx) hxn
    · exact lowest_lt hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyq⟩)
  simpa only [card_erase_of_mem (max'_mem _ hne), card_lowest, min_eq_left hk] using hinit

/-- Removing that coordinate from the ambient set leaves the same shorter initial subset. -/
theorem erase_max_lowest_erase {S : Finset α} {k : ℕ} (hk : k ≤ S.card)
    (hne : (lowest k S).Nonempty) :
    (lowest k S).erase ((lowest k S).max' hne) =
      lowest (k - 1) (S.erase ((lowest k S).max' hne)) := by
  have hsub : (lowest k S).erase ((lowest k S).max' hne) ⊆
      S.erase ((lowest k S).max' hne) := erase_subset_erase _ (lowest_subset _ _)
  have hinit := eq_lowest_of_lt hsub fun x hx y hy =>
    lowest_lt (mem_erase.mp hx).2 <| mem_sdiff.mpr
      ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, fun hyq =>
        (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1, hyq⟩)⟩
  simpa only [card_erase_of_mem (max'_mem _ hne), card_lowest, min_eq_left hk] using hinit

end Finset

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- A set with at most `k` elements is its own selection of `k` lowest elements. -/
theorem lowest_eq_self {k : ℕ} {S : Finset α} (h : S.card ≤ k) : lowest k S = S := by
  refine (lowest_subset k S).antisymm fun x hx => mem_lowest.2 ⟨hx, ?_⟩
  exact (card_lt_card (s := S.filter (· < x)) ⟨filter_subset _ _, fun hsub => lt_irrefl x
    (mem_filter.1 (hsub hx)).2⟩).trans_le h

/-- If `T ⊆ S` contains the `k` lowest elements of `S`, then they are also the `k` lowest elements
of `T`. -/
theorem lowest_eq_lowest_of_subset {k : ℕ} {S T : Finset α} (hTS : T ⊆ S)
    (hT : lowest k S ⊆ T) : lowest k T = lowest k S := by
  ext x
  simp only [mem_lowest]
  constructor
  · rintro ⟨hxT, hx⟩
    refine ⟨hTS hxT, ?_⟩
    by_contra hge
    rw [not_lt] at hge
    -- Every selected element of `S` is then below `x`, so `T` has `k` elements below `x`.
    have hxS : x ∉ lowest k S := fun h => by
      rw [mem_lowest] at h
      omega
    have hcard := card_le_card fun y hy =>
      mem_filter.2 ⟨hT hy, lowest_lt hy (mem_sdiff.2 ⟨hTS hxT, hxS⟩)⟩
    rw [card_lowest] at hcard
    rcases le_total S.card k with hle | hle
    · exact hxS (by rw [lowest_eq_self hle]; exact hTS hxT)
    · omega
  · rintro ⟨hxS, hx⟩
    exact ⟨hT (mem_lowest.2 ⟨hxS, hx⟩),
      lt_of_le_of_lt (card_le_card (filter_subset_filter _ hTS)) hx⟩

/-- **Online selection**: inserting `x` into the `k` lowest elements of `S` and selecting the `k`
lowest again gives the `k` lowest elements of `insert x S`. -/
theorem lowest_insert_lowest [DecidableEq α] (k : ℕ) (x : α) (S : Finset α) :
    lowest k (insert x (lowest k S)) = lowest k (insert x S) :=
  lowest_eq_lowest_of_subset (insert_subset_insert _ (lowest_subset _ _)) fun y hy => by
    rcases mem_insert.1 (lowest_subset _ _ hy) with rfl | hyS
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_lowest.2 ⟨hyS, lt_of_le_of_lt
        (card_le_card (filter_subset_filter _ (subset_insert _ _))) (mem_lowest.1 hy).2⟩)

/-- **Order statistics of a downward-closed property**: when `k ≤ #S`, the `k` lowest elements of
`S` all satisfy a property `P` closed downwards exactly when at least `k` elements of `S` do. -/
theorem forall_mem_lowest_iff {k : ℕ} {S : Finset α} (hk : k ≤ S.card) (P : α → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≤ y → P y → P x) :
    (∀ x ∈ lowest k S, P x) ↔ k ≤ (S.filter P).card := by
  constructor
  · intro h
    have := card_le_card fun x hx => mem_filter.2 ⟨lowest_subset k S hx, h x hx⟩
    rwa [card_lowest, min_eq_left hk] at this
  · intro h x hx
    by_contra hPx
    have hsub : S.filter P ⊆ S.filter (· < x) := fun y hy => by
      obtain ⟨hyS, hPy⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hyS, lt_of_not_ge fun hxy => hPx (hP x y hxy hPy)⟩
    exact absurd ((card_le_card hsub).trans_lt (mem_lowest.1 hx).2) (not_lt.2 h)

/-- Under a key that is injective on a finite set, at most `k` elements have fewer than `k`
elements below them: their keys are among the `k` lowest keys. -/
theorem _root_.Cslib.ForMathlib.Finset.card_filter_card_lt_le {ι : Type*} (s : Finset ι)
    (key : ι → α) (hkey : Set.InjOn key s) (k : ℕ) :
    (s.filter fun a => (s.filter fun b => key b < key a).card < k).card ≤ k := by
  classical
  have hsub : ((s.filter fun a => (s.filter fun b => key b < key a).card < k : Finset ι) : Set ι) ⊆
      s := coe_subset.2 (filter_subset _ _)
  refine (card_le_card_of_injOn key (fun a ha => ?_) (hkey.mono hsub)).trans
    ((card_lowest k (s.image key)).trans_le (min_le_left _ _))
  obtain ⟨has, hlt⟩ := mem_filter.1 (mem_coe.1 ha)
  rw [mem_coe, mem_lowest, filter_image,
    card_image_of_injOn (hkey.mono (coe_subset.2 (filter_subset _ _)))]
  exact ⟨mem_image_of_mem key has, hlt⟩

end Finset

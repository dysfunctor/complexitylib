/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecode

/-!
# Shapes and leaves of local data, and matching bundles

Local data (`Recipe.LocalData`) is a tree whose leaves are stage data and identity stages. This
file provides the generic tools to compare the local data of two selections of one history.

* The skeleton `Recipe.LocalData.skel` forgets the stage data of the leaves and the received
  widths of identity leaves; the postfix program with replaced leaves only depends on it
  (`Recipe.LocalData.flattenWith_skel`).
* The leaf at a path (`Recipe.LocalData.leafAt`), in the path convention of
  `Recipe.LocalData.flattenWith`. If the operation at every leaf path yields the recipe of the
  leaf, the replaced leaves hit (`Recipe.LocalData.picks_of_leafAt`).
* Deduplicated association lists (`Recipe.dedupKeys`, `Recipe.realizedDedup`): one entry per
  distinct key, answering the same lookups.
* Two bundles of prepared contractions with the same address and owner types match
  (`Recipe.Bundle.Match`) when their skeletons agree and their orders agree as numbers. Matching
  is preserved by `Bundle.identity`, `Bundle.rekey`, `Bundle.append` and `Bundle.ofHEq`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

/-! ### Lists of functions on `Fin` -/

/-- `List.ofFn` across an equality of lengths. -/
theorem ofFn_congr_length {α : Type*} {n m : ℕ} (h : n = m) {f : Fin n → α} {g : Fin m → α}
    (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) : List.ofFn f = List.ofFn g := by
  subst h
  exact congrArg List.ofFn (funext fun i => hfg i.val i.isLt)

/-! ### Skeletons -/

/-- Blank stage data of a shrinking stage. -/
def StageData.blank : StageData := ⟨0, [], [], []⟩

/-- Blank stage data of a refresh stage. -/
def CopyStageData.blank : CopyStageData := ⟨0, [], [], []⟩

mutual

/-- The skeleton of local data: blank leaves, identity leaves without received width, and the
same routes. -/
def LocalData.skel : LocalData → LocalData
  | .shrink _ => .shrink StageData.blank
  | .refresh _ => .refresh CopyStageData.blank
  | .identity fields _ => .identity fields 0
  | .rekey data route => .rekey data.skel route
  | .append upper lower route => .append upper.skel (LocalData.skelList lower) route

/-- The skeletons of a list of local data. -/
def LocalData.skelList : List LocalData → List LocalData
  | [] => []
  | data :: rest => data.skel :: LocalData.skelList rest

end

theorem LocalData.skel_shrink (a b : StageData) :
    (LocalData.shrink a).skel = (LocalData.shrink b).skel :=
  rfl

theorem LocalData.skel_refresh (a b : CopyStageData) :
    (LocalData.refresh a).skel = (LocalData.refresh b).skel :=
  rfl

theorem LocalData.skelList_eq_map (l : List LocalData) : LocalData.skelList l = l.map skel := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [LocalData.skelList, ih]

theorem LocalData.skelList_ofFn {n : ℕ} (f : Fin n → LocalData) :
    LocalData.skelList (List.ofFn f) = List.ofFn fun i => (f i).skel := by
  rw [skelList_eq_map, List.map_ofFn]
  rfl

theorem LocalData.length_skelList (l : List LocalData) : (LocalData.skelList l).length = l.length :=
  by simp [skelList_eq_map]

mutual

/-- **The postfix program with replaced leaves depends only on the skeleton.** -/
theorem LocalData.flattenWith_skel :
    ∀ (d : LocalData) (pick : List ℕ → TOp), d.skel.flattenWith pick = d.flattenWith pick
  | .shrink _, _ => rfl
  | .refresh _, _ => rfl
  | .identity _ _, _ => rfl
  | .rekey data route, pick => by
    simp only [LocalData.skel, LocalData.flattenWith, LocalData.flattenWith_skel data]
  | .append upper lower route, pick => by
    simp only [LocalData.skel, LocalData.flattenWith, LocalData.flattenWith_skel upper,
      LocalData.flattenWithList_skel lower, LocalData.length_skelList]

/-- The postfix programs with replaced leaves of a list depend only on the skeletons. -/
theorem LocalData.flattenWithList_skel :
    ∀ (l : List LocalData) (i : ℕ) (pick : List ℕ → TOp),
      LocalData.flattenWithList (LocalData.skelList l) i pick = LocalData.flattenWithList l i pick
  | [], _, _ => rfl
  | data :: rest, i, pick => by
    simp only [LocalData.skelList, LocalData.flattenWithList, LocalData.flattenWith_skel data,
      LocalData.flattenWithList_skel rest]

end

/-- Local data with equal skeletons have equal postfix programs with replaced leaves. -/
theorem LocalData.flattenWith_eq_of_skel {d d' : LocalData} (h : d.skel = d'.skel)
    (pick : List ℕ → TOp) : d.flattenWith pick = d'.flattenWith pick := by
  rw [← LocalData.flattenWith_skel d, h, LocalData.flattenWith_skel]

/-! ### Leaves -/

mutual

/-- The leaf at a path: child `0` of a rekeyed stage and of an append is its upper stage, and
child `i + 1` of an append is its lower stage `i`. -/
def LocalData.leafAt : LocalData → List ℕ → Option LocalData
  | .shrink data, [] => some (.shrink data)
  | .refresh data, [] => some (.refresh data)
  | .identity fields width, [] => some (.identity fields width)
  | .shrink _, _ :: _ => none
  | .refresh _, _ :: _ => none
  | .identity _ _, _ :: _ => none
  | .rekey _ _, [] => none
  | .rekey data _, 0 :: p => data.leafAt p
  | .rekey _ _, (_ + 1) :: _ => none
  | .append _ _ _, [] => none
  | .append upper _ _, 0 :: p => upper.leafAt p
  | .append _ lower _, (i + 1) :: p => LocalData.leafAtList lower i p

/-- The leaf at a path of lower stage `i` of a list. -/
def LocalData.leafAtList : List LocalData → ℕ → List ℕ → Option LocalData
  | [], _, _ => none
  | data :: _, 0, p => data.leafAt p
  | _ :: rest, i + 1, p => LocalData.leafAtList rest i p

end

theorem LocalData.leafAtList_eq (l : List LocalData) (i : ℕ) (p : List ℕ) :
    LocalData.leafAtList l i p = (l[i]?).bind (·.leafAt p) := by
  induction l generalizing i with
  | nil => rfl
  | cons d l ih =>
    rcases i with _ | i
    · rfl
    · simp [LocalData.leafAtList, ih]

theorem LocalData.leafAtList_ofFn {n : ℕ} (f : Fin n → LocalData) (i : ℕ) (p : List ℕ) :
    LocalData.leafAtList (List.ofFn f) i p =
      if h : i < n then (f ⟨i, h⟩).leafAt p else none := by
  rw [leafAtList_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- A leaf is a stage-data or identity leaf. -/
def LocalData.IsLeaf : LocalData → Prop
  | .shrink _ => True
  | .refresh _ => True
  | .identity _ _ => True
  | _ => False

mutual

theorem LocalData.isLeaf_of_leafAt :
    ∀ (d : LocalData) (p : List ℕ) {ℓ : LocalData}, d.leafAt p = some ℓ → ℓ.IsLeaf
  | .shrink _, [], _, h => by cases h; trivial
  | .refresh _, [], _, h => by cases h; trivial
  | .identity _ _, [], _, h => by cases h; trivial
  | .shrink _, _ :: _, _, h => by cases h
  | .refresh _, _ :: _, _, h => by cases h
  | .identity _ _, _ :: _, _, h => by cases h
  | .rekey _ _, [], _, h => by cases h
  | .rekey data _, 0 :: p, _, h => LocalData.isLeaf_of_leafAt data p h
  | .rekey _ _, (_ + 1) :: _, _, h => by cases h
  | .append _ _ _, [], _, h => by cases h
  | .append upper _ _, 0 :: p, _, h => LocalData.isLeaf_of_leafAt upper p h
  | .append _ lower _, (i + 1) :: p, _, h => LocalData.isLeaf_of_leafAtList lower i p h

theorem LocalData.isLeaf_of_leafAtList :
    ∀ (l : List LocalData) (i : ℕ) (p : List ℕ) {ℓ : LocalData},
      LocalData.leafAtList l i p = some ℓ → ℓ.IsLeaf
  | [], _, _, _, h => by cases h
  | data :: _, 0, p, _, h => LocalData.isLeaf_of_leafAt data p h
  | _ :: rest, i + 1, p, _, h => LocalData.isLeaf_of_leafAtList rest i p h

end

mutual

/-- The skeleton has the skeletons of the leaves. -/
theorem LocalData.leafAt_skel :
    ∀ (d : LocalData) (p : List ℕ), d.skel.leafAt p = (d.leafAt p).map skel
  | .shrink _, [] => rfl
  | .refresh _, [] => rfl
  | .identity _ _, [] => rfl
  | .shrink _, _ :: _ => rfl
  | .refresh _, _ :: _ => rfl
  | .identity _ _, _ :: _ => rfl
  | .rekey _ _, [] => rfl
  | .rekey data _, 0 :: p => LocalData.leafAt_skel data p
  | .rekey _ _, (_ + 1) :: _ => rfl
  | .append _ _ _, [] => rfl
  | .append upper _ _, 0 :: p => LocalData.leafAt_skel upper p
  | .append _ lower _, (i + 1) :: p => LocalData.leafAtList_skel lower i p

theorem LocalData.leafAtList_skel :
    ∀ (l : List LocalData) (i : ℕ) (p : List ℕ),
      LocalData.leafAtList (LocalData.skelList l) i p = (LocalData.leafAtList l i p).map skel
  | [], _, _ => rfl
  | data :: _, 0, p => LocalData.leafAt_skel data p
  | _ :: rest, i + 1, p => LocalData.leafAtList_skel rest i p

end

/-- **Equal skeletons have corresponding leaves.** -/
theorem LocalData.exists_leafAt_of_skel {d d' : LocalData} (h : d.skel = d'.skel) {p : List ℕ}
    {ℓ : LocalData} (hp : d.leafAt p = some ℓ) :
    ∃ ℓ', d'.leafAt p = some ℓ' ∧ ℓ.skel = ℓ'.skel := by
  have h₁ := LocalData.leafAt_skel d p
  rw [h, LocalData.leafAt_skel d' p, hp] at h₁
  cases h' : d'.leafAt p with
  | none => rw [h'] at h₁; cases h₁
  | some ℓ' =>
    rw [h'] at h₁
    exact ⟨ℓ', rfl, (Option.some.inj h₁).symm⟩

mutual

/-- **The replaced leaves hit** when the operation at every leaf path yields the leaf's recipe. -/
theorem LocalData.picks_of_leafAt (regs : List ℕ) :
    ∀ (d : LocalData) (pick : List ℕ → TOp),
      (∀ p ℓ, d.leafAt p = some ℓ → (pick p).Yields regs ℓ.recipe) → d.Picks regs pick
  | .shrink data, pick, h => h [] (.shrink data) rfl
  | .refresh data, pick, h => h [] (.refresh data) rfl
  | .identity fields width, pick, h => h [] (.identity fields width) rfl
  | .rekey data _, pick, h =>
    LocalData.picks_of_leafAt regs data _ fun p ℓ hp => h (0 :: p) ℓ hp
  | .append upper lower _, pick, h =>
    ⟨LocalData.picksList_of_leafAt regs lower 1 pick fun j p ℓ hp => by
        simpa [Nat.add_comm] using h ((j + 1) :: p) ℓ hp,
      LocalData.picks_of_leafAt regs upper _ fun p ℓ hp => h (0 :: p) ℓ hp⟩

/-- The replaced leaves of a list hit when the operation at every leaf path yields the leaf's
recipe. -/
theorem LocalData.picksList_of_leafAt (regs : List ℕ) :
    ∀ (l : List LocalData) (i : ℕ) (pick : List ℕ → TOp),
      (∀ j p ℓ, LocalData.leafAtList l j p = some ℓ → (pick ((i + j) :: p)).Yields regs ℓ.recipe) →
        LocalData.PicksList regs l i pick
  | [], _, _, _ => trivial
  | data :: rest, i, pick, h =>
    ⟨LocalData.picks_of_leafAt regs data _ fun p ℓ hp => by simpa using h 0 p ℓ hp,
      LocalData.picksList_of_leafAt regs rest (i + 1) pick fun j p ℓ hp => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) p ℓ hp⟩

end

/-! ### Agreeing leaves -/

/-- **Two local data agree on their leaves**, keyed by `keys`: at every path where both have a
leaf, the leaves are equal when the two value maps agree on the keys of the path. -/
def LocalData.LeafAgree {Q : Type*} (d d' : LocalData) (keys : List ℕ → List Q)
    (val val' : Q → ℕ) : Prop :=
  ∀ p ℓ ℓ', d.leafAt p = some ℓ → d'.leafAt p = some ℓ' → (∀ q ∈ keys p, val q = val' q) →
    ℓ = ℓ'

namespace LocalData.LeafAgree

variable {Q : Type*} {keys : List ℕ → List Q} {val val' : Q → ℕ}

theorem shrink {a b : StageData} (h : (∀ q ∈ keys [], val q = val' q) → a = b) :
    LeafAgree (.shrink a) (.shrink b) keys val val' := by
  rintro (_ | _) ℓ ℓ' h₁ h₂ hk
  · cases h₁; cases h₂; rw [h hk]
  · cases h₁

theorem refresh {a b : CopyStageData} (h : (∀ q ∈ keys [], val q = val' q) → a = b) :
    LeafAgree (.refresh a) (.refresh b) keys val val' := by
  rintro (_ | _) ℓ ℓ' h₁ h₂ hk
  · cases h₁; cases h₂; rw [h hk]
  · cases h₁

theorem identity {fields w w' : ℕ} (h : (∀ q ∈ keys [], val q = val' q) → w = w') :
    LeafAgree (.identity fields w) (.identity fields w') keys val val' := by
  rintro (_ | _) ℓ ℓ' h₁ h₂ hk
  · cases h₁; cases h₂; rw [h hk]
  · cases h₁

theorem rekey {d d' : LocalData} {r r' : List (Option ℕ)}
    (h : LeafAgree d d' (fun p => keys (0 :: p)) val val') :
    LeafAgree (.rekey d r) (.rekey d' r') keys val val' := by
  rintro (_ | ⟨_ | i, p⟩) ℓ ℓ' h₁ h₂ hk
  · cases h₁
  · exact h p ℓ ℓ' h₁ h₂ hk
  · cases h₁

theorem append {u u' : LocalData} {l l' : List LocalData} {r r' : LocalRecipe.Route}
    (hu : LeafAgree u u' (fun p => keys (0 :: p)) val val')
    (hl : ∀ i p ℓ ℓ', LocalData.leafAtList l i p = some ℓ →
      LocalData.leafAtList l' i p = some ℓ' → (∀ q ∈ keys ((i + 1) :: p), val q = val' q) →
        ℓ = ℓ') :
    LeafAgree (.append u l r) (.append u' l' r') keys val val' := by
  rintro (_ | ⟨_ | i, p⟩) ℓ ℓ' h₁ h₂ hk
  · cases h₁
  · exact hu p ℓ ℓ' h₁ h₂ hk
  · exact hl i p ℓ ℓ' h₁ h₂ hk

theorem map_iff {Q' : Type*} (f : Q → Q') {d d' : LocalData} {val val' : Q' → ℕ} :
    LeafAgree d d' (fun p => (keys p).map f) val val' ↔
      LeafAgree d d' keys (val ∘ f) (val' ∘ f) := by
  simp [LeafAgree]

theorem mono {d d' : LocalData} {keys' : List ℕ → List Q} (h : LeafAgree d d' keys val val')
    (hk : ∀ p, ∀ q ∈ keys p, q ∈ keys' p) : LeafAgree d d' keys' val val' :=
  fun p ℓ ℓ' h₁ h₂ hv => h p ℓ ℓ' h₁ h₂ fun q hq => hv q (hk p q hq)

theorem congr_val {d d' : LocalData} {val₂ val₂' : Q → ℕ} (h : LeafAgree d d' keys val val')
    (hv : ∀ p, ∀ q ∈ keys p, val₂ q = val₂' q → val q = val' q) :
    LeafAgree d d' keys val₂ val₂' :=
  fun p ℓ ℓ' h₁ h₂ hk => h p ℓ ℓ' h₁ h₂ fun q hq => hv p q hq (hk q hq)

end LocalData.LeafAgree

/-! ### Deduplicated association lists -/

/-- Keep the first entry of every key. -/
def dedupKeys {α : Type*} (l : List (List ℕ × α)) : List (List ℕ × α) :=
  l.foldr (fun q acc => q :: acc.filter fun q' => q'.1 != q.1) []

theorem lookup_filter_ne {α : Type*} (l : List (List ℕ × α)) {k k' : List ℕ} (h : k ≠ k') :
    (l.filter fun q => q.1 != k').lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases hq : q.1 = k'
    · have hk : (k == k') = false := by simpa using h
      simp [List.filter, hq, List.lookup, hk, ih]
    · have hq' : (q.1 != k') = true := by simpa using hq
      simp only [List.filter, hq']
      obtain ⟨a, b⟩ := q
      simp only [List.lookup]
      split <;> simp_all

/-- **Deduplication answers the same lookups.** -/
theorem lookup_dedupKeys {α : Type*} (l : List (List ℕ × α)) (k : List ℕ) :
    (dedupKeys l).lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    change ((a, b) :: (dedupKeys l).filter fun q' => q'.1 != a).lookup k = _
    by_cases hk : k = a
    · subst hk
      simp [List.lookup]
    · have hb : (k == a) = false := by simpa using hk
      simp only [List.lookup, hb]
      rw [lookup_filter_ne _ hk, ih]

/-- The entries of a deduplicated list are entries of the list. -/
theorem mem_of_mem_dedupKeys {α : Type*} {l : List (List ℕ × α)} {q : List ℕ × α}
    (h : q ∈ dedupKeys l) : q ∈ l := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    change q ∈ a :: (dedupKeys l).filter _ at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp h).1)

/-- **A deduplicated list has one entry per distinct key.** -/
theorem nodup_keys_dedupKeys {α : Type*} (l : List (List ℕ × α)) :
    ((dedupKeys l).map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    change (((a :: (dedupKeys l).filter fun q' => q'.1 != a.1)).map Prod.fst).Nodup
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      have := (List.mem_filter.mp hq).2
      simp [he] at this
    · exact ih.sublist ((List.filter_sublist (p := fun q' : List ℕ × α => q'.1 != a.1)).map
        Prod.fst)

/-- The number of entries of a deduplicated list is at most the number of distinct keys of any
list containing its keys. -/
theorem length_dedupKeys_le {α : Type*} (l : List (List ℕ × α)) (keys : Finset (List ℕ))
    (h : ∀ q ∈ l, q.1 ∈ keys) : (dedupKeys l).length ≤ keys.card := by
  classical
  have hn := nodup_keys_dedupKeys l
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hn]
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  exact h q (mem_of_mem_dedupKeys hq)

/-- The deduplicated association list of the realized cases of a finite family: one entry per
distinct realized key. -/
noncomputable def realizedDedup {J α : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    (key : J → List ℕ) (val : J → α) : List (List ℕ × α) :=
  dedupKeys (realized P key val)

/-- **A deduplicated realized table answers every realized key**, when realized members with
equal keys have equal values. -/
theorem lookup_realizedDedup {J α : Type*} [Fintype J] {P : J → Prop} [DecidablePred P]
    {key : J → List ℕ} {val : J → α}
    (cong : ∀ j j', P j → P j' → key j = key j' → val j = val j') {j : J} (hj : P j) :
    (realizedDedup P key val).lookup (key j) = some (val j) := by
  rw [realizedDedup, lookup_dedupKeys]
  exact lookup_realized cong hj

/-- The keys of a deduplicated realized table are realized keys. -/
theorem key_mem_of_mem_realizedDedup {J α : Type*} [Fintype J] {P : J → Prop} [DecidablePred P]
    {key : J → List ℕ} {val : J → α} {q : List ℕ × α} (h : q ∈ realizedDedup P key val) :
    ∃ j, P j ∧ q.1 = key j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (mem_of_mem_dedupKeys h)
  exact ⟨j, by simpa using hj, rfl⟩

/-! ### Matching bundles -/

section Match

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- **Two bundles match** when their skeletons agree and their address and owner orders agree
as numbers. -/
structure Bundle.Match {eval : PreparedContraction N M place A}
    {eval' : PreparedContraction N' M' place A} {v : W} {bank : eval.ScalarBank v scalar}
    {bank' : eval'.ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // place u = v} → ((e : E) → BitString (N'.width e)) → List Bool}
    (b : Bundle eval v bank recOf lowerRec) (b' : Bundle eval' v bank' recOf' lowerRec') : Prop
    where
  /-- The skeletons agree. -/
  skel : b.data.skel = b'.data.skel
  /-- The address orders agree as numbers. -/
  order : ∀ a, (b.order a : ℕ) = b'.order a
  /-- The owner orders agree as numbers. -/
  owners : ∀ u, (b.owners u : ℕ) = b'.owners u

variable {eval : PreparedContraction N M place A} {eval' : PreparedContraction N' M' place A}
  {v : W} {bank : eval.ScalarBank v scalar} {bank' : eval'.ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {recOf' : ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  {lowerRec' : {u : V // place u = v} → ((e : E) → BitString (N'.width e)) → List Bool}

theorem eq_of_finEquivs {X : Type*} {n m : ℕ} (f : X ≃ Fin n) (g : X ≃ Fin m) : n = m :=
  Fin.equiv_iff_eq.mp ⟨f.symm.trans g⟩

namespace Bundle.Match

variable {b : Bundle eval v bank recOf lowerRec} {b' : Bundle eval' v bank' recOf' lowerRec'}

theorem symm (h : Match b b') : Match b' b :=
  ⟨h.skel.symm, fun a => (h.order a).symm, fun u => (h.owners u).symm⟩

omit b' in
theorem oldOut_length (b' : Bundle eval' v bank' recOf' lowerRec') :
    b.data.recipe.oldOut.length = b'.data.recipe.oldOut.length :=
  eq_of_finEquivs b.owners b'.owners

omit b' in
theorem fields_length (b' : Bundle eval' v bank' recOf' lowerRec') :
    b.data.recipe.fields.length = b'.data.recipe.fields.length :=
  eq_of_finEquivs b.order b'.order

/-- Matching bundles number their owners alike. -/
theorem owners_symm (h : Match b b') (i : ℕ) (hi : i < b.data.recipe.oldOut.length)
    (hi' : i < b'.data.recipe.oldOut.length) : b.owners.symm ⟨i, hi⟩ = b'.owners.symm ⟨i, hi'⟩ :=
  b'.owners.injective (Fin.ext (by rw [← h.owners, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]))

/-- Matching bundles number their addresses alike. -/
theorem order_symm (h : Match b b') (i : ℕ) (hi : i < b.data.recipe.fields.length)
    (hi' : i < b'.data.recipe.fields.length) : b.order.symm ⟨i, hi⟩ = b'.order.symm ⟨i, hi'⟩ :=
  b'.order.injective (Fin.ext (by rw [← h.order, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]))

end Bundle.Match

/-- Identity bundles with the same address order match. -/
theorem Bundle.Match.identity (A : V → Type) (v : V)
    {bank : (PreparedContraction.identity N A).ScalarBank v scalar}
    {bank' : (PreparedContraction.identity N' A).ScalarBank v scalar}
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {recOf' : ((e : E) → BitString (N'.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec' : {u : V // id u = v} → ((e : E) → BitString (N'.width e)) → List Bool}
    {fields width width' : ℕ} (order : A v ≃ Fin fields)
    (hlen : ∀ bits, (recOf bits).length = width) (hlen' : ∀ bits, (recOf' bits).length = width')
    (hrec : ∀ u bits, lowerRec u bits = recOf bits)
    (hrec' : ∀ u bits, lowerRec' u bits = recOf' bits) :
    Bundle.Match (Bundle.identity A v bank order hlen hrec)
      (Bundle.identity A v bank' order hlen' hrec') :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Rekeyed bundles of matching bundles, with the same new address order, match. -/
theorem Bundle.Match.rekey {A' : W → Type} (key : ∀ v, A v → A' v)
    (decode : ∀ v, A' v → Option (A v)) {bank : (eval.rekey key decode).ScalarBank v scalar}
    {bank' : (eval'.rekey key decode).ScalarBank v scalar} {c : ℕ} (order' : A' v ≃ Fin c)
    {inner : Bundle eval v bank.unrekey recOf lowerRec}
    {inner' : Bundle eval' v bank'.unrekey recOf' lowerRec'} (h : Bundle.Match inner inner') :
    Bundle.Match (Bundle.rekey key decode order' inner) (Bundle.rekey key decode order' inner') :=
  ⟨by simp only [Bundle.rekey, LocalData.skel, h.skel, h.order], fun _ => rfl, h.owners⟩

/-- **Transported bundles.** A bundle transported across an equality of output networks has the
data and the orders of the bundle at some scalar bank. -/
theorem Bundle.ofHEq_spec {M'' : WidthNetwork src' dst' K} (hM : M = M'')
    {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
    (he : HEq eval₀ eval'') {v : W} {bank'' : eval''.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval₀.ScalarBank v scalar, Bundle eval₀ v bank (recOf M.width) lowerRec) :
    ∃ bank, (Bundle.ofHEq hM he recOf b (bank' := bank'')).data = (b bank).data ∧
      (∀ a, ((Bundle.ofHEq hM he recOf b (bank' := bank'')).order a : ℕ) = (b bank).order a) ∧
      ∀ u, ((Bundle.ofHEq hM he recOf b (bank' := bank'')).owners u : ℕ) = (b bank).owners u := by
  subst hM
  cases he
  exact ⟨bank'', rfl, fun _ => rfl, fun _ => rfl⟩

section OfHEq

variable {M'' : WidthNetwork src' dst' K} (hM : M = M'')
  {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
  (he : HEq eval₀ eval'') {bank'' : eval''.ScalarBank v scalar}
  (recOf₀ : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
  {lowerRec₀ : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  (b₀ : ∀ bank : eval₀.ScalarBank v scalar, Bundle eval₀ v bank (recOf₀ M.width) lowerRec₀)

/-- A transported bundle matches a bundle matched by the bundle at every scalar bank. -/
theorem Bundle.Match.ofHEq_left {X : Bundle eval' v bank' recOf' lowerRec'}
    (h : ∀ bank, Bundle.Match (b₀ bank) X) :
    Bundle.Match (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) X := by
  obtain ⟨bank, hd, ho, hw⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  refine ⟨?_, fun a => (ho a).trans ((h bank).order a), fun u => (hw u).trans ((h bank).owners u)⟩
  rw [hd]
  exact (h bank).skel

/-- A bundle matching the bundle at every scalar bank matches the transported bundle. -/
theorem Bundle.Match.ofHEq_right {X : Bundle eval' v bank' recOf' lowerRec'}
    (h : ∀ bank, Bundle.Match X (b₀ bank)) :
    Bundle.Match X (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')) :=
  (Bundle.Match.ofHEq_left hM he recOf₀ b₀ fun bank => (h bank).symm).symm

theorem Bundle.leafAgree_ofHEq_left {Q : Type*} {keys : List ℕ → List Q} {val val' : Q → ℕ}
    {d : LocalData} (h : ∀ bank, LocalData.LeafAgree (b₀ bank).data d keys val val') :
    LocalData.LeafAgree (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')).data d keys val val' := by
  obtain ⟨bank, hd, -, -⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  rw [hd]
  exact h bank

theorem Bundle.leafAgree_ofHEq_right {Q : Type*} {keys : List ℕ → List Q} {val val' : Q → ℕ}
    {d : LocalData} (h : ∀ bank, LocalData.LeafAgree d (b₀ bank).data keys val val') :
    LocalData.LeafAgree d (Bundle.ofHEq hM he recOf₀ b₀ (bank' := bank'')).data keys val val' := by
  obtain ⟨bank, hd, -, -⟩ := Bundle.ofHEq_spec hM he recOf₀ b₀ (bank'' := bank'')
  rw [hd]
  exact h bank

end OfHEq

end Match

/-! ### Matching appended bundles -/

/-- The owner route depends only on the counts. -/
theorem ownerRoute_congr {m m' : ℕ} (h : m = m') {c : Fin m → ℕ} {c' : Fin m' → ℕ}
    (hc : ∀ (i : ℕ) (hi : i < m), c ⟨i, hi⟩ = c' ⟨i, h ▸ hi⟩) : ownerRoute c = ownerRoute c' := by
  subst h
  obtain rfl : c = c' := funext fun i => hc i.val i.isLt
  rfl

/-- The lexicographic number of a pair depends only on the counts and the numbers. -/
theorem finSigmaFinEquiv_congr {m m' : ℕ} (h : m = m') {c : Fin m → ℕ} {c' : Fin m' → ℕ}
    (hc : ∀ (i : ℕ) (hi : i < m), c ⟨i, hi⟩ = c' ⟨i, h ▸ hi⟩) (i : Fin m) (j : Fin (c i))
    (i' : Fin m') (j' : Fin (c' i')) (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') :
    (finSigmaFinEquiv ⟨i, j⟩ : ℕ) = finSigmaFinEquiv ⟨i', j'⟩ := by
  subst h
  obtain rfl : c = c' := funext fun i => hc i.val i.isLt
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : j = j' := Fin.ext hj
  rfl

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N N' : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
  {T T' : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {a' : PreparedContraction N' M' first A} {b' : PreparedContraction M' T' last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {recOf' : ((e : H) → BitString (T'.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerB' : {z // last z = v} → ((e : F) → BitString (M'.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}
  {lowerA' : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N'.width e)) → List Bool}
  (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (bank' : (a'.append b' earlierKey decode).ScalarBank v scalar)
  {ub : Bundle b v bank.upper recOf lowerB} {ub' : Bundle b' v bank'.upper recOf' lowerB'}
  {lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid)}
  {lb' : ∀ mid, Bundle a' mid.val (bank'.lower mid) (lowerB' mid) (lowerA' mid)}

/-- The lower data of an appended bundle, element by element. -/
theorem Bundle.leafAtList_lowers (i : ℕ) (p : List ℕ) :
    LocalData.leafAtList (Bundle.lowers bank ub lb) i p =
      if h : i < ub.data.recipe.oldOut.length then
        (lb (ub.owners.symm ⟨i, h⟩)).data.leafAt p else none :=
  LocalData.leafAtList_ofFn _ i p

theorem Bundle.lowerCounts_eq (i : Fin ub.data.recipe.oldOut.length) :
    Bundle.lowerCounts bank ub lb i = (lb (ub.owners.symm i)).data.recipe.oldOut.length := by
  unfold Bundle.lowerCounts Bundle.lowers
  rw [lowerAt_recipes_ofFn]

/-- **Appended bundles of matching bundles match.** -/
theorem Bundle.Match.append (hu : Bundle.Match ub ub')
    (hl : ∀ mid, Bundle.Match (lb mid) (lb' mid)) :
    Bundle.Match (Bundle.append bank ub lb) (Bundle.append bank' ub' lb') := by
  have hlen := Bundle.Match.oldOut_length (b := ub) ub'
  have hmid (i : ℕ) (hi : i < ub.data.recipe.oldOut.length)
      (hi' : i < ub'.data.recipe.oldOut.length) :
      ub.owners.symm ⟨i, hi⟩ = ub'.owners.symm ⟨i, hi'⟩ := hu.owners_symm i hi hi'
  have hcount (i : ℕ) (hi : i < ub.data.recipe.oldOut.length) :
      Bundle.lowerCounts bank ub lb ⟨i, hi⟩ = Bundle.lowerCounts bank' ub' lb' ⟨i, hlen ▸ hi⟩ := by
    rw [Bundle.lowerCounts_eq, Bundle.lowerCounts_eq, hmid i hi (hlen ▸ hi)]
    exact Bundle.Match.oldOut_length _
  refine ⟨?_, fun _ => ?_, fun u => ?_⟩
  · change LocalData.append ub.data.skel (LocalData.skelList (Bundle.lowers bank ub lb))
      (Bundle.appendRoute bank ub lb) = LocalData.append ub'.data.skel
      (LocalData.skelList (Bundle.lowers bank' ub' lb')) (Bundle.appendRoute bank' ub' lb')
    rw [hu.skel]
    congr 1
    · unfold Bundle.lowers
      rw [LocalData.skelList_ofFn, LocalData.skelList_ofFn]
      refine ofFn_congr_length hlen fun i hi => ?_
      rw [hmid i hi (hlen ▸ hi)]
      exact (hl _).skel
    · unfold Bundle.appendRoute fieldRoute
      congr 1
      · refine ofFn_congr_length (Bundle.Match.fields_length (b := ub) ub') fun i hi => ?_
        rw [hu.order_symm i hi (Bundle.Match.fields_length (b := ub) ub' ▸ hi)]
        cases decode v (ub'.order.symm ⟨i, _⟩) with
        | none => rfl
        | some p => simp [hu.owners, (hl p.1).order]
      · exact ownerRoute_congr hlen hcount
  · exact hu.order _
  · simp only [Bundle.append, Bundle.appendOwners]
    exact finSigmaFinEquiv_congr hlen hcount _ _ _ _ (hu.owners _) ((hl _).owners _)

/-- **Appended bundles agree on their leaves** when the upper bundles match and agree on their
leaves, and the lower bundles agree on theirs, keyed by the owner number. -/
theorem Bundle.leafAgree_append {Q : Type*} {keys : List ℕ → List Q} {val val' : Q → ℕ}
    (hu : Bundle.Match ub ub')
    (hU : LocalData.LeafAgree ub.data ub'.data (fun p => keys (0 :: p)) val val')
    (hL : ∀ mid, LocalData.LeafAgree (lb mid).data (lb' mid).data
      (fun p => keys (((ub.owners mid : ℕ) + 1) :: p)) val val') :
    LocalData.LeafAgree (Bundle.append bank ub lb).data (Bundle.append bank' ub' lb').data keys
      val val' := by
  change LocalData.LeafAgree (.append ub.data (Bundle.lowers bank ub lb)
    (Bundle.appendRoute bank ub lb)) (.append ub'.data (Bundle.lowers bank' ub' lb')
    (Bundle.appendRoute bank' ub' lb')) keys val val'
  refine LocalData.LeafAgree.append hU fun i p ℓ ℓ' h₁ h₂ hk => ?_
  rw [Bundle.leafAtList_lowers] at h₁ h₂
  split_ifs at h₁ with hi
  split_ifs at h₂ with hi'
  rw [← hu.owners_symm i hi hi'] at h₂
  have := hL (ub.owners.symm ⟨i, hi⟩)
  rw [Equiv.apply_symm_apply] at this
  exact this p ℓ ℓ' h₁ h₂ hk

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

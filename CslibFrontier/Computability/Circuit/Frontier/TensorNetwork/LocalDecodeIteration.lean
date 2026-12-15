/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeHalo

/-!
# The local recipe of a decoded summand, from a fixed head

Fix a weighted family of placement histories whose summands carry fixed-grid certificates, and a
terminal position `x`. The head `BlockTables.localHead` has one entry per value of the layout
bits: the register program of the layout bits, and the postfix program of the local data of a
representative summand with these layout bits, every leaf replaced by a table of the realized
leaves over all decoded summands with these layout bits, keyed by the registers of the keys of
the leaf.

On the guess tape of any decoded summand, restricted to the union halo of `x`, the generic
decoder `Recipe.decodeRecipe` on this head and the layout bits of the summand computes the recipe
of the local data of the summand (`BlockTables.extract_eq_decode`): the local data of all
summands with the same layout bits have the same skeleton, and the same leaf wherever the halo
quantities keying the leaf agree; the registers hold these quantities.

## Main definitions

* `Recipe.leafPick`: the operation replacing a leaf, from a realized table.
* `BlockTables.layoutBits`: the layout bits of a placement history, as one list.
* `BlockTables.layoutTable` indexes rows by the value of the layout bits.
* `BlockTables.localHeadOf`: the local decoder head for a specified choice of stage orders.
* `BlockTables.localHead`: the same head in the canonical orders.

## Main results

* `BlockTables.extract_eq_decode_of_orders`: the decoder computes the recipe of every
  decoded summand for any choice of stage orders.
* `BlockTables.extract_eq_decode`: the specialization to the canonical orders.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

/-- The stage data of a shrinking leaf, and blank stage data otherwise. -/
def LocalData.shrinkPart : Option LocalData → StageData
  | some (.shrink data) => data
  | _ => StageData.blank

/-- The stage data of a refresh leaf, and blank stage data otherwise. -/
def LocalData.refreshPart : Option LocalData → CopyStageData
  | some (.refresh data) => data
  | _ => CopyStageData.blank

/-- The received width of an identity leaf, and `0` otherwise. -/
def LocalData.widthPart : Option LocalData → ℕ
  | some (.identity _ width) => width
  | _ => 0

/-- **The operation replacing a leaf**, of the kind of the leaf `ℓ₀` of a representative: a table
of the realized leaves of the members of a finite family satisfying `P`, keyed by `key`, looked
up at the key of the registers `keys`. -/
noncomputable def leafPick {J : Type*} [Fintype J] (P : J → Prop) [DecidablePred P]
    (key : J → List ℕ) (leaf : J → Option LocalData) (keys : List ℕ) : Option LocalData → TOp
  | some (.shrink _) => .shrink keys (realizedDedup P key fun j => LocalData.shrinkPart (leaf j))
  | some (.refresh _) =>
    .refresh keys (realizedDedup P key fun j => LocalData.refreshPart (leaf j))
  | some (.identity fields _) =>
    .identity fields keys (realizedDedup P key fun j => LocalData.widthPart (leaf j))
  | _ => .rekey []

/-- **The operation replacing a leaf yields the leaf of every realized member**, when members
with equal keys have equal leaves and the leaf has the skeleton of the representative leaf. -/
theorem yields_leafPick {J : Type*} [Fintype J] {P : J → Prop} [DecidablePred P]
    {key : J → List ℕ} {leaf : J → Option LocalData}
    (cong : ∀ j j', P j → P j' → key j = key j' → leaf j = leaf j') {j : J} (hj : P j)
    {regs keys : List ℕ} (hk : keyOfRegs regs keys = key j) {ℓ₀ ℓ : LocalData}
    (hℓ : leaf j = some ℓ) (hs : ℓ₀.skel = ℓ.skel) (h₀ : ℓ₀.IsLeaf) :
    (leafPick P key leaf keys (some ℓ₀)).Yields regs ℓ.recipe := by
  have hc {α : Type} (f : Option LocalData → α) :
      (realizedDedup P key fun j => f (leaf j)).lookup (keyOfRegs regs keys) = some (f (some ℓ)) :=
    by rw [hk, lookup_realizedDedup (fun j j' hj hj' h => congrArg f (cong j j' hj hj' h)) hj, hℓ]
  rcases ℓ₀ with d₀ | d₀ | ⟨f₀, w₀⟩ | _ | _
  · rcases ℓ with d | d | ⟨f, w⟩ | _ | _ <;> simp only [LocalData.skel, reduceCtorEq] at hs
    exact TOp.yields_shrink (hc LocalData.shrinkPart)
  · rcases ℓ with d | d | ⟨f, w⟩ | _ | _ <;> simp only [LocalData.skel, reduceCtorEq] at hs
    exact TOp.yields_refresh (hc LocalData.refreshPart)
  · rcases ℓ with d | d | ⟨f, w⟩ | _ | _ <;>
      simp only [LocalData.skel, reduceCtorEq, LocalData.identity.injEq, and_true] at hs
    subst hs
    exact TOp.yields_identity (hc LocalData.widthPart)
  · exact h₀.elim
  · exact h₀.elim

/-- **Leaves agreeing on their keys are equal**, for local data of one skeleton. -/
theorem LocalData.leafAt_eq_of_leafAgree {Q : Type*} {d d' : LocalData} {keys : List ℕ → List Q}
    {val val' : Q → ℕ} (hs : d.skel = d'.skel) (ha : LocalData.LeafAgree d d' keys val val')
    (p : List ℕ) (hk : ∀ q ∈ keys p, val q = val' q) : d.leafAt p = d'.leafAt p := by
  cases h : d.leafAt p with
  | none =>
    have h₁ := LocalData.leafAt_skel d p
    rw [hs, LocalData.leafAt_skel d' p, h] at h₁
    exact (Option.map_eq_none_iff.mp h₁).symm
  | some ℓ =>
    obtain ⟨ℓ', h', _⟩ := LocalData.exists_leafAt_of_skel hs h
    rw [h', ha p ℓ ℓ' h h' hk]

end Recipe

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock
open SixPartyLayout.NativeShrinkLookupBatch

namespace BlockTables

/-- **The layout bits of a placement history**, as one list: the layout bits of the blocks in
order. -/
def layoutBits (lam : List (List Bool)) : List Bool :=
  lam.flatten

theorem length_layoutBits_layoutList {k m : ℕ} (f : Fin k → Fin m → Bool) :
    (layoutBits (layoutList f)).length = k * m := by
  simp [layoutBits, layoutList, List.sum_ofFn]

/-- Layout bits of a fixed shape are determined by their concatenation. -/
theorem layoutList_eq_of_layoutBits : ∀ {k m : ℕ} {f g : Fin k → Fin m → Bool},
    layoutBits (layoutList f) = layoutBits (layoutList g) → layoutList f = layoutList g
  | 0, _, _, _, _ => rfl
  | k + 1, m, f, g, h => by
    simp only [layoutBits, layoutList, List.ofFn_succ, List.flatten_cons] at h ⊢
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
    have ih := layoutList_eq_of_layoutBits (f := fun i => f i.succ) (g := fun i => g i.succ) h₂
    rw [h₁]
    exact congrArg _ ih

variable (orders : StageOrders)
variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T]
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

omit [Field K] [ScalarIndex K] [IndexedTables T] [DecidableEq D] in
/-- The layout bits of the placement histories from one level have a fixed length. -/
theorem length_layoutBits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) :
    (layoutBits history.layouts).length = k * T.degrees.length := by
  obtain ⟨f, hf⟩ := VertexIteration.exists_layoutList_eq history
  rw [← hf, length_layoutBits_layoutList]

omit [Field K] [ScalarIndex K] [IndexedTables T] [DecidableEq D] in
/-- **Placement histories from one level are told apart by the value of their layout bits.** -/
theorem layouts_eq_of_lsbValue {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F₁ F₂ : Level (T.outputBases k n) T.degree r} (h₁ : VertexIteration T r k L F₁)
    (h₂ : VertexIteration T r k L F₂)
    (h : BitString.lsbValue (layoutBits h₁.layouts) = BitString.lsbValue (layoutBits h₂.layouts)) :
    h₁.layouts = h₂.layouts := by
  obtain ⟨f₁, hf₁⟩ := VertexIteration.exists_layoutList_eq h₁
  obtain ⟨f₂, hf₂⟩ := VertexIteration.exists_layoutList_eq h₂
  rw [← hf₁, ← hf₂] at h ⊢
  refine layoutList_eq_of_layoutBits (BitString.lsbValue_injective ?_ h)
  rw [length_layoutBits_layoutList, length_layoutBits_layoutList]

/-- **Two selections of placement histories with the same layout bits**, both following the
fixed grid, have local data of the same skeleton at every terminal position, the same keys, and
the same leaves wherever their values agree on the keys, in any stage orders. -/
theorem extract_pair_of_layouts_orders {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {N : L.Network K} {F₁ F₂ : Level (T.outputBases k n) T.degree r}
    {h₁ : VertexIteration T r k L F₁} {h₂ : VertexIteration T r k L F₂}
    (hl : h₁.layouts = h₂.layouts) {M₁ : F₁.Network K} {M₂ : F₂.Network K}
    {tape₁ tape₂ : T.IterationTape r k n} (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁)
    (sel₂ : SelectedBlocks v r h₂ N M₂ tape₂) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid) (x : NumberedPosition (T.outputBases k n) r) :
    (sel₁.extract orders x (sel₁.indexBank _ hg₁ x)).skel =
        (sel₂.extract orders x (sel₂.indexBank _ hg₂ x)).skel ∧
      sel₁.keysAt e orders _ (AddrOrder.original _) x =
        sel₂.keysAt e orders _ (AddrOrder.original _) x ∧
      LocalData.LeafAgree (sel₁.extract orders x (sel₁.indexBank _ hg₁ x))
        (sel₂.extract orders x (sel₂.indexBank _ hg₂ x))
        (sel₁.keysAt e orders _ (AddrOrder.original _) x) (sel₁.value e)
        (sel₂.value e) := by
  obtain ⟨rfl, same⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  obtain ⟨hm, hk, ha⟩ := SelectedBlocks.bundle_pair e orders sel₁ sel₂ hg₁ hg₂ _
    (AddrOrder.original _) x (sel₁.indexBank _ hg₁ x) (sel₂.indexBank _ hg₂ x)
  exact ⟨hm.skel, hk, ha⟩

/-- **Two selections of placement histories with the same layout bits**, both following the
fixed grid, have local data of the same skeleton at every terminal position, the same keys, and
the same leaves wherever their values agree on the keys. -/
theorem extract_pair_of_layouts {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {N : L.Network K} {F₁ F₂ : Level (T.outputBases k n) T.degree r}
    {h₁ : VertexIteration T r k L F₁} {h₂ : VertexIteration T r k L F₂}
    (hl : h₁.layouts = h₂.layouts) {M₁ : F₁.Network K} {M₂ : F₂.Network K}
    {tape₁ tape₂ : T.IterationTape r k n} (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁)
    (sel₂ : SelectedBlocks v r h₂ N M₂ tape₂) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid) (x : NumberedPosition (T.outputBases k n) r) :
    (sel₁.extract canonicalOrders x (sel₁.indexBank _ hg₁ x)).skel =
        (sel₂.extract canonicalOrders x (sel₂.indexBank _ hg₂ x)).skel ∧
      sel₁.keysAt e canonicalOrders _ (AddrOrder.original _) x =
        sel₂.keysAt e canonicalOrders _ (AddrOrder.original _) x ∧
      LocalData.LeafAgree (sel₁.extract canonicalOrders x (sel₁.indexBank _ hg₁ x))
        (sel₂.extract canonicalOrders x (sel₂.indexBank _ hg₂ x))
        (sel₁.keysAt e canonicalOrders _ (AddrOrder.original _) x) (sel₁.value e)
        (sel₂.value e) := by
  exact extract_pair_of_layouts_orders canonicalOrders v e hl sel₁ sel₂ hg₁ hg₂ x

section Family

variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

/-- The scalar bank of a decoded iteration at one terminal position. -/
noncomputable abbrev decodedBank (j : I) (x : NumberedPosition (T.outputBases k n) r) :=
  (decodedSelection v fixed j).indexBank (RecordFamily.original _)
    (decodedSelection_allFollowGrid v fixed j) x

/-! ### Decoding in arbitrary stage orders -/

/-- The local data of the selection of a summand at a terminal position, in given stage
orders. -/
noncomputable def decodedLocalDataOf (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    LocalData :=
  (decodedSelection v fixed j).extract orders x
      (decodedBank v fixed j x)

/-- The keys of the leaves of the local data of the selection of a summand, in given stage
orders. -/
noncomputable def decodedKeysOf (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    List ℕ → List (T.HaloQuantity r k n) :=
  (decodedSelection v fixed j).keysAt e orders _ (AddrOrder.original _) x

/-- The leaf at path `p` of the local data of the summand decoded from a guess tape, in given
stage orders. -/
noncomputable def tapeLeafOf (x : Fin (T.outputBases k n) × BitString r) (p : List ℕ)
    (t : BitString (guessBitCharge T r k n Wd)) : Option LocalData :=
  ((chargedDecoder v e dec bound).read t).bind fun j =>
    (decodedLocalDataOf orders v fixed j x).leafAt p

open Classical in
/-- **The operation replacing the leaf at path `p`** for the layout bits `lam`, from the
representative summand `j₀`, in given stage orders: the table of the leaves at `p` of all decoded
summands with layout bits `lam`, keyed by the registers of the keys of the leaf of `j₀`. -/
noncomputable def leafOpOf (lam : List (List Bool)) (x : Fin (T.outputBases k n) × BitString r)
    (j₀ : I) (p : List ℕ) : TOp :=
  let keys := (decodedKeysOf orders v e fixed j₀ x p).map (regIndex v e L lam x)
  leafPick (fun t : BitString (guessBitCharge T r k n Wd) =>
      ∃ j, (chargedDecoder v e dec bound).read t = some j ∧ (paths j).layouts = lam)
    (fun t => keyOfRegs (runRegs (List.ofFn (t ∘ unionEmbedding v e L Wd x))
      (regProg v e fixed bound lam x)) keys)
    (tapeLeafOf orders v e fixed bound x p) keys
    ((decodedLocalDataOf orders v fixed j₀ x).leafAt p)

open Classical in
/-- **The head entry of some layout bits**, in given stage orders: the register program of the
layout bits, and the postfix program of the local data of a representative summand with these
layout bits, with the leaves replaced. -/
noncomputable def headEntryOf (lam : List (List Bool))
    (x : Fin (T.outputBases k n) × BitString r) : List Reg × List TOp :=
  if h : ∃ j, (paths j).layouts = lam then
    (regProg v e fixed bound lam x, (decodedLocalDataOf orders v fixed h.choose x).flattenWith
      (leafOpOf orders v e fixed bound lam x h.choose))
  else ([], [])

theorem headEntryOf_eq {lam : List (List Bool)} (x : Fin (T.outputBases k n) × BitString r)
    (h : ∃ j, (paths j).layouts = lam) :
    headEntryOf orders v e fixed bound lam x = (regProg v e fixed bound lam x,
      (decodedLocalDataOf orders v fixed h.choose x).flattenWith
        (leafOpOf orders v e fixed bound lam x h.choose)) :=
  dite_eq_left h

open Classical in
/-- Tabulate a row for each layout value, using `blank` for values not realized by any history. -/
noncomputable def layoutTable {α : Type*} (paths : (i : I) → VertexIteration T r k L (F i))
    (row : List (List Bool) → α) (blank : α) : List α :=
  List.ofFn fun i : Fin (2 ^ (k * T.degrees.length)) =>
    if h : ∃ lam, (∃ j, (paths j).layouts = lam) ∧ BitString.lsbValue (layoutBits lam) = i then
      row h.choose
    else blank

omit [Field K] [ScalarIndex K] [IndexedTables T] [DecidableEq D] in
/-- The layout bits of a history select the row for exactly that layout. -/
theorem layoutTable_getElem? {α : Type*} (row : List (List Bool) → α) (blank : α) (j : I) :
    (layoutTable paths row blank)[BitString.lsbValue (layoutBits (paths j).layouts)]? =
      some (row (paths j).layouts) := by
  classical
  have hlt : BitString.lsbValue (layoutBits (paths j).layouts) < 2 ^ (k * T.degrees.length) :=
    (length_layoutBits (paths j)) ▸ BitString.lsbValue_lt _
  have h : ∃ lam, (∃ j', (paths j').layouts = lam) ∧
      BitString.lsbValue (layoutBits lam) = BitString.lsbValue (layoutBits (paths j).layouts) :=
    ⟨_, ⟨j, rfl⟩, rfl⟩
  have hc : h.choose = (paths j).layouts := by
    obtain ⟨⟨j', hj'⟩, hv⟩ := h.choose_spec
    rw [← hj'] at hv ⊢
    exact layouts_eq_of_lsbValue (paths j') (paths j) hv
  rw [layoutTable, List.getElem?_ofFn, dite_eq_left hlt]
  simp only [Option.some.injEq]
  rw [dite_eq_left h, hc]

omit [Field K] [ScalarIndex K] [IndexedTables T] [DecidableEq D] in
/-- Every entry is blank or supplied by one of the histories. -/
theorem mem_layoutTable {α : Type*} {row : List (List Bool) → α} {blank a : α}
    (h : a ∈ layoutTable paths row blank) :
    a = blank ∨ ∃ j, a = row (paths j).layouts := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  split
  next hs =>
    obtain ⟨j, hj⟩ := hs.choose_spec.1
    exact Or.inr ⟨j, congrArg row hj.symm⟩
  exact Or.inl rfl

omit [Field K] [ScalarIndex K] [IndexedTables T] [DecidableEq D] in
/-- Agreement on realized layouts suffices for equality of the entire tables. -/
theorem layoutTable_congr {α : Type*} {row row' : List (List Bool) → α} {blank : α}
    (h : ∀ j, row (paths j).layouts = row' (paths j).layouts) :
    layoutTable paths row blank = layoutTable paths row' blank := by
  unfold layoutTable
  congr 1
  funext i
  split
  next hs =>
    obtain ⟨j, hj⟩ := hs.choose_spec.1
    rw [← hj]
    exact h j
  rfl

/-- **The head of the local decoder** at a terminal position, in given stage orders: the head
entry of the layout bits with each value, for every value of `k` blocks of layout bits. -/
noncomputable def localHeadOf (x : Fin (T.outputBases k n) × BitString r) :
    List (List Reg × List TOp) :=
  layoutTable paths (fun lam => headEntryOf orders v e fixed bound lam x) ([], [])

theorem localHeadOf_getElem? (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    (localHeadOf orders v e fixed bound x)[BitString.lsbValue (layoutBits (paths j).layouts)]? =
      some (headEntryOf orders v e fixed bound (paths j).layouts x) := by
  simpa only [localHeadOf] using
    layoutTable_getElem? (paths := paths) (fun lam => headEntryOf orders v e fixed bound lam x)
      ([], []) j

/-- **Registers agreeing on the keys of a leaf**, in given stage orders: two decoded summands with
the layout bits `lam` whose registers agree on the keys of the leaf at `p` of a summand with
layout bits `lam` agree on the values of these keys. -/
theorem value_eq_of_keyOfRegs_orders {lam : List (List Bool)}
    (x : Fin (T.outputBases k n) × BitString r) {j₀ : I} (hj₀ : (paths j₀).layouts = lam)
    (p : List ℕ) {t₁ t₂ : BitString (guessBitCharge T r k n Wd)} {j₁ j₂ : I}
    (hj₁ : (chargedDecoder v e dec bound).read t₁ = some j₁) (hl₁ : (paths j₁).layouts = lam)
    (hj₂ : (chargedDecoder v e dec bound).read t₂ = some j₂) (hl₂ : (paths j₂).layouts = lam)
    (hk : keyOfRegs (runRegs (List.ofFn (t₁ ∘ unionEmbedding v e L Wd x))
        (regProg v e fixed bound lam x)) ((decodedKeysOf orders v e fixed j₀ x p).map
          (regIndex v e L lam x)) =
      keyOfRegs (runRegs (List.ofFn (t₂ ∘ unionEmbedding v e L Wd x))
        (regProg v e fixed bound lam x)) ((decodedKeysOf orders v e fixed j₀ x p).map
          (regIndex v e L lam x)))
    (q : T.HaloQuantity r k n) (hq : q ∈ decodedKeysOf orders v e fixed j₀ x p) :
    (decodedSelection v fixed j₁).value e q = (decodedSelection v fixed j₂).value e q := by
  rcases (decodedSelection v fixed j₀).keysAt_mem_quantities e orders _
      (AddrOrder.original _) (W := ∅) (X := {x}) rfl p hq with hm | ⟨_, a, rfl⟩
  · have hm' (j : I) (hl : (paths j).layouts = lam) : q ∈ (paths j).quantities v e ∅ {x} := by
      rw [← layoutQuantities_layouts, hl, ← hj₀, layoutQuantities_layouts]
      exact hm
    have hreg := List.map_inj_left.mp (by simpa [keyOfRegs, List.map_map] using hk) q hq
    have r₁ := runRegs_regProg v e fixed bound hj₁ x (hm' j₁ hl₁)
    have r₂ := runRegs_regProg v e fixed bound hj₂ x (hm' j₂ hl₂)
    rw [hl₁] at r₁
    rw [hl₂] at r₂
    exact r₁.symm.trans (hreg.trans r₂)
  · rw [SelectedBlocks.value_width, SelectedBlocks.value_width,
      SelectedBlocks.widthAt_zero_zero, SelectedBlocks.widthAt_zero_zero]

/-- **In any stage orders, the local decoder computes the local recipe of every decoded
summand.** On the guess tape of a decoded summand, restricted to the union halo of a terminal
position `x`, the generic decoder on the head at `x` in the orders and the layout bits of the
summand is the recipe of the local data of the selection of the summand at `x` in the orders. -/
theorem extract_eq_decode_of_orders {t : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read t = some j)
    (x : Fin (T.outputBases k n) × BitString r) :
    ((decodedSelection v fixed j).extract orders x
      (decodedBank v fixed j x)).recipe =
      decodeRecipe (localHeadOf orders v e fixed bound x) (layoutBits (paths j).layouts)
        (List.ofFn (t ∘ unionEmbedding v e L Wd x)) := by
  classical
  have h : ∃ j', (paths j').layouts = (paths j).layouts := ⟨j, rfl⟩
  have hh := localHeadOf_getElem? orders v e fixed bound j x
  rw [headEntryOf_eq orders v e fixed bound x h] at hh
  rw [decodeRecipe_of_getElem? hh]
  obtain hj₀ := h.choose_spec
  set j₀ := h.choose
  set lam := (paths j).layouts
  have pair (j₁ j₂ : I) (hl₁ : (paths j₁).layouts = lam) (hl₂ : (paths j₂).layouts = lam) :
      (decodedLocalDataOf orders v fixed j₁ x).skel =
          (decodedLocalDataOf orders v fixed j₂ x).skel ∧
        decodedKeysOf orders v e fixed j₁ x = decodedKeysOf orders v e fixed j₂ x ∧
        LocalData.LeafAgree (decodedLocalDataOf orders v fixed j₁ x)
          (decodedLocalDataOf orders v fixed j₂ x) (decodedKeysOf orders v e fixed j₁ x)
          ((decodedSelection v fixed j₁).value e) ((decodedSelection v fixed j₂).value e) :=
    extract_pair_of_layouts_orders orders v e (hl₁.trans hl₂.symm) _ _
      (decodedSelection_allFollowGrid v fixed j₁) (decodedSelection_allFollowGrid v fixed j₂) x
  have hskel := (pair j₀ j hj₀ rfl).1
  change (decodedLocalDataOf orders v fixed j x).recipe = _
  rw [LocalData.flattenWith_eq_of_skel hskel, evalOps_flattenWith]
  refine LocalData.picks_of_leafAt _ _ _ fun p ℓ hℓ => ?_
  obtain ⟨ℓ₀, hℓ₀, hs⟩ := LocalData.exists_leafAt_of_skel hskel.symm hℓ
  dsimp only [leafOpOf]
  rw [hℓ₀]
  refine yields_leafPick (J := BitString (guessBitCharge T r k n Wd)) (j := t) ?_ ⟨j, hj, rfl⟩
    rfl (by simp [tapeLeafOf, hj, hℓ]) hs.symm
    (LocalData.isLeaf_of_leafAt _ p hℓ₀)
  rintro t₁ t₂ ⟨j₁, hj₁, hl₁⟩ ⟨j₂, hj₂, hl₂⟩ hk
  simp only [tapeLeafOf, hj₁, hj₂, Option.bind_some]
  obtain ⟨hs₁₂, -, ha⟩ := pair j₁ j₂ hl₁ hl₂
  refine LocalData.leafAt_eq_of_leafAgree hs₁₂ ha p fun q hq => ?_
  have hk₁ : decodedKeysOf orders v e fixed j₁ x p = decodedKeysOf orders v e fixed j₀ x p :=
    congrFun (pair j₁ j₀ hl₁ hj₀).2.1 p
  exact value_eq_of_keyOfRegs_orders orders v e fixed bound x hj₀ p hj₁ hl₁ hj₂ hl₂ hk q
    ((congrArg (q ∈ ·) hk₁).mp hq)

/-! ### Decoding in the canonical orders -/

/-- The local data of the selection of a summand at a terminal position. -/
noncomputable def decodedLocalData (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    LocalData :=
  decodedLocalDataOf canonicalOrders v fixed j x

/-- The keys of the leaves of the local data of the selection of a summand. -/
noncomputable def decodedKeys (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    List ℕ → List (T.HaloQuantity r k n) :=
  decodedKeysOf canonicalOrders v e fixed j x

/-- The leaf at path `p` of the local data of the summand decoded from a guess tape. -/
noncomputable def tapeLeaf (x : Fin (T.outputBases k n) × BitString r) (p : List ℕ)
    (t : BitString (guessBitCharge T r k n Wd)) : Option LocalData :=
  tapeLeafOf canonicalOrders v e fixed bound x p t

/-- **The operation replacing the leaf at path `p`** for the layout bits `lam`, from the
representative summand `j₀`: the table of the leaves at `p` of all decoded summands with layout
bits `lam`, keyed by the registers of the keys of the leaf of `j₀`. -/
noncomputable def leafOp (lam : List (List Bool)) (x : Fin (T.outputBases k n) × BitString r)
    (j₀ : I) (p : List ℕ) : TOp :=
  leafOpOf canonicalOrders v e fixed bound lam x j₀ p

/-- **The head entry of some layout bits**: the register program of the layout bits, and the
postfix program of the local data of a representative summand with these layout bits, with the
leaves replaced. -/
noncomputable def headEntry (lam : List (List Bool)) (x : Fin (T.outputBases k n) × BitString r) :
    List Reg × List TOp :=
  headEntryOf canonicalOrders v e fixed bound lam x

theorem headEntry_eq {lam : List (List Bool)} (x : Fin (T.outputBases k n) × BitString r)
    (h : ∃ j, (paths j).layouts = lam) :
    headEntry v e fixed bound lam x = (regProg v e fixed bound lam x,
      (decodedLocalData v fixed h.choose x).flattenWith (leafOp v e fixed bound lam x h.choose)) :=
  headEntryOf_eq canonicalOrders v e fixed bound x h

/-- **The head of the local decoder** at a terminal position: the head entry of the layout bits
with each value, for every value of `k` blocks of layout bits. -/
noncomputable def localHead (x : Fin (T.outputBases k n) × BitString r) :
    List (List Reg × List TOp) :=
  localHeadOf canonicalOrders v e fixed bound x

theorem localHead_getElem? (j : I) (x : Fin (T.outputBases k n) × BitString r) :
    (localHead v e fixed bound x)[BitString.lsbValue (layoutBits (paths j).layouts)]? =
      some (headEntry v e fixed bound (paths j).layouts x) := by
  exact localHeadOf_getElem? canonicalOrders v e fixed bound j x

/-- **Registers agreeing on the keys of a leaf**: two decoded summands with the layout bits
`lam` whose registers agree on the keys of the leaf at `p` of a summand with layout bits `lam`
agree on the values of these keys. -/
theorem value_eq_of_keyOfRegs {lam : List (List Bool)} (x : Fin (T.outputBases k n) × BitString r)
    {j₀ : I} (hj₀ : (paths j₀).layouts = lam) (p : List ℕ)
    {t₁ t₂ : BitString (guessBitCharge T r k n Wd)} {j₁ j₂ : I}
    (hj₁ : (chargedDecoder v e dec bound).read t₁ = some j₁) (hl₁ : (paths j₁).layouts = lam)
    (hj₂ : (chargedDecoder v e dec bound).read t₂ = some j₂) (hl₂ : (paths j₂).layouts = lam)
    (hk : keyOfRegs (runRegs (List.ofFn (t₁ ∘ unionEmbedding v e L Wd x))
        (regProg v e fixed bound lam x)) ((decodedKeys v e fixed j₀ x p).map
          (regIndex v e L lam x)) =
      keyOfRegs (runRegs (List.ofFn (t₂ ∘ unionEmbedding v e L Wd x))
        (regProg v e fixed bound lam x)) ((decodedKeys v e fixed j₀ x p).map
          (regIndex v e L lam x)))
    (q : T.HaloQuantity r k n) (hq : q ∈ decodedKeys v e fixed j₀ x p) :
    (decodedSelection v fixed j₁).value e q = (decodedSelection v fixed j₂).value e q := by
  exact value_eq_of_keyOfRegs_orders canonicalOrders v e fixed bound x hj₀ p hj₁ hl₁ hj₂ hl₂ hk q hq

/-- **The local decoder computes the local recipe of every decoded summand.** On the guess tape
of a decoded summand, restricted to the union halo of a terminal position `x`, the generic
decoder on the head at `x` and the layout bits of the summand is the recipe of the local data of
the selection of the summand at `x`. -/
theorem extract_eq_decode {t : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read t = some j)
    (x : Fin (T.outputBases k n) × BitString r) :
    ((decodedSelection v fixed j).extract canonicalOrders x
        (decodedBank v fixed j x)).recipe =
      decodeRecipe (localHead v e fixed bound x) (layoutBits (paths j).layouts)
        (List.ofFn (t ∘ unionEmbedding v e L Wd x)) := by
  exact extract_eq_decode_of_orders canonicalOrders v e fixed bound hj x

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

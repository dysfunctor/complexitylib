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

* `BlockTables.layoutBits`: the layout bits of a placement history, as one list.
* `BlockTables.layoutTable` indexes rows by the value of the layout bits.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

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

/-! ### Decoding in the canonical orders -/

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

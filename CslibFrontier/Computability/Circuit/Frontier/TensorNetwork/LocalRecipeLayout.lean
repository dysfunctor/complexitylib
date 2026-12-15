/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeSelectors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors

/-!
# Stage data: local recipes from field pieces

A prepared field of one stage is either read directly (a range of hidden bits, a range of
received bits, zero padding) or copied from other fields (a slice of the concatenation of some
direct fields). `StageData` lists the pieces of every field, the selector maps by field
references, and the pieces of every old output. `StageData.recipe` resolves the references by
list operations. A stage's extraction therefore only names field indices, offsets and widths.

## Main definitions

* `Recipe.Piece`: one piece of a prepared field.
* `Recipe.MapSpec`: one selector map whose supply and demand are given by field indices.
* `Recipe.StageData`, `Recipe.StageData.recipe`: the data of one stage and its recipe.

## Main results

* `Recipe.Piece.readAll_hid`, `Recipe.Piece.readAll_recv`, `Recipe.Piece.readAll_slice`:
  what each piece reads.
* `Recipe.ofFn_eq_flatten_slices`, `Recipe.drop_take_flatten_ofFn`: list forms of
  concatenated bit strings.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib Circuits.Frontier.SixPartyLayout

/-- One piece of a prepared field. -/
inductive Piece
  /-- `w` hidden bits starting at `off`. -/
  | hid (off w : ℕ)
  /-- `w` received bits starting at `off`. -/
  | recv (off w : ℕ)
  /-- `w` zero bits. -/
  | zero (w : ℕ)
  /-- `w` bits starting at `off` of the concatenation of the direct fields `ks`. -/
  | slice (ks : List ℕ) (off w : ℕ)
  deriving DecidableEq, Repr

namespace Piece

/-- The sources of a direct piece. A slice reads nothing directly. -/
def direct : Piece → List Src
  | .hid off w => (List.range w).map fun i => .hid (off + i)
  | .recv off w => (List.range w).map fun i => .recv (off + i)
  | .zero w => List.replicate w (.const false)
  | .slice .. => []

end Piece

/-- The direct sources of field `k`: slices inside it are ignored. -/
def baseField (fields : List (List Piece)) (k : ℕ) : List Src :=
  (fields.getD k []).flatMap Piece.direct

/-- The sources of one piece, with slices read from the direct fields. -/
def Piece.resolve (fields : List (List Piece)) : Piece → List Src
  | .slice ks off w => ((ks.flatMap (baseField fields)).drop off).take w
  | p => p.direct

/-- The sources of a field given by its pieces. -/
def fieldSrc (fields : List (List Piece)) (pieces : List Piece) : List Src :=
  pieces.flatMap (Piece.resolve fields)

/-- One selector map, with its supply fields and its padded demand field given by indices. The
`i`-th output chunk is the `i`-th block of `chunk` bits of the demand field. -/
structure MapSpec where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The field index of each incident supply field, in incident order. -/
  supply : List ℕ
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The field index of the padded demand field. -/
  demand : ℕ
  /-- The width of one output chunk. -/
  chunk : ℕ
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)
  deriving DecidableEq, Repr

/-- The selector map of a map specification. -/
def MapSpec.toSelectorMap (fields : List (List Piece)) (d : MapSpec) : SelectorMap where
  copies := d.copies
  headerBits := d.headerBits
  selectors := d.selectors
  anchor := d.anchor
  supply := d.supply.map fun k => fieldSrc fields (fields.getD k [])
  widths := d.widths
  checks := d.checks
  demand := (List.range d.copies).map fun i =>
    ((fieldSrc fields (fields.getD d.demand [])).drop (i * d.chunk)).take d.chunk
  table := d.table

/-- The data of one stage at one position: the hidden width, the pieces of every prepared
field in address order, the selector maps, and the pieces of every old output. -/
structure StageData where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The pieces of each prepared field, in address order. -/
  fields : List (List Piece)
  /-- The selector maps. -/
  maps : List MapSpec
  /-- The pieces of the received bits of each owner of the preceding stage. -/
  oldOut : List (List Piece)
  deriving DecidableEq, Repr

/-- The recipe of a stage: resolve every field reference. -/
def StageData.recipe (D : StageData) : LocalRecipe where
  hidden := D.hidden
  fields := D.fields.map (fieldSrc D.fields)
  maps := D.maps.map (MapSpec.toSelectorMap D.fields)
  oldOut := D.oldOut.map (fieldSrc D.fields)

namespace StageData

variable (D : StageData)

@[simp] theorem length_recipe_fields : D.recipe.fields.length = D.fields.length :=
  List.length_map ..

@[simp] theorem length_recipe_maps : D.recipe.maps.length = D.maps.length :=
  List.length_map ..

@[simp] theorem length_recipe_oldOut : D.recipe.oldOut.length = D.oldOut.length :=
  List.length_map ..

theorem recipe_fields_getElem (i : ℕ) (h : i < D.recipe.fields.length) :
    D.recipe.fields[i] = fieldSrc D.fields (D.fields[i]'(by simpa using h)) :=
  List.getElem_map ..

theorem recipe_maps_getElem (i : ℕ) (h : i < D.recipe.maps.length) :
    D.recipe.maps[i] = (D.maps[i]'(by simpa using h)).toSelectorMap D.fields :=
  List.getElem_map ..

theorem recipe_oldOut_getElem (i : ℕ) (h : i < D.recipe.oldOut.length) :
    D.recipe.oldOut[i] = fieldSrc D.fields (D.oldOut[i]'(by simpa using h)) :=
  List.getElem_map ..

end StageData

section Reads

variable (env : Env) (fields : List (List Piece))

theorem Piece.readAll_hid {off w : ℕ} (h : off + w ≤ env.1.length) :
    Src.readAll env (Piece.hid off w).direct = (env.1.drop off).take w := by
  apply List.ext_getElem
  · simp only [Src.length_readAll, direct, List.length_map, List.length_range, List.length_take,
      List.length_drop]
    omega
  · intro i h₁ h₂
    simp only [Src.readAll, direct, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Src.read, List.getElem_take, List.getElem_drop]
    simp only [Src.length_readAll, direct, List.length_map, List.length_range] at h₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem Piece.readAll_recv {off w : ℕ} (h : off + w ≤ env.2.length) :
    Src.readAll env (Piece.recv off w).direct = (env.2.drop off).take w := by
  apply List.ext_getElem
  · simp only [Src.length_readAll, direct, List.length_map, List.length_range, List.length_take,
      List.length_drop]
    omega
  · intro i h₁ h₂
    simp only [Src.readAll, direct, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Src.read, List.getElem_take, List.getElem_drop]
    simp only [Src.length_readAll, direct, List.length_map, List.length_range] at h₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem Piece.readAll_zero (w : ℕ) :
    Src.readAll env (Piece.zero w).direct = List.replicate w false := by
  simp [Src.readAll, direct, Src.read]

theorem Piece.readAll_slice (ks : List ℕ) (off w : ℕ) :
    Src.readAll env ((Piece.slice ks off w).resolve fields) =
      ((ks.flatMap fun k => Src.readAll env (baseField fields k)).drop off).take w := by
  simp only [resolve, Src.readAll, List.map_take, List.map_drop, List.map_flatMap]

theorem readAll_fieldSrc (pieces : List Piece) :
    Src.readAll env (fieldSrc fields pieces) =
      pieces.flatMap fun p => Src.readAll env (p.resolve fields) := by
  simp only [fieldSrc, Src.readAll, List.map_flatMap]

theorem baseField_of_getD {k : ℕ} {pieces : List Piece} (h : fields.getD k [] = pieces) :
    baseField fields k = pieces.flatMap Piece.direct := by
  rw [baseField, h]

end Reads

section Lists

/-- The exclusive prefix sum of a width vector, as `Packing.offset`. -/
private theorem offset_succ {u : ℕ} (w : Fin (u + 1) → ℕ) (i : Fin u) :
    Packing.offset w id i.succ = w 0 + Packing.offset (fun j => w j.succ) id i := by
  rw [Packing.offset_id_eq_sum, Packing.offset_id_eq_sum]
  change ∑ j : Fin (i.val + 1), w (Fin.castLE (by omega) j) = _
  rw [Fin.sum_univ_succ]
  rfl

/-- A list on a concatenation is the concatenation of its slices. -/
theorem ofFn_eq_flatten_chunks {α : Type} :
    ∀ {u : ℕ} (w : Fin u → ℕ) {n : ℕ} (h : ∑ i, w i = n) (g : Fin n → α),
      List.ofFn g = (List.ofFn fun i => List.ofFn fun j : Fin (w i) =>
        g ⟨Packing.offset w id i + j.val,
          (Nat.add_lt_add_left j.isLt _).trans_le
            ((Packing.offset_add_le_sum w id i).trans_eq h)⟩).flatten
  | 0, w, n, h, g => by
    subst h
    simp
  | u + 1, w, n, h, g => by
    have split : n = w 0 + ∑ i : Fin u, w i.succ := by rw [← h, Fin.sum_univ_succ]
    subst split
    rw [List.ofFn_add, ofFn_eq_flatten_chunks (fun i : Fin u => w i.succ) rfl, List.ofFn_succ,
      List.flatten_cons]
    congr 1
    · refine congrArg List.ofFn (funext fun j => congrArg g (Fin.ext ?_))
      simp [Packing.offset_id_eq_sum]
    · refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
        congrArg List.ofFn (funext fun j => congrArg g (Fin.ext ?_))))
      simp only [Fin.val_natAdd, offset_succ]
      omega

/-- A bit string is the concatenation of its `sliceFields` slices. -/
theorem ofFn_eq_flatten_slices {u : ℕ} (w : Fin u → ℕ) (g : BitString (∑ i, w i)) :
    List.ofFn g = (List.ofFn fun i => List.ofFn (sliceFields w g i)).flatten := by
  rw [ofFn_eq_flatten_chunks w rfl g]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  exact (sliceFields_apply w g i j).symm

/-- The list of an inverse slicing is the concatenation of the slices. -/
theorem ofFn_sliceFields_symm {u : ℕ} (w : Fin u → ℕ) (x : (i : Fin u) → BitString (w i)) :
    List.ofFn ((sliceFields w).symm x) = (List.ofFn fun i => List.ofFn (x i)).flatten := by
  rw [ofFn_eq_flatten_slices, Equiv.apply_symm_apply]

/-- The list of a bit string sliced at declared widths is the concatenation of its slices. -/
theorem ofFn_eq_flatten_sliceAtWidth {u b : ℕ} (w : Fin u → ℕ) (h : ∑ i, w i = b)
    (g : BitString b) :
    List.ofFn g = (List.ofFn fun i => List.ofFn (sliceAtWidth w h g i)).flatten := by
  subst h
  exact ofFn_eq_flatten_slices w g

private theorem sum_take_lengths {α : Type} {u : ℕ} (L : Fin u → List α) :
    ∀ (t : ℕ) (ht : t ≤ u), (((List.ofFn L).take t).map List.length).sum =
      ∑ j : Fin t, (L (Fin.castLE ht j)).length
  | 0, _ => by simp
  | t + 1, ht => by
    rw [List.take_add_one, List.map_append, List.sum_append, sum_take_lengths L t (by omega),
      Fin.sum_univ_castSucc]
    simp only [List.length_ofFn, show t < u by omega, getElem?_pos, List.getElem_ofFn,
      Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.castLE_castSucc, Nat.add_left_cancel_iff]
    rfl

/-- A window inside one block of a concatenation reads that block. -/
theorem drop_take_flatten_ofFn {α : Type} {u : ℕ} (L : Fin u → List α) (i : Fin u)
    {a b : ℕ} (h : a + b ≤ (L i).length) :
    (((List.ofFn L).flatten).drop (Packing.offset (fun j => (L j).length) id i + a)).take b =
      ((L i).drop a).take b := by
  have split : List.ofFn L = (List.ofFn L).take i ++ L i :: (List.ofFn L).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn L)]
    congr 1
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hlen : ((List.ofFn L).take i).flatten.length =
      Packing.offset (fun j => (L j).length) id i := by
    rw [List.length_flatten, sum_take_lengths L i i.isLt.le, Packing.offset_id_eq_sum]
  rw [split, List.flatten_append, List.flatten_cons, ← hlen, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- A whole block of a concatenation. -/
theorem drop_take_flatten_ofFn_block {α : Type} {u : ℕ} (L : Fin u → List α) (i : Fin u) :
    (((List.ofFn L).flatten).drop (Packing.offset (fun j => (L j).length) id i)).take
      (L i).length = L i := by
  have := drop_take_flatten_ofFn L i (a := 0) (b := (L i).length) (by simp)
  simpa using this

/-- A window inside one slice of an inverse slicing reads that slice. -/
theorem drop_take_ofFn_sliceFields_symm {u : ℕ} (w : Fin u → ℕ)
    (x : (i : Fin u) → BitString (w i)) (i : Fin u) {a b : ℕ} (h : a + b ≤ w i) :
    ((List.ofFn ((sliceFields w).symm x)).drop (Packing.offset w id i + a)).take b =
      ((List.ofFn (x i)).drop a).take b := by
  have hw : (fun j => (List.ofFn (x j)).length) = w := funext fun j => List.length_ofFn
  have := drop_take_flatten_ofFn (fun j => List.ofFn (x j)) i (a := a) (b := b)
    (by rw [List.length_ofFn]; exact h)
  rw [hw] at this
  rw [ofFn_sliceFields_symm]
  exact this

/-- One whole slice of an inverse slicing. -/
theorem drop_take_ofFn_sliceFields_symm_block {u : ℕ} (w : Fin u → ℕ)
    (x : (i : Fin u) → BitString (w i)) (i : Fin u) :
    ((List.ofFn ((sliceFields w).symm x)).drop (Packing.offset w id i)).take (w i) =
      List.ofFn (x i) := by
  have := drop_take_ofFn_sliceFields_symm w x i (a := 0) (b := w i) (by simp)
  rw [Nat.add_zero, List.drop_zero, List.take_of_length_le (l := List.ofFn (x i)) (by simp)]
    at this
  exact this

/-- The list of a dependent bit string at equal indices. -/
theorem ofFn_congr_dep {α : Type} {W : α → ℕ} (f : (a : α) → BitString (W a)) {a b : α}
    (h : a = b) : List.ofFn (f a) = List.ofFn (f b) := by
  subst h
  rfl

/-- Zero padding appends zero bits. -/
theorem ofFn_zeroExtend {a b : ℕ} (h : a ≤ b) (x : BitString a) :
    List.ofFn (BitString.zeroExtend (d' := b) x) = List.ofFn x ++ List.replicate (b - a) false := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, BitString.zeroExtend]
    by_cases hi : i < a
    · rw [dite_eq_left_of_eq_true (eq_true hi), List.getElem_append_left (by simpa using hi)]
      simp
    · rw [dite_eq_right_of_eq_false (eq_false hi), List.getElem_append_right (by simp; omega)]
      simp

end Lists

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

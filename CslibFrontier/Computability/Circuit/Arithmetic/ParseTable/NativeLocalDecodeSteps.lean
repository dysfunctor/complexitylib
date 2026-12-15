/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipePolyTime
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# The steps of the local decoder run in polynomial time

This file encodes the data of the generic local decoder (`Recipe.decodeRecipe`) and shows that
each of its steps is polynomial-time: the recipe of the stage data of a leaf, rekeying,
identity recipes, composition along a route, one step of a postfix recipe program
(`Recipe.TOp.step`), and a register program (`Recipe.runRegs`).

Every number stored as structure is encoded in unary: piece offsets and widths, field indices,
map dimensions, slice widths, table entries of selector maps, register indices, input positions,
identity field counts and widths, rekey and composition routes. A register value is read off
input bits with `BitString.lsbValue` and may be exponential in the number of bits read, so
register values are binary: the values of a register program, the keys of the alternatives of
a leaf and the keys and entries of a register table.

## Main definitions

* `Recipe.ePiece`, `Recipe.eMapSpec`, `Recipe.eCopyMapSpec`, `Recipe.eStageData`,
  `Recipe.eCopyStageData`, `Recipe.eRoute`, `Recipe.eReg`, `Recipe.eTOp`: the encodings.
* `Recipe.eFieldPieces`, `Recipe.eStack`, `Recipe.eRegsStack`, `Recipe.eHead`: lists of field
  pieces, stacks of recipes, registers with a stack, and decoder heads.

## Main results

* `Recipe.StageData.recipe_polyTime`, `Recipe.CopyStageData.recipe_polyTime`: stage recipes.
* `Recipe.LocalRecipe.rekey_polyTime`, `Recipe.LocalRecipe.identity_polyTime`,
  `Recipe.LocalRecipe.compose_polyTime`: the inner operations.
* `Recipe.computableInPolyTime_step`: one step of a postfix recipe program.
* `Recipe.computableInPolyTime_runRegs`: a register program.

## Implementation notes

`eStageData`, `eCopyStageData` and `eRoute` are the tuple encodings that `enc_structure` would
declare, written by hand as `Recipe.eLocalRecipe` is: each of these structures has a field named
`fields`, whose generated rule clashes with the rule for the tuple of fields.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encodings -/

/-- Encoding of a piece: a constructor tag, then its offsets and widths in unary, and for a
slice its direct field indices as a framed list of unary numbers. -/
enc_inductive ePiece : Piece where
  | hid : encUnary, encUnary
  | recv : encUnary, encUnary
  | zero : encUnary
  | slice : (encList encUnary), encUnary, encUnary

attribute [nolint defsWithUnderscore] ePiece_toSum ePiece_elim

/-- Encoding of the pieces of a list of fields: a framed list of framed lists of pieces. -/
abbrev eFieldPieces : List (List Piece) ↪ List Bool :=
  encList (encList ePiece)

/-- Encoding of a map specification: every number in unary, every list framed. -/
enc_structure eMapSpec : MapSpec where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList encUnary), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : encUnary, chunk : encUnary,
  table : (encList (encList encUnary))

/-- Encoding of a map specification with output chunks given by pieces: every number in unary,
every list framed. -/
enc_structure eCopyMapSpec : CopyMapSpec where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList encUnary), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : eFieldPieces,
  table : (encList (encList encUnary))

/-- The tuple of the fields of stage data. -/
abbrev StageData.tuple (D : StageData) :
    ℕ × List (List Piece) × List MapSpec × List (List Piece) :=
  (D.hidden, D.fields, D.maps, D.oldOut)

/-- Encoding of the tuple of the fields of stage data: the hidden width in unary, the field
pieces, the map specifications and the old output pieces, each part but the last framed. -/
abbrev eStageDataFields :
    (ℕ × List (List Piece) × List MapSpec × List (List Piece)) ↪ List Bool :=
  encProd encUnary (encProd eFieldPieces (encProd (encList eMapSpec) eFieldPieces))

/-- Encoding of stage data: the hidden width in unary, then its field pieces, map
specifications and old output pieces as framed lists. -/
def eStageData : StageData ↪ List Bool :=
  ⟨fun D => eStageDataFields D.tuple, fun D E h => by
    have := eStageDataFields.injective h
    cases D
    cases E
    simp only [StageData.tuple, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl⟩

theorem eStageData_apply (D : StageData) : eStageData D = eStageDataFields D.tuple :=
  rfl

/-- The tuple of the fields of copy stage data. -/
abbrev CopyStageData.tuple (D : CopyStageData) :
    ℕ × List (List Piece) × List CopyMapSpec × List (List Piece) :=
  (D.hidden, D.fields, D.maps, D.oldOut)

/-- Encoding of the tuple of the fields of copy stage data: the hidden width in unary, the field
pieces, the map specifications and the old output pieces, each part but the last framed. -/
abbrev eCopyStageDataFields :
    (ℕ × List (List Piece) × List CopyMapSpec × List (List Piece)) ↪ List Bool :=
  encProd encUnary (encProd eFieldPieces (encProd (encList eCopyMapSpec) eFieldPieces))

/-- Encoding of copy stage data: the hidden width in unary, then its field pieces, map
specifications and old output pieces as framed lists. -/
def eCopyStageData : CopyStageData ↪ List Bool :=
  ⟨fun D => eCopyStageDataFields D.tuple, fun D E h => by
    have := eCopyStageDataFields.injective h
    cases D
    cases E
    simp only [CopyStageData.tuple, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl⟩

theorem eCopyStageData_apply (D : CopyStageData) :
    eCopyStageData D = eCopyStageDataFields D.tuple :=
  rfl

/-- The tuple of the fields of a route. -/
abbrev LocalRecipe.Route.tuple (r : LocalRecipe.Route) :
    List (ℕ ⊕ ℕ × ℕ) × List (ℕ × ℕ) :=
  (r.fields, r.old)

/-- Encoding of the tuple of the fields of a route: the framed list of field sources (an upper
field index, or a lower stage and field index, tagged and in unary), then the list of old
outputs (pairs of a lower stage and an old output index, in unary). -/
abbrev eRouteFields : (List (ℕ ⊕ ℕ × ℕ) × List (ℕ × ℕ)) ↪ List Bool :=
  encProd (encList (encSum encUnary (encProd encUnary encUnary)))
    (encList (encProd encUnary encUnary))

/-- Encoding of a route: its field sources (tagged, in unary) and its old outputs (pairs in
unary), as framed lists. -/
def eRoute : LocalRecipe.Route ↪ List Bool :=
  ⟨fun r => eRouteFields r.tuple, fun r s h => by
    have := eRouteFields.injective h
    cases r
    cases s
    simp only [LocalRecipe.Route.tuple, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl⟩

theorem eRoute_apply (r : LocalRecipe.Route) : eRoute r = eRouteFields r.tuple :=
  rfl

/-- Encoding of a register: a constructor tag, then the input positions in unary, or the
register indices of the key in unary followed by the table, whose keys and entries are register
values in binary. -/
enc_inductive eReg : Reg where
  | word : (encList encUnary)
  | look : (encList encUnary), (encList (encProd (encList encNat) encNat))

attribute [nolint defsWithUnderscore] eReg_toSum eReg_elim

/-- Encoding of an operation of a postfix recipe program: a constructor tag, then its register
indices in unary, its alternatives with binary keys, and its unary data (identity field count
and widths, rekey route, number of lower recipes, composition route). -/
enc_inductive eTOp : TOp where
  | shrink : (encList encUnary), (encList (encProd (encList encNat) eStageData))
  | refresh : (encList encUnary), (encList (encProd (encList encNat) eCopyStageData))
  | identity : encUnary, (encList encUnary), (encList (encProd (encList encNat) encUnary))
  | rekey : (encList (encOption encUnary))
  | append : encUnary, eRoute

attribute [nolint defsWithUnderscore] eTOp_toSum eTOp_elim

/-- Encoding of a stack of recipes, top first. -/
abbrev eStack : List LocalRecipe ↪ List Bool :=
  encList eLocalRecipe

/-- Encoding of a decoder head: a framed list of entries, each a register program and a postfix
recipe program. -/
abbrev eHead : List (List Reg × List TOp) ↪ List Bool :=
  encList (encProd (encList eReg) (encList eTOp))

/-! ### Field reads of hand-written tuple encodings -/

section Reads

variable {γ : Type} {encIn : γ ↪ List Bool}

namespace StageData

variable {D : γ → StageData}

theorem tuple_polyTime : ComputableInPolyTime StageData.tuple eStageData eStageDataFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem hidden_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).hidden) encIn encUnary :=
  ((fst _ _).comp tuple_polyTime).comp hD

@[fun_prop]
theorem fields_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).fields) encIn eFieldPieces :=
  ((fst _ _).comp ((snd _ _).comp tuple_polyTime)).comp hD

@[fun_prop]
theorem maps_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).maps) encIn (encList eMapSpec) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

@[fun_prop]
theorem oldOut_polyTime (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).oldOut) encIn eFieldPieces :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

end StageData

namespace CopyStageData

variable {D : γ → CopyStageData}

theorem tuple_polyTime :
    ComputableInPolyTime CopyStageData.tuple eCopyStageData eCopyStageDataFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem hidden_polyTime (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).hidden) encIn encUnary :=
  ((fst _ _).comp tuple_polyTime).comp hD

@[fun_prop]
theorem fields_polyTime (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).fields) encIn eFieldPieces :=
  ((fst _ _).comp ((snd _ _).comp tuple_polyTime)).comp hD

@[fun_prop]
theorem maps_polyTime (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).maps) encIn (encList eCopyMapSpec) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

@[fun_prop]
theorem oldOut_polyTime (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).oldOut) encIn eFieldPieces :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hD

end CopyStageData

namespace LocalRecipe.Route

variable {r : γ → LocalRecipe.Route}

theorem tuple_polyTime : ComputableInPolyTime LocalRecipe.Route.tuple eRoute eRouteFields :=
  of_eq fun _ => rfl

@[fun_prop]
theorem fields_polyTime (hr : ComputableInPolyTime r encIn eRoute) :
    ComputableInPolyTime (fun x => (r x).fields) encIn
      (encList (encSum encUnary (encProd encUnary encUnary))) :=
  ((fst _ _).comp tuple_polyTime).comp hr

@[fun_prop]
theorem old_polyTime (hr : ComputableInPolyTime r encIn eRoute) :
    ComputableInPolyTime (fun x => (r x).old) encIn (encList (encProd encUnary encUnary)) :=
  ((snd _ _).comp tuple_polyTime).comp hr

end LocalRecipe.Route

end Reads

/-! ### Primitives -/

section Primitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- A framed list of bits as a raw word. -/
private theorem bitsOfList {w : γ → List Bool}
    (hw : ComputableInPolyTime w encIn (encList encBool)) :
    ComputableInPolyTime w encIn encBits :=
  (bits_encList_polyTime encBool).2.comp hw

/-- The key of computed registers at computed register indices. -/
@[fun_prop]
theorem keyOfRegs_polyTime {regs : γ → List ℕ} {keys : γ → List ℕ}
    (hregs : ComputableInPolyTime regs encIn (encList encNat))
    (hkeys : ComputableInPolyTime keys encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => keyOfRegs (regs x) (keys x)) encIn (encList encNat) := by
  unfold keyOfRegs
  exact mapWithInput hkeys (listGetDWithInput (hregs.comp (fst _ _)) (snd _ _) 0)

/-- Looking up a computed binary key in computed alternatives. -/
theorem lookup_polyTime {β : Type} {encV : β ↪ List Bool} {key : γ → List ℕ}
    {alts : γ → List (List ℕ × β)}
    (hkey : ComputableInPolyTime key encIn (encList encNat))
    (halts : ComputableInPolyTime alts encIn (encList (encProd (encList encNat) encV))) :
    ComputableInPolyTime (fun x => (alts x).lookup (key x)) encIn (encOption encV) :=
  (listLookup (encList encNat) encV).comp (hkey.prod halts)

end Primitives

/-! ### Pieces and stage recipes -/

section Stages

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The direct sources of a computed piece. -/
@[fun_prop]
theorem Piece.direct_polyTime {p : γ → Piece} (hp : ComputableInPolyTime p encIn ePiece) :
    ComputableInPolyTime (fun x => (p x).direct) encIn (encList eSrc) := by
  have h := ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (g0 := fun q : γ × (ℕ × ℕ) => (List.range q.2.2).map fun i => Src.hid (q.2.1 + i))
    (g1 := fun q : γ × (ℕ × ℕ) => (List.range q.2.2).map fun i => Src.recv (q.2.1 + i))
    (g2 := fun q : γ × ℕ => List.replicate q.2 (Src.const false))
    (g3 := fun _ : γ × (List ℕ × ℕ × ℕ) => ([] : List Src))
    (mapWithInput (unary_range' (by fun_prop))
      (eSrc_hid_polyTime (unary_add' (by fun_prop) (snd _ _))))
    (mapWithInput (unary_range' (by fun_prop))
      (eSrc_recv_polyTime (unary_add' (by fun_prop) (snd _ _))))
    (replicate (snd _ _) (eSrc_const_polyTime (const false))) (const [])
  convert h.comp (id'.prod hp) using 1
  funext x
  simp only [Function.comp_apply]
  generalize p x = q
  cases q <;> rfl

/-- The direct sources of field `k` of computed pieces. -/
@[fun_prop]
theorem baseField_polyTime {fields : γ → List (List Piece)} {k : γ → ℕ}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => baseField (fields x) (k x)) encIn (encList eSrc) := by
  unfold baseField
  exact flatMapWithInput (listGetDWithInput hf hk []) (Piece.direct_polyTime (snd _ _))

/-- The resolved sources of a computed piece. -/
@[fun_prop]
theorem Piece.resolve_polyTime {fields : γ → List (List Piece)} {p : γ → Piece}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hp : ComputableInPolyTime p encIn ePiece) :
    ComputableInPolyTime (fun x => (p x).resolve (fields x)) encIn (encList eSrc) := by
  have hslice : ComputableInPolyTime (fun q : γ × (List ℕ × ℕ × ℕ) =>
      ((q.2.1.flatMap (baseField (fields q.1))).drop q.2.2.1).take q.2.2.2)
      (encProd encIn (encProd (encList encUnary) (encProd encUnary encUnary)))
      (encList eSrc) := by
    refine listTakeWithInput (listDropWithInput (flatMapWithInput (by fun_prop)
      (baseField_polyTime (hf.comp ((fst _ _).comp (fst _ _))) (snd _ _))) (by fun_prop))
      (by fun_prop)
  have h := ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (g0 := fun q : γ × (ℕ × ℕ) => (Piece.hid q.2.1 q.2.2).direct)
    (g1 := fun q : γ × (ℕ × ℕ) => (Piece.recv q.2.1 q.2.2).direct)
    (g2 := fun q : γ × ℕ => (Piece.zero q.2).direct)
    (g3 := fun q : γ × (List ℕ × ℕ × ℕ) =>
      ((q.2.1.flatMap (baseField (fields q.1))).drop q.2.2.1).take q.2.2.2)
    (Piece.direct_polyTime (ePiece_hid_polyTime (by fun_prop) (by fun_prop)))
    (Piece.direct_polyTime (ePiece_recv_polyTime (by fun_prop) (by fun_prop)))
    (Piece.direct_polyTime (ePiece_zero_polyTime (by fun_prop))) hslice
  convert h.comp (id'.prod hp) using 1
  funext x
  simp only [Function.comp_apply]
  generalize p x = q
  cases q <;> rfl

/-- The sources of computed field pieces. -/
@[fun_prop]
theorem fieldSrc_polyTime {fields : γ → List (List Piece)} {pieces : γ → List Piece}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hp : ComputableInPolyTime pieces encIn (encList ePiece)) :
    ComputableInPolyTime (fun x => fieldSrc (fields x) (pieces x)) encIn (encList eSrc) := by
  unfold fieldSrc
  exact flatMapWithInput hp (Piece.resolve_polyTime (hf.comp (fst _ _)) (snd _ _))

/-- The selector map of a computed map specification. -/
@[fun_prop]
theorem MapSpec.toSelectorMap_polyTime {fields : γ → List (List Piece)} {d : γ → MapSpec}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hd : ComputableInPolyTime d encIn eMapSpec) :
    ComputableInPolyTime (fun x => (d x).toSelectorMap (fields x)) encIn eSelectorMap := by
  unfold MapSpec.toSelectorMap
  have hsupply : ComputableInPolyTime (fun x => (d x).supply.map fun k =>
      fieldSrc (fields x) ((fields x).getD k [])) encIn (encList (encList eSrc)) :=
    mapWithInput (by fun_prop)
      (fieldSrc_polyTime (hf.comp (fst _ _)) (listGetDWithInput (hf.comp (fst _ _)) (snd _ _) []))
  have hdemand : ComputableInPolyTime (fun x => (List.range (d x).copies).map fun i =>
      ((fieldSrc (fields x) ((fields x).getD (d x).demand [])).drop (i * (d x).chunk)).take
        (d x).chunk) encIn (encList (encList eSrc)) := by
    have hd' := hd.comp (fst encIn encUnary)
    have hf' := hf.comp (fst encIn encUnary)
    refine mapWithInput (unary_range' (by fun_prop)) (listTakeWithInput (listDropWithInput
      (fieldSrc_polyTime hf' (listGetDWithInput hf' (by fun_prop) [])) ?_) (by fun_prop))
    exact unary_mul' (snd _ _) (by fun_prop)
  exact eSelectorMap_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hsupply
    (by fun_prop) (by fun_prop) hdemand (by fun_prop)

/-- The selector map of a computed map specification with output chunks given by pieces. -/
@[fun_prop]
theorem CopyMapSpec.toSelectorMap_polyTime {fields : γ → List (List Piece)}
    {d : γ → CopyMapSpec}
    (hf : ComputableInPolyTime fields encIn eFieldPieces)
    (hd : ComputableInPolyTime d encIn eCopyMapSpec) :
    ComputableInPolyTime (fun x => (d x).toSelectorMap (fields x)) encIn eSelectorMap := by
  unfold CopyMapSpec.toSelectorMap
  have hsupply : ComputableInPolyTime (fun x => (d x).supply.map fun k =>
      fieldSrc (fields x) ((fields x).getD k [])) encIn (encList (encList eSrc)) :=
    mapWithInput (by fun_prop)
      (fieldSrc_polyTime (hf.comp (fst _ _)) (listGetDWithInput (hf.comp (fst _ _)) (snd _ _) []))
  have hdemand : ComputableInPolyTime (fun x => (d x).demand.map (fieldSrc (fields x))) encIn
      (encList (encList eSrc)) :=
    mapWithInput (by fun_prop) (fieldSrc_polyTime (hf.comp (fst _ _)) (snd _ _))
  exact eSelectorMap_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hsupply
    (by fun_prop) (by fun_prop) hdemand (by fun_prop)

/-- The recipe of computed stage data. -/
@[fun_prop]
theorem StageData.recipe_polyTime {D : γ → StageData}
    (hD : ComputableInPolyTime D encIn eStageData) :
    ComputableInPolyTime (fun x => (D x).recipe) encIn eLocalRecipe := by
  unfold StageData.recipe
  have hf := (StageData.fields_polyTime hD).comp (fst encIn (encList ePiece))
  exact LocalRecipe.mk_polyTime (by fun_prop)
    (mapWithInput (by fun_prop) (fieldSrc_polyTime hf (snd _ _)))
    (mapWithInput (by fun_prop) (MapSpec.toSelectorMap_polyTime
      ((StageData.fields_polyTime hD).comp (fst _ _)) (snd _ _)))
    (mapWithInput (by fun_prop) (fieldSrc_polyTime hf (snd _ _)))

/-- The recipe of computed copy stage data. -/
@[fun_prop]
theorem CopyStageData.recipe_polyTime {D : γ → CopyStageData}
    (hD : ComputableInPolyTime D encIn eCopyStageData) :
    ComputableInPolyTime (fun x => (D x).recipe) encIn eLocalRecipe := by
  unfold CopyStageData.recipe
  have hf := (CopyStageData.fields_polyTime hD).comp (fst encIn (encList ePiece))
  exact LocalRecipe.mk_polyTime (by fun_prop)
    (mapWithInput (by fun_prop) (fieldSrc_polyTime hf (snd _ _)))
    (mapWithInput (by fun_prop) (CopyMapSpec.toSelectorMap_polyTime
      ((CopyStageData.fields_polyTime hD).comp (fst _ _)) (snd _ _)))
    (mapWithInput (by fun_prop) (fieldSrc_polyTime hf (snd _ _)))

end Stages

/-! ### Inner operations -/

section Operations

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- A substituted computed source. -/
theorem Src.subst_polyTime {hidden offset : γ → ℕ} {received : γ → ℕ → Src}
    {s : γ → Src}
    (hh : ComputableInPolyTime hidden encIn encUnary)
    (ho : ComputableInPolyTime offset encIn encUnary)
    (hr : ComputableInPolyTime (fun p : γ × ℕ => received p.1 p.2) (encProd encIn encUnary)
      eSrc)
    (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => (s x).subst (hidden x) (offset x) (received x)) encIn eSrc := by
  have h := eSrc_elim_polyTime (encP := encIn) (encE := eSrc)
    (g0 := fun q : γ × ℕ =>
      if q.2 < hidden q.1 then Src.hid (offset q.1 + q.2) else .const false)
    (g1 := fun q : γ × ℕ => received q.1 q.2)
    (g2 := fun q : γ × Bool => Src.const q.2)
    (ite_decide (unary_lt' (snd _ _) (hh.comp (fst _ _)))
      (eSrc_hid_polyTime (unary_add' (ho.comp (fst _ _)) (snd _ _)))
      (eSrc_const_polyTime (ComputableInPolyTime.const false))) hr
    (eSrc_const_polyTime (snd _ _))
  convert h.comp (id'.prod hs) using 1
  funext x
  simp only [Function.comp_apply]
  generalize s x = t
  cases t <;> rfl

/-- A substituted computed selector map. -/
theorem SelectorMap.subst_polyTime {d : γ → SelectorMap} {f : γ → Src → Src}
    (hd : ComputableInPolyTime d encIn eSelectorMap)
    (hf : ComputableInPolyTime (fun p : γ × Src => f p.1 p.2) (encProd encIn eSrc) eSrc) :
    ComputableInPolyTime (fun x => (d x).subst (f x)) encIn eSelectorMap := by
  unfold SelectorMap.subst
  have hmap : ComputableInPolyTime (fun p : γ × List Src => p.2.map (f p.1))
      (encProd encIn (encList eSrc)) (encList eSrc) :=
    mapWithInput (snd _ _) (hf.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
  have hmaps (l : γ → List (List Src))
      (hl : ComputableInPolyTime l encIn (encList (encList eSrc))) :
      ComputableInPolyTime (fun x => (l x).map (·.map (f x))) encIn (encList (encList eSrc)) :=
    mapWithInput hl hmap
  exact eSelectorMap_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (hmaps _ (by fun_prop)) (by fun_prop) (by fun_prop) (hmaps _ (by fun_prop)) (by fun_prop)

namespace LocalRecipe

variable {R Rb : γ → LocalRecipe} {Ra : γ → List LocalRecipe}

/-- A rekeyed computed recipe. -/
@[fun_prop]
theorem rekey_polyTime {route : γ → List (Option ℕ)}
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hroute : ComputableInPolyTime route encIn (encList (encOption encUnary))) :
    ComputableInPolyTime (fun x => (R x).rekey (route x)) encIn eLocalRecipe := by
  unfold rekey
  refine mk_polyTime (by fun_prop) ?_ (by fun_prop) (by fun_prop)
  refine mapWithInput hroute (optionElimWithInput (snd _ _) (const []) ?_)
  exact listGetDWithInput ((fields_polyTime hR).comp ((fst _ _).comp (fst _ _))) (snd _ _) []

/-- The identity recipe of computed sizes. -/
@[fun_prop]
theorem identity_polyTime {fields width : γ → ℕ}
    (hf : ComputableInPolyTime fields encIn encUnary)
    (hw : ComputableInPolyTime width encIn encUnary) :
    ComputableInPolyTime (fun x => identity (fields x) (width x)) encIn eLocalRecipe := by
  unfold identity
  refine mk_polyTime (const 0) (replicate hf (const [])) (const []) ?_
  exact (cons (encList eSrc)).comp ((mapWithInput (unary_range' hw)
    (eSrc_recv_polyTime (snd _ _))).prod (const []))

/-- The lower recipe at a computed owner. -/
@[fun_prop]
theorem lowerAt_polyTime {i : γ → ℕ}
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lowerAt (Ra x) (i x)) encIn eLocalRecipe := by
  unfold lowerAt
  exact listGetDWithInput hRa hi empty

/-- The offset of a computed lower stage. -/
@[fun_prop]
theorem lowerOffset_polyTime {i : γ → ℕ} (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lowerOffset (Rb x) (Ra x) (i x)) encIn encUnary := by
  unfold lowerOffset
  refine unary_add' (by fun_prop) (unarySum_polyTime (mapWithInput (unary_range' hi) ?_))
  exact hidden_polyTime (lowerAt_polyTime (hRa.comp (fst _ _)) (snd _ _))

/-- An upper source of a computed recipe in the composite. -/
@[fun_prop]
theorem upperSubst_polyTime {s : γ → Src} (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => (Rb x).upperSubst (s x)) encIn eSrc :=
  Src.subst_polyTime (received := fun _ => Src.recv) (by fun_prop) (const 0)
    (eSrc_recv_polyTime (snd _ _)) hs

/-- A source of a computed lower stage in the composite. -/
@[fun_prop]
theorem lowerSubst_polyTime {i : γ → ℕ} {s : γ → Src}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hi : ComputableInPolyTime i encIn encUnary) (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => lowerSubst (Rb x) (Ra x) (i x) (s x)) encIn eSrc := by
  unfold lowerSubst
  have hRb' := hRb.comp (fst encIn encUnary)
  refine Src.subst_polyTime (by fun_prop) (by fun_prop) ?_ hs
  refine upperSubst_polyTime hRb' (listGetDWithInput (listGetDWithInput ?_ ?_ []) (snd _ _) _)
  · exact oldOut_polyTime hRb'
  · exact hi.comp (fst _ _)

/-- One computed composite field. -/
@[fun_prop]
theorem routeField_polyTime {r : γ → ℕ ⊕ ℕ × ℕ}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hr : ComputableInPolyTime r encIn (encSum encUnary (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun x => routeField (Rb x) (Ra x) (r x)) encIn (encList eSrc) := by
  have hRb' := hRb.comp (fst encIn encUnary)
  have hRb'' := hRb.comp (fst encIn (encProd encUnary encUnary))
  have hRa'' := hRa.comp (fst encIn (encProd encUnary encUnary))
  have h := sumElimWithInput (left := fun x (p : ℕ) => ((Rb x).fields.getD p []).map
      (Rb x).upperSubst)
    (right := fun x (iq : ℕ × ℕ) => ((lowerAt (Ra x) iq.1).fields.getD iq.2 []).map
      (lowerSubst (Rb x) (Ra x) iq.1)) hr
    (mapWithInput (listGetDWithInput (fields_polyTime hRb') (snd _ _) [])
      (upperSubst_polyTime (hRb'.comp (fst _ _)) (snd _ _)))
    (mapWithInput (listGetDWithInput (fields_polyTime (lowerAt_polyTime hRa'' (by fun_prop)))
      (by fun_prop) []) (lowerSubst_polyTime (hRb''.comp (fst _ _)) (hRa''.comp (fst _ _))
        (by fun_prop) (snd _ _)))
  convert h using 1
  funext x
  generalize r x = t
  rcases t with p | ⟨i, q⟩ <;> rfl

/-- One computed composite old output. -/
@[fun_prop]
theorem routeOld_polyTime {r : γ → ℕ × ℕ}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hr : ComputableInPolyTime r encIn (encProd encUnary encUnary)) :
    ComputableInPolyTime (fun x => routeOld (Rb x) (Ra x) (r x)) encIn (encList eSrc) := by
  unfold routeOld
  exact mapWithInput (listGetDWithInput (oldOut_polyTime (lowerAt_polyTime hRa (by fun_prop)))
    (by fun_prop) []) (lowerSubst_polyTime (hRb.comp (fst _ _)) (hRa.comp (fst _ _))
      ((hr.comp (fst _ _)).fst') (snd _ _))

/-- **Composing computed recipes is polynomial-time.** -/
@[fun_prop]
theorem compose_polyTime {route : γ → Route}
    (hRb : ComputableInPolyTime Rb encIn eLocalRecipe)
    (hRa : ComputableInPolyTime Ra encIn (encList eLocalRecipe))
    (hroute : ComputableInPolyTime route encIn eRoute) :
    ComputableInPolyTime (fun x => (Rb x).compose (Ra x) (route x)) encIn eLocalRecipe := by
  unfold compose
  have hlen : ComputableInPolyTime (fun x => (Rb x).oldOut.length) encIn encUnary := by
    fun_prop
  refine mk_polyTime (lowerOffset_polyTime hRb hRa hlen) ?_ ?_ ?_
  · exact mapWithInput (Route.fields_polyTime hroute)
      (routeField_polyTime (hRb.comp (fst _ _)) (hRa.comp (fst _ _)) (snd _ _))
  · refine listAppend' (mapWithInput (by fun_prop) (SelectorMap.subst_polyTime (snd _ _)
      (upperSubst_polyTime ((hRb.comp (fst _ _)).comp (fst _ _)) (snd _ _)))) ?_
    refine flatMapWithInput (unary_range' hlen) (mapWithInput
      (maps_polyTime (lowerAt_polyTime (hRa.comp (fst _ _)) (snd _ _)))
      (SelectorMap.subst_polyTime (snd _ _) ?_))
    exact lowerSubst_polyTime ((hRb.comp (fst _ _)).comp ((fst _ _).comp (fst _ _)))
      ((hRa.comp (fst _ _)).comp ((fst _ _).comp (fst _ _))) (((snd _ _).comp (fst _ _)).comp
        (fst _ _)) (snd _ _)
  · exact mapWithInput (Route.old_polyTime hroute)
      (routeOld_polyTime (hRb.comp (fst _ _)) (hRa.comp (fst _ _)) (snd _ _))

end LocalRecipe

end Operations

/-! ### Steps of the decoder -/

/-- Encoding of the state of a step of a postfix recipe program: the framed list of registers
in binary, then the stack. -/
abbrev eRegsStack : List ℕ × List LocalRecipe ↪ List Bool :=
  encProd (encList encNat) eStack

/-- **One step of a postfix recipe program is polynomial-time**, jointly in the registers, the
stack and the operation. -/
theorem computableInPolyTime_step :
    ComputableInPolyTime (fun p : (List ℕ × List LocalRecipe) × TOp => TOp.step p.1.1 p.1.2 p.2)
      (encProd eRegsStack eTOp) eStack := by
  have hregs {δ : Type} {encD : δ ↪ List Bool} :
      ComputableInPolyTime (fun q : (List ℕ × List LocalRecipe) × δ => q.1.1)
        (encProd eRegsStack encD) (encList encNat) := (fst _ _).fst'
  have hstack {δ : Type} {encD : δ ↪ List Bool} :
      ComputableInPolyTime (fun q : (List ℕ × List LocalRecipe) × δ => q.1.2)
        (encProd eRegsStack encD) eStack := (fst _ _).snd'
  have htail {δ : Type} {encD : δ ↪ List Bool} :
      ComputableInPolyTime (fun q : (List ℕ × List LocalRecipe) × δ => q.1.2.tail)
        (encProd eRegsStack encD) eStack := (listTail eLocalRecipe).comp hstack
  have h := eTOp_elim_polyTime (encP := eRegsStack) (encE := eStack)
    (g0 := fun q : (List ℕ × List LocalRecipe) × (List ℕ × List (List ℕ × StageData)) =>
      ((q.2.2.lookup (keyOfRegs q.1.1 q.2.1)).map StageData.recipe).getD .empty :: q.1.2)
    (g1 := fun q : (List ℕ × List LocalRecipe) ×
        (List ℕ × List (List ℕ × CopyStageData)) =>
      ((q.2.2.lookup (keyOfRegs q.1.1 q.2.1)).map CopyStageData.recipe).getD .empty :: q.1.2)
    (g2 := fun q : (List ℕ × List LocalRecipe) × (ℕ × List ℕ × List (List ℕ × ℕ)) =>
      LocalRecipe.identity q.2.1 ((q.2.2.2.lookup (keyOfRegs q.1.1 q.2.2.1)).getD 0) :: q.1.2)
    (g3 := fun q : (List ℕ × List LocalRecipe) × List (Option ℕ) =>
      (q.1.2.headD .empty).rekey q.2 :: q.1.2.tail)
    (g4 := fun q : (List ℕ × List LocalRecipe) × (ℕ × LocalRecipe.Route) =>
      (q.1.2.headD .empty).compose (q.1.2.tail.take q.2.1).reverse q.2.2 ::
        q.1.2.tail.drop q.2.1)
    ((cons eLocalRecipe).comp ((optionGetDWithInput (optionMapWithInput
      (lookup_polyTime (keyOfRegs_polyTime hregs (by fun_prop)) (by fun_prop))
      (StageData.recipe_polyTime (snd _ _))) (const _)).prod hstack))
    ((cons eLocalRecipe).comp ((optionGetDWithInput (optionMapWithInput
      (lookup_polyTime (keyOfRegs_polyTime hregs (by fun_prop)) (by fun_prop))
      (CopyStageData.recipe_polyTime (snd _ _))) (const _)).prod hstack))
    ((cons eLocalRecipe).comp ((LocalRecipe.identity_polyTime (by fun_prop)
      (optionGetDWithInput (lookup_polyTime (keyOfRegs_polyTime hregs (by fun_prop))
        (by fun_prop)) (const 0))).prod hstack))
    ((cons eLocalRecipe).comp ((LocalRecipe.rekey_polyTime (listHeadDWithInput hstack (const _))
      (snd _ _)).prod htail))
    ((cons eLocalRecipe).comp ((LocalRecipe.compose_polyTime
      (listHeadDWithInput hstack (const _))
      ((listReverse eLocalRecipe).comp (listTakeWithInput htail (by fun_prop)))
      (by fun_prop)).prod
      (listDropWithInput htail (by fun_prop))))
  convert h using 1
  funext p
  obtain ⟨⟨regs, stack⟩, o⟩ := p
  cases o <;> rfl

/-- **One register is polynomial-time**, jointly in the input bits, the earlier registers and
the register. -/
theorem computableInPolyTime_regEval :
    ComputableInPolyTime (fun p : (List Bool × List ℕ) × Reg => p.2.eval p.1.1 p.1.2)
      (encProd (encProd encBits (encList encNat)) eReg) encNat := by
  have h := eReg_elim_polyTime (encP := encProd encBits (encList encNat)) (encE := encNat)
    (g0 := fun q : (List Bool × List ℕ) × List ℕ =>
      BitString.lsbValue (q.2.map (q.1.1.getD · false)))
    (g1 := fun q : (List Bool × List ℕ) × (List ℕ × List (List ℕ × ℕ)) =>
      (q.2.2.lookup (keyOfRegs q.1.2 q.2.1)).getD 0)
    (lsbValue_polyTime (bitsOfList (mapWithInput (snd _ _)
      (bitsGetDWithInput ((fst _ _).fst'.fst') (snd _ _) false))))
    (optionGetDWithInput (lookup_polyTime (keyOfRegs_polyTime (fst _ _).snd' (by fun_prop))
      (by fun_prop)) (const 0))
  convert h using 1
  funext p
  obtain ⟨⟨input, regs⟩, g⟩ := p
  cases g <;> rfl

/-! ### Register programs -/

/-- An element of a framed list is no longer than the list. -/
theorem length_le_encList_of_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (h : a ∈ l) : (enc a).length ≤ (encList enc l).length :=
  SizedListEncoding.length_elem_le (encA := enc) (encL := encList enc) l a h

/-- A looked-up value is in the association list. -/
theorem exists_mem_of_lookup {κ β : Type} [BEq κ] {t : List (κ × β)} {k : κ} {v : β}
    (h : t.lookup k = some v) : ∃ k', (k', v) ∈ t := by
  induction t with
  | nil => simp at h
  | cons kv t ih =>
    obtain ⟨k', w⟩ := kv
    simp only [List.lookup] at h
    split at h
    · cases h
      exact ⟨k', List.mem_cons_self⟩
    · obtain ⟨k'', hm⟩ := ih h
      exact ⟨k'', List.mem_cons_of_mem _ hm⟩

/-- A looked-up value is no longer than the association list. -/
theorem length_le_of_lookup {κ β : Type} [BEq κ] (encK : κ ↪ List Bool) (encV : β ↪ List Bool)
    {t : List (κ × β)} {k : κ} {v : β} (h : t.lookup k = some v) :
    (encV v).length ≤ (encList (encProd encK encV) t).length := by
  obtain ⟨k', hm⟩ := exists_mem_of_lookup h
  exact (length_le_encProd_right encK encV (k', v)).trans (length_le_encList_of_mem _ hm)

/-- A register value is no longer, in binary, than the register. -/
theorem length_encNat_eval_le (input : List Bool) (regs : List ℕ) (g : Reg) :
    (encNat (g.eval input regs)).length ≤ (eReg g).length := by
  cases g with
  | word pos =>
    have h := length_encNat_ofBits_le (pos.map (input.getD · false))
    rw [ofBits_eq_lsbValue, List.length_map] at h
    rw [Reg.eval_word]
    refine h.trans ?_
    simp [eReg_apply, eReg_toSum]
    omega
  | look keys table =>
    simp only [Reg.eval]
    rcases hl : table.lookup (keyOfRegs regs keys) with _ | v
    · simp [encNat_apply]
    · have h := length_le_of_lookup (encList encNat) encNat hl
      simp only [Option.getD_some]
      refine h.trans ?_
      simp [eReg_apply, eReg_toSum]
      omega

/-- **A register program is polynomial-time**, on the input bits and the program. -/
theorem computableInPolyTime_runRegs :
    ComputableInPolyTime (fun p : List Bool × List Reg => runRegs p.1 p.2)
      (encProd encBits (encList eReg)) (encList encNat) := by
  unfold runRegs
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × Reg => q.1.2 ++ [q.2.eval q.1.1 q.1.2])
      (encProd (encProd encBits (encList encNat)) eReg) (encList encNat) :=
    (listAppend encNat).comp ((fst _ _).snd'.prod
      ((cons encNat).comp (computableInPolyTime_regEval.prod (const []))))
  refine foldlWith_of_bounded_growth (par := fun p : List Bool × List Reg => p.1)
    (list := fun p => p.2) (init := fun _ => [])
    (step := fun (input : List Bool) (rs : List ℕ) (g : Reg) => rs ++ [g.eval input rs])
    (fst _ _) (snd _ _) (const []) hstep
    (growth := fun p => 2 * (encList eReg p.2).length + 1)
    (((PolyBounded.const 2).mul (snd encBits (encList eReg)).polyBounded_length).add
      (.const 1)) ?_
  intro p rs g hg
  have h1 := length_encNat_eval_le p.1 rs g
  have h2 := length_le_encList_of_mem eReg hg
  simp only [encList_append, List.length_append, encList_cons, encList_nil, length_delimit,
    List.length_nil]
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

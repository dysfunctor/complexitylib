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

This file encodes the data of the generic local decoder and shows that the following steps are
polynomial-time: the recipe of the stage data of a leaf, rekeying, identity recipes, composition
along a route, and one step of a postfix recipe program (`Recipe.TOp.step`).

Every number stored as structure is encoded in unary: piece offsets and widths, field indices,
map dimensions, slice widths, table entries of selector maps, register indices, input positions,
identity field counts and widths, rekey and composition routes. A register value is read off
input bits with `BitString.lsbValue` and may be exponential in the number of bits read, so
register values are binary: the values of a register program, the keys of the alternatives of
a leaf and the keys and entries of a register table.

## Main definitions

* `Recipe.ePiece`, `Recipe.eMapSpec`, `Recipe.eCopyMapSpec`, `Recipe.eStageData`,
  `Recipe.eCopyStageData`, `Recipe.eRoute`, `Recipe.eTOp`: the encodings.
* `Recipe.eFieldPieces`, `Recipe.eStack`, `Recipe.eRegsStack`: lists of field pieces, stacks of
  recipes, and registers with a stack.

## Main results

* `Recipe.StageData.recipe_polyTime`, `Recipe.CopyStageData.recipe_polyTime`: stage recipes.
* `Recipe.LocalRecipe.rekey_polyTime`, `Recipe.LocalRecipe.identity_polyTime`,
  `Recipe.LocalRecipe.compose_polyTime`: the inner operations.
* `Recipe.computableInPolyTime_step`: one step of a postfix recipe program.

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
    ComputableInPolyTime (fun x => (p x).direct) encIn (encList eSrc) :=
  ((ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (mapWithInput (f := fun (q : γ × ℕ × ℕ) i => Src.hid (q.2.1 + i))
      (unary_range' (snd encIn (encProd encUnary encUnary)).snd')
      (eSrc_hid_polyTime (unary_add' (fst _ _).snd'.fst' (snd _ _))))
    (mapWithInput (f := fun (q : γ × ℕ × ℕ) i => Src.recv (q.2.1 + i))
      (unary_range' (snd encIn (encProd encUnary encUnary)).snd')
      (eSrc_recv_polyTime (unary_add' (fst _ _).snd'.fst' (snd _ _))))
    (replicate (snd _ _) (eSrc_const_polyTime (const false))) (const [])).comp
      (id'.prod hp)).of_enc_eq fun x => by
    apply congrArg (encList eSrc); dsimp only [Function.comp_apply]
    cases p x <;> simp [ePiece_elim, ePiece_toSum, Piece.direct]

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
  have h2 := snd encIn (encProd encUnary encUnary)
  have h3 := snd encIn (encProd (encList encUnary) (encProd encUnary encUnary))
  have hbf : ComputableInPolyTime
      (fun q : (γ × List ℕ × ℕ × ℕ) × ℕ => baseField (fields q.1.1) q.2)
      (encProd (encProd encIn (encProd (encList encUnary) (encProd encUnary encUnary))) encUnary)
      (encList eSrc) := baseField_polyTime (hf.comp (fst _ _).fst') (snd _ _)
  refine ((ePiece_elim_polyTime (encP := encIn) (encE := encList eSrc)
    (Piece.direct_polyTime (ePiece_hid_polyTime h2.fst' h2.snd'))
    (Piece.direct_polyTime (ePiece_recv_polyTime h2.fst' h2.snd'))
    (Piece.direct_polyTime (ePiece_zero_polyTime (snd encIn encUnary)))
    (listTakeWithInput (listDropWithInput
      (flatMapWithInput (f := fun (q : γ × List ℕ × ℕ × ℕ) k => baseField (fields q.1) k)
        h3.fst' hbf) h3.snd'.fst') h3.snd'.snd')).comp (id'.prod hp)).of_enc_eq fun x => ?_
  apply congrArg (encList eSrc); dsimp only [Function.comp_apply]
  cases p x <;> simp [ePiece_elim, ePiece_toSum, Piece.resolve]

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
  have hf' : ComputableInPolyTime (fun p : γ × ℕ => fields p.1)
      (encProd encIn encUnary) eFieldPieces := hf.comp (fst encIn encUnary)
  have hd' : ComputableInPolyTime (fun p : γ × ℕ => d p.1)
      (encProd encIn encUnary) eMapSpec := hd.comp (fst encIn encUnary)
  have hsupply := mapWithInput (f := fun x k => fieldSrc (fields x) ((fields x).getD k []))
    (eMapSpec_supply_polyTime hd) (fieldSrc_polyTime hf' (listGetDWithInput hf' (snd _ _) []))
  have hdemand := mapWithInput (f := fun x i =>
      ((fieldSrc (fields x) ((fields x).getD (d x).demand [])).drop (i * (d x).chunk)).take
        (d x).chunk)
    (unary_range' (eMapSpec_copies_polyTime hd))
    (listTakeWithInput (listDropWithInput
      (fieldSrc_polyTime hf' (listGetDWithInput hf' (eMapSpec_demand_polyTime hd') []))
      (unary_mul' (snd _ _) (eMapSpec_chunk_polyTime hd'))) (eMapSpec_chunk_polyTime hd'))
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
  have hf' : ComputableInPolyTime (fun p : γ × ℕ => fields p.1)
      (encProd encIn encUnary) eFieldPieces := hf.comp (fst encIn encUnary)
  have hsupply := mapWithInput (f := fun x k => fieldSrc (fields x) ((fields x).getD k []))
    (eCopyMapSpec_supply_polyTime hd) (fieldSrc_polyTime hf' (listGetDWithInput hf' (snd _ _) []))
  have hdemand := mapWithInput (f := fun x ps => fieldSrc (fields x) ps)
    (eCopyMapSpec_demand_polyTime hd) (fieldSrc_polyTime (hf.comp (fst _ _)) (snd _ _))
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
    ComputableInPolyTime (fun x => (s x).subst (hidden x) (offset x) (received x)) encIn eSrc :=
  ((eSrc_elim_polyTime (encP := encIn) (encE := eSrc)
    (ite_decide (unary_lt' (snd _ _) (hh.comp (fst _ _)))
      (eSrc_hid_polyTime (unary_add' (ho.comp (fst _ _)) (snd _ _)))
      (eSrc_const_polyTime (ComputableInPolyTime.const false)))
    hr (eSrc_const_polyTime (snd _ _))).comp (id'.prod hs)).of_enc_eq fun x => by
    apply congrArg eSrc; dsimp only [Function.comp_apply]
    cases s x <;> simp [eSrc_elim, eSrc_toSum, Src.subst]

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
  have hRb' : ComputableInPolyTime (fun p : γ × ℕ => Rb p.1) (encProd encIn encUnary)
      eLocalRecipe := hRb.comp (fst encIn encUnary)
  have hRb'' : ComputableInPolyTime (fun p : γ × ℕ × ℕ => Rb p.1)
      (encProd encIn (encProd encUnary encUnary)) eLocalRecipe := hRb.comp (fst _ _)
  have hRa'' : ComputableInPolyTime (fun p : γ × ℕ × ℕ => Ra p.1)
      (encProd encIn (encProd encUnary encUnary)) (encList eLocalRecipe) := hRa.comp (fst _ _)
  have hp := snd encIn (encProd encUnary encUnary)
  exact (sumElimWithInput
    (right := fun x iq => ((lowerAt (Ra x) iq.1).fields.getD iq.2 []).map
      (lowerSubst (Rb x) (Ra x) iq.1)) hr
    (mapWithInput (f := fun p s => (Rb p.1).upperSubst s)
      (listGetDWithInput (fields_polyTime hRb') (snd _ _) [])
      (upperSubst_polyTime (hRb'.comp (fst _ _)) (snd _ _)))
    (mapWithInput (f := fun p s => lowerSubst (Rb p.1) (Ra p.1) p.2.1 s)
      (listGetDWithInput (fields_polyTime (lowerAt_polyTime hRa'' hp.fst')) hp.snd' [])
      (lowerSubst_polyTime (hRb''.comp (fst _ _)) (hRa''.comp (fst _ _))
        (hp.fst'.comp (fst _ _)) (snd _ _)))).of_enc_eq fun x => by
    apply congrArg (encList eSrc); rcases r x with p | ⟨i, q⟩ <;> rfl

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
  have hs0 := snd eRegsStack
    (encProd (encList encUnary) (encList (encProd (encList encNat) eStageData)))
  have hs1 := snd eRegsStack
    (encProd (encList encUnary) (encList (encProd (encList encNat) eCopyStageData)))
  have hs2 := snd eRegsStack (encProd encUnary
    (encProd (encList encUnary) (encList (encProd (encList encNat) encUnary))))
  have hs4 := snd eRegsStack (encProd encUnary eRoute)
  exact (eTOp_elim_polyTime (encP := eRegsStack) (encE := eStack)
    (cons' (optionGetDWithInput (optionMapWithInput (f := fun _ => StageData.recipe)
      (lookup_polyTime (keyOfRegs_polyTime hregs hs0.fst') hs0.snd')
      (StageData.recipe_polyTime (snd _ _))) (const LocalRecipe.empty)) hstack)
    (cons' (optionGetDWithInput (optionMapWithInput (f := fun _ => CopyStageData.recipe)
      (lookup_polyTime (keyOfRegs_polyTime hregs hs1.fst') hs1.snd')
      (CopyStageData.recipe_polyTime (snd _ _))) (const LocalRecipe.empty)) hstack)
    (cons' (LocalRecipe.identity_polyTime hs2.fst'
      (optionGetDWithInput (lookup_polyTime (keyOfRegs_polyTime hregs hs2.snd'.fst') hs2.snd'.snd')
        (const 0))) hstack)
    (cons' (LocalRecipe.rekey_polyTime (listHeadDWithInput hstack (const LocalRecipe.empty))
      (snd _ _)) htail)
    (cons' (LocalRecipe.compose_polyTime (listHeadDWithInput hstack (const LocalRecipe.empty))
      ((listReverse eLocalRecipe).comp (listTakeWithInput htail hs4.fst')) hs4.snd')
      (listDropWithInput htail hs4.fst'))).of_enc_eq fun ⟨⟨_, _⟩, o⟩ => by
    apply congrArg eStack
    cases o <;> simp [eTOp_elim, eTOp_toSum, TOp.step, Function.comp_apply]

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

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

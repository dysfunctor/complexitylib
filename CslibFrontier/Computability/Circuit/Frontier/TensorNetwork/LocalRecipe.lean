/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds
public import CslibFrontier.Foundations.Data.BitString.Counter

/-!
# Local recipes for one prepared terminal contraction

A local recipe is a small concrete description of the private check at one terminal
position. Every bit it reads is a source: a bit of the guessed hidden word, a bit of the
received input, or a constant. A recipe lists

* the width of the hidden word;
* the prepared fields, each a fixed list of sources;
* the selector maps, each decoded by one fixed list interpreter;
* the old assignments handed to the owners of the preceding stage.

`Represents` relates a recipe to a `PreparedContraction` at a position. It states the
observables of the contraction (hidden word, prepared words, map admission, the label
histogram, and the old assignments) rather than the claim test itself, so that recipes of
consecutive stages compose.

## Main definitions

* `Recipe.Src`, `Recipe.Src.read`, `Recipe.Src.readAll`: sources and their values.
* `Recipe.SelectorMap`: one selector map with its admission check and decoded labels.
* `Recipe.LocalRecipe`: hidden width, fields, maps and old outputs.
* `Recipe.Represents`: a recipe describes a prepared contraction at one position.

All interpreter functions are total list functions: `take`, `drop`, `getD`, `all`, `sum`,
`flatMap` and `count`. Selector and key words are numbered least significant bit first by
`BitString.lsbValue`, matching `BitString.equivFin` (`BitString.lsbValue_ofFn`).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Compressor

/-- One bit read by the local check: a hidden bit, a received bit, or a constant. -/
inductive Src
  /-- Bit `i` of the guessed hidden word. -/
  | hid (i : ℕ)
  /-- Bit `i` of the received input. -/
  | recv (i : ℕ)
  /-- A fixed constant bit. -/
  | const (b : Bool)
  deriving DecidableEq, Repr

/-- The values available to a local check: the hidden word and the received bits. -/
abbrev Env := List Bool × List Bool

/-- Read one source. Bits beyond the end of a word read as `false`. -/
def Src.read (env : Env) : Src → Bool
  | .hid i => env.1.getD i false
  | .recv i => env.2.getD i false
  | .const b => b

/-- Read a list of sources in order. -/
def Src.readAll (env : Env) (s : List Src) : List Bool :=
  s.map (Src.read env)

@[simp] theorem Src.length_readAll (env : Env) (s : List Src) :
    (Src.readAll env s).length = s.length :=
  List.length_map ..

/-- One selector map.

Each incident supply field consists of `copies` selectors of `headerBits` bits followed by a
payload. The headers of all incident fields must agree with the one on field `anchor`. The
selector of copy `i` is read from that header and must be below `selectors`. Each check
`(row, payload)` requires `∑ i, row[selector i] = payload`. On incident field `e` the payload
slice of copy `i` has width `widths[e][selector i]` and starts after the earlier copies. The
key of copy `i` is the concatenation of its slices in incident order followed by the output
chunk `demand[i]`, and its label is `table[selector i][lsbValue key]`. -/
structure SelectorMap where
  /-- The number of selected copies. -/
  copies : ℕ
  /-- The bits of one selector. -/
  headerBits : ℕ
  /-- The number of admitted selectors. -/
  selectors : ℕ
  /-- The incident field whose header is decoded. -/
  anchor : ℕ
  /-- The incident header and payload fields, in incident order. -/
  supply : List (List Src)
  /-- `widths[e][sel]`: the slice width of selector `sel` on incident field `e`. -/
  widths : List (List ℕ)
  /-- Width rows over selectors with their announced payload totals. -/
  checks : List (List ℕ × ℕ)
  /-- The output chunk of each copy, already padded. -/
  demand : List (List Src)
  /-- `table[sel][key]`: the scalar number of each key of selector `sel`. -/
  table : List (List ℕ)
  deriving DecidableEq, Repr

namespace SelectorMap

variable (d : SelectorMap) (env : Env)

/-- The physical bits of each incident supply field. -/
def supplyBits : List (List Bool) :=
  d.supply.map (Src.readAll env)

/-- The number of header bits at the front of each supply field. -/
def headerLength : ℕ :=
  d.copies * d.headerBits

/-- The header read on the anchor field. -/
def anchorHeader : List Bool :=
  ((d.supplyBits env).getD d.anchor []).take d.headerLength

/-- The selector of each copy, read least significant bit first from the anchor header. -/
def selectorNumbers : List ℕ :=
  (List.range d.copies).map fun i =>
    BitString.lsbValue (((d.anchorHeader env).drop (i * d.headerBits)).take d.headerBits)

/-- The headers agree, every selector is admitted, and every announced payload total holds. -/
def admit : Bool :=
  (d.supplyBits env).all (fun bits => bits.take d.headerLength == d.anchorHeader env) &&
    (d.selectorNumbers env).all (· < d.selectors) &&
    d.checks.all fun check =>
      ((d.selectorNumbers env).map (check.1.getD · 0)).sum == check.2

/-- The payload slice of copy `i` on incident field `e`: its offset is the prefix sum of the
widths of the earlier copies. -/
def slice (e i : ℕ) : List Bool :=
  let row := d.widths.getD e []
  let offset := (((d.selectorNumbers env).take i).map (row.getD · 0)).sum
  (((d.supplyBits env).getD e []).drop (d.headerLength + offset)).take
    (row.getD ((d.selectorNumbers env).getD i 0) 0)

/-- The key of copy `i`: its slices in incident order followed by its output chunk. -/
def key (i : ℕ) : List Bool :=
  (List.range d.supply.length).flatMap (fun e => d.slice env e i) ++
    Src.readAll env (d.demand.getD i [])

/-- The scalar number of each copy, in copy order. Total, also on rejected inputs. -/
def labels : List ℕ :=
  (List.range d.copies).map fun i =>
    (d.table.getD ((d.selectorNumbers env).getD i 0) []).getD (BitString.lsbValue (d.key env i)) 0

@[simp] theorem length_selectorNumbers : (d.selectorNumbers env).length = d.copies := by
  simp [selectorNumbers]

@[simp] theorem length_labels : (d.labels env).length = d.copies := by
  simp [labels]

end SelectorMap

/-- A local recipe: the hidden width, the prepared fields, the selector maps and the old
assignments handed to the owners of the preceding stage. -/
structure LocalRecipe where
  /-- The number of hidden bits. -/
  hidden : ℕ
  /-- The prepared fields, in address order. -/
  fields : List (List Src)
  /-- The selector maps. -/
  maps : List SelectorMap
  /-- The received bits of each owner of the preceding stage, in owner order. -/
  oldOut : List (List Src)
  deriving DecidableEq, Repr

namespace LocalRecipe

variable (R : LocalRecipe) (env : Env)

/-- Every selector map admits. -/
def admit : Bool :=
  R.maps.all (·.admit env)

/-- The labels of all maps, map after map. -/
def labels : List ℕ :=
  R.maps.flatMap (·.labels env)

/-- The packed tape of all prepared fields. -/
def packed : List Bool :=
  R.fields.flatMap (Src.readAll env)

end LocalRecipe

/-- A recipe describes a prepared contraction at the terminal position `v`.

* `word` numbers the hidden choices by words of `R.hidden` bits.
* `field`: the prepared word at each address is read by the field of that address.
* `admit`: the recipe admits exactly when every local map selects its parameters.
* `count`: on admission, the label histogram is the dense claim in the scalar bank `bank`.
* `old`: the received bits of each owner of the preceding stage, on its old assignment, are
  read by its old output.

The received bits are `recOf bits` at this stage and `lowerRec u` at the owner `u`. -/
structure Represents {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {k : ℕ} {scalar : Fin k → K}
    (R : LocalRecipe) (eval : PreparedContraction N M place A) (v : W)
    (bank : eval.ScalarBank v scalar)
    (recOf : ((e : F) → BitString (M.width e)) → List Bool)
    (lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool)
    (order : A v ≃ Fin R.fields.length)
    (owners : {u : V // place u = v} ≃ Fin R.oldOut.length) where
  /-- The hidden choices are exactly the words of `R.hidden` bits. -/
  word : eval.Hidden v ≃ BitString R.hidden
  /-- The prepared word at each address is read by its field. -/
  field : ∀ z bits a, List.ofFn (eval.sourceWord v z bits a).2 =
    Src.readAll (List.ofFn (word z), recOf bits) R.fields[order a]
  /-- The recipe admits exactly when every local map selects its parameters. -/
  admit : ∀ z bits, R.admit (List.ofFn (word z), recOf bits) = true ↔
    ∀ m, (eval.selectParameters v z bits m).isSome
  /-- On admission, each scalar occurs among the labels as often as the dense claim says. -/
  count : ∀ z bits, R.admit (List.ofFn (word z), recOf bits) = true → ∀ j : Fin k,
    (R.labels (List.ofFn (word z), recOf bits)).count j.val = eval.claim v bank z bits j
  /-- Each owner's received bits on its old assignment are read by its old output. -/
  old : ∀ z bits u, lowerRec u (eval.oldAssignment v z bits u) =
    Src.readAll (List.ofFn (word z), recOf bits) R.oldOut[owners u]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

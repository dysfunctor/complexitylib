/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRecipeCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime

/-!
# The recipe interpreter runs in polynomial time

The verdict `recipeVerdict` of a local recipe is computed by a multi-tape Turing machine in
time polynomial in the encoded recipe, claim, received word and guess.

Every number stored in a recipe is encoded in unary: source indices, map dimensions, slice
widths, announced payload totals and table entries. A recipe is therefore at least as long as
each of its numbers, also for adversarial recipes. The selector and key numbers, which the
interpreter reads off guessed bits with `BitString.lsbValue`, are computed in binary, and the
tables are read at these binary indices by `ComputableInPolyTime.listGetD_binary`. The claim
words are binary.

## Main definitions

* `Recipe.eSrc`, `Recipe.eSelectorMap`, `Recipe.eLocalRecipe`: the encodings of sources,
  selector maps and recipes.

## Main results

* `Recipe.SelectorMap.admit_polyTime`, `Recipe.SelectorMap.labels_polyTime`,
  `Recipe.LocalRecipe.admit_polyTime`, `Recipe.LocalRecipe.labels_polyTime`: the admission
  check and the labels of a computed map or recipe.
* `Recipe.recipeVerdict_polyTime`: the verdict of computed data, with computed old factors
  that are polynomial-time on the hidden word.

## Implementation notes

`eLocalRecipe` is the tuple encoding that `enc_structure` would declare. The command cannot be
used for `LocalRecipe`, since its generated rule `eLocalRecipe_fields_deg` for the tuple of
fields clashes with the rule of the field `fields`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a source: a constructor tag, then the bit index in unary or the constant bit. -/
enc_inductive eSrc : Src where
  | hid : encUnary
  | recv : encUnary
  | const : encBool

attribute [nolint defsWithUnderscore] eSrc_toSum eSrc_elim

/-- Encoding of an environment: the hidden word, framed, followed by the received bits. -/
abbrev encEnv : Env ↪ List Bool := encProd encBits encBits

section Primitives

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The sum of a list of unary naturals, in unary. -/
theorem computableInPolyTime_unarySum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have h := foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (list := id) (init := fun _ => 0) (step := fun acc a => acc + a) id' (const 0)
    unary_add (B := fun l => (encList encUnary l).length) .self (fun l i _ => by
      simp only [id_eq, encUnary_apply, List.length_replicate, ← List.sum_eq_foldl,
        Cslib.Encoding.length_encList, List.map_id']
      have := List.sum_take_add_sum_drop l i
      omega)
  simpa only [id_eq, ← List.sum_eq_foldl] using h

/-- The sum of a computed list of unary naturals, in unary. -/
@[fun_prop]
theorem unarySum_polyTime {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (l x).sum) encIn encUnary :=
  computableInPolyTime_unarySum.comp hl

/-- The value of a computed word, least significant bit first, in binary. -/
@[fun_prop]
theorem lsbValue_polyTime {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => BitString.lsbValue (w x)) encIn encNat := by
  simpa only [Function.comp_def, ofBits_eq_lsbValue] using bitsToNat.comp hw

/-- A framed list of bits as a raw word. -/
private theorem bits_of_list {w : γ → List Bool}
    (hw : ComputableInPolyTime w encIn (encList encBool)) :
    ComputableInPolyTime w encIn encBits :=
  (bits_encList_polyTime encBool).2.comp hw

/-- A raw word as a framed list of bits. -/
private theorem list_of_bits {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime w encIn (encList encBool) :=
  (bits_encList_polyTime encBool).1.comp hw

/-- Read a computed unary row at each of a computed list of binary indices. -/
private theorem map_getD_binary {row : γ → List ℕ} {sels : γ → List ℕ}
    (hrow : ComputableInPolyTime row encIn (encList encUnary))
    (hsels : ComputableInPolyTime sels encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (sels x).map ((row x).getD · 0)) encIn
      (encList encUnary) :=
  mapWithInput hsels (listGetD_binary 0 (hrow.comp (fst encIn encNat)) (snd encIn encNat))

end Primitives

section Sources

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_read :
    ComputableInPolyTime (fun p : Env × Src => Src.read p.1 p.2) (encProd encEnv eSrc)
      encBool := by
  have h := eSrc_elim_polyTime (encP := encEnv) (encE := encBool)
    (g0 := fun q : Env × ℕ => q.1.1.getD q.2 false)
    (g1 := fun q : Env × ℕ => q.1.2.getD q.2 false)
    (g2 := fun q : Env × Bool => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.of_enc_eq fun ⟨_, s⟩ => by cases s <;> rfl

/-- Reading a computed source in a computed environment. -/
@[fun_prop]
theorem Src.read_polyTime {env : γ → Env} {s : γ → Src}
    (henv : ComputableInPolyTime env encIn encEnv) (hs : ComputableInPolyTime s encIn eSrc) :
    ComputableInPolyTime (fun x => Src.read (env x) (s x)) encIn encBool :=
  computableInPolyTime_read.comp (henv.prod hs)

/-- Reading a computed list of sources, as a raw word. -/
@[fun_prop]
theorem Src.readAll_polyTime {env : γ → Env} {s : γ → List Src}
    (henv : ComputableInPolyTime env encIn encEnv)
    (hs : ComputableInPolyTime s encIn (encList eSrc)) :
    ComputableInPolyTime (fun x => Src.readAll (env x) (s x)) encIn encBits :=
  bits_of_list (by unfold Src.readAll; polytime)

end Sources

/-- Encoding of a selector map: its four numbers in unary, then its supply fields, width rows,
checks, demand chunks and table rows as framed lists, every entry in unary. -/
enc_structure eSelectorMap : SelectorMap where
  copies : encUnary, headerBits : encUnary, selectors : encUnary, anchor : encUnary,
  supply : (encList (encList eSrc)), widths : (encList (encList encUnary)),
  checks : (encList (encProd (encList encUnary) encUnary)), demand : (encList (encList eSrc)),
  table : (encList (encList encUnary))

namespace SelectorMap

variable {γ : Type} {encIn : γ ↪ List Bool} {d : γ → SelectorMap} {env : γ → Env}

/-- The supply fields of a computed map, as raw words. -/
@[fun_prop]
theorem supplyBits_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).supplyBits (env x)) encIn (encList encBits) := by
  polytime [supplyBits]

/-- The header length of a computed map, in unary. -/
@[fun_prop]
theorem headerLength_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap) :
    ComputableInPolyTime (fun x => (d x).headerLength) encIn encUnary := by
  polytime [headerLength]

/-- The anchor header of a computed map. -/
@[fun_prop]
theorem anchorHeader_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).anchorHeader (env x)) encIn encBits := by
  polytime [anchorHeader]

/-- The selector numbers of a computed map, in binary. -/
@[fun_prop]
theorem selectorNumbers_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).selectorNumbers (env x)) encIn (encList encNat) := by
  polytime [selectorNumbers]

/-- The admission check of a computed map. -/
@[fun_prop]
theorem admit_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).admit (env x)) encIn encBool := by
  unfold admit
  have hsel := selectorNumbers_polyTime hd henv
  have hhead : ComputableInPolyTime (fun x => (d x).supplyBits (env x)
      |>.all fun bits => bits.take (d x).headerLength == (d x).anchorHeader (env x))
      encIn encBool := by polytime
  have hlt : ComputableInPolyTime (fun x => (d x).selectorNumbers (env x)
      |>.all (· < (d x).selectors)) encIn encBool :=
    allWithInput hsel (binary_lt' (snd encIn encNat) (unary_to_binary.comp (by polytime)))
  have hcheck : ComputableInPolyTime (fun x => (d x).checks.all fun check =>
      (((d x).selectorNumbers (env x)).map (check.1.getD · 0)).sum == check.2)
      encIn encBool :=
    allWithInput (by fun_prop) (unary_beq (unarySum_polyTime
      (map_getD_binary (by fun_prop) (hsel.comp (fst encIn _)))) (by fun_prop))
  exact bool_and' (bool_and' hhead hlt) hcheck

/-- The payload slice of a computed copy on a computed incident field. -/
@[fun_prop]
theorem slice_polyTime {e i : γ → ℕ} (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv)
    (he : ComputableInPolyTime e encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (d x).slice (env x) (e x) (i x)) encIn encBits := by
  unfold slice
  have hsel := selectorNumbers_polyTime hd henv
  have hrow : ComputableInPolyTime (fun x => (d x).widths.getD (e x) []) encIn
      (encList encUnary) := by fun_prop
  have hoffset := unarySum_polyTime (map_getD_binary hrow (listTakeWithInput hsel hi))
  have hwidth := listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 hrow
    (listGetDWithInput hsel hi 0)
  polytime

/-- The key of a computed copy. -/
@[fun_prop]
theorem key_polyTime {i : γ → ℕ} (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (d x).key (env x) (i x)) encIn encBits := by
  unfold key
  have hslices : ComputableInPolyTime (fun x => (List.range (d x).supply.length).flatMap
      fun e => (d x).slice (env x) e (i x)) encIn encBits :=
    bits_of_list (flatMapWithInput (by fun_prop) (list_of_bits (by polytime)))
  polytime

/-- The labels of a computed map, in unary. -/
@[fun_prop]
theorem labels_polyTime (hd : ComputableInPolyTime d encIn eSelectorMap)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (d x).labels (env x)) encIn (encList encUnary) := by
  unfold labels
  refine mapWithInput (by fun_prop) ?_
  exact listGetD_binary (encA := encUnary) (encL := encList encUnary) 0
    (listGetD_binary (encA := encList encUnary) (encL := encList (encList encUnary))
      [] (by fun_prop) (by polytime)) (by polytime)

end SelectorMap

/-- The tuple of the fields of a local recipe. -/
abbrev LocalRecipe.tuple (R : LocalRecipe) :
    ℕ × List (List Src) × List SelectorMap × List (List Src) :=
  (R.hidden, R.fields, R.maps, R.oldOut)

/-- Encoding of a list of source lists (such as recipe fields or old outputs). -/
abbrev eSrcLists : List (List Src) ↪ List Bool :=
  encList (encList eSrc)

/-- Encoding of the tuple of the fields of a local recipe. -/
abbrev eLocalRecipeFields :
    (ℕ × List (List Src) × List SelectorMap × List (List Src)) ↪ List Bool :=
  encProd encUnary (encProd (encList (encList eSrc)) (encProd (encList eSelectorMap)
    (encList (encList eSrc))))

/-- Encoding of a local recipe: the hidden width in unary, then its fields, its maps and its
old outputs as framed lists. -/
def eLocalRecipe : LocalRecipe ↪ List Bool :=
  ⟨fun R => eLocalRecipeFields R.tuple, fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (eLocalRecipeFields.injective h); rfl⟩

/-- A recipe is encoded as the tuple of its fields. -/
theorem eLocalRecipe_apply (R : LocalRecipe) : eLocalRecipe R = eLocalRecipeFields R.tuple :=
  rfl

namespace LocalRecipe

variable {γ : Type} {encIn : γ ↪ List Bool} {R : γ → LocalRecipe} {env : γ → Env}

/-- Reading the tuple of the fields of a recipe. -/
theorem tuple_polyTime : ComputableInPolyTime LocalRecipe.tuple eLocalRecipe eLocalRecipeFields :=
  of_eq fun _ => rfl

/-- Reading the hidden width of a computed recipe. -/
@[fun_prop]
theorem hidden_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).hidden) encIn encUnary :=
  ((fst _ _).comp tuple_polyTime).comp hR

/-- Reading the fields of a computed recipe. -/
@[fun_prop]
theorem fields_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).fields) encIn eSrcLists :=
  ((fst _ _).comp ((snd _ _).comp tuple_polyTime)).comp hR

/-- Reading the maps of a computed recipe. -/
@[fun_prop]
theorem maps_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).maps) encIn (encList eSelectorMap) :=
  ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hR

/-- Reading the old outputs of a computed recipe. -/
@[fun_prop]
theorem oldOut_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe) :
    ComputableInPolyTime (fun x => (R x).oldOut) encIn eSrcLists :=
  ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp tuple_polyTime))).comp hR

/-- Building a recipe from computed parts. -/
@[fun_prop]
theorem mk_polyTime {hidden : γ → ℕ} {fields oldOut : γ → List (List Src)}
    {maps : γ → List SelectorMap}
    (hhidden : ComputableInPolyTime hidden encIn encUnary)
    (hfields : ComputableInPolyTime fields encIn eSrcLists)
    (hmaps : ComputableInPolyTime maps encIn (encList eSelectorMap))
    (holdOut : ComputableInPolyTime oldOut encIn eSrcLists) :
    ComputableInPolyTime (fun x => LocalRecipe.mk (hidden x) (fields x) (maps x) (oldOut x))
      encIn eLocalRecipe :=
  (of_eq (encIn := eLocalRecipeFields) (encOut := eLocalRecipe)
    (f := fun t => LocalRecipe.mk t.1 t.2.1 t.2.2.1 t.2.2.2) fun _ => rfl).comp
    (hhidden.prod (hfields.prod (hmaps.prod holdOut)))

/-- The admission check of a computed recipe. -/
@[fun_prop]
theorem admit_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (R x).admit (env x)) encIn encBool := by
  polytime [admit]

/-- The labels of a computed recipe, in unary. -/
@[fun_prop]
theorem labels_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (R x).labels (env x)) encIn (encList encUnary) := by
  polytime [labels]

/-- The packed tape of a computed recipe. -/
@[fun_prop]
theorem packed_polyTime (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime (fun x => (R x).packed (env x)) encIn encBits :=
  bits_of_list (flatMapWithInput (by fun_prop) (list_of_bits (by polytime)))

end LocalRecipe

section Verdict

variable {γ : Type} {encIn : γ ↪ List Bool} {R : γ → LocalRecipe} {cap : γ → ℕ}
  {claim : γ → List ℕ} {rec word : γ → List Bool}

/-- The verdict with old factors `old` is the verdict without them, conjoined with `old` on
the hidden word. -/
theorem recipeVerdict_eq_and (R : LocalRecipe) (old : Env → Bool) (cap : ℕ) (claim : List ℕ)
    (rec word : List Bool) :
    recipeVerdict R old cap claim rec word =
      (recipeVerdict R (fun _ => true) cap claim rec word && old (word.take R.hidden, rec)) := by
  simp only [recipeVerdict, Bool.and_true, Bool.and_assoc]

/-- **The recipe verdict is polynomial-time.** Let the recipe (`eLocalRecipe`), the padded
width (unary), the claim words (binary), the received word and the guess be computed in
polynomial time, and let the old factors be polynomial-time on the hidden word of the guess.
Then the verdict is polynomial-time. -/
theorem recipeVerdict_polyTime {old : γ → Env → Bool}
    (hR : ComputableInPolyTime R encIn eLocalRecipe)
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hclaim : ComputableInPolyTime claim encIn (encList encNat))
    (hrec : ComputableInPolyTime rec encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits)
    (hold : ComputableInPolyTime (fun x => old x ((word x).take (R x).hidden, rec x)) encIn
      encBool) :
    ComputableInPolyTime
      (fun x => recipeVerdict (R x) (old x) (cap x) (claim x) (rec x) (word x))
      encIn encBool := by
  unfold recipeVerdict
  have hcounts : ComputableInPolyTime (fun x => (List.range (claim x).length).all fun j =>
      ((R x).labels ((word x).take (R x).hidden, rec x)).count j == (claim x).getD j 0)
      encIn encBool :=
    allWithInput (by fun_prop)
      (beq (unary_to_binary.comp (countWithInput (by polytime) (snd encIn encUnary))) (by polytime))
  polytime

end Verdict

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

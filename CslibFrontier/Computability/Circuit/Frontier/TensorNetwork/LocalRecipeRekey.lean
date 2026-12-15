/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeAppend

/-!
# Rekeyed and identity contractions, and transport of `Represents`

`PreparedContraction.rekey` installs a contraction under a larger address family: an added key
carries no field, and an old key keeps its field. `LocalRecipe.rekey` performs the same change on
a recipe: a route lists, for every new field, the old field it copies (or none).

`PreparedContraction.identity` is the contraction of depth zero: there is no hidden bit, no map
and no field, and the single owner receives the received bits unchanged. `LocalRecipe.identity`
is its recipe.

## Main definitions

* `Recipe.LocalRecipe.rekey`, `Recipe.LocalRecipe.identity`: the two recipes.
* `PreparedContraction.ScalarBank.rekey`, `PreparedContraction.ScalarBank.upper`,
  `PreparedContraction.ScalarBank.lower`: scalar banks of the pieces of a contraction.
* `Recipe.Represents.rekey`, `Recipe.Represents.identity`: the recipes represent them.
* `Recipe.Represents.congr`: transport along an equality of recipes and orders.

## Main results

* `PreparedContraction.ScalarBank.append_upper_lower`: every scalar bank of an appended
  contraction is the appended bank of its two pieces.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}

/-- A scalar bank of a contraction is one of its rekeyed contraction (the maps are the same). -/
def ScalarBank.rekey {eval : PreparedContraction N M first A} {v : W} {A' : W → Type}
    (bank : eval.ScalarBank v scalar) (key : ∀ v, A v → A' v)
    (decode : ∀ v, A' v → Option (A v)) : (eval.rekey key decode).ScalarBank v scalar :=
  ⟨bank.number, bank.value_eq⟩

/-- A scalar bank of a rekeyed contraction is one of the original contraction. -/
def ScalarBank.unrekey {eval : PreparedContraction N M first A} {v : W} {A' : W → Type}
    {key : ∀ v, A v → A' v} {decode : ∀ v, A' v → Option (A v)}
    (bank : (eval.rekey key decode).ScalarBank v scalar) : eval.ScalarBank v scalar :=
  ⟨bank.number, bank.value_eq⟩

variable {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}

/-- The upper part of a scalar bank of an appended contraction. -/
def ScalarBank.upper (bank : (a.append b earlierKey decode).ScalarBank v scalar) :
    b.ScalarBank v scalar :=
  ⟨fun m => bank.number (.inl m), fun m => bank.value_eq (.inl m)⟩

/-- The part of a scalar bank of an appended contraction at one middle position. -/
def ScalarBank.lower (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (mid : {z // last z = v}) : a.ScalarBank mid.val scalar :=
  ⟨fun m => bank.number (.inr ⟨mid, m⟩), fun m => bank.value_eq (.inr ⟨mid, m⟩)⟩

/-- A scalar bank of an appended contraction is the appended bank of its parts. -/
theorem ScalarBank.append_upper_lower
    (bank : (a.append b earlierKey decode).ScalarBank v scalar) :
    ScalarBank.append earlierKey decode bank.upper bank.lower = bank := by
  obtain ⟨number, value_eq⟩ := bank
  have : (ScalarBank.append earlierKey decode (ScalarBank.upper ⟨number, value_eq⟩)
      (ScalarBank.lower ⟨number, value_eq⟩)).number = number := by
    funext m
    rcases m with m | ⟨mid, m⟩ <;> rfl
  change (⟨_, _⟩ : (a.append b earlierKey decode).ScalarBank v scalar) = ⟨number, value_eq⟩
  congr

end PreparedContraction

namespace Recipe

namespace LocalRecipe

/-- Reindex the fields of a recipe: new field `i` copies field `p` for `route[i] = some p`
and is empty for `route[i] = none`. -/
def rekey (R : LocalRecipe) (route : List (Option ℕ)) : LocalRecipe where
  hidden := R.hidden
  fields := route.map fun o => o.elim [] (R.fields.getD · [])
  maps := R.maps
  oldOut := R.oldOut

/-- The recipe of the contraction of depth zero with `fields` addresses at a position whose
received bits have `width` bits: no hidden bit, empty fields, no map, and one owner receiving
the received bits. -/
def identity (fields width : ℕ) : LocalRecipe where
  hidden := 0
  fields := List.replicate fields []
  maps := []
  oldOut := [(List.range width).map .recv]

@[simp] theorem length_rekey_fields (R : LocalRecipe) (route : List (Option ℕ)) :
    (R.rekey route).fields.length = route.length :=
  List.length_map ..

@[simp] theorem length_identity_fields (fields width : ℕ) :
    (identity fields width).fields.length = fields :=
  List.length_replicate ..

@[simp] theorem length_identity_oldOut (fields width : ℕ) :
    (identity fields width).oldOut.length = 1 :=
  rfl

end LocalRecipe

section Transport

open PreparedContraction LocalRecipe

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}
  {eval : PreparedContraction N M place A} {v : W} {bank : eval.ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}

/-- Transport `Represents` along an equality of recipes and of the numbers of the orders. -/
def Represents.congr {R R' : LocalRecipe} {order : A v ≃ Fin R.fields.length}
    {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (r : Represents R eval v bank recOf lowerRec order owners) (h : R = R')
    {order' : A v ≃ Fin R'.fields.length}
    {owners' : {u : V // place u = v} ≃ Fin R'.oldOut.length}
    (horder : ∀ a, (order' a : ℕ) = order a) (howners : ∀ u, (owners' u : ℕ) = owners u) :
    Represents R' eval v bank recOf lowerRec order' owners' := by
  subst h
  obtain rfl : order' = order := Equiv.ext fun a => Fin.ext (horder a)
  obtain rfl : owners' = owners := Equiv.ext fun u => Fin.ext (howners u)
  exact r

/-- **Recipes of rekeyed contractions.** If `R` represents `eval`, and the route copies to the
new number of every decoded key the old number of its old key (and nothing to an added key),
then the rekeyed recipe represents the rekeyed contraction. -/
def Represents.rekey {R : LocalRecipe} {order : A v ≃ Fin R.fields.length}
    {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (r : Represents R eval v bank recOf lowerRec order owners)
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {route : List (Option ℕ)}
    {order' : A' v ≃ Fin (R.rekey route).fields.length}
    (hroute : ∀ a', route[(order' a' : ℕ)]? = some ((decode v a').map fun a => (order a : ℕ))) :
    Represents (R.rekey route) (eval.rekey key decode) v (bank.rekey key decode) recOf lowerRec
      order' owners where
  word := r.word
  field z bits a' := by
    have hget : (R.rekey route).fields[order' a'] =
        ((decode v a').map fun a => (order a : ℕ)).elim [] (R.fields.getD · []) := by
      have h : (R.rekey route).fields[(order' a' : ℕ)]? = some
          (((decode v a').map fun a => (order a : ℕ)).elim [] (R.fields.getD · [])) := by
        change (route.map _)[(order' a' : ℕ)]? = _
        rw [List.getElem?_map, hroute]
        rfl
      rw [List.getElem?_eq_getElem (order' a').isLt] at h
      exact Option.some.inj h
    rw [hget]
    cases hd : decode v a' with
    | none =>
      have hw : (eval.rekey key decode).sourceWord v z bits a' = ⟨0, Fin.elim0⟩ := by
        simp only [sourceWord, PreparedContraction.rekey, hd, Option.bind_none,
          Option.getD_none]
      rw [hw]
      rfl
    | some a =>
      have hw : (eval.rekey key decode).sourceWord v z bits a' = eval.sourceWord v z bits a := by
        simp only [sourceWord, PreparedContraction.rekey, hd, Option.bind_some]
      rw [hw, r.field z bits a]
      simp only [Option.map_some, Option.elim_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (order a).isLt, Option.getD_some, Fin.getElem_fin]
      rfl
  «admit» z bits := r.admit z bits
  count z bits := r.count z bits
  old z bits u := r.old z bits u

/-- The scalar bank of the identity contraction (it has no map). -/
def identityBank (A : V → Type) (v : V) {k : ℕ} (scalar : Fin k → K) :
    (PreparedContraction.identity N A).ScalarBank v scalar :=
  ⟨fun m => m.elim, fun m => m.elim⟩

/-- **The recipe of the identity contraction.** The single owner receives the received bits,
which have a fixed width. -/
def Represents.identity (A : V → Type) (v : V)
    (bank : (PreparedContraction.identity N A).ScalarBank v scalar)
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {fields width : ℕ} (hlen : ∀ bits, (recOf bits).length = width)
    (hrec : ∀ u bits, lowerRec u bits = recOf bits)
    (order : A v ≃ Fin (LocalRecipe.identity fields width).fields.length)
    (owners : {u : V // id u = v} ≃ Fin (LocalRecipe.identity fields width).oldOut.length) :
    Represents (LocalRecipe.identity fields width) (PreparedContraction.identity N A) v bank
      recOf lowerRec order owners where
  word := Equiv.ofUnique Unit (BitString 0)
  field z bits a := by
    have hget : (LocalRecipe.identity fields width).fields[order a] = [] := by
      simp [LocalRecipe.identity]
    rw [hget]
    rfl
  «admit» z bits := by
    simp only [LocalRecipe.admit, LocalRecipe.identity, List.all_nil, true_iff]
    intro m
    exact m.elim
  count z bits _ j := by
    simp only [LocalRecipe.labels, LocalRecipe.identity, List.flatMap_nil, List.count_nil,
      PreparedContraction.claim]
    have : IsEmpty ((PreparedContraction.identity N A).Map v) := inferInstanceAs (IsEmpty Empty)
    exact (Finset.sum_of_isEmpty _).symm
  old z bits u := by
    have hget : ∀ i : Fin (LocalRecipe.identity fields width).oldOut.length,
        (LocalRecipe.identity fields width).oldOut[i] = (List.range width).map .recv := by
      rintro ⟨i, hi⟩
      obtain rfl : i = 0 := by
        simp only [LocalRecipe.length_identity_oldOut] at hi
        omega
      rfl
    rw [hget (owners u)]
    rw [hrec]
    change recOf bits = Src.readAll _ _
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [Src.readAll, List.getElem_map, List.getElem_range, Src.read,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

end Transport

end Recipe

end Cslib.Circuits.Frontier.ShrinkPacking

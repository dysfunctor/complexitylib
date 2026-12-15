/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekey
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshData

/-!
# Local data of composite recipes, and represented bundles

`Recipe.LocalData` is plain data describing a composite recipe: stage data of shrinking and
refresh stages, identity stages, rekeyed stages, and appended stages with their routes. Its
recipe `Recipe.LocalData.recipe` is a total list function.

A `Recipe.Bundle` of a prepared contraction at a position consists of local data together with
orders of the addresses and owners for which its recipe represents the contraction. Bundles are
built along the constructions of prepared contractions:

* `Recipe.Bundle.identity` for `PreparedContraction.identity`;
* `Recipe.Bundle.rekey` for `PreparedContraction.rekey`, given an order of the new addresses;
* `Recipe.Bundle.append` for `PreparedContraction.append`, for any scalar bank of the appended
  contraction (split into its parts by `ScalarBank.upper` and `ScalarBank.lower`);
* `Recipe.Bundle.ofHEq` across an equality of output networks.

The composite order of `Bundle.append` is the order of the upper bundle (the upper and the
composite contraction have the same addresses). The composite owners are numbered
lexicographically: first by the owner number of their middle position in the upper bundle, then
by their owner number in the lower bundle at that middle position. The routes are read off from
the record decoder and these orders.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open PreparedContraction LocalRecipe

/-- Plain local data describing a composite recipe. -/
inductive LocalData
  /-- The stage data of a shrinking stage. -/
  | shrink (data : StageData)
  /-- The stage data of a refresh stage. -/
  | refresh (data : CopyStageData)
  /-- The identity stage with `fields` addresses and `width` received bits. -/
  | identity (fields width : ℕ)
  /-- A stage installed under a larger address family. -/
  | rekey (data : LocalData) (route : List (Option ℕ))
  /-- An upper stage appended to the lower stages of its owners, in owner order. -/
  | append (upper : LocalData) (lower : List LocalData) (route : Route)

mutual

/-- The recipe of local data. -/
def LocalData.recipe : LocalData → LocalRecipe
  | .shrink data => data.recipe
  | .refresh data => data.recipe
  | .identity fields width => LocalRecipe.identity fields width
  | .rekey data route => data.recipe.rekey route
  | .append upper lower route => upper.recipe.compose (LocalData.recipes lower) route

/-- The recipes of a list of local data. -/
def LocalData.recipes : List LocalData → List LocalRecipe
  | [] => []
  | data :: rest => data.recipe :: LocalData.recipes rest

end

theorem LocalData.recipes_eq_map (l : List LocalData) : LocalData.recipes l = l.map recipe := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [LocalData.recipes, ih]

/-- The recipe of local data, as an option (total: always `some`). -/
def recipeOfData (data : LocalData) : Option LocalRecipe :=
  some data.recipe

/-- The field route of an appended contraction: an address recovered at a middle position reads
the lower field of its old address there, and any other address reads the upper field of the
same number. -/
def fieldRoute {W U : Type} {last : W → U} {A : W → Type} {B : U → Type} {v : U}
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {n : ℕ}
    (orderB : B v ≃ Fin n) (ownersB : {z // last z = v} → ℕ)
    (orderA : ∀ mid : {z // last z = v}, A mid.val → ℕ) : List (ℕ ⊕ ℕ × ℕ) :=
  List.ofFn fun i : Fin n =>
    (decode v (orderB.symm i)).elim (.inl i) fun p => .inr (ownersB p.1, orderA p.1 p.2)

/-- The lexicographic owner route: owner `q` of lower stage `i`, for all `i` and `q`. -/
def ownerRoute {m : ℕ} (c : Fin m → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun k : Fin (∑ i, c i) =>
    (((finSigmaFinEquiv.symm k).1 : ℕ), ((finSigmaFinEquiv.symm k).2 : ℕ))

theorem getElem?_fieldRoute {W U : Type} {last : W → U} {A : W → Type} {B : U → Type} {v : U}
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {n : ℕ}
    (orderB : B v ≃ Fin n) (ownersB : {z // last z = v} → ℕ)
    (orderA : ∀ mid : {z // last z = v}, A mid.val → ℕ) (key : B v) :
    (fieldRoute decode orderB ownersB orderA)[(orderB key : ℕ)]? =
      some ((decode v key).elim (.inl (orderB key)) fun p =>
        .inr (ownersB p.1, orderA p.1 p.2)) := by
  simp [fieldRoute]

@[simp] theorem length_fieldRoute {W U : Type} {last : W → U} {A : W → Type} {B : U → Type}
    {v : U} (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) {n : ℕ}
    (orderB : B v ≃ Fin n) (ownersB : {z // last z = v} → ℕ)
    (orderA : ∀ mid : {z // last z = v}, A mid.val → ℕ) :
    (fieldRoute decode orderB ownersB orderA).length = n := by
  simp [fieldRoute]

@[simp] theorem length_ownerRoute {m : ℕ} (c : Fin m → ℕ) :
    (ownerRoute c).length = ∑ i, c i := by
  simp [ownerRoute]

theorem getElem?_ownerRoute {m : ℕ} (c : Fin m → ℕ) (i : Fin m) (q : Fin (c i)) :
    (ownerRoute c)[(finSigmaFinEquiv ⟨i, q⟩ : ℕ)]? = some ((i : ℕ), (q : ℕ)) := by
  have h : (finSigmaFinEquiv ⟨i, q⟩ : ℕ) < (ownerRoute c).length := by
    rw [length_ownerRoute]
    exact (finSigmaFinEquiv ⟨i, q⟩).isLt
  rw [List.getElem?_eq_getElem h]
  simp only [ownerRoute, List.getElem_ofFn, Fin.eta]
  rw [Equiv.symm_apply_apply]

theorem lowerAt_recipes_ofFn {m : ℕ} (f : Fin m → LocalData) (i : Fin m) :
    lowerAt (LocalData.recipes (List.ofFn f)) i = (f i).recipe := by
  simp [lowerAt, LocalData.recipes_eq_map, List.getD_eq_getElem?_getD]

/-- Local data with orders for which its recipe represents a prepared contraction at a
position. -/
structure Bundle {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {k : ℕ} {scalar : Fin k → K}
    (eval : PreparedContraction N M place A) (v : W) (bank : eval.ScalarBank v scalar)
    (recOf : ((e : F) → BitString (M.width e)) → List Bool)
    (lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool) where
  /-- The local data. -/
  data : LocalData
  /-- The order of the addresses. -/
  order : A v ≃ Fin data.recipe.fields.length
  /-- The order of the owners. -/
  owners : {u : V // place u = v} ≃ Fin data.recipe.oldOut.length
  /-- The recipe of the data represents the contraction. -/
  rep : Represents data.recipe eval v bank recOf lowerRec order owners

section Basic

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- The owner of a position under the identity placement. -/
def identityOwners (v : V) : {u : V // id u = v} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨v, rfl⟩
  left_inv u := Subtype.ext u.property.symm
  right_inv _ := Subsingleton.elim _ _

/-- The bundle of the identity contraction, for any order of its addresses. -/
noncomputable def Bundle.identity (A : V → Type) (v : V)
    (bank : (PreparedContraction.identity N A).ScalarBank v scalar)
    {recOf : ((e : E) → BitString (N.width e)) → List Bool}
    {lowerRec : {u : V // id u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {fields width : ℕ} (order : A v ≃ Fin fields) (hlen : ∀ bits, (recOf bits).length = width)
    (hrec : ∀ u bits, lowerRec u bits = recOf bits) :
    Bundle (PreparedContraction.identity N A) v bank recOf lowerRec where
  data := .identity fields width
  order := order.trans (finCongr (LocalRecipe.length_identity_fields fields width).symm)
  owners := identityOwners v
  rep := Represents.identity A v bank hlen hrec _ _

/-- The bundle of a rekeyed contraction: the new addresses are numbered by `order'`, and the
route copies the field of every decoded address. -/
noncomputable def Bundle.rekey {eval : PreparedContraction N M place A}
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {v : W}
    {bank : (eval.rekey key decode).ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {c : ℕ} (order' : A' v ≃ Fin c) (inner : Bundle eval v bank.unrekey recOf lowerRec) :
    Bundle (eval.rekey key decode) v bank recOf lowerRec :=
  let route := List.ofFn fun i : Fin c => (decode v (order'.symm i)).map fun a =>
    (inner.order a : ℕ)
  have hlen : c = (inner.data.recipe.rekey route).fields.length := by
    simp [route]
  { data := .rekey inner.data route
    order := order'.trans (finCongr hlen)
    owners := inner.owners
    rep := inner.rep.rekey key decode fun a' => by
      change route[(order' a' : ℕ)]? = _
      simp [route] }

/-- Transport a bundle across an equality of output networks, for a received-bit reader that
is defined for every width function. -/
noncomputable def Bundle.ofHEq {M' : WidthNetwork src' dst' K} (hM : M = M')
    {eval : PreparedContraction N M place A} {eval' : PreparedContraction N M' place A}
    (he : HEq eval eval') {v : W} {bank' : eval'.ScalarBank v scalar}
    (recOf : ∀ w : F → ℕ, ((e : F) → BitString (w e)) → List Bool)
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    (b : ∀ bank : eval.ScalarBank v scalar, Bundle eval v bank (recOf M.width) lowerRec) :
    Bundle eval' v bank' (recOf M'.width) lowerRec := by
  subst hM
  cases he
  exact b bank'

end Basic

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}

variable (bank : (a.append b earlierKey decode).ScalarBank v scalar)
  (ub : Bundle b v bank.upper recOf lowerB)
  (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid))

/-- Change the scalar bank of `Represents` along an equality. -/
def Represents.ofBank {R : LocalRecipe} {eval : PreparedContraction N M first A} {w : W}
    {bank bank' : eval.ScalarBank w scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // first u = w} → ((e : E) → BitString (N.width e)) → List Bool}
    {order : A w ≃ Fin R.fields.length} {owners : {u : V // first u = w} ≃ Fin R.oldOut.length}
    (h : bank = bank') (r : Represents R eval w bank recOf lowerRec order owners) :
    Represents R eval w bank' recOf lowerRec order owners := by
  subst h
  exact r

/-- The lower data of an appended bundle, in the owner order of the upper bundle. -/
def Bundle.lowers : List LocalData :=
  List.ofFn fun i : Fin ub.data.recipe.oldOut.length => (lb (ub.owners.symm i)).data

theorem Bundle.lowerAt_lowers (mid : {z // last z = v}) :
    lowerAt (LocalData.recipes (Bundle.lowers bank ub lb)) (ub.owners mid) =
      (lb mid).data.recipe :=
  (lowerAt_recipes_ofFn _ _).trans
    (congrArg (fun x => (lb x).data.recipe) (ub.owners.symm_apply_apply mid))

/-- The number of owners of each lower stage. -/
def Bundle.lowerCounts (i : Fin ub.data.recipe.oldOut.length) : ℕ :=
  (lowerAt (LocalData.recipes (Bundle.lowers bank ub lb)) i).oldOut.length

/-- The route of an appended bundle. -/
def Bundle.appendRoute : Route :=
  ⟨fieldRoute decode ub.order (fun mid => ub.owners mid) (fun mid lk => (lb mid).order lk),
    ownerRoute (Bundle.lowerCounts bank ub lb)⟩

/-- The address order of the lower stage at a middle position. -/
def Bundle.lowerOrder (mid : {z // last z = v}) :
    A mid.val ≃ Fin (lowerAt (LocalData.recipes (Bundle.lowers bank ub lb))
      (ub.owners mid)).fields.length :=
  (lb mid).order.trans
    (finCongr (congrArg (fun R => R.fields.length) (Bundle.lowerAt_lowers bank ub lb mid)).symm)

/-- The owner order of the lower stage at a middle position. -/
def Bundle.lowerOwners (mid : {z // last z = v}) :
    {u : V // first u = mid.val} ≃ Fin (Bundle.lowerCounts bank ub lb (ub.owners mid)) :=
  (lb mid).owners.trans
    (finCongr (congrArg (fun R => R.oldOut.length) (Bundle.lowerAt_lowers bank ub lb mid)).symm)

/-- The address order of an appended bundle: the order of the upper bundle. -/
def Bundle.appendOrder : B v ≃ Fin (ub.data.recipe.compose
    (LocalData.recipes (Bundle.lowers bank ub lb)) (Bundle.appendRoute bank ub lb)).fields.length :=
  ub.order.trans (finCongr (by simp [compose, Bundle.appendRoute]))

/-- The owner order of an appended bundle: lexicographic in the upper and lower owner orders. -/
def Bundle.appendOwners : {u : V // (last ∘ first) u = v} ≃ Fin (ub.data.recipe.compose
    (LocalData.recipes (Bundle.lowers bank ub lb)) (Bundle.appendRoute bank ub lb)).oldOut.length :=
  (composeFiber first last v).trans ((Equiv.sigmaCongrRight (Bundle.lowerOwners bank ub lb)).trans
    ((Equiv.sigmaCongrLeft (β := fun i => Fin (Bundle.lowerCounts bank ub lb i)) ub.owners).trans
      (finSigmaFinEquiv.trans (finCongr (by simp [compose, Bundle.appendRoute])))))

theorem Bundle.appendRoute_field (key : B v) :
    (Bundle.appendRoute bank ub lb).fields[(Bundle.appendOrder bank ub lb key : ℕ)]? =
      some ((decode v key).elim (.inl (ub.order key)) fun p =>
        .inr ((ub.owners p.1 : ℕ), ((lb p.1).order p.2 : ℕ))) :=
  getElem?_fieldRoute decode ub.order (fun mid => ub.owners mid)
    (fun mid lk => (lb mid).order lk) key

theorem Bundle.appendRoute_old (u : {u : V // (last ∘ first) u = v}) :
    (Bundle.appendRoute bank ub lb).old[(Bundle.appendOwners bank ub lb u : ℕ)]? =
      some ((ub.owners (composeFiber first last v u).1 : ℕ),
        (Bundle.lowerOwners bank ub lb _ (composeFiber first last v u).2 : ℕ)) :=
  getElem?_ownerRoute _ _ _

/-- **Bundles compose along appended contractions**, for any scalar bank of the composite. -/
noncomputable def Bundle.append :
    Bundle (a.append b earlierKey decode) v bank recOf
      (fun u => lowerA (composeFiber first last v u).1 (composeFiber first last v u).2) where
  data := .append ub.data (Bundle.lowers bank ub lb) (Bundle.appendRoute bank ub lb)
  order := Bundle.appendOrder bank ub lb
  owners := Bundle.appendOwners bank ub lb
  rep := Represents.ofBank (ScalarBank.append_upper_lower bank)
    (ub.rep.append (Ra := LocalData.recipes (Bundle.lowers bank ub lb))
      (orderA := Bundle.lowerOrder bank ub lb) (ownersA := Bundle.lowerOwners bank ub lb)
      (fun mid => (lb mid).rep.congr (Bundle.lowerAt_lowers bank ub lb mid).symm
        (fun _ => rfl) (fun _ => rfl))
      (fun key hd => by rw [Bundle.appendRoute_field, hd]; rfl)
      (fun key mid lk hd => by rw [Bundle.appendRoute_field, hd]; rfl)
      (Bundle.appendRoute_old bank ub lb))

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

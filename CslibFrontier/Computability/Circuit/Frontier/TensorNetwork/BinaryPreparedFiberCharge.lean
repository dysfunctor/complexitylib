/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes

/-!
# Fiber-local private bit bound in terms of selected child vertices

The original half-wire records account for both orientations at every old
tensor in an active placement fiber. Each compact absorbed field embeds into
one source party record of an active child.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace BinaryPreparedFiberCharge

open Geometry SixPartyLayout NativeMotifInput PlacementTable
open NativePreparedFiberMetadata NativePreparedOwnerMasks

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop) [DecidablePred active]

local notation "D" => 2 ^ j
local notation "Nodes" => n * 2 ^ tagBits D
local notation "Sites" => Nodes * 2 ^ r
local notation "OldSites" => n * 2 ^ shrinkBits j r
local notation "OldCount" => OldSites * (D + D)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "AbsCount" => Motifs * 4
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Chosen" => {v : NumberedPosition Nodes r // active v}

private theorem card_restrict_le {X Y : Type} [Finite X] [Finite Y]
    (f : X → Y) (live : Y → Prop) (cap : ℕ)
    (bounded : ∀ y, Nat.card {x // f x = y} ≤ cap) :
    Nat.card {x // live (f x)} ≤ Nat.card {y // live y} * cap := by
  classical
  let Owner := {y // live y}
  let f' : {x // live (f x)} → Owner := fun x => ⟨f x.val, x.property⟩
  let := Fintype.ofFinite Owner
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f'), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Owner, cap := by
      apply Finset.sum_le_sum
      intro y hy
      apply le_trans _ (bounded y.val)
      let embed (a : {x // f' x = y}) : {x // f x = y.val} :=
        ⟨a.val.val, congrArg Subtype.val a.property⟩
      apply Nat.card_le_card_of_injective embed
      intro a b h
      have hab : Subtype.val (Subtype.val a) = Subtype.val (Subtype.val b) :=
        congrArg (fun t : {x // f x = y.val} => t.val) h
      exact Subtype.ext (Subtype.ext hab)
    _ = Nat.card Owner * cap := by
      simp [Nat.card_eq_fintype_card]

private theorem card_restrict {X Y : Type} [Finite X] [Finite Y]
    (f : X → Y) (live : Y → Prop) (cap : ℕ)
    (count : ∀ y, Nat.card {x // f x = y} = cap) :
    Nat.card {x // live (f x)} = Nat.card {y // live y} * cap := by
  classical
  let Owner := {y // live y}
  let f' : {x // live (f x)} → Owner := fun x => ⟨f x.val, x.property⟩
  let := Fintype.ofFinite Owner
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f'), Nat.card_sigma]
  have fiber (y : Owner) : Nat.card {x // f' x = y} = cap := by
    let e : {x // f' x = y} ≃ {x // f x = y.val} :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun x =>
          ⟨⟨x.val, x.property.symm ▸ y.property⟩, Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (count y.val)
  change (∑ y : Owner, Nat.card {x // f' x = y}) = Nat.card Owner * cap
  simp [fiber, Nat.card_eq_fintype_card]

/-- Every active old tensor contributes exactly its ordered incoming and outgoing fields. -/
theorem card_old :
    (activeOld step active).card = Nat.card Chosen * Fan * (D + D) := by
  let Half := NumberedPosition n (shrinkBits j r) × (Fin D ⊕ Fin D)
  let half : {i : Fin OldCount // i ∈ activeOld step active} ≃
      {q : Half // active (step.place q.fst)} :=
    Equiv.subtypeEquiv (halfChoiceNumber n j r).symm (fun _ => by simp [activeOld])
  let e : {i : Fin OldCount // i ∈ activeOld step active} ≃
      {u : NumberedPosition n (shrinkBits j r) // active (step.place u)} × (Fin D ⊕ Fin D) :=
    half.trans
      { toFun := fun ⟨(u, s), h⟩ => (⟨u, h⟩, s)
        invFun := fun (⟨u, h⟩, s) => ⟨(u, s), h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
    card_restrict step.place active Fan step.card_fiber, Nat.card_sum, Nat.card_fin]

private theorem absorbedPartyColumn_inj :
    Function.Injective (absorbedPartyColumn step.layout) := by
  cases h : step.layout
  · intro c d
    fin_cases c <;> fin_cases d <;> decide
  · intro c d
    fin_cases c <;> fin_cases d <;> decide

/-- The guessed absorbed field array embeds into the actual active source party rows. -/
theorem card_absorbed_le :
    (activeAbsorbed step active).card ≤ Nat.card Chosen * localPartyCount j := by
  let row : Fin AbsCount → Fin (Motifs * 32) := fun i =>
    let (m, c) := finProdFinEquiv.symm i
    finProdFinEquiv (m, absorbedPartyColumn step.layout c)
  let people (i : Fin Sites) := active ((positionNumber Nodes r).symm i)
  have rowOwner (i : Fin AbsCount) :
      people (step.partyRowOwner (row i)) ↔ active (step.absorbedChoiceOwner
        (finProdFinEquiv.symm i)) := by
    obtain ⟨⟨m, c⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply, people, row, absorbedPartyOwner]
  let embed (i : {i // i ∈ activeAbsorbed step active}) :
      {a // people (step.partyRowOwner a)} :=
    ⟨row i.val, (rowOwner _).mpr (by simpa [activeAbsorbed] using i.property)⟩
  have inj : Function.Injective embed := by
    intro a b same
    have eq := congrArg Subtype.val same
    change row a.val = row b.val at eq
    apply Subtype.ext
    apply finProdFinEquiv.symm.injective
    have keep := Prod.mk.inj (finProdFinEquiv.injective eq)
    exact Prod.ext keep.1 (absorbedPartyColumn_inj step keep.2)
  have owners : Nat.card {i : Fin Sites // people i} = Nat.card Chosen :=
    Nat.card_congr (Equiv.subtypeEquiv (positionNumber Nodes r).symm fun _ => Iff.rfl)
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← owners]
  exact (Nat.card_le_card_of_injective embed inj).trans
    (card_restrict_le step.partyRowOwner people _ fun v => (step.card_partyRowFiber v).le)

/-- The bound on guessed bits scales with the exact contributing child fiber size. -/
theorem width_charge_le (U : ℕ) (oldBound : ∀ e, N.width e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U) :
    (step.fiberOldTape N active).extent + (step.fiberAbsorbedTape N term active).extent ≤
      Nat.card Chosen * (Fan * (D + D) + localPartyCount j) * U := by
  refine (fiber_charge_le step N term active U oldBound supplyBound).trans ?_
  rw [card_old step active, Nat.mul_assoc (Nat.card Chosen)]
  refine Nat.mul_le_mul_right U ((Nat.add_le_add_left (card_absorbed_le step active) _).trans ?_)
  rw [← Nat.mul_add]

end BinaryPreparedFiberCharge
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

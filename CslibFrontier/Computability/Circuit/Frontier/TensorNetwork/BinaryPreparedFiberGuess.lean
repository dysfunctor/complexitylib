/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedGuessInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Restrict a canonical guess to the selected ownership fiber

The old and absorbed field ordinals are unchanged. A field of an inactive
owner has zero length in the guess and a fixed zero choice in the recursive
assignment. The restricted guess therefore introduces no multiplicity
from other sites at the same numbered level.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput Finset

namespace RestrictedGuess

/-- Keep the canonical ordinals and give the fixed fields zero guessed width. -/
def tape {X : Type} {n : ℕ} (L : FieldTape X n) (active : X → Prop) [DecidablePred active] :
    FieldTape X n := ⟨L.order, fun q => if active q then L.width q else 0⟩

/-- Take only the active field bits, preserving their literal original order. -/
def word {X : Type} {n : ℕ} (L : FieldTape X n) (active : X → Prop) [DecidablePred active]
    (bits : (q : X) → BitString (L.width q)) (q : X) :
    BitString ((tape L active).width q) :=
  fun i => if h : active q then bits q (Fin.cast (ite_eq_left h) i) else false

/-- The exact number of guessed bits is the sum of just the active field widths. -/
theorem extent_eq {X : Type} {n : ℕ} (L : FieldTape X n) (active : X → Prop)
    [DecidablePred active] :
    (tape L active).extent =
      ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => active (L.order.symm i)), L.lengths i := by
  unfold FieldTape.extent FieldTape.lengths tape
  rw [sum_filter]

/-- Agreeing on the compact guess and on the fixed fields determines every original field. -/
theorem words_eq {X : Type} {n : ℕ} (L : FieldTape X n) (active : X → Prop)
    [DecidablePred active] {left right : (q : X) → BitString (L.width q)}
    (packed : (tape L active).pack (word L active left) =
      (tape L active).pack (word L active right))
    (fixed : ∀ q, ¬active q → left q = right q) : left = right := by
  have same := (tape L active).pack_injective packed
  funext q
  by_cases h : active q
  · funext i
    have castWidth : (tape L active).width q = L.width q := ite_eq_left h
    have read := congrFun (congrFun same q) (Fin.cast castWidth.symm i)
    simp only [word, dite_eq_left h] at read
    change left q (Fin.cast castWidth (Fin.cast castWidth.symm i)) =
      right q (Fin.cast castWidth (Fin.cast castWidth.symm i)) at read
    have castVal : Fin.cast castWidth (Fin.cast castWidth.symm i) = i := Fin.ext rfl
    rw [castVal] at read
    exact read
  · exact fixed q h

end RestrictedGuess

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Site" => NumberedPosition Nodes r
local notation "D" => 2 ^ j
local notation "Half" => NumberedPosition n (shrinkBits j r) × (Fin D ⊕ Fin D)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "OldTape" => oldChoiceTape N
local notation "AbsTape" => step.absorbedChoiceTape N term

variable (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop)
  [DecidablePred active]

/-- Only owners selected by the recursive ancestry need hidden inputs. -/
abbrev FiberChoice := (v : {v : Site // active v}) → step.PreparedHidden N term v.val

/-- Give every noncontributing site the fixed all-zero recursive assignment. -/
def extendFiberChoice (h : step.FiberChoice N term active) : step.LevelHiddenAssignment N term :=
  fun v => if hv : active v then h ⟨v, hv⟩ else
    ⟨fun _ => (fun _ _ => false, fun _ _ => false), fun _ _ _ => false⟩

omit [Field K] in
/-- The extension recovers the original choice at every contributing site. -/
theorem extendFiberChoice_at (h : step.FiberChoice N term active)
    (v : {v : Site // active v}) :
    step.extendFiberChoice N term active h v.val = h v := by
  unfold extendFiberChoice
  rw [dite_eq_left v.property]

/-- The absorbed coordinate owns the exact numbered relocated supply factor. -/
def absorbedChoiceOwner (q : Fin Motifs × Fin 4) : Site :=
  let e := NativeAdmission.supplyOrder (absorbedColumn step.layout q.snd)
  step.outputNumbering.nodes (step.geometry.roleSite step.layout (step.motifAt q.fst)
    (SixPartyLayout.site step.layout (supplySrc e)))

/-- The guess keeps precisely the old half-wires of contributing original tensors. -/
def fiberOldTape : FieldTape Half (n * 2 ^ shrinkBits j r * (D + D)) :=
  RestrictedGuess.tape (OldTape) fun q => active (step.place q.fst)

/-- The guess keeps precisely the absorbed supplies whose canonical owner contributes. -/
def fiberAbsorbedTape : FieldTape (Fin Motifs × Fin 4) (Motifs * 4) :=
  RestrictedGuess.tape (AbsTape) fun q => active (step.absorbedChoiceOwner q)

/-- An injective physical private tape for one selected ancestry. -/
def fiberChoiceBits (h : step.FiberChoice N term active) :
    BitString ((step.fiberOldTape N active).extent +
      (step.fiberAbsorbedTape N term active).extent) :=
  let global := step.extendFiberChoice N term active h
  let old := RestrictedGuess.word (OldTape) (fun q => active (step.place q.fst))
    (step.oldChoiceWord N term global)
  let absorbed := RestrictedGuess.word (AbsTape) (fun q => active (step.absorbedChoiceOwner q))
    (step.absorbedChoiceWord N term global)
  Fin.append ((step.fiberOldTape N active).pack old)
    ((step.fiberAbsorbedTape N term active).pack absorbed)

namespace NativePreparedFiberExpansion

omit [Field K] in
/-- An inactive owner contributes only zero bits to either half of the old wire. -/
theorem oldFixed (h : step.FiberChoice N term active) (q : Half)
    (b : Fin ((OldTape).width q)) (out : ¬active (step.place q.fst)) :
    step.oldChoiceWord N term (step.extendFiberChoice N term active h) q b = false := by
  obtain ⟨u, s⟩ := q
  let v := step.place u
  let atV : {i // step.place i = v} := ⟨u, rfl⟩
  let args := (step.extendFiberChoice N term active h v).fst (step.fiberEquiv v atV)
  let isZero (w : PreparedWord) := ∀ i : Fin w.fst, w.snd i = false
  have z : step.extendFiberChoice N term active h v =
      ⟨fun _ => (fun _ _ => false, fun _ _ => false), fun _ _ _ => false⟩ := by
    unfold extendFiberChoice
    exact dite_eq_right out
  cases s with
  | inl slot =>
    have e := step.originalArguments_departure v N atV args slot
    have data : isZero ⟨_, args.fst slot⟩ := by simp [isZero, args, z]
    exact (e.symm ▸ data : isZero ⟨_, step.oldChoiceWord N term
      (step.extendFiberChoice N term active h) (u, Sum.inl slot)⟩) b
  | inr slot =>
    have e := step.originalArguments_arrival v N atV args slot
    have data : isZero ⟨_, args.snd slot⟩ := by simp [isZero, args, z]
    exact (e.symm ▸ data : isZero ⟨_, step.oldChoiceWord N term
      (step.extendFiberChoice N term active h) (u, Sum.inr slot)⟩) b

omit [Field K] in
/-- A private absorbed field is zero when its owner lies outside the fiber. -/
theorem absFixed (h : step.FiberChoice N term active) (q : Fin Motifs × Fin 4)
    (b : Fin ((AbsTape).width q)) (out : ¬active (step.absorbedChoiceOwner q)) :
    step.absorbedChoiceWord N term (step.extendFiberChoice N term active h) q b = false := by
  unfold absorbedChoiceWord absorbedTapeWord
  rw [dite_eq_left (absorbedColumn_group step.layout q.snd)]
  change (step.extendFiberChoice N term active h (step.absorbedChoiceOwner q)).snd _ _ _ = false
  unfold extendFiberChoice
  rw [dite_eq_right out]

end NativePreparedFiberExpansion

omit [Field K] in
/-- Each distinct contributing hidden assignment has one canonical compact guess. -/
theorem fiberChoiceBits_injective : Function.Injective (step.fiberChoiceBits N term active) := by
  intro a b eq
  have oldPack := congrArg BitString.fstBits eq
  have absPack := congrArg BitString.sndBits eq
  simp only [fiberChoiceBits, BitString.fstBits_append] at oldPack
  simp only [fiberChoiceBits, BitString.sndBits_append] at absPack
  have old := RestrictedGuess.words_eq (OldTape) (fun q => active (step.place q.fst)) oldPack
    (fun q h => funext fun i =>
      (NativePreparedFiberExpansion.oldFixed step N term active a q i h).trans
        (NativePreparedFiberExpansion.oldFixed step N term active b q i h).symm)
  have abs := RestrictedGuess.words_eq (AbsTape) (fun q => active (step.absorbedChoiceOwner q))
    absPack (fun q h => funext fun i =>
      (NativePreparedFiberExpansion.absFixed step N term active a q i h).trans
        (NativePreparedFiberExpansion.absFixed step N term active b q i h).symm)
  have all := step.levelHiddenAssignment_injective N term
    (Prod.ext (congrArg ((OldTape).pack) old) (congrArg ((AbsTape).pack) abs))
  funext v
  exact (step.extendFiberChoice_at N term active a v).symm.trans
    ((congrFun all v.val).trans (step.extendFiberChoice_at N term active b v))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

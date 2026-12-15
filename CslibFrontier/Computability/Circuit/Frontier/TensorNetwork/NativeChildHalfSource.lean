/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildFromNextShrink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedGuessInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes

/-!
# Prepare the next visit's half-edge values before forward gathering

The next visit's selected compact owner tape determines both old endpoint words.
A separate pass expands those words and prepares absolute oriented pointers before
any child argument of the earlier visit is needed.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeChildHalfSource

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable NativePreparedFiberMetadata

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (M : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork M) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop) [DecidablePred active]

local notation "D" => 2 ^ j
local notation "Lanes" => shrinkBits j r
local notation "H" => 2 ^ Lanes
local notation "OldCount" => n * H * (D + D)
local notation "AbsCount" => bundleCount n j r * (3 * quarter D) * 4
local notation "OldTape" => oldChoiceTape M
local notation "AbsTape" => step.absorbedChoiceTape M term
local notation "HalfKey" => NumberedPosition n Lanes × (Fin D ⊕ Fin D)

/-- Expand the selected fiber and produce the absolute old-half pointer array. -/
def code : Code .exact 174 :=
  NativeOrdered.followedBy NativePreparedFiberMetadata.prepareCode NativePreparedOffsets.code

/-- The source starts from public graph and compact tape addresses. -/
def initial (G : Graph) (bank raw payload pointers : ℕ) (mem : ℕ → ℕ) : Data 174 :=
  NativeOrdered.banks (prepareInitial step M term active G bank raw payload mem)
    (NativePreparedOffsets.initialAt bank pointers OldCount payload mem).regs

/-- Charge all graph scans, expanded fields and oriented pointer cells. -/
def ticks (U : ℕ) : ℕ :=
  prepareTicks OldCount AbsCount (OldTape).extent (AbsTape).extent U + (8 * OldCount + 2)

omit [Field K] in
/-- Construct the exact native reads used by the preceding visit's oriented child lookup.
This pass has no dependency on the later visit's own child-edge assignment. -/
theorem exec {w bank raw payload pointers U : ℕ} (G : Graph)
    (h : step.FiberChoice M term active) (mem : ℕ → ℕ)
    (before : Before G n j r bank) (input : Inputs step M term active G mem)
    (rawBefore : raw + (step.fiberOldTape M active).extent +
      (step.fiberAbsorbedTape M term active).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits M term active h) raw mem)
    (bankBefore : limit bank OldCount AbsCount ≤ payload)
    (degree : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (beforePointers : payload + (OldTape).extent + (AbsTape).extent ≤ pointers)
    (room : Fits w (pointers + OldCount)) (oldBound : ∀ e, M.width e ≤ U)
    (absBound : ∀ m e, term.width m e ≤ U) :
    ∃ y, ExecWithin w code (initial step M term active G bank raw payload pointers mem) y
        (ticks step M term U) ∧
      ChoiceTapeAt (step.oldChoiceBits M term (step.extendFiberChoice M term active h))
        payload y.mem ∧
      (∀ q : HalfKey, y.mem (pointers + (halfChoiceNumber n j r q).val) =
        payload + ((OldTape).slice q).start) ∧
      ∀ a < bank, y.mem a = mem a := by
  have payloadRoom : Fits w (payload + (OldTape).extent + (AbsTape).extent) :=
    room.of_le (beforePointers.trans (Nat.le_add_right ..))
  obtain ⟨prepared, baseRun, guessed, widths, frame⟩ :=
    prepare_exec step M term active G h mem before input rawBefore guess bankBefore degree small
      packed payloadRoom oldBound absBound
  have oldBelow : payload + (OldTape).extent ≤ pointers :=
    (Nat.le_add_right ..).trans beforePointers
  have tapeBefore : bank + OldCount ≤ pointers := by
    unfold limit at bankBefore
    omega
  obtain ⟨p, prefixed, _, read, retained⟩ := NativePreparedOffsets.execAt (OldTape)
    bank pointers payload prepared.mem widths.oldWidths tapeBefore room
    (payloadRoom.of_le (Nat.le_add_right ..))
  have suffix : ExecWithin w NativePreparedOffsets.code
      ⟨(NativePreparedOffsets.initialAt bank pointers OldCount payload mem).regs, prepared.mem⟩ p
      (8 * OldCount + 2) := prefixed
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec baseRun suffix
  have oldInput : ChoiceTapeAt (step.oldChoiceBits M term (step.extendFiberChoice M term active h))
      payload prepared.mem := by
    intro i
    simpa only [privateChoiceBits, Fin.append_left, Fin.val_castAdd] using
      guessed (Fin.castAdd (AbsTape).extent i)
  have keep (a : ℕ) (ha : a < pointers) : y.mem a = prepared.mem a :=
    (congrFun same a).trans (retained a (.inl ha))
  refine ⟨y, run, oldInput.congr_before oldBelow keep, ?_, ?_⟩
  · intro q
    rw [same, read, FieldTape.slice_start]
    rfl
  · intro a ha
    exact (keep a (ha.trans_le ((Nat.le_add_right ..).trans tapeBefore))).trans (frame a ha)

end NativeChildHalfSource
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

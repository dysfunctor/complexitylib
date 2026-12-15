/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs

/-!
# One physical bit tape for the private shrinking choices

The old and absorbed bits are consecutive parts of one word-per-bit image.
No child boundary bit and no zero-filled retained column is included in the
private tape length.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "OldLength" => FieldTape.extent (oldChoiceTape N)
local notation "AbsLength" => FieldTape.extent (step.absorbedChoiceTape N term)
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "HalfCount" => n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j)

/-- Exactly one packed native guess with contiguous old and absorbed sections. -/
def privateChoiceBits (hidden : step.LevelHiddenAssignment N term) :
    BitString (OldLength + AbsLength) :=
  Fin.append (step.oldChoiceBits N term hidden) (step.absorbedChoiceBits N term hidden)

omit [Field K] in
/-- Distinct recursive hidden assignments give distinct literal private guesses. -/
theorem privateChoiceBits_injective : Function.Injective (step.privateChoiceBits N term) := by
  intro a b eq
  apply step.levelHiddenAssignment_injective N term
  have left := congrArg (BitString.fstBits (a := OldLength) (b := AbsLength)) eq
  have right := congrArg (BitString.sndBits (a := OldLength) (b := AbsLength)) eq
  exact Prod.ext (by simpa only [privateChoiceBits, BitString.fstBits_append] using left)
    (by simpa only [privateChoiceBits, BitString.sndBits_append] using right)

omit [Field K] in
/-- The word-per-bit image of this single guess feeds both native private input passes. -/
theorem privateChoiceBits_sections (hidden : step.LevelHiddenAssignment N term) {base : ℕ}
    {mem : ℕ → ℕ} (image : ChoiceTapeAt (step.privateChoiceBits N term hidden) base mem) :
    ChoiceTapeAt (step.oldChoiceBits N term hidden) base mem ∧
      ChoiceTapeAt (step.absorbedChoiceBits N term hidden) (base + OldLength) mem := by
  constructor
  · intro i
    simpa only [privateChoiceBits, Fin.append_left, Fin.val_castAdd] using
      image (Fin.castAdd AbsLength i)
  · intro i
    simpa only [privateChoiceBits, Fin.append_right, Fin.val_natAdd, Nat.add_assoc] using
      image (Fin.natAdd OldLength i)

omit [Field K] in
/-- The count charges each oriented old half-wire and each private supply exactly once. -/
theorem privateChoiceBits_length_le (U V : ℕ)
    (oldBound : ∀ a, N.width a ≤ U) (supplyBound : ∀ m e, term.width m e ≤ V) :
    OldLength + AbsLength ≤ HalfCount * U + (Motifs * 4) * V :=
  Nat.add_le_add (oldChoice_extent_le N U oldBound)
    (step.absorbedChoice_extent_le N term V supplyBound)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

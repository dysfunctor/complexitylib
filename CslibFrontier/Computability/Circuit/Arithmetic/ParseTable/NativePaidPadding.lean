/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.WordRAM.RegisterFrame
import all CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.GhostLoop

/-! # Unique padding for a fixed paid history reservation -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding

open WordRAM

/-- Extend the charged literal to a fixed public capacity with zero bits. -/
def pad {used capacity : ℕ} (tape : BitString used) : BitString capacity :=
  fun i => if h : i.val < used then tape ⟨i.val, h⟩ else false

/-- Testing the unused suffix gives exactly one extension of each charged literal. -/
theorem eq_pad_iff {used capacity : ℕ} (fits : used ≤ capacity)
    (tape : BitString used) (candidate : BitString capacity) :
    candidate = pad tape ↔
      (∀ i : Fin used, candidate (Fin.castLE fits i) = tape i) ∧
      ∀ i : Fin capacity, used ≤ i.val → candidate i = false := by
  constructor
  · rintro rfl
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · change (if h : i.val < used then tape ⟨i.val, h⟩ else false) = tape i
      rw [dite_eq_left i.isLt]
    · exact dite_eq_right (Nat.not_lt_of_ge hi)
  · rintro ⟨front, suffix⟩
    funext i
    unfold pad
    split
    · rename_i hi
      have index : Fin.castLE fits ⟨i.val, hi⟩ = i := Fin.ext rfl
      simpa only [index] using front ⟨i.val, hi⟩
    · exact suffix i (Nat.le_of_not_gt ‹_›)

/-- Canonical zero padding preserves the exact set of charged guesses up to equivalence. -/
def paddedEquiv {used capacity : ℕ} (fits : used ≤ capacity) :
    BitString used ≃ {candidate : BitString capacity //
      ∀ i : Fin capacity, used ≤ i.val → candidate i = false} where
  toFun tape := ⟨pad tape, ((eq_pad_iff fits tape (pad tape)).mp rfl).2⟩
  invFun tape i := tape.val (Fin.castLE fits i)
  left_inv tape := funext (((eq_pad_iff fits tape (pad tape)).mp rfl).1)
  right_inv tape := Subtype.ext ((eq_pad_iff fits (fun i => tape.val (Fin.castLE fits i))
    tape.val).mpr ⟨fun _ => rfl, tape.property⟩).symm

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

end Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding

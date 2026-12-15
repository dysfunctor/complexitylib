/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativePaidPadding
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs

/-! # The terminal assignment on a received tape of public length

Every path of a vertex receives a tape of the same public length. The terminal assignment of
one path is packed in the first cells of that tape; the remaining cells are padding. The
assignment read from a tape depends only on those first cells, and the canonically padded
tapes are in bijection with the assignments.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeHistoryLiteralWindow

open Circuits.Frontier.ShrinkPacking.BinaryLane
open Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Circuits.Frontier.ShrinkPacking.Geometry
open Circuits.Frontier.ShrinkPacking.WidthNetwork

variable {K : Type} {nodes degree lanes : ℕ} {F : Level nodes degree lanes}
  (M : F.Network K)

/-- Packing all final arc words in order gives exactly the bits of the terminal tape. -/
noncomputable def terminalAssignmentEquiv :
    ((e : Arc nodes degree lanes) → BitString (M.width e)) ≃
      BitString (NativeChildSiteTape.tape M).extent :=
  Equiv.ofBijective (NativeChildSiteTape.tape M).pack
    ⟨(NativeChildSiteTape.tape M).pack_injective, (NativeChildSiteTape.tape M).pack_surjective⟩

/-- Decoding the actual issued word and packing its result gives the original word. -/
theorem terminalAssignmentEquiv_read (word : BitString (NativeChildSiteTape.tape M).extent) :
    (NativeChildSiteTape.tape M).pack ((terminalAssignmentEquiv M).symm word) = word :=
  (terminalAssignmentEquiv M).apply_symm_apply word

/-- The terminal assignment packed in the first cells of a received tape. -/
@[expose] noncomputable def receivedAssignment {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) (received : BitString size) :
    (e : Arc nodes degree lanes) → BitString (M.width e) :=
  (terminalAssignmentEquiv M).symm fun i => received (Fin.castLE fits i)

/-- Packing the assignment of a received tape gives back the first cells of the tape. -/
theorem pack_receivedAssignment {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) (received : BitString size) :
    (NativeChildSiteTape.tape M).pack (receivedAssignment M fits received) =
      fun i => received (Fin.castLE fits i) :=
  terminalAssignmentEquiv_read M _

/-- A resident received tape holds the packed assignment in its first cells. -/
theorem receivedAssignment_tape {size base : ℕ} {mem : ℕ → ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) {received : BitString size}
    (image : ChoiceTapeAt received base mem) :
    ChoiceTapeAt ((NativeChildSiteTape.tape M).pack (receivedAssignment M fits received))
      base mem := by
  rw [pack_receivedAssignment]
  exact fun i => image (Fin.castLE fits i)

/-- A tape of the exact length carries the assignment it encodes. -/
theorem receivedAssignment_self (received : BitString (NativeChildSiteTape.tape M).extent) :
    receivedAssignment M le_rfl received = (terminalAssignmentEquiv M).symm received :=
  rfl

/-- The canonically padded tape of a packed word carries the assignment of that word. -/
theorem receivedAssignment_pad {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size)
    (word : BitString (NativeChildSiteTape.tape M).extent) :
    receivedAssignment M fits (NativePaidPadding.pad word) =
      (terminalAssignmentEquiv M).symm word :=
  congrArg (terminalAssignmentEquiv M).symm
    (funext ((NativePaidPadding.eq_pad_iff fits word _).mp rfl).1)

/-- Received tapes with a zero tail are in bijection with terminal assignments. -/
theorem receivedAssignment_bijective {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) :
    Function.Bijective fun word : {word : BitString size // ∀ i : Fin size,
      (NativeChildSiteTape.tape M).extent ≤ i.val → word i = false} =>
        receivedAssignment M fits word.val := by
  refine ⟨fun first second same => Subtype.ext ?_, fun bits => ?_⟩
  · have cells := congrFun ((terminalAssignmentEquiv M).symm.injective same)
    exact ((NativePaidPadding.eq_pad_iff fits _ first.val).mpr
      ⟨cells, first.property⟩).trans ((NativePaidPadding.eq_pad_iff fits _ second.val).mpr
        ⟨fun _ => rfl, second.property⟩).symm
  · exact ⟨⟨NativePaidPadding.pad (terminalAssignmentEquiv M bits),
      ((NativePaidPadding.eq_pad_iff fits _ _).mp rfl).2⟩,
      (receivedAssignment_pad M fits _).trans ((terminalAssignmentEquiv M).symm_apply_apply bits)⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeHistoryLiteralWindow

/-
Copyright (c) 2026 Christian Reitwiessner, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Justesen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryFieldHorner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Wozencraft
import CslibFrontier.Tactic.Space

/-!
# An indexed Justesen bit from a retained field context

Decode the indexed field point, evaluate the binary label's packed coefficient blocks and
select the indicated Wozencraft bit. The workspace bound composes the certificates of these
operations and charges the retained modulus and decoded point to the encoded request.

* `Cslib.Code.JustesenFamily.fieldContext_indexedBit_eq` identifies the result with the
  existing table-free indexed bit.
* `Cslib.Code.JustesenFamily.fieldContext_indexedBit_inSpace` composes the
  native space bounds for decoding, packed Horner evaluation and bit selection.
-/

public section

namespace Cslib.Code.JustesenFamily

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.BinaryField

private def selectBit (ctx : FieldContext) (label : ℕ) (coord : CoordinateWord) : Bool :=
  let y := (⟨ctx.modulus, coord.point, label, ctx.count⟩ : HornerInput).evaluate
  wozencraftBitWith (BinaryField.fieldMulMod ctx.modulus) coord.point y coord.half coord.bit

/-- Compute one Justesen bit from a retained field context, a binary label and a binary index. -/
def FieldContext.indexedBit (ctx : FieldContext) (label index : ℕ) : Bool :=
  selectBit ctx label (ctx.decodeWord index)

/-- At valid labels and indices, the retained-context evaluator returns the existing indexed
table-free Justesen bit. -/
theorem fieldContext_indexedBit_eq {w n : ℕ} (label : Fin w) (index : Fin (codeLength w n)) :
    (fieldContext w n).indexedBit label.val index.val = indexedCodewordMod label index := by
  unfold FieldContext.indexedBit
  rw [fieldContext_decodeWord_eq, indexedCodewordMod_eq_hornerBits]
  obtain ⟨point, half, bit⟩ := decodeCoordinate w n index
  simp only [selectBit, HornerInput.evaluate_eq]
  rw [length_fieldContext_modulus, Nat.add_sub_cancel, fieldContext_eq]

/-- Framed (retained field context, binary label), followed by the binary bit index. -/
abbrev encIndexedBitInput := encProd (encProd encFieldContext encNat) encNat

attribute [local fun_prop] Turing.Wozencraft.encBitInput_mk_budget in
/-- The indexed bit uses workspace linear in the encoded context, label and index. -/
theorem fieldContext_indexedBit_inSpace :
    ComputableInSpaceWithOutput (fun ((ctx, label), index) => ctx.indexedBit label index)
      encIndexedBitInput encBool (fun p => (encIndexedBitInput p).length) := by
  let encOperands := encProd encCoefficients (encProd encCoefficients encCoefficients)
  have hmul :
      ComputableInSpaceWithOutput
        (fun p : List Bool × List Bool × List Bool => BinaryField.fieldMulMod p.1 p.2.1 p.2.2)
        encOperands encCoefficients (fun p => (encOperands p).length) :=
    budget_comp_linear fieldMulMod_inSpace (by space : ComputableInSpaceWithOutput
      (fun p : List Bool × List Bool × List Bool => (⟨p.1, p.2.1, p.2.2⟩ : MulInput))
      encOperands encMulInput (fun p => (encOperands p).length))
  have hcoord : ComputableInSpaceWithOutput (fun ((ctx, _), index) => ctx.decodeWord index)
      encIndexedBitInput encCoordinateWord (fun p => (encIndexedBitInput p).length) :=
    budget_comp_linear (f := fun (((ctx, _), index) : (FieldContext × ℕ) × ℕ) => (ctx, index))
      fieldContext_decodeWord_inSpace (by space)
  have hmod : ComputableInSpaceWithOutput (fun ((ctx, _), _) => ctx.modulus)
      encIndexedBitInput encCoefficients (fun p => (encIndexedBitInput p).length) :=
    budget_comp_linear (f := fun (((ctx, _), _) : (FieldContext × ℕ) × ℕ) => ctx.modulus)
      (of_inO ComputableInDegree.bitsToList.inO_one) (by space)
  have hy := budget_comp_linear HornerInput.evaluate_inSpace (by space : ComputableInSpaceWithOutput
    (fun ((ctx, label), index) =>
      (⟨ctx.modulus, (ctx.decodeWord index).point, label, ctx.count⟩ : HornerInput))
    encIndexedBitInput encHornerInput (fun p => (encIndexedBitInput p).length))
  exact (budget_comp_linear (Turing.Wozencraft.bitWith_inSpace hmul)
    (by space : ComputableInSpaceWithOutput
      (fun ((ctx, label), index) =>
        (⟨ctx.modulus, (ctx.decodeWord index).point,
          (⟨ctx.modulus, (ctx.decodeWord index).point, label, ctx.count⟩ :
            HornerInput).evaluate,
          (ctx.decodeWord index).half, (ctx.decodeWord index).bit⟩ :
          Turing.Wozencraft.BitInput (List Bool)))
      encIndexedBitInput (Turing.Wozencraft.encBitInput encCoefficients)
      (fun p => (encIndexedBitInput p).length))).of_enc_eq fun ⟨⟨_, _⟩, _⟩ => rfl

end Cslib.Code.JustesenFamily

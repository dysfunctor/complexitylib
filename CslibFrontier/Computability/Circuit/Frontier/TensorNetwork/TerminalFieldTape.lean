/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.TapeField
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPayloadRead

/-!
# Contiguous physical slices for numbered records

A width vector partitions one tape. Each numbered record has a proved offset
and endpoint, and the packed words are recovered by the same slice operation
used by the native job frame. Packing fixed words introduces no new choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Finset BitString.TapeField

/-- The physical layout of a collection of record words. -/
structure FieldTape (A : Type) (n : ℕ) where
  /-- Physical order of the records. -/
  order : A ≃ Fin n
  /-- Each record has one fixed physical bit width. -/
  width : A → ℕ

namespace FieldTape

variable {A : Type} {n : ℕ} (layout : FieldTape A n)

/-- Width at a numerical record index. -/
def lengths (i : Fin n) : ℕ := layout.width (layout.order.symm i)

/-- End of the contiguous tape. -/
def extent : ℕ := ∑ i, layout.lengths i

/-- The native slice at a numbered position, including zero-width records. -/
def numberedSlice (i : Fin n) : Slice layout.extent (layout.lengths i) :=
  ⟨Packing.offset layout.lengths id i, Packing.offset_add_le_sum layout.lengths id i⟩

/-- The physical reference for the actual record. -/
def slice (a : A) : Slice layout.extent (layout.width a) :=
  layout.order.symm_apply_apply a ▸ layout.numberedSlice (layout.order a)

/-- The record's physical start is the sum of the widths before its ordinal. -/
theorem slice_start (a : A) :
    (layout.slice a).start = Packing.offset layout.lengths id (layout.order a) := by
  have transport {a b : A} (eq : a = b) (cut : Slice layout.extent (layout.width a)) :
      (eq ▸ cut : Slice layout.extent (layout.width b)).start = cut.start := by
    cases eq
    rfl
  exact transport _ _

/-- Pack all the supplied words, in exact physical order. -/
def pack (words : (a : A) → BitString (layout.width a)) : BitString layout.extent :=
  (sliceFields layout.lengths).symm (fun i => words (layout.order.symm i))

/-- The native physical read of a numbered slice gives its literal packed word. -/
theorem read_numberedSlice (words : (a : A) → BitString (layout.width a)) (i : Fin n) :
    BitString.sliceBits (layout.pack words) (layout.numberedSlice i).start (layout.lengths i) =
      words (layout.order.symm i) := by
  have h : (sliceFields layout.lengths) (layout.pack words) =
      fun i => words (layout.order.symm i) := (sliceFields layout.lengths).apply_symm_apply _
  funext j
  rw [BitString.sliceBits_apply_of_lt _ j
    ((Nat.add_lt_add_left j.isLt _).trans_le (layout.numberedSlice i).endpoint)]
  exact (sliceFields_apply layout.lengths _ i j).symm.trans
    (congrFun (congrFun h i) j)

/-- Every actual record recovers precisely the word used to fill the tape. -/
theorem read_slice (words : (a : A) → BitString (layout.width a)) (a : A) :
    BitString.sliceBits (layout.pack words) (layout.slice a).start (layout.width a) = words a := by
  obtain ⟨i, rfl⟩ := layout.order.symm.surjective a
  simpa only [slice_start, Equiv.apply_symm_apply, numberedSlice, lengths] using
    layout.read_numberedSlice words i

/-- Packing does not add a private choice beyond the original family of words. -/
theorem pack_injective : Function.Injective layout.pack := by
  intro left right equal
  funext a
  exact (layout.read_slice left a).symm.trans
    ((congrArg (fun x => BitString.sliceBits x (layout.slice a).start (layout.width a)) equal).trans
      (layout.read_slice right a))

/-- Every literal of the tape's extent is the packing of a family of field words. -/
theorem pack_surjective :
    Function.Surjective layout.pack :=
  ((Equiv.piCongrLeft' (fun a => BitString (layout.width a)) layout.order).trans
    (sliceFields layout.lengths).symm).surjective

end FieldTape

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

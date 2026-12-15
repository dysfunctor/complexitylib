/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPayloadRead

/-!
# Contiguous physical slices for numbered records

A width vector partitions one tape. Each numbered record has a proved offset
and endpoint, and the packed words are recovered by the same slice operation
used by the native job frame. Packing fixed words introduces no new choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Finset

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

/-- The physical start is at most its ordinal times the maximum record width. -/
theorem slice_start_le (W : ℕ) (bound : ∀ a, layout.width a ≤ W) (a : A) :
    (layout.slice a).start ≤ (layout.order a).val * W := by
  rw [layout.slice_start]
  unfold Packing.offset
  rw [show univ.filter (fun i => id i < id (layout.order a)) = Iio (layout.order a) by
    ext i; simp]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => bound (layout.order.symm i))).trans
    (by simp)

/-- The record's position in the shared private bit tape. -/
def internalRef {exterior : ℕ} (a : A) : FieldRef exterior layout.extent (layout.width a) :=
  .internal (layout.slice a)

/-- The record's position when its tape is supplied by the exterior. -/
def exteriorRef {hidden : ℕ} (a : A) : FieldRef layout.extent hidden (layout.width a) :=
  .exterior (layout.slice a)

/-- Pack all the supplied words, in exact physical order. -/
def pack (words : (a : A) → BitString (layout.width a)) : BitString layout.extent :=
  (sliceFields layout.lengths).symm (fun i => words (layout.order.symm i))

/-- The native physical read of a numbered slice gives its literal packed word. -/
theorem read_numberedSlice (words : (a : A) → BitString (layout.width a)) (i : Fin n) :
    (layout.numberedSlice i).read (layout.pack words) = words (layout.order.symm i) := by
  have h : (sliceFields layout.lengths) (layout.pack words) =
      fun i => words (layout.order.symm i) := (sliceFields layout.lengths).apply_symm_apply _
  funext j
  exact (sliceFields_apply layout.lengths _ i j).symm.trans
    (congrFun (congrFun h i) j)

private theorem read_transport {a b : A} (h : a = b) (f : Slice layout.extent (layout.width a))
    (bits : BitString layout.extent) :
    (h ▸ f : Slice layout.extent (layout.width b)).read bits =
      (h ▸ f.read bits : BitString (layout.width b)) := by
  cases h
  rfl

private theorem value_transport (words : (a : A) → BitString (layout.width a))
    {a b : A} (h : a = b) : (h ▸ words a : BitString (layout.width b)) = words b := by
  cases h
  rfl

/-- Every actual record recovers precisely the word used to fill the tape. -/
theorem read_slice (words : (a : A) → BitString (layout.width a)) (a : A) :
    (layout.slice a).read (layout.pack words) = words a := by
  let i := layout.order a
  have h := layout.order.symm_apply_apply a
  let transport (bits : BitString (layout.width (layout.order.symm (layout.order a)))) :
      BitString (layout.width a) := h ▸ bits
  have read := layout.read_numberedSlice words i
  exact (layout.read_transport h (layout.numberedSlice i) (layout.pack words)).trans
    ((congrArg transport read).trans (layout.value_transport words h))

/-- The native private field reference reads the supplied value of its record. -/
theorem read_internalRef {exterior : ℕ} (pub : BitString exterior)
    (words : (a : A) → BitString (layout.width a)) (a : A) :
    FieldRef.read pub (layout.pack words) (layout.internalRef a) = words a :=
  layout.read_slice words a

/-- Use the same private tape location with an equivalent field dimension. -/
def internalRefOfWidth {exterior size : ℕ} (a : A) (h : layout.width a = size) :
    FieldRef exterior layout.extent size :=
  h ▸ layout.internalRef a

/-- Reading the width-transported reference returns the same transported word. -/
theorem read_internalRefOfWidth {exterior size : ℕ} (pub : BitString exterior)
    (words : (a : A) → BitString (layout.width a)) (a : A) (h : layout.width a = size) :
    FieldRef.read pub (layout.pack words) (layout.internalRefOfWidth a h) = h ▸ words a := by
  cases h
  exact layout.read_internalRef pub words a

/-- The native exterior field reference reads the supplied value of its record. -/
theorem read_exteriorRef {hidden : ℕ} (guess : BitString hidden)
    (words : (a : A) → BitString (layout.width a)) (a : A) :
    FieldRef.read (layout.pack words) guess (layout.exteriorRef a) = words a :=
  layout.read_slice words a

/-- Distinct positions in the packed records have distinct physical locations. -/
theorem location_injective :
    Function.Injective (fun j : (i : Fin n) × Fin (layout.lengths i) =>
      (layout.numberedSlice j.1).start + j.2.val) := by
  intro a b h
  apply (Packing.pack (v := layout.lengths) (key := id) (Set.injOn_id _)).injective
  apply Fin.ext
  rw [Packing.val_pack_apply, Packing.val_pack_apply]
  exact h

/-- Packing does not add a private choice beyond the original family of words. -/
theorem pack_injective : Function.Injective layout.pack := by
  intro left right equal
  funext a
  exact (layout.read_slice left a).symm.trans
    ((congrArg (layout.slice a).read equal).trans (layout.read_slice right a))

/-- Every literal of the tape's extent is the packing of a family of field words. -/
theorem pack_surjective :
    Function.Surjective layout.pack :=
  ((Equiv.piCongrLeft' (fun a => BitString (layout.width a)) layout.order).trans
    (sliceFields layout.lengths).symm).surjective

/-- At the uniform local width bound, the tape has at most one such word per record. -/
theorem extent_le (W : ℕ) (bound : ∀ a, layout.width a ≤ W) : layout.extent ≤ n * W := by
  unfold extent
  calc
    _ ≤ ∑ _ : Fin n, W := sum_le_sum fun i _ => bound (layout.order.symm i)
    _ = _ := by simp

end FieldTape

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

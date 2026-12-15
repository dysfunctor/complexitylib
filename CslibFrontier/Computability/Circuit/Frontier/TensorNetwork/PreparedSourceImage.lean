/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalGatheredTape

/-!
# Construct the source-word image of one fixed recursive choice

The exact prepared bit words determine the widths, contiguous source slots
and the corresponding gather rows. The actual original-factor assignments
and map keys and values remain available through the same fixed choice.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Finset Cslib.WordRAM SixPartyLayout.NativeMotifInput
open SixPartyLayout.NativeMotifInput.TerminalRecordGather

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))

/-- A key with no prepared field contributes zero source bits. -/
def sourceWord (key : Address v) : PreparedWord :=
  (eval.prepare v h bits key).getD ⟨0, Fin.elim0⟩

variable {n : ℕ} (order : Address v ≃ Fin n)

/-- The source image sizes come from the literal words of this choice. -/
def sourceLayout : FieldTape (Address v) n :=
  ⟨order, fun key => (eval.sourceWord v h bits key).1⟩

/-- The selected field value at each terminal address. -/
def sourceWords (key : Address v) : BitString ((eval.sourceLayout v h bits order).width key) :=
  (eval.sourceWord v h bits key).2

/-- A present prepared word supplies a field reference with its exact decoded width. -/
def preparedRef {outside size : ℕ} (key : Address v) (word : BitString size)
    (present : eval.prepare v h bits key = some ⟨size, word⟩) :
    FieldRef outside (eval.sourceLayout v h bits order).extent size :=
  (eval.sourceLayout v h bits order).internalRefOfWidth key (by
    change (eval.sourceWord v h bits key).1 = size
    simp only [sourceWord, present, Option.getD_some])

private theorem castPreparedWord (a b : PreparedWord) (eq : a = b) :
    (congrArg Sigma.fst eq ▸ a.2) = b.2 := by
  subst b
  rfl

/-- A width-typed reference to a present field reads its actual prepared word. -/
theorem read_preparedRef {outside size : ℕ} (exterior : BitString outside)
    (key : Address v) (word : BitString size)
    (present : eval.prepare v h bits key = some ⟨size, word⟩) :
    FieldRef.read exterior ((eval.sourceLayout v h bits order).pack
      (eval.sourceWords v h bits order))
      (eval.preparedRef v h bits order key word present) = word := by
  unfold preparedRef
  rw [FieldTape.read_internalRefOfWidth]
  have same : eval.sourceWord v h bits key = ⟨size, word⟩ := by
    rw [sourceWord, present, Option.getD_some]
  exact castPreparedWord _ _ same

/-- Leave the first three words per record for the compact gather descriptor. -/
def sourceAddress (i : Fin n) : ℕ :=
  destination (eval.sourceLayout v h bits order) (3 * n) i

/-- Put the output tape after the descriptor and the whole source tape. -/
def outputBase : ℕ := 3 * n + (eval.sourceLayout v h bits order).extent

/-- The exact prepared source memory of this recursively fixed choice. -/
def sourceMemory (a : ℕ) : ℕ :=
  let layout := eval.sourceLayout v h bits order
  if isRow : a < 3 * n then
    descriptorCell layout (eval.outputBase v h bits order) (eval.sourceAddress v h bits order)
      ⟨a, by omega⟩
  else if isField : a - 3 * n < layout.extent then
    (layout.pack (eval.sourceWords v h bits order) ⟨a - 3 * n, isField⟩).toNat
  else 0

/-- The actual prepared source memory has the literal three-word row descriptors. -/
theorem sourceMemory_rows :
    RowImage (eval.sourceLayout v h bits order) 0 (eval.outputBase v h bits order)
      (eval.sourceMemory v h bits order) (eval.sourceAddress v h bits order) := by
  apply RowImage.of_descriptor
  · simp only [Nat.zero_add, outputBase]
    exact Nat.le_add_right ..
  · intro i
    unfold sourceAddress destination outputBase
    have endpoint := ((eval.sourceLayout v h bits order).numberedSlice i).endpoint
    omega
  · intro j
    simp only [Nat.zero_add, sourceMemory]
    rw [dite_eq_left (show j.val < 3 * n by have := j.isLt; omega)]

/-- The source pointer at each record reads the exact bits prepared at that key. -/
theorem sourceMemory_bits (i : Fin n)
    (j : Fin ((eval.sourceLayout v h bits order).lengths i)) :
    eval.sourceMemory v h bits order (eval.sourceAddress v h bits order i + j.val) =
      (eval.sourceWords v h bits order (order.symm i) j).toNat := by
  let layout := eval.sourceLayout v h bits order
  have bounds := (layout.numberedSlice i).endpoint
  have addr : eval.sourceAddress v h bits order i + j.val =
      3 * n + ((layout.numberedSlice i).start + j.val) := by
    change 3 * n + (layout.numberedSlice i).start + j.val =
      3 * n + ((layout.numberedSlice i).start + j.val)
    exact Nat.add_assoc ..
  have jlt : j.val < layout.lengths i := j.isLt
  have fits : (layout.numberedSlice i).start + j.val < layout.extent :=
    (Nat.add_lt_add_left jlt _).trans_le bounds
  rw [addr, sourceMemory]
  rw [dite_eq_right (show ¬ 3 * n + ((layout.numberedSlice i).start + j.val) < 3 * n by omega)]
  have indexEq : 3 * n + ((layout.numberedSlice i).start + j.val) - 3 * n =
      (layout.numberedSlice i).start + j.val := by omega
  split
  next eq =>
    have read := congrFun (layout.read_numberedSlice (eval.sourceWords v h bits order) i) j
    unfold Slice.read at read
    exact congrArg Bool.toNat
      ((congrArg (layout.pack (eval.sourceWords v h bits order)) (Fin.ext indexEq)).trans read)
  next ne => exact (ne (indexEq.symm ▸ fits)).elim

/-- The native gatherer runs on the constructed source image of a fixed choice. -/
theorem preparedGather_exec {w : ℕ} (hOne : Fits w 1)
    (hEnd : Fits w (eval.outputBase v h bits order + (eval.sourceLayout v h bits order).extent)) :
    let layout := eval.sourceLayout v h bits order
    let source := eval.sourceMemory v h bits order
    ∃ y, ExecWithin w code (initial 0 n source) y (7 * layout.extent + 13 * n + 2) ∧
      readTape layout (eval.outputBase v h bits order) y.mem =
        layout.pack (eval.sourceWords v h bits order) ∧
      (∀ q, q < eval.outputBase v h bits order ∨
        eval.outputBase v h bits order + layout.extent ≤ q → y.mem q = source q) :=
  gather_packed_exec (eval.sourceLayout v h bits order) (eval.sourceMemory v h bits order)
    (eval.sourceAddress v h bits order) (eval.sourceMemory_rows v h bits order)
    (eval.sourceWords v h bits order) (eval.sourceMemory_bits v h bits order) hOne hEnd

/-- Address of a prepared word when the packed field tape starts at `base`. -/
def gatheredAddressAt (base : ℕ) (key : Address v) : ℕ :=
  destination (eval.sourceLayout v h bits order) base (order key)

/-- Actual base address of a prepared word on the canonical gathered tape. -/
def gatheredAddress (key : Address v) : ℕ :=
  eval.gatheredAddressAt v h bits order (eval.outputBase v h bits order) key

/-- Native gathering remains exact when other prepared inputs are allocated above its source. -/
theorem preparedGather_overlay {w : ℕ} (memory : ℕ → ℕ)
    (source_agrees : ∀ a < eval.outputBase v h bits order,
      memory a = eval.sourceMemory v h bits order a) (hOne : Fits w 1)
    (hEnd : Fits w (eval.outputBase v h bits order + (eval.sourceLayout v h bits order).extent)) :
    let layout := eval.sourceLayout v h bits order
    ∃ y, ExecWithin w code (initial 0 n memory) y (7 * layout.extent + 13 * n + 2) ∧
      (∀ (key : Address v) (i : Fin (layout.width key)),
        y.mem (eval.gatheredAddress v h bits order key + i.val) =
          (eval.sourceWords v h bits order key i).toNat) ∧
      ∀ q, q < eval.outputBase v h bits order ∨
        eval.outputBase v h bits order + layout.extent ≤ q → y.mem q = memory q := by
  let layout := eval.sourceLayout v h bits order
  let dst := eval.outputBase v h bits order
  let src := eval.sourceAddress v h bits order
  have before := eval.sourceMemory_rows v h bits order
  have rowBound (i : Fin n) (j : ℕ) (h : j < 3) : 0 + 3 * i.val + j < dst := by
    have hi := i.isLt
    have table := before.before
    change 0 + 3 * n ≤ dst at table
    omega
  have image : RowImage layout 0 dst memory src :=
    ⟨before.before, before.sourceBefore,
      fun i => (source_agrees _ (by simpa only [Nat.add_zero] using rowBound i 0 (by decide))).trans
        (before.sourceWord i),
      fun i => (source_agrees _ (rowBound i 1 (by decide))).trans (before.destinationWord i),
      fun i => (source_agrees _ (rowBound i 2 (by decide))).trans (before.widthWord i)⟩
  obtain ⟨y, run, copied, frame⟩ := gather_exec layout memory src image hOne hEnd
  refine ⟨y, run, ?_, frame⟩
  intro key i
  have back : layout.order.symm (order key) = key := order.symm_apply_apply key
  have inRow : i.val < layout.lengths (order key) := by
    change i.val < layout.width (layout.order.symm (order key))
    rw [back]
    exact i.isLt
  let j : Fin (layout.lengths (order key)) := ⟨i.val, inRow⟩
  have address : src (order key) + j.val < dst :=
    (Nat.add_lt_add_left j.isLt _).trans_le (image.sourceBefore _)
  have read := ((copied (order key) j).trans (source_agrees _ address)).trans
    (eval.sourceMemory_bits v h bits order (order key) j)
  have transfer (a : Address v) (eq : a = key) (q : Fin (layout.width a)) (hq : q.val = i.val) :
      eval.sourceWords v h bits order a q = eval.sourceWords v h bits order key i := by
    subst a
    exact congrArg (eval.sourceWords v h bits order key) (Fin.ext hq)
  exact read.trans (congrArg Bool.toNat (transfer _ back j rfl))

/-- The exact words at the actual gathered addresses, including a literal zero for each zero bit. -/
theorem preparedGather_words {w : ℕ} (hOne : Fits w 1)
    (hEnd : Fits w (eval.outputBase v h bits order + (eval.sourceLayout v h bits order).extent)) :
    let layout := eval.sourceLayout v h bits order
    let source := eval.sourceMemory v h bits order
    ∃ y, ExecWithin w code (initial 0 n source) y (7 * layout.extent + 13 * n + 2) ∧
      (∀ (key : Address v) (i : Fin (layout.width key)),
        y.mem (eval.gatheredAddress v h bits order key + i.val) =
          (eval.sourceWords v h bits order key i).toNat) ∧
      ∀ q, q < eval.outputBase v h bits order ∨
        eval.outputBase v h bits order + layout.extent ≤ q → y.mem q = source q :=
  eval.preparedGather_overlay v h bits order (eval.sourceMemory v h bits order)
    (fun _ _ => rfl) hOne hEnd

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

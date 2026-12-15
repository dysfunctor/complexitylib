/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRankedChildArc
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Produce prepared records for the two ends of one numbered shrinking slot

Both orientations use the width column and the chosen bit word of the same
actual scratch row. The incoming field follows the inverse of the child's
route. A padding slot has the same three descriptor words and an empty field.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open WordRAM SixPartyLayout.NativeMotifInput SixPartyLayout.NativeMotifInput.TerminalRecordGather

namespace PreparedContraction

/-- The value of a source word determines both the row width and each stored bit. -/
theorem sourceMemory_word {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
    (bits : (e : F) → BitString (M.width e)) {count width : ℕ} (order : Address v ≃ Fin count)
    (key : Address v) (word : BitString width)
    (value : eval.sourceWord v h bits key = ⟨width, word⟩) :
    let i := order key
    (eval.sourceLayout v h bits order).lengths i = width ∧
      ∀ j : Fin width,
        eval.sourceMemory v h bits order (eval.sourceAddress v h bits order i + j.val) =
          (word j).toNat := by
  intro i
  have selected : eval.sourceWord v h bits (order.symm i) = ⟨width, word⟩ := by
    change eval.sourceWord v h bits (order.symm (order key)) = _
    rw [Equiv.symm_apply_apply, value]
  have widths : (eval.sourceLayout v h bits order).lengths i = width :=
    congrArg Sigma.fst selected
  refine ⟨widths, fun j => ?_⟩
  let q : Fin ((eval.sourceLayout v h bits order).lengths i) :=
    ⟨j.val, by rw [widths]; exact j.isLt⟩
  have transfer (a b : PreparedWord) (same : a = b) (s : Fin a.1) (t : Fin b.1)
      (pos : s.val = t.val) : a.2 s = b.2 t := by
    subst b
    exact congrArg a.2 (Fin.ext pos)
  exact (eval.sourceMemory_bits v h bits order i q).trans
    (congrArg Bool.toNat (transfer _ _ selected q j rfl))

/-- A present word determines both the row width and every physical source bit. -/
theorem sourceMemory_present {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
    (bits : (e : F) → BitString (M.width e)) {count width : ℕ} (order : Address v ≃ Fin count)
    (key : Address v) (word : BitString width)
    (present : eval.prepare v h bits key = some ⟨width, word⟩) :
    let i := order key
    (eval.sourceLayout v h bits order).lengths i = width ∧
      ∀ j : Fin width,
        eval.sourceMemory v h bits order (eval.sourceAddress v h bits order i + j.val) =
          (word j).toNat := by
  apply eval.sourceMemory_word v h bits order key word
  rw [sourceWord, present, Option.getD_some]

/-- Write one canonical prepared record from its physical scratch row and bit word. -/
theorem sourceRecord_exec {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
    (bits : (e : F) → BitString (M.width e)) {count width : ℕ} (order : Address v ≃ Fin count)
    (key : Address v) (word : BitString width)
    (present : eval.prepare v h bits key = some ⟨width, word⟩)
    {w slot slotBase input : ℕ} (mem : ℕ → ℕ)
    (widthAt : mem (slotBase + slot * 6 + 5) = width)
    (bitAt : ∀ b : Fin width, mem (input + b.val) = (word b).toNat)
    (scratchFit : Fits w (slotBase + slot * 6 + 5))
    (inputFit : Fits w (input + width))
    (outputFit : Fits w
      (eval.outputBase v h bits order + (eval.sourceLayout v h bits order).extent))
    (inputAfter : eval.outputBase v h bits order ≤ input) :
    let i := order key
    let layout := eval.sourceLayout v h bits order
    let source := eval.sourceAddress v h bits order i
    let image := eval.sourceMemory v h bits order
    ∃ y, ExecWithin w NativePreparedRecord.code
      (NativePreparedRecord.initial slot slotBase i.val count
        (layout.numberedSlice i).start layout.extent input mem) y (7 * width + 21) ∧
      y.mem (3 * i.val) = image (3 * i.val) ∧
      y.mem (3 * i.val + 1) = image (3 * i.val + 1) ∧
      y.mem (3 * i.val + 2) = image (3 * i.val + 2) ∧
      (∀ b : Fin width, y.mem (source + b.val) = image (source + b.val)) ∧
      ∀ a, (a < 3 * i.val ∨ 3 * i.val + 3 ≤ a) →
        (a < source ∨ source + width ≤ a) → y.mem a = mem a := by
  intro i layout source image
  obtain ⟨widths, reads⟩ := eval.sourceMemory_present v h bits order key word present
  change layout.lengths i = width at widths
  let start := (layout.numberedSlice i).start
  have sourceEq : source = 3 * count + start := rfl
  have fieldEnd : start + layout.lengths i ≤ layout.extent := (layout.numberedSlice i).endpoint
  have fit : Fits w (3 * count + start + layout.extent) := by
    apply outputFit.of_le
    change 3 * count + start + layout.extent ≤ 3 * count + layout.extent + layout.extent
    omega
  have sourceEnd : 3 * count + start + width ≤ input := by
    change 3 * count + layout.extent ≤ input at inputAfter
    omega
  obtain ⟨y, run, first, second, third, fields, frame⟩ :=
    NativePreparedRecord.exec i mem widthAt scratchFit fit inputFit sourceEnd
  have row := eval.sourceMemory_rows v h bits order
  have rowSource : image (3 * i.val) = source := by
    simpa only [Nat.zero_add] using row.sourceWord i
  have rowTarget : image (3 * i.val + 1) =
      destination layout (eval.outputBase v h bits order) i := by
    simpa only [Nat.zero_add] using row.destinationWord i
  have targetEq : destination layout (eval.outputBase v h bits order) i =
      3 * count + layout.extent + start := rfl
  have rowWidth : image (3 * i.val + 2) = layout.lengths i := by
    simpa only [Nat.zero_add] using row.widthWord i
  refine ⟨y, run, first.trans (sourceEq.symm.trans rowSource.symm), ?_,
    third.trans (widths.symm.trans rowWidth.symm), ?_, ?_⟩
  · exact second.trans ((Nat.add_right_comm _ _ _).trans (rowTarget.trans targetEq).symm)
  · intro b
    rw [sourceEq]
    exact (fields b).trans ((bitAt b).trans ((reads b).symm.trans (by rw [← sourceEq])))
  · rw [sourceEq]
    exact frame

end PreparedContraction

namespace BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout Compressor

variable {K : Type} [Field K] {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "U" => n * 2 ^ tagBits (2 ^ j)
local notation "S" => (bundleCount n j r * (3 * quarter (2 ^ j)) *
  (∑ c, cutCounts (2 ^ j) out step.layout c) +
  (U * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout))

/-- An actual oriented slot contributes this key at its numbered site. -/
def childRecordKey (outgoing : Bool) (slot : Fin S) :
    step.Records (BinaryLane.site (step.slotDart outgoing (step.slotRow slot))) :=
  let ((_, lane), _) := step.slotDart outgoing (step.slotRow slot)
  if outgoing then .inl (.inl lane) else .inl (.inr lane)

variable (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (tables : ShrinkGrid K) (grid : tables.SelectedGridTerm (step.inputNetwork N) term)
    (outgoing : Bool)
    (slot : Fin (bundleCount n j r * (3 * quarter (2 ^ j)) *
      (∑ c, cutCounts (2 ^ j) out step.layout c) +
      (n * 2 ^ tagBits (2 ^ j) * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout)))

local notation "Child" => step.outputNumbering.network term.network
local notation "v" => BinaryLane.site (step.slotDart outgoing (step.slotRow slot))
local notation "arc" => step.sourceDart slot
local notation "key" => step.childRecordKey outgoing slot
local notation "eval" => step.preparedTerm N term tables grid

/-- In either orientation, the selected immediate record carries the bit word on the same arc. -/
theorem prepare_childRecord (h : step.PreparedHidden N term v)
    (bits : (e : Arc U out r) → BitString ((Child).width e)) :
    (eval).prepare v h bits key = some ⟨(Child).width arc, bits arc⟩ := by
  cases outgoing
  · let arrive := step.slotDart false (step.slotRow slot)
    have routed : B.route arc = arrive := step.slotDart_route (step.slotRow slot)
    have depart : B.route.symm arrive = arc := by rw [← routed, Equiv.symm_apply_apply]
    change some (⟨(Child).width (B.route.symm arrive), bits (B.route.symm arrive)⟩ :
      PreparedWord) =
      some ⟨(Child).width arc, bits arc⟩
    rw [depart]
  · rfl

/-- Produce the three canonical descriptor cells and all source bits from the real slot row.
The chosen word is supplied once, in outgoing arc order, and the writer covers both endpoints. -/
theorem childRecord_exec {w count slotBase input : ℕ}
    (h : step.PreparedHidden N term v)
    (bits : (e : Arc U out r) → BitString ((Child).width e)) (order : step.Records v ≃ Fin count)
    (mem : ℕ → ℕ)
    (widthAt : mem (slotBase + slot.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow slot) 5)
    (bitAt : ∀ b : Fin ((Child).width arc), mem (input + b.val) = (bits arc b).toNat)
    (scratchFit : Fits w (slotBase + slot.val * 6 + 5))
    (inputFit : Fits w (input + (Child).width arc))
    (outputFit : Fits w
      ((eval).outputBase v h bits order + ((eval).sourceLayout v h bits order).extent))
    (inputAfter : (eval).outputBase v h bits order ≤ input) :
    let i := order key
    let layout := (eval).sourceLayout v h bits order
    let source := (eval).sourceAddress v h bits order i
    let image := (eval).sourceMemory v h bits order
    ∃ y, ExecWithin w NativePreparedRecord.code
      (NativePreparedRecord.initial slot.val slotBase i.val count
        (layout.numberedSlice i).start layout.extent input mem) y (7 * (Child).width arc + 21) ∧
      y.mem (3 * i.val) = image (3 * i.val) ∧
      y.mem (3 * i.val + 1) = image (3 * i.val + 1) ∧
      y.mem (3 * i.val + 2) = image (3 * i.val + 2) ∧
      (∀ b : Fin ((Child).width arc), y.mem (source + b.val) = image (source + b.val)) ∧
      ∀ a, (a < 3 * i.val ∨ 3 * i.val + 3 ≤ a) →
        (a < source ∨ source + (Child).width arc ≤ a) → y.mem a = mem a := by
  have widthAt' : mem (slotBase + slot.val * 6 + 5) = (Child).width arc :=
    widthAt.trans (NativeSlotRecord.fields_width step N term _)
  exact (eval).sourceRecord_exec v h bits order key (bits arc)
    (step.prepare_childRecord N term tables grid outgoing slot h bits)
    mem widthAt' bitAt scratchFit inputFit outputFit inputAfter

end BinaryLane.ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking

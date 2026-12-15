/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine

/-!
# Local addresses for a private compressor motif

The private processor's ordinary word-list input starts with its fixed
register image. The constant tables, source and target fields, and claims
occupy the remaining live input cells. The private counters start immediately
after the supplied words and are cleared by the processor.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifLayout

open Cslib.WordRAM

/-- The sizes carried by one admitted motif occurrence. -/
structure Sizes where
  /-- Number of base maps in the fixed compressor identity. -/
  selectors : ℕ
  /-- Number of copies of the selected base map. -/
  copies : ℕ
  /-- Bits in one selector header code. -/
  selectorBits : ℕ
  /-- Largest base source or target width in bits. -/
  baseBits : ℕ
  /-- The width of this party's padded target field per copy. -/
  targetBits : ℕ
  /-- Number of compressor scalars. -/
  scalars : ℕ

/-- A uniform capacity for a source field, with space for its selectors and payload. -/
@[expose] def Sizes.stride (S : Sizes) : ℕ :=
  S.copies * S.selectorBits + S.copies * S.baseBits

/-- Address of the first width-table cell, beyond the 377 register words. -/
abbrev widthTable : ℕ := 378

/-- The literal word shared by nonincident supplies. -/
@[expose] def Sizes.zeroWidth (S : Sizes) : ℕ := widthTable + 8 * S.selectors

/-- The literal width of the last coordinate. -/
@[expose] def Sizes.targetWidth (S : Sizes) : ℕ := S.zeroWidth + 1

/-- First cell of the fixed scalar-index lookup table. -/
@[expose] def Sizes.scalarTable (S : Sizes) : ℕ := S.targetWidth + 1

/-- First cell of the eight equal source reservations. -/
@[expose] def Sizes.sources (S : Sizes) : ℕ :=
  S.scalarTable + NativeScalar.slots S.selectors S.baseBits

/-- Address of the literal source indexed by its order in the width table. -/
@[expose] def Sizes.source (S : Sizes) (e : Supply) : ℕ :=
  S.sources + (NativeAdmission.supplyOrder.symm e).val * S.stride

/-- First cell of the padded demand field. -/
@[expose] def Sizes.target (S : Sizes) : ℕ := S.sources + 8 * S.stride

/-- First private scratch cell for the decoded selectors. -/
@[expose] def Sizes.numbers (S : Sizes) : ℕ := S.target + S.copies * S.targetBits

/-- First private scratch cell of the coordinate rectangle. -/
@[expose] def Sizes.rows (S : Sizes) : ℕ := S.numbers + S.copies

/-- First private scratch cell for the selected scalar addresses. -/
@[expose] def Sizes.entries (S : Sizes) : ℕ := S.rows + 9 + S.copies * 9

/-- First cell of the dense public exponent claim. -/
@[expose] def Sizes.claim (S : Sizes) : ℕ := S.entries + S.copies

/-- First private counter, immediately after the supplied data. -/
@[expose] def Sizes.counters (S : Sizes) : ℕ := S.claim + S.scalars

/-- The first address beyond all initialized input and private scratch. -/
@[expose] def Sizes.endpoint (S : Sizes) : ℕ := S.counters + S.scalars

/-- The natural number of supplied data words, excluding native address zero. -/
@[expose] def Sizes.inputWords (S : Sizes) : ℕ := S.counters - 1

/-- The exact raw local-job view of this canonical allocation. -/
@[expose] def Sizes.layout (S : Sizes) (v : Party) : NativeRawLocalJob.Layout v where
  entry :=
    { admission := ⟨fun e => S.source e.val, widthTable, S.numbers⟩
      zeroWidth := S.zeroWidth
      targetWidthCell := S.targetWidth
      targetBits := S.target
      rows := S.rows
      table := S.scalarTable
      entries := S.entries
      counters := S.counters }
  claim := S.claim

/-- Each actual source tape (including its header) lies within its reserved slice. -/
theorem Sizes.source_end (S : Sizes) (e : Supply) (p : ℕ) (hp : p ≤ S.copies * S.baseBits) :
    S.source e + S.copies * S.selectorBits + p ≤ S.target := by
  have hi := (NativeAdmission.supplyOrder.symm e).isLt
  have hmul := Nat.mul_le_mul_right S.stride (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hmul
  unfold Sizes.source Sizes.target
  have hbox : S.copies * S.selectorBits + p ≤ S.stride := Nat.add_le_add_left hp _
  omega

/-- The canonical layout needs one endpoint bound for the complete physical data
and an independent fit for the width scan's maximum payload sum. -/
theorem Sizes.valid (S : Sizes) (v : Party) (w : ℕ) (payload : Supply → ℕ)
    (hPayload : ∀ e, payload e ≤ S.copies * S.baseBits)
    (hBits : S.baseBits ≤ w) (hSelectorBits : S.selectorBits ≤ w)
    (hSum : Fits w (S.copies * S.baseBits)) (hEndpoint : Fits w S.endpoint) :
    (S.layout v).Valid w S.selectors S.copies S.selectorBits S.baseBits S.scalars
      payload S.targetBits := by
  have before (e : Incident v) :
      S.source e.val + S.copies * S.selectorBits + payload e.val ≤ S.numbers :=
    (S.source_end e.val (payload e.val) (hPayload e.val)).trans (Nat.le_add_right ..)
  have hWidths : widthTable + 8 * S.selectors ≤ S.numbers := by
    unfold Sizes.numbers Sizes.target Sizes.sources Sizes.scalarTable Sizes.targetWidth
      Sizes.zeroWidth
    omega
  have hTable : S.scalarTable + NativeScalar.slots S.selectors S.baseBits ≤ S.numbers := by
    unfold Sizes.numbers Sizes.target Sizes.sources
    omega
  have hTarget : S.target + S.copies * S.targetBits ≤ S.numbers := le_rfl
  have hZero : S.zeroWidth < S.numbers := by
    unfold Sizes.numbers Sizes.target Sizes.sources Sizes.scalarTable Sizes.targetWidth
    omega
  have hTargetWidth : S.targetWidth < S.numbers := by
    unfold Sizes.numbers Sizes.target Sizes.sources Sizes.scalarTable
    omega
  have hBounds : S.numbers + S.copies ≤ S.endpoint ∧ S.entries + S.copies ≤ S.endpoint ∧
      2 ≤ S.endpoint := by
    unfold Sizes.endpoint Sizes.counters Sizes.claim Sizes.entries Sizes.rows Sizes.numbers
      Sizes.target Sizes.sources Sizes.scalarTable Sizes.targetWidth Sizes.zeroWidth
    omega
  have two : Fits w 2 := hEndpoint.of_le hBounds.2.2
  constructor
  · exact ⟨fun e => (Nat.le_add_right ..).trans (before e), hWidths, hEndpoint.of_le hBounds.1,
      hSelectorBits, two⟩
  · exact hSum
  · exact ⟨fun e => (before e).trans (Nat.le_add_right ..),
      hWidths.trans (Nat.le_add_right ..), hZero.trans_le (Nat.le_add_right ..),
      hTargetWidth.trans_le (Nat.le_add_right ..), hTarget.trans (Nat.le_add_right ..), le_rfl,
      le_rfl, hTable.trans (Nat.le_add_right ..), hEndpoint.of_le hBounds.2.1,
      hEndpoint, two, hBits⟩
  · exact ⟨Nat.le_add_right .., le_rfl, hEndpoint⟩
  · exact before
  · exact hTargetWidth
  · exact hZero
  · exact hTarget
  · exact hTable
  · exact le_rfl

/-- The literal word cost is explicit, including all three private scratch arrays
before the claims. The counter array is reserved beyond this input. -/
theorem Sizes.inputWords_eq (S : Sizes) :
    S.inputWords = 388 + 8 * S.selectors + NativeScalar.slots S.selectors S.baseBits +
      8 * S.stride + S.copies * S.targetBits + 11 * S.copies + S.scalars := by
  unfold Sizes.inputWords Sizes.counters Sizes.claim Sizes.entries Sizes.rows Sizes.numbers
    Sizes.target Sizes.sources Sizes.scalarTable Sizes.targetWidth Sizes.zeroWidth widthTable
  omega

/-- Clock after ordinary-input loading, in terms of the actual occurrence dimensions. -/
theorem Sizes.processor_ticks (S : Sizes) :
    NativeRawLocalJob.ticks S.copies S.selectorBits S.baseBits S.scalars + 760 =
      41 * (S.copies * S.selectorBits) + 99 * (S.copies * S.baseBits) +
        394 * S.copies + 14 * S.scalars + 849 := by
  unfold NativeRawLocalJob.ticks NativeAdmission.ticks NativeLocalEntries.ticks
  ring

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifLayout

end

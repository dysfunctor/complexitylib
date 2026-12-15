/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# Readback of the runtime-gathered tape

The physical row image gives the read addresses for the already fixed field
words. The fixed native gather program installs those words in the shared
tape, in precisely the packing order used by subsequent job frame slices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

open Cslib.WordRAM

/-- A physical gather of numbered source words is the exact packed bitstring. -/
theorem gatherPacked_exec {A : Type} {n w rows dst : ℕ} (layout : FieldTape A n)
    (word : (key : A) → BitString (layout.width key))
    (mem : ℕ → ℕ) (source : Fin n → ℕ) (image : RowImage layout rows dst mem source)
    (reads : ∀ (i : Fin n) (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (word (layout.order.symm i) j).toNat)
    (one : Fits w 1) (fit : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * layout.extent + 13 * n + 2) ∧
      (∀ j : Fin layout.extent, y.mem (dst + j.val) = (layout.pack word j).toNat) ∧
      ∀ a, a < dst ∨ dst + layout.extent ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, cells, frame⟩ := gather_exec layout mem source image one fit
  refine ⟨y, run, (layout.pack_bits_iff word).mpr ?_, frame⟩
  exact fun i j => (cells i j).trans (reads i j)

variable {A : Type} {n : ℕ} (layout : FieldTape A n)

/-- Read the bit tape from its allocated native memory region. -/
def readTape (dst : ℕ) (mem : ℕ → ℕ) : BitString layout.extent :=
  fun j => decide (mem (dst + j.val) = 1)

/-- The runtime output encodes precisely the packed record words. -/
theorem gather_packed_exec {w rows dst : ℕ} (mem : ℕ → ℕ) (source : Fin n → ℕ)
    (image : RowImage layout rows dst mem source)
    (words : (a : A) → BitString (layout.width a))
    (hWords : ∀ (i : Fin n) (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (words (layout.order.symm i) j).toNat)
    (hOne : Fits w 1) (hEnd : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * layout.extent + 13 * n + 2) ∧
      readTape layout dst y.mem = layout.pack words ∧
      (∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q) := by
  obtain ⟨y, run, copied, frame⟩ := gatherPacked_exec layout words mem source image hWords hOne hEnd
  refine ⟨y, run, ?_, frame⟩
  funext j
  simp [readTape, copied]

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

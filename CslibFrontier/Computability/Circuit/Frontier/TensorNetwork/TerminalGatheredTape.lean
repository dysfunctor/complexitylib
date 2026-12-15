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
  obtain ⟨y, run, copied, frame⟩ := gather_exec layout mem source image hOne hEnd
  refine ⟨y, run, ?_, frame⟩
  funext j
  let order := finSigmaFinEquiv (n := layout.lengths)
  obtain ⟨⟨i, k⟩, rfl⟩ := order.surjective j
  have location : dst + (order ⟨i, k⟩).val = destination layout dst i + k.val := by
    have offset := Packing.val_pack_apply (v := layout.lengths) (key := id)
      (Set.injOn_id _) ⟨i, k⟩
    rw [Packing.pack_id_eq_finSigmaFinEquiv] at offset
    change (order ⟨i, k⟩).val = (layout.numberedSlice i).start + k.val at offset
    exact (congrArg (dst + ·) offset).trans (Nat.add_assoc ..).symm
  have word := (copied i k).trans (hWords i k)
  have packed := congrFun ((sliceFields layout.lengths).apply_symm_apply
    (fun i => words (layout.order.symm i))) i
  have packedBit : layout.pack words (order ⟨i, k⟩) = words (layout.order.symm i) k :=
    congrFun packed k
  simp only [readTape, location, word, packedBit]
  cases words (layout.order.symm i) k <;> rfl

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

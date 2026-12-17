/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPrivateMachine

/-!
# One private compressor motif from exterior and hidden field slices

Each local field selects an ordered slice of the public exterior word or the
single private word of hidden fields. Two references to the same hidden field
always select the same guessed bits. The expanded physical image uses the
ordinary word-list input convention of the checked local processor.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Cslib.WordRAM Turing.MultiTapeTM

/-- A contiguous ordered slice with its declared length verified. -/
structure Slice (extent size : ℕ) where
  /-- The field's local offset in the appropriate bit tape. -/
  start : ℕ
  /-- The complete field is within the selected tape. -/
  endpoint : start + size ≤ extent

/-- Read a slice in literal order. -/
@[expose] def Slice.read {extent size : ℕ} (S : Slice extent size)
    (tape : BitString extent) : BitString size :=
  fun i => tape ⟨S.start + i.val, by have := S.endpoint; have := i.isLt; omega⟩

/-- A field is addressed in one of the two actual bit tapes. -/
inductive FieldRef (outside hidden size : ℕ) where
  /-- A field supplied by the public history and final arguments. -/
  | exterior (slice : Slice outside size)
  /-- A field shared via the private hidden-bit identifiers. -/
  | internal (slice : Slice hidden size)

/-- Read literal bits with no independent guess at a referenced use. -/
@[expose] def FieldRef.read {outside hidden size : ℕ} (exterior : BitString outside)
    (guess : BitString hidden) : FieldRef outside hidden size → BitString size
  | .exterior f => f.read exterior
  | .internal f => f.read guess

variable {outside hidden : ℕ}

private def rectangle {r c : ℕ} (cell : Fin r → Fin c → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (r * c) =>
    let p := finProdFinEquiv.symm i
    cell p.1 p.2

private theorem rectangle_length {r c : ℕ} (cell : Fin r → Fin c → ℕ) :
    (rectangle cell).length = r * c := List.length_ofFn

private theorem product_offset {r c : ℕ} (i : Fin r) (j : Fin c) :
    (finProdFinEquiv (i, j)).val = c * i.val + j.val := by
  change _ + _ = _ + _
  ac_rfl

private theorem read_segment {r : ℕ} (before data suffix : List ℕ) (i : Fin data.length) :
    (Data.init (before ++ data ++ suffix) : Data r).mem (before.length + 1 + i.val) = data[i] := by
  rw [show before.length + 1 + i.val = (before.length + i.val) + 1 by omega, Data.init_mem_succ]
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left i.isLt, List.getElem?_eq_getElem i.isLt]
  rfl

private theorem read_ofFn {r n : ℕ} (before suffix : List ℕ) (f : Fin n → ℕ) (i : Fin n) :
    (Data.init (before ++ List.ofFn f ++ suffix) : Data r).mem (before.length + 1 + i.val) = f i :=
  (read_segment before (List.ofFn f) suffix (Fin.cast List.length_ofFn.symm i)).trans
    (by simp [List.getElem_ofFn])

private theorem rectangle_read {r rows cols : ℕ} (before suffix : List ℕ)
    (f : Fin rows → Fin cols → ℕ) (i : Fin rows) (j : Fin cols) :
    (Data.init (before ++ rectangle f ++ suffix) : Data r).mem
      (before.length + 1 + (cols * i.val + j.val)) = f i j := by
  rw [← product_offset i j]
  unfold rectangle
  simpa only [Equiv.symm_apply_apply] using
    (read_ofFn (r := r) before suffix
      (fun p : Fin (rows * cols) =>
        let pos := finProdFinEquiv.symm p
        f pos.1 pos.2) (finProdFinEquiv (i, j)))

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end

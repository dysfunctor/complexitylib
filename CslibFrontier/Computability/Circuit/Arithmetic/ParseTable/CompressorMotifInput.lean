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

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end

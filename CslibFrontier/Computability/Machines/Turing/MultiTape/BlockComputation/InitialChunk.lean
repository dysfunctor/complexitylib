/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native packed chunks of the initial block source

Only the success tag and initial finite control may contain nonzero bits in the initial label.
Reading a requested numeric chunk of this fixed prefix therefore avoids allocating the runtime
blank windows or a padded label. Chunk width and index remain binary runtime inputs.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.InitialChunk

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k s : ℕ} {Q : Type}

/-- The initial label's potentially nonzero prefix; the remaining head/window bits are zero. -/
@[expose] def headerWord (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : List Bool :=
  true :: List.ofFn (Encoding.encodeState e (some M.q₀))

/-- Binary requested chunk width and index. -/
structure Args where
  /-- Requested chunk width in bits. -/
  chunkWidth : ℕ
  /-- Requested chunk index. -/
  chunk : ℕ
  deriving @[expose] DecidableEq

/-- Binary encoding of `(chunkWidth, chunk)`: both requested chunk coordinates are encoded as
binary naturals (`encNat`), with `chunkWidth` framed. -/
enc_structure encArgs : Args where
  chunkWidth : encNat, chunk : encNat

/-- Read an initial-source chunk without constructing the label's blank suffix. -/
@[expose] def chunk (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (a : Args) : ℕ :=
  Encoding.NativeDecode.readNat (headerWord M e) (a.chunk * a.chunkWidth) a.chunkWidth

/-- The fixed control prefix is part of the machine; runtime chunk metadata pays only its
actual binary digits. A large binary chunk width does not allocate its numeric magnitude. -/
theorem chunk_inSpace (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (chunk M e) encArgs encNat (fun a => (encArgs a).length) :=
  budget_comp_linear Encoding.NativeDecode.readNat_inSpace
    (f := fun a : Args => (headerWord M e, a.chunk * a.chunkWidth, a.chunkWidth)) (by space)

end Turing.MultiTapePTM.BlockComputation.InitialChunk

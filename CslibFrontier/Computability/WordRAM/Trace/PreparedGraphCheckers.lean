/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.ProcessorPinBaseline
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord

/-!
# Native checker baselines and live truth tables in one physical rectangle

The native frame builder first writes the signed description and false
padding. The canonical graph pin pass then writes every live record in place.
The exact record addresses delimit which cells change from the initialized
framing and which retain their header, padding or incidence baseline.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Prepared

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- Consecutive work regions for the signed prefix, the graph opcodes and packed pin words. -/
structure Layout where
  /-- Scratch base for the native literal signed description. -/
  headerSource : ℕ
  /-- Original De Morgan gate operation words. -/
  gateSource : ℕ
  /-- Reserved canonical vertex opcode tape. -/
  tagBase : ℕ
  /-- Beginning of the checker word rectangle. -/
  wordBase : ℕ
  /-- Size of a checker word. -/
  width : ℕ

variable {n o : ℕ} (c : Circuit signature n o)

/-- Number of live checker records of the canonical graph. -/
def vertices (L : Layout) : ℕ := (TagTape.circuitLayout c L.gateSource L.tagBase).count

/-- Number of physical checker words reserved for all live records. -/
def words (L : Layout) : ℕ := vertices c L ⌈/⌉ (L.width / 24)

private abbrev framesBank : Fin 16 ↪ Fin 65 := Fin.castAddEmb 49
private abbrev pinBank : Fin 49 ↪ Fin 65 := Fin.natAddEmb 16

private theorem disjoint (i : Fin 16) (j : Fin 49) : framesBank i ≠ pinBank j := by
  intro he
  have hv := congrArg Fin.val he
  change i.val = 16 + j.val at hv
  omega

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins.Prepared

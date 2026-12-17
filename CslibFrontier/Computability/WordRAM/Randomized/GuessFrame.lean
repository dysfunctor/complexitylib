/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Binary choices in a framed public input

A precompiled template contains literal words and positions filled by the
public binary choices. One physical bit word is written for each position,
and the native length word is written at the beginning of the frame.
-/

@[expose] public section

namespace Cslib.WordRAM.GuessFrame

open Cslib.Probability

/-- Sources for one physical word in the frame. -/
inductive Pin where
  /-- A known bit from the framing or shared advice. -/
  | literal (b : Bool)
  /-- One native binary choice. -/
  | choose
  /-- Copy a word at the caller's given address. -/
  | read (addr : ℕ)
  deriving DecidableEq

/-- Number of binary choices in the fixed template. -/
def choiceCount (pins : List Pin) : ℕ := (pins.filter (· == .choose)).length

/-- The exact memory law, with one independent binary choice for each empty pin. -/
noncomputable def memoryLaw :
    List Pin → (ℕ → ℕ) → ℕ → PMF (ℕ → ℕ)
  | [], m, _ => PMF.pure m
  | .literal b :: pins, m, addr => memoryLaw pins (Function.update m addr b.toNat) (addr + 1)
  | .read src :: pins, m, addr => memoryLaw pins (Function.update m addr (m src)) (addr + 1)
  | .choose :: pins, m, addr =>
    (PMF.uniformOfFintype (Fin 2)).bind fun b =>
      memoryLaw pins (Function.update m addr b.val) (addr + 1)

end Cslib.WordRAM.GuessFrame

end

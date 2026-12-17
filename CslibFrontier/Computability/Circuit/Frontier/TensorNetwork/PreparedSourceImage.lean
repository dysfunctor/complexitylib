/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Construct the source-word image of one fixed recursive choice

The exact prepared bit words determine the widths, contiguous source slots
and the corresponding gather rows. The actual original-factor assignments
and map keys and values remain available through the same fixed choice.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Finset Cslib.WordRAM SixPartyLayout.NativeMotifInput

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

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

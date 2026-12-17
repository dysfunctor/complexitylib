/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork

/-!
# The fixed native frame for an actual shrinking grid entry

Supply references address the selector header and payload as one word. The
native target reference addresses the zero-padded old exterior argument in
copy order. These exact words make the fixed frame select the scalar entries
in the actual grid map, including rejection for a malformed selector.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Cslib.WordRAM Finset SixPartyLayout
open NativeMotifInput

variable {K : Type} (S : ShrinkGrid K) {u outside hidden : ℕ}
  (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
  (fits : ∀ p, targetWidth old p ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p)
  (payload : PayloadVector u (S.shape z).bound) (p : Party)

/-- The actual target slices of the map, packed in the native copy-major order. -/
def frameTarget (x : BitString (targetWidth old p)) :
    BitString (u * targetWidth (fun e => S.power * (z e).val) p) :=
  fun i =>
    let j := finProdFinEquiv.symm i
    sliceFields (fun _ : Fin u => targetWidth (fun e => S.power * (z e).val) p)
      (BitString.zeroExtend x) j.1 j.2

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

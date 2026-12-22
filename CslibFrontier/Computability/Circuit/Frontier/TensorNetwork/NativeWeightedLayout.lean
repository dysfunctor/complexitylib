/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder

/-!
# Reading the layout of a selected weighted term in physical motif order

The row number is the bundle number followed by the source-relative CD slot. Numbering
the same selected supply widths in this order preserves their total retained energy.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRoot
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationInput

/-!
# Bootstrap the first shrinking stage on the actual butterfly

The incoming network is the padded physical butterfly. Its width and route arrays are
written before graph extraction, coloring and labeling. The resulting memory meets every
input requirement of the selected first shrinking stage and keeps the input prefix intact.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep ForbiddenRows PlacementTable NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Widths, routes and graph workspace occupy three consecutive public intervals. -/
def rootBase (h d wb : ℕ) := wb + h * d * 2 ^ h + h * d * 2 ^ h

/-- The public register image also initializes route extraction and the two label passes. -/
def rootInitial (h j r port wb : ℕ) (mem : ℕ → ℕ) :=
  let rb := wb + h * 2 ^ j * 2 ^ h
  NativeNextLabels.routeInitial (initial h (2 ^ j) port wb rb mem) h j r rb (rootBase h (2 ^ j) wb)

/-- Width and routing initialization followed by graph preparation at the fixed starting degree. -/
def rootCode (j : ℕ) := NativeNextLabels.afterRoute code j

/-- The initial butterfly needs one dense arc scan and a graph initialization pass. -/
def rootTime (h j : ℕ) := (26 * (h * 2 ^ j * 2 ^ h) + 2) + nextGraphTime h j

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

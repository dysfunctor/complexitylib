/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationRecords

/-!
# Joint bounds for the local contractions of binary compression

The same weighted summands carry their physical vertex owners, intermediate
fields, symbolic map entries, and recursive record counts. A single block
amplification controls all the local resources.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compressor.KernelWidthHistory

end Cslib.Circuits.Frontier.Compressor.KernelWidthHistory

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Compressor Finset

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Common block amplification for vertex records, widths and parameter degrees. -/
def contractionGrowth := max B.recordGrowth B.kernelGrowth

variable [Field K]

variable [DecidableEq D]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

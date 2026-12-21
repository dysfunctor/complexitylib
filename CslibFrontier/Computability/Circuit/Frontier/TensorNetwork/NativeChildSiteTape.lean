/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSourceRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Foundations.Data.BitString.FieldTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords

/-!
# Produce the complete child input tape for one numbered site

Each site's oriented half-edge sources are independent of its neighbors' sources.
Absolute edge offsets and the routed incidences determine the only copied fields.
The off-incidence words in the site's tape are zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeChildSiteTape

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable

variable {K : Type} {n d r : ℕ} {B : Level n d r} (M : B.Network K)
  (v : NumberedPosition n r)

local notation "Arcs" => n * d * 2 ^ r

/-- The canonical child tape has one field per actual numbered departing arc. -/
@[expose] def tape : BitString.FieldTape (Arc n d r) Arcs :=
  ⟨arcNumber n d r, M.width⟩

-- Match the three native register banks with the checked component initializers.

-- Normalize the two native banks after the descriptor phases.

end NativeChildSiteTape
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

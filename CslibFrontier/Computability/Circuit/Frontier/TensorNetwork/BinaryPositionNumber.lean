/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable

/-!
# Physical position numbers

Number vertex and lane pairs in base-major order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- The storage index for a vertex is its base followed by the binary lane. -/
@[expose] def positionNumber (n r : ℕ) : Fin n × BitString r ≃ Fin (n * 2 ^ r) :=
  ((Equiv.refl (Fin n)).prodCongr (BitString.equivFin r)).trans finProdFinEquiv

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGuessBits
public import CslibFrontier.Computability.WordRAM.PackedFieldStream

/-!
# Read fixed-length private bit tapes into their numbered word slots

The binary tape consumed by the guess decoder is also the literal input of the native packer.
Each field has exactly the orientation used by the decoder.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

open WordRAM

theorem bitFields_apply {Q : Type} {count b : ℕ} (order : Q ≃ Fin count)
    (values : Q → Fin (2 ^ b)) (i : Fin count) (j : Fin b) :
    bitFields order b values (finProdFinEquiv (i, j)) =
      (BitString.equivFin b).symm (values (order.symm i)) j := by
  simp [bitFields]

end Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

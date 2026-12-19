/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativePaidPadding
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteTape

/-! # The terminal assignment on a received tape of public length

Every path of a vertex receives a tape of the same public length. The terminal assignment of
one path is packed in the first cells of that tape; the remaining cells are padding. The
assignment read from a tape depends only on those first cells, and the canonically padded
tapes are in bijection with the assignments.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeHistoryLiteralWindow

open Circuits.Frontier.ShrinkPacking.BinaryLane
open Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Circuits.Frontier.ShrinkPacking.Geometry
open Circuits.Frontier.ShrinkPacking.WidthNetwork

variable {K : Type} {nodes degree lanes : ℕ} {F : Level nodes degree lanes}
  (M : F.Network K)

/-- The terminal assignment packed in the first cells of a received tape. -/
@[expose] def receivedAssignment {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) (received : BitString size) :
    (e : Arc nodes degree lanes) → BitString (M.width e) :=
  (NativeChildSiteTape.tape M).pack.symm fun i => received (Fin.castLE fits i)

/-- Packing the assignment of a received tape gives back the first cells of the tape. -/
theorem pack_receivedAssignment {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) (received : BitString size) :
    (NativeChildSiteTape.tape M).pack (receivedAssignment M fits received) =
      fun i => received (Fin.castLE fits i) :=
  (NativeChildSiteTape.tape M).pack.apply_symm_apply _

/-- Received tapes with a zero tail are in bijection with terminal assignments. -/
theorem receivedAssignment_bijective {size : ℕ}
    (fits : (NativeChildSiteTape.tape M).extent ≤ size) :
    Function.Bijective fun word : {word : BitString size // ∀ i : Fin size,
      (NativeChildSiteTape.tape M).extent ≤ i.val → word i = false} =>
        receivedAssignment M fits word.val :=
  ((NativePaidPadding.paddedEquiv fits).symm.trans (NativeChildSiteTape.tape M).pack.symm).bijective

end Cslib.Circuits.Arithmetic.ParseTable.NativeHistoryLiteralWindow

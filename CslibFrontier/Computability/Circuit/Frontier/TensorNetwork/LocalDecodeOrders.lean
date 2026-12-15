/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftStageOrders

/-!
# The local decoder in canonical and lane-invariant stage orders

The generic decoder in `LocalDecodeIteration` works for arbitrary stage orders.
Its canonical head agrees definitionally with `BlockTables.localHead`. In the
lane-invariant orders `laneOrders base`, the same theorem computes the recipe of
each decoded summand on the union halo.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace BinaryLane

open Recipe NativeOwnerSchedule PlacementTable.NativeBlock
open SixPartyLayout.NativeShrinkLookupBatch

namespace BlockTables

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

section Family

variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

/-- In the classical orders, the head is `BlockTables.localHead`. -/
theorem localHeadOf_canonicalOrders (x : Fin (T.outputBases k n) × BitString r) :
    localHeadOf canonicalOrders v e fixed bound x = localHead v e fixed bound x :=
  rfl

/-- **In the lane orders of base stage orders, the local decoder computes the local recipe of
every decoded summand.** -/
theorem extract_eq_decode_laneOrders (base : StageOrders)
    {t : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read t = some j)
    (x : Fin (T.outputBases k n) × BitString r) :
    ((decodedSelection v fixed j).extract (laneOrders base) x
        (decodedBank v fixed j x)).recipe =
      decodeRecipe (localHeadOf (laneOrders base) v e fixed bound x)
        (layoutBits (paths j).layouts) (List.ofFn (t ∘ unionEmbedding v e L Wd x)) :=
  extract_eq_decode_of_orders (laneOrders base) v e fixed bound hj x

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking

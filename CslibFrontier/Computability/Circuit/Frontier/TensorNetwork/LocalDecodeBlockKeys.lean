/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords

/-!
# The keys of the leaves of a selected block

A selected iteration at a terminal position reads two kinds of numbers that depend on the guess:
the words of the charged iteration tape, and the widths of numbered arcs at the stages of its
blocks. A *halo quantity* (`BlockTables.HaloQuantity`) is one of these numbers.

The bundle of a block selection at a restored position (`BlockTables.BlockSelection.bundle`) is
the refresh stage, followed by the bundle of the selected shrinking history at the unique
pre-refresh position below it. The refresh stage data is read off its *refresh keys*
(`BlockTables.refreshKeys`): the pre-refresh widths of the old darts of the region of its port,
and the raw refresh indices of that region. The keys of every leaf of the block bundle
(`BlockTables.blockKeys`) are the refresh keys for the refresh stage, and the keys of the
shrinking summand (`SelectedShrinks.keysAt`) for the leaves below it. Two selections of one block
have matching bundles at every restored position (`BlockTables.BlockSelection.bundle_match`).

## Main definitions

* `BlockTables.HaloQuantity`: a word of the iteration tape, or the width of a numbered arc at a
  stage; `BlockTables.shrinkQuantity` embeds the quantities of the first shrinking summand.
* `BlockTables.refreshKeys`: the keys of the refresh stage data at a restored position.
* `BlockTables.blockKeys`: the keys of the leaves of a block bundle, by path.

## Main results

* `BlockTables.forall_refreshKeys`: a property holds on the refresh keys exactly when it holds on
  the pre-refresh widths of the old darts of the region and on its refresh words.
* `BlockTables.BlockSelection.bundle_match`: two selections of one block have matching bundles.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PortRefresh RotationMap

namespace BlockTables

/-! ### Halo quantities -/

section Quantity

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- **A halo quantity**: a word of the charged iteration tape, or the width of the arc numbered
`a` at stage `(b, s)`, the level after `s` shrinking steps of block `b`. -/
inductive HaloQuantity (r k n : ℕ) where
  /-- A word of the iteration tape. -/
  | word (q : T.IterationWord r k n)
  /-- The width of the arc numbered `a` at stage `(b, s)`. -/
  | width (b s a : ℕ)

variable {T}

/-- A halo quantity of the remaining blocks, as a quantity with one more block. -/
@[expose] def HaloQuantity.lift {r k n : ℕ} :
    T.HaloQuantity r k (T.nextBases n) → T.HaloQuantity r (k + 1) n
  | .word q => .word (.inr q)
  | .width b s a => .width (b + 1) s a

open PlacementTable.NativeBlock in
/-- A quantity of the shrinking summand of the first block, as a halo quantity: a width at stage
`(0, s)`, or a column of a shrinking row, as a word of the first block. -/
@[expose] def shrinkQuantity (T : BlockTables K D) {r k n : ℕ} :
    ShrinkVertexHistory.StageQuantity T.port (T.inputLanes r k) T.degrees n →
      T.HaloQuantity r (k + 1) n
  | .inl p => .width 0 p.1 p.2
  | .inr p => .word (.inl (shrinkWord T (T.inputLanes r k) n p.1 p.2))

end Quantity

/-! ### Refresh keys -/

section Refresh

open PlacementTable.NativeBlock RefreshNumbering ShrinkVertexStep

variable {K D : Type} [Fintype D] {B : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  {r k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  (block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A)
  (v : NumberedPosition (B.nextBases n) (B.inputLanes r k))

/-- The pre-refresh region of the port of the restored position `v`. -/
local notation "region" =>
  Prod.fst (Equiv.symm (Numbering.nodes (output (BlockVertexHistory.middle block) B.graph hn nl
    B.slots)) v)

/-- **The keys of the refresh stage data** of a block at a restored position: the pre-refresh
widths of the old darts of the region of its port, and the raw refresh indices of that region,
one word for each port and direction. -/
noncomputable def refreshKeys : List (B.HaloQuantity r (k + 1) n) :=
  (arcNums (incidentArcs block.middle {region})).map (.width 0 B.degrees.length) ++
    (Finset.univ : Finset (Fin (2 ^ B.port) × D)).toList.map fun q =>
      .word (.inl (refreshWord B e (B.inputLanes r k) n (region) q.1 q.2))

variable {block v} in
/-- A property holds on the refresh keys exactly when it holds on the pre-refresh width of each
old dart of the region and on the refresh word of the region at each port and direction. -/
theorem forall_refreshKeys {P : B.HaloQuantity r (k + 1) n → Prop} :
    (∀ q ∈ refreshKeys e block v, P q) ↔
      (∀ a ∈ incidentArcs block.middle {region},
        P (.width 0 B.degrees.length (arcNumber _ _ _ a))) ∧
      ∀ p d, P (.word (.inl (refreshWord B e (B.inputLanes r k) n (region) p d))) := by
  simp only [refreshKeys, arcNums, List.forall_mem_append, List.forall_mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, forall_const, Prod.forall]

end Refresh

/-! ### Block keys -/

section Keys

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] {B : BlockTables K D}
  (e : D ≃ Fin (Fintype.card D)) {r k n m : ℕ}
  {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  {block : BlockVertexHistory B.graph hn nl B.slots B.degrees L A}

/-- **The keys of the leaves of a block bundle**, by path: the refresh keys at the refresh stage,
and the keys of the shrinking summand at the unique pre-refresh position below, read in banks
into `scalar`. -/
@[expose] noncomputable def blockKeys (orders : StageOrders) (scalar : Fin m → K)
    {input : L.Network K} {middle : block.middle.Network K}
    {tape : PayloadTape (guessRows B.port (B.inputLanes r k) B.degrees n)}
    (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input middle
      tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (v : NumberedPosition (B.nextBases n) (B.inputLanes r k)) :
    List ℕ → List (B.HaloQuantity r (k + 1) n)
  | [] => []
  | 0 :: _ => refreshKeys e block v
  | (_ + 1) :: q => (shrinking.keysAt orders scalar old ord
      ((vertices (beforeRefresh B.degrees n) B.port (B.inputLanes r k)).symm v) q).map
      (shrinkQuantity B)

end Keys

/-! ### Two selections of one block -/

section Match

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix m : ℕ} {scalar : Fin m → K}
  {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}

/-- **Two selections of one block have matching bundles** at every restored position, in any
banks. -/
theorem BlockSelection.bundle_match (orders : StageOrders)
    (choice : B.BlockSelection valid block input output)
    (choice' : B.BlockSelection valid block input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix block.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix block.shrinking input' choice'.middle
      choice'.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank v scalar) :
    Bundle.Match (choice.bundle orders shrinking old ord v bank)
      (choice'.bundle orders shrinking' old ord v bank') := by
  rcases block with ⟨middle, shrink, rfl⟩
  unfold BlockSelection.bundle
  exact Bundle.Match.ofHEq_left _ _ _ _ fun _ => Bundle.Match.ofHEq_right _ _ _ _ fun _ =>
    Bundle.Match.append _ _ (Bundle.Match.rekey _ _ _ (leafBundle_match _ _ _ _ _ _ _ _ _ _ _))
      fun w => SelectedShrinks.bundle_match orders shrinking shrinking' old ord w.val _ _

end Match

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

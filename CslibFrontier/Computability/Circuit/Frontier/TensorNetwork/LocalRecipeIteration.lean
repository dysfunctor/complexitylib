/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedBlocksPrepared

/-!
# The local recipe of a whole selected iteration

The prepared contraction of a selected iteration (`SelectedBlocks.prepared`) is assembled from
shrinking stages and refreshes by `PreparedContraction.rekey`, `PreparedContraction.append` and
`PreparedContraction.identity`. Following the same recursion, this file builds a bundle
(`Recipe.Bundle`): plain local data whose recipe represents the contraction at a terminal
position, for any scalar bank of the contraction.

The layout depends on orders of the stage-local objects: a `StageOrders` chooses the orders of
one shrinking stage (`ShrinkVertexStep.ShrinkOrders`) and of one refresh
(`RefreshNumbering.RefreshOrders`) at every position. All other orders are then explicit:

* the addresses of a record family are numbered by `AddrOrder`, recursively: the immediate
  records of a stage first (in the stage order), then the old addresses of each owner (in the
  owner order of the stage), see `ShrinkVertexStep.addrOrder`, `BlockVertexHistory.addrOrder`;
* a composite numbers its addresses as its upper stage does (`Bundle.append`); in particular the
  bundle of a whole selection numbers the terminal records by the address order built
  recursively above;
* owners of a composite are numbered lexicographically (`Bundle.appendOwners`).

## Main definitions

* `BinaryLane.AddrOrder`: an order of the addresses of a record family at every position, and
  `AddrOrder.original` for the original records.
* `BinaryLane.StageOrders`: the stage-local orders.
* `ShrinkVertexStep.addrOrder`, `ShrinkVertexHistory.addrOrder`, `BlockVertexHistory.addrOrder`:
  the address orders of the terminal records of a stage, a shrinking history and a block.
* `NativeOwnerSchedule.SelectedShrinks.bundle`, `BlockTables.BlockSelection.bundle`,
  `NativeOwnerSchedule.SelectedBlocks.bundle`: the bundles of a selected shrinking history, a
  block selection and a selected iteration.
* `NativeOwnerSchedule.SelectedBlocks.extract`: the local data of a selected iteration at a
  terminal position.

This file contains definitions only. The first property of each bundle is built into its type:
a `Recipe.Bundle` carries the proof `Recipe.Bundle.rep` that its recipe represents the prepared
contraction at the position (`Recipe.Represents`), for the given scalar bank.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap

/-- An order of the addresses of a record family at every position. -/
structure AddrOrder {V : Type} (R : RecordFamily V) where
  /-- The number of addresses at each position. -/
  count : V → ℕ
  /-- The order of the addresses at each position. -/
  order : ∀ v, R.Address v ≃ Fin (count v)

/-- The order of the original records: one address at every position. -/
@[expose] def AddrOrder.original (V : Type) : AddrOrder (RecordFamily.original V) where
  count _ := 1
  order _ := Equiv.ofUnique Unit (Fin 1)

/-- The stage-local orders of every shrinking stage and every refresh at every position. -/
structure StageOrders where
  /-- The orders of a shrinking stage at a position. -/
  shrink : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r), step.ShrinkOrders v
  /-- The orders of a refresh at a restored position. -/
  refresh : ∀ {D : Type} [Finite D] {n p r : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (pad : ℕ)
    (v : Fin (n * 2 ^ p) × BitString r), RefreshNumbering.RefreshOrders ports pad v

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The addresses of a shrinking stage: its immediate records in the stage order, then the old
addresses of each old tensor of the fiber, in the owner order of the stage. -/
@[expose] def addrOrder (O : ∀ v, step.ShrinkOrders v)
    {old : RecordFamily (NumberedPosition n (shrinkBits j r))} (ord : AddrOrder old) :
    AddrOrder (step.terminalRecords old) where
  count v := (O v).count + ∑ i : Fin (O v).ownerCount, ord.count ((O v).owners.symm i).val
  order v := (Equiv.sumCongr (O v).order
    (((Equiv.sigmaCongrRight fun u : {u // step.place u = v} => ord.order u.val).trans
      (Equiv.sigmaCongrLeft' (O v).owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- The addresses at the end of a shrinking history, stage after stage. -/
@[expose] def addrOrder (orders : StageOrders) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    (hist : ShrinkVertexHistory port suffix js A C) →
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))} → AddrOrder old →
    AddrOrder (hist.terminalRecords old)
  | [], _, _, _, .nil _, _, ord => ord
  | _ :: _, _, _, _, .cons step rest, _, ord =>
    addrOrder orders rest (step.addrOrder (orders.shrink step) ord)

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}

/-- The addresses of a block: the refresh records in the refresh order, then the addresses of
the unique pre-refresh position. -/
@[expose] def addrOrder (orders : StageOrders)
    (history : BlockVertexHistory ports hn nl slots js A F)
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))} (ord : AddrOrder old) :
    AddrOrder (history.terminalRecords old) :=
  haveI : Finite D := Finite.of_injective (fun i => slots (.inr (.inl i)))
    fun _ _ h => Sum.inl.inj (Sum.inr.inj (slots.injective h))
  { count v := (orders.refresh ports pad v).count + (history.shrinking.addrOrder orders ord).count
      ((RefreshNumbering.vertices _ _ _).symm v)
    order v := (Equiv.sumCongr (orders.refresh ports pad v).order
      ((history.shrinking.addrOrder orders ord).order
        ((RefreshNumbering.vertices _ _ _).symm v))).trans
      finSumFinEquiv }

end BlockVertexHistory

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ} {k : ℕ}
  {scalar : Fin k → K}

/-- **The bundle of a selected shrinking history** at a position of its last level, for any
address order of the record family at its first level and any scalar bank. -/
@[expose] noncomputable def bundle (orders : StageOrders) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    (selection : SelectedShrinks S port suffix hist N M words) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) → (ord : AddrOrder old) →
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    (bank : (selection.prepared old).ScalarBank v scalar) →
    Bundle (selection.prepared old) v bank (fun bits => levelRec C v bits)
      (fun u bits => levelRec A u.val bits)
  | [], _, A, _, _, _, _, _, .nil .., old, ord, v, bank =>
    Bundle.identity old.Address v bank (ord.order v) (length_levelRec A v)
      (fun u _ => by obtain ⟨u, rfl⟩ := u; rfl)
  | _ :: _, _, _, _, _, N, _, _, .cons (step := step) term _ _ grid _ later, old, ord, v, bank =>
    let earlier := step.addrOrder (orders.shrink step) ord
    Bundle.append bank (bundle orders later (step.terminalRecords old) earlier v bank.upper)
      fun mid => Bundle.rekey _ _ (earlier.order mid.val)
        (step.leafBundle N term mid.val grid (orders.shrink step mid.val)
          (bank.lower mid).unrekey)
termination_by structural selection => selection

end NativeOwnerSchedule.SelectedShrinks

namespace BlockTables.BlockSelection

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ} {k : ℕ} {scalar : Fin k → K}

/-- **The bundle of a block selection** at a restored position, for any address order of the
record family before the block and any scalar bank: the bundle of the refresh, rekeyed to the
block's addresses, appended to the bundles of the selected shrinking history, transported to
the selection's output network. -/
@[expose] noncomputable def bundle (orders : StageOrders)
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar) :
    Bundle (choice.prepared shrinking old) v bank (fun bits => levelRec F v bits)
      (fun u bits => levelRec A u.val bits) :=
  match F, history, output, choice, shrinking, bank with
  | _, ⟨middle, shrink, rfl⟩, _, choice, shrinking, _ =>
    Bundle.ofHEq (eq_of_heq choice.output).symm (prepared_heq choice shrinking old)
      (fun _ bits => levelRec _ v bits) fun bank =>
        Bundle.append bank
          (Bundle.rekey _ _
            ((BlockVertexHistory.addrOrder orders ⟨middle, shrink, rfl⟩ ord).order v)
            (leafBundle middle choice.middle B.graph valid.portOrder valid.loopless B.slots v
              choice.term (orders.refresh B.graph _ v) bank.upper.unrekey))
          fun mid => shrinking.bundle orders old ord mid.val (bank.lower mid)

end BlockTables.BlockSelection

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} {k : ℕ} {scalar : Fin k → K}

/-- **The bundle of a selected iteration** at a terminal position, for any address order of
the record family at its input level and any scalar bank: its recipe represents the prepared
contraction of the selection there. -/
@[expose] noncomputable def bundle (orders : StageOrders) :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} →
    (selection : SelectedBlocks valid r history input output tape) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) → (ord : AddrOrder old) →
    (v : NumberedPosition (B.outputBases t n) r) →
    (bank : (selection.prepared old).ScalarBank v scalar) →
    Bundle (selection.prepared old) v bank (fun bits => levelRec F v bits)
      (fun u bits => levelRec A u.val bits)
  | 0, _, A, _, _, _, _, _, .nil .., old, ord, v, bank =>
    Bundle.identity old.Address v bank (ord.order v) (length_levelRec A v)
      (fun w _ => by obtain ⟨w, rfl⟩ := w; rfl)
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) choice _ shrinking later, old, ord, v,
      bank =>
    Bundle.append bank
      (bundle orders later (block.terminalRecords old) (block.addrOrder orders ord) v bank.upper)
      fun mid => choice.bundle orders shrinking old ord mid.val (bank.lower mid)
termination_by structural selection => selection

variable {t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n}

/-- **The local data of a selected iteration** at a terminal position, from the original
records, the stage orders and a scalar bank. -/
@[expose] noncomputable def extract (orders : StageOrders)
    (selection : SelectedBlocks valid r history input output tape)
    (v : NumberedPosition (B.outputBases t n) r)
    (bank : (selection.prepared (RecordFamily.original _)).ScalarBank v scalar) : LocalData :=
  (selection.bundle orders _ (AddrOrder.original _) v bank).data

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

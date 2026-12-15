/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundle
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalIteration

/-!
# The local recipe of the whole selected iteration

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
* the order of the addresses of a composite is that of its upper stage (`Bundle.append`), and so
  is the address order of the record family at the top of the recursion;
* owners of a composite are numbered lexicographically (`Bundle.appendOwners`).

## Main definitions

* `BinaryLane.AddrOrder`: an order of the addresses of a record family at every position.
* `BinaryLane.StageOrders`: the stage-local orders.
* `SelectedShrinks.bundle`, `BlockSelection.bundle`, `SelectedBlocks.bundle`: the bundles.
* `SelectedBlocks.extract`: the local data of a selected iteration at a terminal position.

## Main results

* `SelectedBlocks.represents_recipeOfData`: the recipe of the extracted data represents the
  prepared contraction of the selected iteration at the terminal position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap

/-- An order of the addresses of a record family at every position. -/
structure AddrOrder {V : Type} (R : RecordFamily V) where
  /-- The number of addresses at each position. -/
  count : V → ℕ
  /-- The order of the addresses at each position. -/
  order : ∀ v, R.Address v ≃ Fin (count v)

/-- The single original address. -/
def AddrOrder.original (V : Type) : AddrOrder (RecordFamily.original V) where
  count _ := 1
  order _ := Equiv.ofUnique Unit (Fin 1)

/-- The stage-local orders of every shrinking stage and every refresh at every position. -/
structure StageOrders where
  /-- The orders of a shrinking stage at a position. -/
  shrink : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r), step.ShrinkOrders v
  /-- The orders of a refresh at a restored position. -/
  refresh : ∀ {D : Type} [Fintype D] {n p r : ℕ} (ports : RotationMap (Fin (2 ^ p)) D) (pad : ℕ)
    (v : Fin (n * 2 ^ p) × BitString r), RefreshNumbering.RefreshOrders ports pad v

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The addresses of a shrinking stage: its immediate records in the stage order, then the old
addresses of each old tensor of the fiber, in the owner order of the stage. -/
def addrOrder (O : ∀ v, step.ShrinkOrders v)
    {old : RecordFamily (NumberedPosition n (shrinkBits j r))} (ord : AddrOrder old) :
    AddrOrder (step.terminalRecords old) where
  count v := (O v).count + ∑ i : Fin (O v).ownerCount, ord.count ((O v).owners.symm i).val
  order v := (Equiv.sumCongr (O v).order
    (((Equiv.sigmaCongrRight fun u : {u // step.place u = v} => ord.order u.val).trans
      (Equiv.sigmaCongrLeft' (O v).owners)).trans finSigmaFinEquiv)).trans finSumFinEquiv

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  {k : ℕ} {scalar : Fin k → K}

/-- The bundle of one shrinking stage at a position. -/
noncomputable def leafBundle (bank : (step.preparedTerm N term S grid).ScalarBank v scalar) :
    Bundle (step.preparedTerm N term S grid) v bank (fun bits => levelRec B v bits)
      (fun u bits => levelRec A u.val bits) :=
  ⟨.shrink (step.shrinkData N term S grid v O bank), _, _,
    step.shrinkRepresents N term S grid v O bank⟩

end ShrinkVertexStep

namespace RefreshNumbering

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r)
  (term : (plan L N).PortTerm (G := ports) (K := K)) (O : RefreshOrders ports pad v)
  {k : ℕ} {scalar : Fin k → K}

/-- The bundle of one refresh at a restored position. -/
noncomputable def leafBundle
    (bank : (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).ScalarBank v scalar) :
    Bundle (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v bank
      (fun bits => levelRec (L.refresh ports hn nl slots) v bits)
      (fun u bits => levelRec L u.val bits) :=
  ⟨.refresh (refreshData L N ports hn nl slots v term O bank), _, _,
    refreshRepresents L N ports hn nl slots v term O bank⟩

end RefreshNumbering

namespace ShrinkVertexHistory

/-- The addresses at the end of a shrinking history, stage after stage. -/
def addrOrder (orders : StageOrders) {port suffix : ℕ} :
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

variable {D : Type} [Fintype D] {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}

/-- The addresses of a block: the refresh records in the refresh order, then the addresses of
the unique pre-refresh position. -/
def addrOrder (orders : StageOrders) (history : BlockVertexHistory ports hn nl slots js A F)
    {old : RecordFamily (NumberedPosition n (laneBits port suffix js))} (ord : AddrOrder old) :
    AddrOrder (history.terminalRecords old) where
  count v := (orders.refresh ports pad v).count + (history.shrinking.addrOrder orders ord).count
    ((RefreshNumbering.vertices history.middle ports hn nl slots).symm v)
  order v := (Equiv.sumCongr (orders.refresh ports pad v).order
    ((history.shrinking.addrOrder orders ord).order
      ((RefreshNumbering.vertices history.middle ports hn nl slots).symm v))).trans
    finSumFinEquiv

end BlockVertexHistory

namespace BlockTables.VertexIteration

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The addresses at the end of a selected iteration, block after block. -/
def addrOrder (orders : StageOrders) {r : ℕ} :
    {t n : ℕ} → {L : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → (history : VertexIteration B r t L F) →
    {old : RecordFamily (NumberedPosition n (B.inputLanes r t))} → AddrOrder old →
    AddrOrder (history.terminalRecords old)
  | 0, _, _, _, .nil _, _, ord => ord
  | _ + 1, _, _, _, .cons block rest, _, ord => addrOrder orders rest (block.addrOrder orders ord)

end BlockTables.VertexIteration

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ} {k : ℕ} {scalar : Fin k → K}

/-- **The bundle of a selected shrinking history** at a position of its last level, for any
address order of the record family at its first level and any scalar bank. -/
noncomputable def bundle (orders : StageOrders) :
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
  | _ :: _, _, _, _, _, N, _, _, .cons (step := step) (rest := rest) term _ _ grid _ later, old,
      ord, v, bank =>
    let earlier := step.addrOrder (orders.shrink step) ord
    Bundle.append bank (bundle orders later (step.terminalRecords old) earlier v bank.upper)
      fun mid => Bundle.rekey _ _ (earlier.order mid.val)
        (step.leafBundle N term S grid mid.val (orders.shrink step mid.val)
          (bank.lower mid).unrekey)
termination_by structural selection => selection

end NativeOwnerSchedule.SelectedShrinks

namespace BlockTables.BlockSelection

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ}
  {A : Level n B.degree (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) B.degree suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input : A.Network K} {output : F.Network K}
  {k : ℕ} {scalar : Fin k → K}

/-- **The bundle of a checked block** at a restored position, for any address order of the
record family before the block and any scalar bank. -/
noncomputable def bundle (orders : StageOrders)
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar) :
    Bundle (choice.prepared shrinking old) v bank (fun bits => levelRec F v bits)
      (fun u bits => levelRec A u.val bits) := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    refine Bundle.ofHEq (eq_of_heq choice.output).symm (prepared_heq choice shrinking old)
      (fun _ bits => levelRec _ v bits) fun bank => ?_
    exact Bundle.append bank
      (Bundle.rekey _ _ ((BlockVertexHistory.addrOrder orders ⟨middle, shrink, rfl⟩ ord).order v)
        (leafBundle middle choice.middle B.graph valid.portOrder valid.loopless B.slots v
          choice.term (orders.refresh B.graph _ v) bank.upper.unrekey))
      fun mid => shrinking.bundle orders old ord mid.val (bank.lower mid)

end BlockTables.BlockSelection

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} {k : ℕ} {scalar : Fin k → K}

/-- **The bundle of a selected iteration** at a terminal position, for any address order of
the record family at its input level and any scalar bank. -/
noncomputable def bundle (orders : StageOrders) :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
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

variable {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n}

/-- **The local data of a selected iteration** at a terminal position, from the original
records, the stage orders and a scalar bank. -/
noncomputable def extract (orders : StageOrders)
    (selection : SelectedBlocks valid r history input output tape)
    (v : NumberedPosition (B.outputBases t n) r)
    (bank : (selection.prepared (RecordFamily.original _)).ScalarBank v scalar) : LocalData :=
  (selection.bundle orders _ (AddrOrder.original _) v bank).data

/-- **The recipe of the whole selected iteration.** The recipe of the extracted local data
represents the prepared contraction of the selected iteration at the terminal position, on the
received bits of the terminal position and of the original positions, for any scalar bank. -/
theorem represents_recipeOfData (orders : StageOrders)
    (selection : SelectedBlocks valid r history input output tape)
    (v : NumberedPosition (B.outputBases t n) r)
    (bank : (selection.prepared (RecordFamily.original _)).ScalarBank v scalar) :
    ∃ R, recipeOfData (selection.extract orders v bank) = some R ∧
      ∃ (order : (history.terminalRecords (RecordFamily.original _)).Address v ≃
          Fin R.fields.length) (owners : {u // history.place u = v} ≃ Fin R.oldOut.length),
        Nonempty (Represents R (selection.prepared (RecordFamily.original _)) v bank
          (fun bits => levelRec F v bits) (fun u bits => levelRec A u.val bits) order owners) :=
  let b := selection.bundle orders _ (AddrOrder.original _) v bank
  ⟨b.data.recipe, rfl, b.order, b.owners, ⟨b.rep⟩⟩

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

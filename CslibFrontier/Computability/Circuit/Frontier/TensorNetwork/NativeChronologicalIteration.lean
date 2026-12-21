/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPositionNumber
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalHidden
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge

/-! # The prepared evaluator of the complete checked chronological iteration -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout BlockTables PortRefresh RefreshNumbering ShrinkVertexStep

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- Retain the actual admitted blocks, including the selected shrinking terms, from
the exact checked word. The intermediate network is the input of the next retained block. -/
inductive SelectedBlocks (valid : B.Valid) (r : ℕ) :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    VertexIteration B r t A F → A.Network K → F.Network K → B.IterationTape r t n → Type
  | nil {n : ℕ} {A : Level n B.degree r} (N : A.Network K) (tape : B.IterationTape r 0 n) :
      SelectedBlocks valid r (.nil A) N N tape
  | cons {t n : ℕ} {L : Level n B.degree (B.inputLanes r (t + 1))}
      {A : Level (B.nextBases n) B.degree (B.inputLanes r t)}
      {F : Level (B.outputBases t (B.nextBases n)) B.degree r}
      {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
      {rest : VertexIteration B r t A F}
      {input : L.Network K} {mid : A.Network K} {output : F.Network K}
      {tape : B.IterationTape r (t + 1) n}
      (choice : B.BlockSelection valid block input mid)
      (words : choice.words B = tape.1)
      (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r t)
        block.shrinking input choice.middle choice.tape)
      (later : SelectedBlocks valid r rest mid output tape.2) :
      SelectedBlocks valid r (.cons block rest) input output tape

namespace SelectedBlocks

variable {valid : B.Valid} {r : ℕ}

/-- Reconstruct the complete right-associated weighted iteration on precisely the selected
network at every boundary. -/
@[expose] noncomputable def prepared :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} → SelectedBlocks valid r history input output tape →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) →
    PreparedContraction input output history.place (history.terminalRecords old).Address
  | 0, _, _, _, _, N, _, _, .nil .., old => PreparedContraction.identity N old.Address
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _ shrinking later,
      old =>
    let prior := block.terminalRecords old
    let transfer := rest.recordTransfer prior
    (choice.prepared shrinking old).append (prepared later prior) transfer.embedAt transfer.recover
termination_by structural selection => selection


section Cons

variable {t n : ℕ} {L : Level n B.degree (B.inputLanes r (t + 1))}
  {A : Level (B.nextBases n) B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t (B.nextBases n)) B.degree r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r t A F}
  {input : L.Network K} {mid : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r (t + 1) n}
  (choice : B.BlockSelection valid block input mid)
  (words : choice.words B = tape.1)
  (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r t)
    block.shrinking input choice.middle choice.tape)
  (later : SelectedBlocks valid r rest mid output tape.2)
  (old : RecordFamily (NumberedPosition n (B.inputLanes r (t + 1))))
  (rows : ℕ → ℕ) (offset : ℕ) (v : NumberedPosition (B.outputBases t (B.nextBases n)) r)

local notation "Selection" => SelectedBlocks.cons (tape := tape) choice words shrinking later
local notation "Head" => choice.prepared shrinking old
local notation "Later" => later.prepared (block.terminalRecords old)
local notation "Ordinal" => positionNumber (B.outputBases t (B.nextBases n)) r v

end Cons

end SelectedBlocks
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

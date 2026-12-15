/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChronologicalHidden
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule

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

/-- Charge exactly the chosen shrinking slices and the half-wire fiber of each refresh. -/
@[expose] noncomputable def paidExtent :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} → SelectedBlocks valid r history input output tape →
    (ℕ → ℕ) → ℕ → Fin (B.outputBases t n * 2 ^ r) → ℕ
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _ => 0
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _ shrinking later,
      rows, offset, terminal =>
    let tail := iteration rest rows (offset + B.degrees.length)
    let before := NativeOwnerSchedule.Path.cons
      (Step.refresh block.middle B.graph valid.portOrder valid.loopless B.slots) tail
    shrinking.privateBits B.grid rows offset before terminal +
      refreshPrivateBits block.middle choice.middle B.graph valid.portOrder valid.loopless
        B.slots tail terminal +
      paidExtent later rows (offset + B.degrees.length) terminal
termination_by structural selection => selection

/-- Recover the actual selected blocks and their exact charge from the accepted word. -/
theorem of_exact {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r}
    {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r t n} {v : Fin (B.outputBases t n * 2 ^ r)}
    {rows : ℕ → ℕ} {offset extent : ℕ}
    (h : ExactPrivateBits valid r rows history input output tape v offset extent) :
    ∃ selection : SelectedBlocks valid r history input output tape,
      selection.paidExtent rows offset v = extent := by
  induction history generalizing offset extent with
  | nil =>
    obtain ⟨same, bits⟩ := h
    subst output
    exact ⟨.nil input tape, bits.symm⟩
  | cons _ _ later =>
    obtain ⟨mid, choice, words, shrinking, bits, tail, charge⟩ := h
    obtain ⟨selected, size⟩ := later tail
    refine ⟨.cons choice words shrinking selected, ?_⟩
    exact (congrArg (fun len => _ + _ + len) size).trans charge.symm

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

/-- The chronological mixed hidden tuple uses the genuine numbered gathers for each shrinking
block and the actual half-wire owner fiber for its following refresh. -/
@[expose] noncomputable def PaidChoices :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} → SelectedBlocks valid r history input output tape →
    (ℕ → ℕ) → ℕ → Fin (B.outputBases t n * 2 ^ r) → Type
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _ => Unit
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _ shrinking later,
      rows, offset, terminal =>
    let tail := iteration rest rows (offset + B.degrees.length)
    let before := NativeOwnerSchedule.Path.cons
      (Step.refresh block.middle B.graph valid.portOrder valid.loopless B.slots) tail
    (NativeFiberChoiceTape.Choices (shrinking.visits B.grid rows offset before) terminal ×
      FiberHalfChoice block.middle choice.middle B.graph valid.portOrder valid.loopless
        B.slots tail terminal) ×
      PaidChoices later rows (offset + B.degrees.length) terminal
termination_by structural selection => selection

/-- The terminal contraction's own hidden word is the complete chronological mixed tuple.
The earlier owner's fiber is exactly the owner computed by the remaining checked path. -/
@[expose] noncomputable def terminalPaidHiddenEquiv :
    {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} →
    (selection : SelectedBlocks valid r history input output tape) →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) →
    (rows : ℕ → ℕ) → (offset : ℕ) → (v : NumberedPosition (B.outputBases t n) r) →
    (selection.prepared old).Hidden v ≃ selection.PaidChoices rows offset (positionNumber _ _ v)
  | 0, _, _, _, _, _, _, _, .nil .., _, _, _, _ => Equiv.refl Unit
  | t + 1, n, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _ shrinking later,
      old, rows, offset, v => by
    let prior := block.terminalRecords old
    let transfer := rest.recordTransfer prior
    let head := choice.prepared shrinking old
    let after := later.prepared prior
    let tail := iteration rest rows (offset + B.degrees.length)
    let terminal := positionNumber (B.outputBases t (B.nextBases n)) r v
    letI : Unique {u // u = v} := ⟨⟨⟨v, rfl⟩⟩, fun u => Subtype.ext u.property⟩
    have owned (u : NumberedPosition (B.nextBases n) (B.inputLanes r t)) :
        rest.place u = v ↔ tail.owns terminal u := by
      change rest.place u = v ↔ tail.owner (positionNumber _ _ u) = terminal
      have numbered := iteration_owner rest rows (offset + B.degrees.length) u
      rw [show tail.owner (positionNumber _ _ u) = positionNumber _ _ (rest.place u) from numbered]
      exact Iff.symm (Equiv.apply_eq_iff_eq _)
    let headOwned := Equiv.piCongrLeft
      (fun u : {u // tail.owns terminal u} => head.Hidden u.val) (Equiv.subtypeEquivRight owned)
    let headChoices := headOwned.trans (choice.paidHiddenEquiv shrinking old rows offset
      tail terminal)
    let tailOwned := Equiv.piUnique (fun u : {u // u = v} => after.Hidden u.val)
    let tailChoices := tailOwned.trans
      (terminalPaidHiddenEquiv later prior rows (offset + B.degrees.length) v)
    let joined := head.append after transfer.embedAt transfer.recover
    exact (Equiv.piUnique (fun u : {u // u = v} => joined.Hidden u.val)).symm.trans
      ((PreparedContraction.ownedAppendEquiv head after transfer.embedAt transfer.recover
        (· = v)).trans (headChoices.prodCongr tailChoices))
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
local notation "TailPath" => iteration rest rows (offset + B.degrees.length)

omit [Field K] [DecidableEq D] in
/-- A preceding vertex belongs to the terminal fiber exactly along the actual remaining path. -/
theorem headOwner
    (u : {u : NumberedPosition (B.nextBases n) (B.inputLanes r t) // rest.place u = v}) :
    (TailPath).owns Ordinal u.val :=
  (iteration_owner rest rows (offset + B.degrees.length) u.val).trans
    (congrArg (positionNumber _ _) u.property)

variable (paid : (SelectedBlocks.cons (tape := tape) choice words shrinking later).PaidChoices
  rows offset (positionNumber (B.outputBases t (B.nextBases n)) r v))

/-- The tail of the chronological word supplies exactly the original right-associated tail
evaluator. -/
theorem terminalPaidHiddenEquiv_tail :
    (((Selection).terminalPaidHiddenEquiv old rows offset v).symm paid).1 =
      ((later.terminalPaidHiddenEquiv (block.terminalRecords old)
        rows (offset + B.degrees.length) v).symm (Prod.snd paid)) :=
  rfl

/-- The first block's word supplies exactly the earlier hidden assignment at its physical owner. -/
theorem terminalPaidHiddenEquiv_head
    (u : {u : NumberedPosition (B.nextBases n) (B.inputLanes r t) // rest.place u = v}) :
    (((Selection).terminalPaidHiddenEquiv old rows offset v).symm paid).2 u =
      ((choice.paidHiddenEquiv shrinking old rows offset TailPath Ordinal).symm (Prod.fst paid))
        ⟨u.val, headOwner rows offset v u⟩ :=
  rfl

/-- An old factor is evaluated with its original chronological hidden words at both ends
of the first block's argument transfer. -/
theorem terminalPaidHiddenEquiv_oldAssignment
    (bits : (e : Arc (B.outputBases t (B.nextBases n)) B.degree r) → BitString (output.width e))
    (u : {u // (rest.place ∘ block.place) u = v}) :
    ((Selection).prepared old).oldAssignment v
        (((Selection).terminalPaidHiddenEquiv old rows offset v).symm paid) bits u =
      let owner := PreparedContraction.composeFiber block.place rest.place v u
      let head := (choice.paidHiddenEquiv shrinking old rows offset TailPath Ordinal).symm
        (Prod.fst paid) ⟨owner.1.val, headOwner rows offset v owner.1⟩
      let suffix := (later.terminalPaidHiddenEquiv (block.terminalRecords old)
        rows (offset + B.degrees.length) v).symm (Prod.snd paid)
      (Head).oldAssignment owner.1.val head ((Later).oldAssignment v suffix bits owner.1)
        owner.2 :=
  rfl

/-- An occurrence in the tail contributes the same selected base parameters. -/
theorem terminalPaidHiddenEquiv_selectTail
    (bits : (e : Arc (B.outputBases t (B.nextBases n)) B.degree r) → BitString (output.width e))
    (m : (Later).Map v) :
    ((Selection).prepared old).selectParameters v
        (((Selection).terminalPaidHiddenEquiv old rows offset v).symm paid) bits (.inl m) =
      (Later).selectParameters v
        ((later.terminalPaidHiddenEquiv (block.terminalRecords old)
          rows (offset + B.degrees.length) v).symm (Prod.snd paid)) bits m :=
  rfl

/-- An occurrence in the first block contributes the same selected base parameters
at its actual owner and on the arguments read from the tail. -/
theorem terminalPaidHiddenEquiv_selectHead
    (bits : (e : Arc (B.outputBases t (B.nextBases n)) B.degree r) → BitString (output.width e))
    (u : {u : NumberedPosition (B.nextBases n) (B.inputLanes r t) // rest.place u = v})
    (m : (Head).Map u.val) :
    ((Selection).prepared old).selectParameters v
        (((Selection).terminalPaidHiddenEquiv old rows offset v).symm paid) bits (.inr ⟨u, m⟩) =
      let head := (choice.paidHiddenEquiv shrinking old rows offset TailPath Ordinal).symm
        (Prod.fst paid) ⟨u.val, headOwner rows offset v u⟩
      let suffix := (later.terminalPaidHiddenEquiv (block.terminalRecords old)
        rows (offset + B.degrees.length) v).symm (Prod.snd paid)
      (Head).selectParameters u.val head ((Later).oldAssignment v suffix bits u) m :=
  rfl

end Cons

end SelectedBlocks
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

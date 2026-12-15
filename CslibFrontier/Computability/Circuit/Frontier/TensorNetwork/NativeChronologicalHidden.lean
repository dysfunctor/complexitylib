/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePaidHiddenRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFiberChoiceTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPrivateShrinkVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-! # The right-associated evaluator of the charged shrinking visits -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep

namespace SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- Reconstruct the actual weighted shrinking evaluator in the same right-associated order as
the history expansion. Each head is installed under its fresh record tag. -/
@[expose] noncomputable def prepared :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    PreparedContraction N M hist.place (hist.terminalRecords old).Address
  | [], _, _, _, _, N, _, _, .nil .., old => PreparedContraction.identity N old.Address
  | _ :: _, _, _, _, _, N, _, _, .cons (step := step) (rest := rest) term _ _ grid _ later, old =>
    let earlier := step.terminalRecords old
    let before : PreparedContraction N (step.outputNumbering.network term.network)
        step.place earlier.Address := (step.preparedTerm N term S grid).rekey
      (fun _ => Sum.inl) (fun _ => Sum.elim some (fun _ => none))
    let transfer := rest.recordTransfer earlier
    before.append (prepared later earlier) transfer.embedAt transfer.recover
termination_by structural selection => selection

open NativeFiberChoiceTape

private def consChoices {final : ℕ} (head : ShrinkVisit S final) (rest : List (ShrinkVisit S final))
    (terminal : Fin final) :
    (head.step.FiberChoice head.network head.term (head.after.owns terminal) ×
      Choices rest terminal) ≃ Choices (head :: rest) terminal where
  toFun p := Fin.cons p.1 p.2
  invFun h := ⟨h 0, fun i => h i.succ⟩
  left_inv _ := rfl
  right_inv h := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Each complete shrinking stack's recursive assignment is exactly one compact chronological
choice for every actual visit. The suffix carries ownership from later blocks. -/
noncomputable def paidHiddenEquiv {final : ℕ} :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    (selection : SelectedShrinks S port suffix hist N M words) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (rows : ℕ → ℕ) → (offset : ℕ) →
    (next : NativeOwnerSchedule.Path (beforeRefresh js n * 2 ^ (port + suffix)) final) →
    (terminal : Fin final) →
    ((v : {v // next.owns terminal v}) → (selection.prepared old).Hidden v.val) ≃
      Choices (selection.visits S rows offset next) terminal
  | [], _, _, _, _, _, _, _, .nil .., _, _, _, next, terminal => by
    change ((v : {v // next.owns terminal v}) → Unit) ≃
      Choices ([] : List (ShrinkVisit S final)) terminal
    refine ⟨fun _ i => i.elim0, fun _ _ => (), ?_, ?_⟩
    · exact fun h => funext fun v => Subsingleton.elim _ (h v)
    · exact fun h => funext fun i => i.elim0
  | j :: js, n, A, _, _, N, _, _, .cons (B := child) (step := step) (rest := rest)
      term order _ grid _ later, old, rows, offset, next, terminal => by
    let earlier := step.terminalRecords old
    let before : PreparedContraction N (step.outputNumbering.network term.network)
        step.place earlier.Address := (step.preparedTerm N term S grid).rekey
      (fun _ => Sum.inl) (fun _ => Sum.elim some (fun _ => none))
    let transfer := rest.recordTransfer earlier
    let head : ShrinkVisit S final :=
      ⟨n, j, laneBits port suffix js, 2 ^ js.headD port, A, child, step, N, term, grid,
        order, rows offset, prependShrinking rest rows (offset + 1) next⟩
    have owned (u : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) (laneBits port suffix js)) :
        next.owns terminal (rest.place u) ↔ head.after.owns terminal u := by
      change next.owner (positionNumber _ _ (rest.place u)) = terminal ↔
        (prependShrinking rest rows (offset + 1) next).owner (positionNumber _ _ u) = terminal
      exact Iff.of_eq (congrArg (· = terminal)
        (prependShrinking_owner rest rows (offset + 1) next u).symm)
    let firstChoice := Equiv.piCongrLeft (fun u => step.PreparedHidden N term u.val)
      (Equiv.subtypeEquivRight owned)
    let laterChoices := paidHiddenEquiv later earlier rows (offset + 1) next terminal
    exact (((PreparedContraction.ownedAppendEquiv before (prepared later earlier)
      transfer.embedAt transfer.recover (next.owns terminal)).trans
      (firstChoice.prodCongr laterChoices)).trans
      (consChoices head (later.visits S rows (offset + 1) next) terminal))
termination_by structural selection => selection

end SelectedShrinks
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

open NativeOwnerSchedule RefreshNumbering PortRefresh RotationMap PartyTensor

variable {K D : Type} [Field K] [Fintype D] {port d₀ pad suffix n final : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
  {input : A.Network K} {middle : history.middle.Network K}
  (term : (RefreshNumbering.plan history.middle middle).PortTerm (G := ports) (K := K))
  {S : ShrinkGrid K} {words : PayloadTape (guessRows port suffix js n)}
  (selected : SelectedShrinks S port suffix history.shrinking input middle words)
  (rows : ℕ → ℕ) (offset : ℕ)
  (tail : NativeOwnerSchedule.Path ((beforeRefresh js n * 2 ^ port) * 2 ^ suffix) final)
  (terminal : Fin final)

local notation "Refresh" => history.refreshEvaluator old middle term
local notation "Transfer" => history.refreshTransfer old
local notation "Before" =>
  (NativeOwnerSchedule.Path.cons (Step.refresh history.middle ports hn nl slots) tail)

/-- The selected block evaluator keeps the exact shrinking and refresh record transfers. -/
@[expose] noncomputable def preparedFromSelection :
    PreparedContraction input (termNetwork history.middle middle hn nl slots term)
      history.place (history.terminalRecords old).Address :=
  (selected.prepared old).append Refresh (Transfer).embedAt (Transfer).recover

/-- Every hidden assignment of the checked block gives exactly its chronological shrinking
choices followed by the real half-wires at its retained refresh. -/
noncomputable def paidHiddenEquiv :
    ((v : {v // tail.owns terminal v}) →
        (history.preparedFromSelection old term selected).Hidden v.val) ≃
      (NativeFiberChoiceTape.Choices (selected.visits S rows offset Before) terminal ×
        FiberHalfChoice history.middle middle ports hn nl slots tail terminal) :=
  history.appendRefreshPaidEquiv old term (selected.prepared old) tail terminal
    (selected.paidHiddenEquiv old rows offset Before terminal)

variable (vertex : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)

local notation "LastPath" =>
  (NativeOwnerSchedule.Path.nil ((beforeRefresh js n * 2 ^ port) * 2 ^ suffix))
local notation "Ordinal" => positionNumber (beforeRefresh js n * 2 ^ port) suffix vertex
local notation "LastBefore" =>
  (NativeOwnerSchedule.Path.cons (Step.refresh history.middle ports hn nl slots) LastPath)

/-- For a terminal block the paid tuple is a direct inverse of its prepared hidden word
at the selected vertex. -/
noncomputable def terminalPaidHiddenEquiv :
    (history.preparedFromSelection old term selected).Hidden vertex ≃
      (NativeFiberChoiceTape.Choices (selected.visits S rows offset LastBefore) Ordinal ×
        FiberHalfChoice history.middle middle ports hn nl slots LastPath Ordinal) :=
  (history.terminalRefreshHiddenEquiv old term (selected.prepared old) vertex).trans
    ((selected.paidHiddenEquiv old rows offset LastBefore Ordinal).prodCongr (Equiv.refl _))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.BlockSelection

open Geometry SixPartyLayout NativeOwnerSchedule PortRefresh RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix final : ℕ}
  {A : Level n B.degree (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) B.degree suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input : A.Network K} {output : F.Network K}
  (choice : B.BlockSelection valid history input output)
  (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
    input choice.middle choice.tape)
  (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))

/-- The weighted block evaluator has the checked output network itself, using the exact
output equality supplied by the checked block selection. -/
@[expose] noncomputable def prepared :
    PreparedContraction input output history.place (history.terminalRecords old).Address := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    exact (eq_of_heq choice.output).symm ▸
      BlockVertexHistory.preparedFromSelection _ old choice.term shrinking

/-- The checked block evaluator is its selection evaluator, transported to the output network. -/
theorem prepared_heq {middle : Level (beforeRefresh B.degrees n) (2 ^ B.port) (B.port + suffix)}
    {shrink : ShrinkVertexHistory B.port suffix B.degrees A middle}
    {output : (middle.refresh B.graph valid.portOrder valid.loopless B.slots).Network K}
    (choice : B.BlockSelection valid ⟨middle, shrink, rfl⟩ input output)
    (shrinking : SelectedShrinks B.grid B.port suffix shrink input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees))) :
    HEq (BlockVertexHistory.preparedFromSelection ⟨middle, shrink, rfl⟩ old choice.term shrinking)
      (choice.prepared shrinking old) := by
  dsimp only [BlockSelection.prepared]
  exact (eqRec_heq (φ := fun M => PreparedContraction input M _ _)
    (eq_of_heq choice.output).symm _).symm

private def castOutputHiddenEquiv {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M M' : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (eq : M = M') (v : W) :
    (eq ▸ eval : PreparedContraction N M' place Address).Hidden v ≃ eval.Hidden v := by
  subst M'
  exact Equiv.refl _

variable (rows : ℕ → ℕ) (offset : ℕ)
  (tail : NativeOwnerSchedule.Path ((B.nextBases n) * 2 ^ suffix) final)
  (terminal : Fin final)

local notation "Before" =>
  (NativeOwnerSchedule.Path.cons
    (Step.refresh history.middle B.graph valid.portOrder valid.loopless B.slots) tail)

/-- The checked block's evaluator exposes its actual paid chronological choices after
transport to the selected output network. -/
noncomputable def paidHiddenEquiv :
    ((v : {v // tail.owns terminal v}) → (choice.prepared shrinking old).Hidden v.val) ≃
      (NativeFiberChoiceTape.Choices (shrinking.visits B.grid rows offset Before) terminal ×
        FiberHalfChoice history.middle choice.middle B.graph valid.portOrder valid.loopless
          B.slots tail terminal) := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    let eval := BlockVertexHistory.preparedFromSelection _ old choice.term shrinking
    have outputEq := (eq_of_heq choice.output).symm
    let transport := Equiv.piCongrRight
      (fun v : {v // tail.owns terminal v} => castOutputHiddenEquiv eval outputEq v.val)
    exact transport.trans
      (BlockVertexHistory.paidHiddenEquiv _ old choice.term shrinking rows offset tail terminal)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.BlockSelection

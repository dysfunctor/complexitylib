/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePaidHiddenAppend
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRefreshCoverage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRefreshCoverage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerScheduleStep

/-! # Chronological hidden choices across a weighted block refresh -/

public section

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
  (prior : PreparedContraction input middle history.shrinking.place
    (history.shrinking.terminalRecords old).Address)
  (tail : NativeOwnerSchedule.Path ((beforeRefresh js n * 2 ^ port) * 2 ^ suffix) final)
  (terminal : Fin final)

local notation "Restored" => vertices history.middle ports hn nl slots
local notation "Before" =>
  (NativeOwnerSchedule.Path.cons (Step.refresh history.middle ports hn nl slots) tail)
local notation "Refresh" => history.refreshEvaluator old middle term
local notation "Transfer" => history.refreshTransfer old
local notation "Joined" =>
  (prior.append Refresh (RecordTransfer.embedAt Transfer) (RecordTransfer.recover Transfer))

omit [Fintype D] in
/-- The preceding side of the contraction uses the exact backwards owner predicate
of the charged refresh's numbered path. -/
theorem refreshPrefix_owns (u : NumberedPosition (beforeRefresh js n) (port + suffix)) :
    tail.owns terminal (Restored u) ↔ (Before).owns terminal u := by
  change tail.owner (positionNumber _ _ (Restored u)) = terminal ↔
    tail.owner (positionNumber _ _
      (Restored ((positionNumber _ _).symm (positionNumber _ _ u)))) = terminal
  rw [Equiv.symm_apply_apply]

/-- The actual weighted block evaluator appends precisely the charged hidden half-wires
of the retained refresh. Previous choices are indexed by the actual pre-refresh path. -/
@[expose] noncomputable def appendRefreshHiddenEquiv :
    ((v : {v // tail.owns terminal v}) → (Joined).Hidden v.val) ≃
      (((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
        FiberHalfChoice history.middle middle ports hn nl slots tail terminal) := by
  exact (PreparedContraction.ownedAppendEquiv prior Refresh (Transfer).embedAt (Transfer).recover
      (tail.owns terminal)).trans
    ((Equiv.piCongrLeft (fun u => prior.Hidden u.val)
      (Equiv.subtypeEquivRight (history.refreshPrefix_owns tail terminal))).prodCongr
      (Equiv.refl _))

/-- Recover the assigned half-wires at precisely their restored site. -/
theorem appendRefreshHiddenEquiv_refresh
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v}) :
    ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v).1 =
      paid.2 v :=
  rfl

/-- Recover the earlier hidden assignment at the pre-refresh site selected by the actual route. -/
theorem appendRefreshHiddenEquiv_prior
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v}) (u : {u // Restored u = v.val}) :
    ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v).2 u =
      paid.1 ⟨u.val, (history.refreshPrefix_owns tail terminal u.val).mp
        ((congrArg (tail.owns terminal) u.property).mpr v.property)⟩ :=
  rfl

/-- The old tensor receives its exact earlier hidden word and the old arguments supplied
by the physical refresh term. -/
theorem appendRefreshHiddenEquiv_oldAssignment
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
      BitString ((termNetwork history.middle middle hn nl slots term).width e))
    (u : {u // (Restored ∘ history.shrinking.place) u = v.val}) :
    (Joined).oldAssignment v.val
        ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v) bits u =
      let mid := PreparedContraction.composeFiber history.shrinking.place Restored v.val u
      prior.oldAssignment mid.1.val
        (paid.1 ⟨mid.1.val, (history.refreshPrefix_owns tail terminal mid.1.val).mp
          ((congrArg (tail.owns terminal) mid.1.property).mpr v.property)⟩)
        ((Refresh).oldAssignment v.val (paid.2 v) bits mid.1) mid.2 :=
  rfl

/-- The appended native refresh occurrence selects parameters from the paid half-wires. -/
theorem appendRefreshHiddenEquiv_selectRefresh
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
      BitString ((termNetwork history.middle middle hn nl slots term).width e))
    (m : (Refresh).Map v.val) :
    (Joined).selectParameters v.val
      ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v) bits (.inl m) =
      (Refresh).selectParameters v.val (paid.2 v) bits m :=
  rfl

/-- Every earlier map retains the same hidden choice and consumes the actual refreshed
argument at the preceding position. -/
theorem appendRefreshHiddenEquiv_selectEarlier
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
      BitString ((termNetwork history.middle middle hn nl slots term).width e))
    (u : {u // Restored u = v.val}) (m : prior.Map u.val) :
    (Joined).selectParameters v.val
        ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v) bits
        (.inr ⟨u, m⟩) =
      prior.selectParameters u.val
        (paid.1 ⟨u.val, (history.refreshPrefix_owns tail terminal u.val).mp
          ((congrArg (tail.owns terminal) u.property).mpr v.property)⟩)
        ((Refresh).oldAssignment v.val (paid.2 v) bits u) m :=
  rfl


/-- A transported pre-refresh record has exactly its original prepared word. -/
theorem appendRefreshHiddenEquiv_prepareEarlier
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
      BitString ((termNetwork history.middle middle hn nl slots term).width e))
    (u : {u // Restored u = v.val}) (key : (history.shrinking.terminalRecords old).Address u.val) :
    (Joined).prepare v.val
        ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v) bits
        ((Transfer).embedAt v.val u key) =
      prior.prepare u.val
        (paid.1 ⟨u.val, (history.refreshPrefix_owns tail terminal u.val).mp
          ((congrArg (tail.owns terminal) u.property).mpr v.property)⟩)
        ((Refresh).oldAssignment v.val (paid.2 v) bits u) key := by
  simp only [PreparedContraction.append, (Transfer).recover_embedAt]
  rfl

/-- A fresh refresh address reads the original local prepared word on the paid half-wires. -/
theorem appendRefreshHiddenEquiv_prepareRefresh
    (paid : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ×
      FiberHalfChoice history.middle middle ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
      BitString ((termNetwork history.middle middle hn nl slots term).width e))
    (key : RefreshNumbering.Records (ports := ports) (pad := pad) v.val) :
    (Joined).prepare v.val
        ((history.appendRefreshHiddenEquiv old term prior tail terminal).symm paid v) bits
        (.inl key) =
      RefreshNumbering.prepareWord term v.val (paid.2 v) bits key :=
  rfl

/-- Supply the already decoded shrinking tuple and append this block's actual refresh tuple. -/
noncomputable def appendRefreshPaidEquiv {Earlier : Type}
    (decodePrior : ((u : {u // (Before).owns terminal u}) → prior.Hidden u.val) ≃ Earlier) :
    ((v : {v // tail.owns terminal v}) → (Joined).Hidden v.val) ≃
      Earlier × FiberHalfChoice history.middle middle ports hn nl slots tail terminal :=
  (history.appendRefreshHiddenEquiv old term prior tail terminal).trans
    (decodePrior.prodCongr (Equiv.refl _))


variable (vertex : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)

local notation "LastPath" =>
  (NativeOwnerSchedule.Path.nil ((beforeRefresh js n * 2 ^ port) * 2 ^ suffix))
local notation "Ordinal" => positionNumber (beforeRefresh js n * 2 ^ port) suffix vertex
local notation "LastBefore" =>
  (NativeOwnerSchedule.Path.cons (Step.refresh history.middle ports hn nl slots) LastPath)

/-- At the last refresh the owned output family collapses to the actual single
`PreparedContraction.Hidden` at the selected terminal vertex. -/
noncomputable def terminalRefreshHiddenEquiv :
    (Joined).Hidden vertex ≃
      (((u : {u // (LastBefore).owns Ordinal u}) → prior.Hidden u.val) ×
        FiberHalfChoice history.middle middle ports hn nl slots LastPath Ordinal) :=
  letI : Unique {v // (LastPath).owns Ordinal v} :=
    ⟨⟨⟨vertex, rfl⟩⟩, fun u =>
      Subtype.ext ((positionNumber (beforeRefresh js n * 2 ^ port) suffix).injective u.property)⟩
  (Equiv.piUnique (fun v : {v // (LastPath).owns Ordinal v} => (Joined).Hidden v.val)).symm.trans
    (history.appendRefreshHiddenEquiv old term prior LastPath Ordinal)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

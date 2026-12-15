/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLocalContractionBounds

/-!
# Recursive addresses for one terminal vertex

An immediate record lives at its actual packed site or restored port. The other
addresses refer recursively to old vertices in that position's fiber. Initial
record labels can carry arbitrary finite vertex data. One label family gathers
the records for a terminal vertex without enumerating hidden field assignments.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open RotationMap PortRefresh Finset

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))

/-- The physical address count is exactly the local recursive cost. -/
theorem terminalRecords_card : (step.terminalRecords old).card = step.recordCost old.card := by
  classical
  funext v
  let : ∀ u : {u // step.place u = v}, Finite (old.Address u.val) := fun u => old.finite u.val
  simp only [RecordFamily.card, terminalRecords, recordCost, Nat.card_sum, Nat.card_sigma]

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- Addresses gathered before refresh have the cardinality of the shrinking cost. -/
theorem terminalRecords_card {port r n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
    (history : ShrinkVertexHistory port r js A F) :
    ∀ old, (history.terminalRecords old).card = history.recordCost old.card := by
  induction history with
  | nil A =>
    intro old
    rfl
  | cons step rest ih =>
    intro old
    exact (ih (step.terminalRecords old)).trans
      (congrArg rest.recordCost (step.terminalRecords_card old))

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} [Fintype D] {port d₀ pad r n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port r js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port r js)))

/-- Each refresh address is counted once, including the reindexed old records. -/
theorem terminalRecords_card :
    (history.terminalRecords old).card = history.recordCost old.card := by
  funext v
  let place := RefreshNumbering.vertices history.middle ports hn nl slots
  let := (history.shrinking.terminalRecords old).finite (place.symm v)
  simp only [terminalRecords, RecordFamily.card, recordCost, Nat.card_sum]
  exact congrArg (_ + ·) (congrFun (history.shrinking.terminalRecords_card old) _)

end BlockVertexHistory

namespace BlockTables.VertexIteration

variable {K D : Type} [Fintype D] {B : BlockTables K D}

variable {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
  {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)

/-- A terminal address family counts each recursive record exactly once. -/
theorem terminalRecords_card :
    ∀ old, (history.terminalRecords old).card = history.recordCost old.card := by
  induction history with
  | nil L =>
    intro old
    rfl
  | cons block rest ih =>
    intro old
    exact (ih (block.terminalRecords old)).trans
      (congrArg rest.recordCost (block.terminalRecords_card old))

/-- One terminal vertex's complete recursive addresses can be assigned consecutive
local ordinals, with the same block amplification as the other resources. -/
theorem exists_terminalRecordNumbering (v : NumberedPosition (B.outputBases t n) r) :
    let records := history.terminalRecords (RecordFamily.original _)
    ∃ m ≤ B.contractionGrowth ^ t, Nonempty (records.Address v ≃ Fin m) := by
  let old := RecordFamily.original (NumberedPosition n (B.inputLanes r t))
  let records := history.terminalRecords old
  let := records.finite v
  let := Fintype.ofFinite (records.Address v)
  have h : records.card v ≤ B.contractionGrowth ^ t := by
    rw [show records.card = history.recordCost old.card from history.terminalRecords_card old,
      show old.card = fun _ => 1 from RecordFamily.card_original]
    have cost := history.recordCost_le (fun _ => 1) Nat.zero_lt_one (fun _ => le_rfl) v
    exact (by simpa only [Nat.mul_one] using cost : _ ≤ B.recordGrowth ^ t).trans
      (Nat.pow_le_pow_left (le_max_left _ _) t)
  refine ⟨records.card v, h, ⟨Fintype.equivFinOfCardEq ?_⟩⟩
  exact (Nat.card_eq_fintype_card (α := records.Address v)).symm

end BlockTables.VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

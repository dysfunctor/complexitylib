/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionInputs

/-!
# One physically loaded visit of a weighted iteration

At the final row the driver accepts or rejects the complete local tape. At an interior row
its successful branch supplies the next graph at the public cursor.
`loaded_visit` gives the single-step transition. `loaded_visit_with_output` also
identifies the stored block output below the refreshed frontier.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D) (v : T.Valid)
  (e : D ≃ Fin (Fintype.card D))

variable {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js) (k n r shapes raw base low w : ℕ) (c : Cursor)
    {A : Level n T.degree (T.inputLanes r (k + 1))} (N : A.Network K) {I : Type}
    {F : I → Level (T.nextBases n) T.degree (T.inputLanes r k)} {M : (j : I) → (F j).Network K}
    {paths : (j : I) → BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F j)}
    {decoder : SelectionDecoder (T.SelectionTape n (T.inputLanes r k)) I}
    (decision : T.BlockDecision v N I F M paths decoder) (initial mem : ℕ → ℕ)

include machine decision

/-- The same loaded instruction row implements the weighted head on all candidate tapes.
Earlier words and bounded memory carry into the next successful call. -/
theorem loaded_visit_with_output :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let choice := decoder.read (tapeAt T e f initial)
    RowReady T i t w low base f (nextSuffix T r k) initial →
    (∀ next, nextSuffix T r k = some next → LinkRoom T w f next) →
    Starts T r shapes mem c (k + 1) A N → (∀ addr, Fits w (mem addr)) →
    (∀ addr < low, mem addr = initial addr) →
    ∃ y, ExecWithin w (if k = 0 then lastCode T e shrink else linkedCode T e shrink)
        (⟨fun a => mem (base + a.val), mem⟩ : Data (rowSize T i t)) y
        (fullClock T i t f + (if k = 0 then 0 else nextGraphTime (T.nextBases n)
          (T.degrees.headD T.port) + 3)) ∧ y.regs (rowFlag T i t) = choice.isSome.toNat ∧
      (∀ addr < c.base, y.mem addr = mem addr) ∧
      (∀ addr < low, y.mem addr = initial addr) ∧ (∀ addr, Fits w (y.mem addr)) ∧
      ∀ j, choice = some j →
        Starts T r shapes y.mem (f.nextCursor T (T.nextBases n)) k (F j) (M j) ∧
        ∃ prior, Output T e v f (paths j) N (M j) mem prior ∧
          ∀ addr < f.frontier T, y.mem addr = prior addr := by
  intro f choice row space start fit frame
  have entry := row.entry frame N start fit
  have tape := row.tape frame e
  have small := row.bounded frame fit
  have load := row.loaded frame
  have kept {y : ℕ → ℕ} (old : ∀ addr < c.base, y addr = mem addr) :
      ∀ addr < low, y addr = initial addr := fun addr ha =>
    (old addr (ha.trans_le row.below)).trans (frame addr ha)
  cases k with
  | zero =>
    obtain ⟨y, run, bit, old, output⟩ := last_run T e v machine f w N decision mem entry
    rw [tape] at bit
    exact ⟨y, by simpa only [ite_true, Nat.add_zero] using load.symm ▸ run,
      bit, old, kept old, (run.bounded small).2, fun j hit =>
        ⟨trivial, y.mem, output j ((congrArg decoder.read tape).trans hit), fun _ _ => rfl⟩⟩
  | succ k =>
    obtain ⟨y, run, bit, old, ready⟩ := linked_run T e v machine n (T.inputLanes r k) c raw
      shapes w N decision mem entry (space _ rfl)
    change y.regs (rowFlag T i t) = (decoder.read (tapeAt T e f mem)).isSome.toNat at bit
    rw [tape] at bit
    refine ⟨y, ?_, bit, old, kept old, (run.bounded small).2, ?_⟩
    · simpa only [Nat.succ_ne_zero, ↓reduceIte] using load.symm ▸ run
    · intro j hit
      exact ready j ((congrArg decoder.read tape).trans hit)

/-- The loaded row advances to precisely the graph selected by the decoder. -/
theorem loaded_visit :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let choice := decoder.read (tapeAt T e f initial)
    RowReady T i t w low base f (nextSuffix T r k) initial →
    (∀ next, nextSuffix T r k = some next → LinkRoom T w f next) →
    Starts T r shapes mem c (k + 1) A N → (∀ addr, Fits w (mem addr)) →
    (∀ addr < low, mem addr = initial addr) →
    ∃ y, ExecWithin w (if k = 0 then lastCode T e shrink else linkedCode T e shrink)
        (⟨fun a => mem (base + a.val), mem⟩ : Data (rowSize T i t)) y
        (fullClock T i t f + (if k = 0 then 0 else nextGraphTime (T.nextBases n)
          (T.degrees.headD T.port) + 3)) ∧ y.regs (rowFlag T i t) = choice.isSome.toNat ∧
      (∀ addr < low, y.mem addr = initial addr) ∧ (∀ addr, Fits w (y.mem addr)) ∧
      ∀ j, choice = some j →
        Starts T r shapes y.mem (f.nextCursor T (T.nextBases n)) k (F j) (M j) := by
  intro f choice row space start fit frame
  obtain ⟨y, run, bit, _, kept, bounded, ready⟩ :=
    loaded_visit_with_output T v e machine k n r shapes raw base low w c N decision initial mem
      row space start fit frame
  exact ⟨y, run, bit, kept, bounded, fun j hit => (ready j hit).1⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

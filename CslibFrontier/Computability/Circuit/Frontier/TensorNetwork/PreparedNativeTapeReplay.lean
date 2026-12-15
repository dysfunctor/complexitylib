/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeTape
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Replay the produced tape of the selected contraction history

Immediately after the fixed producer, the checked replay consumes its actual
register frames and field values. The combined clock charges gathering,
padding, installing register words, and checking the one selected claim.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Cslib.WordRAM SixPartyLayout NativeOccurrenceReplay

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))
    {n : ℕ} (order : Address v ≃ Fin n)
    {k r : ℕ} {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
    (replay : eval.NativeReplay v bank h bits r)
    (demands : List (PaddingDemand (eval.sourceLayout v h bits order)))
    (sources : TapeSources)

/-- The checked replay starts immediately after the writes of the fixed producer. -/
def tapeReplayCode (actor : Actor r) : Code .exact (32 + Checked.registers r) :=
  Frames.append tapeCode (Checked.code actor)

/-- The claim and the actual occurrence frame destination initialize the replay bank. -/
def tapeReplayInitial (L : NativeOccurrenceReplay.Layout) (claim : ℕ) (source : ℕ → ℕ) :
    Data (32 + Checked.registers r) :=
  Frames.start (eval.tapeInitial v h bits order bank replay demands sources L.frames source)
    (Checked.initial L claim replay.rows.length k source)

/-- The producer's exact field readback and all immutable words available to a replay actor. -/
structure TapeActorInputs (L : NativeOccurrenceReplay.Layout) (source memory : ℕ → ℕ) : Prop where
  /-- Every actual gathered field carries its literal prepared bits. -/
  gathered : ∀ (key : Address v) (i : Fin ((eval.sourceLayout v h bits order).width key)),
    memory (eval.gatheredAddress v h bits order key + i.val) =
      (eval.sourceWords v h bits order key i).toNat
  /-- Every actual padded demand carries the zero-extension of its own field. -/
  padded : ∀ d ∈ demands, ∀ i : Fin d.width, memory (d.destination + i.val) =
    (BitString.zeroExtend (eval.sourceWords v h bits order d.key) i).toNat
  /-- Every immutable word outside the three writes keeps its input value. -/
  unchanged : ∀ a < L.inputsEnd,
    (a < eval.outputBase v h bits order ∨ eval.gatherEnd v h bits order ≤ a) →
    (∀ d ∈ demands, a < d.destination ∨ d.destination + d.width ≤ a) →
    (a < L.frames ∨ L.frames + r * replay.rows.length ≤ a) → memory a = source a

/-- One native run produces and consumes the addressed tape of the selected history. -/
theorem tapeReplay_exec {w : ℕ} (hr : 0 < r) (actor : Actor r)
    (L : NativeOccurrenceReplay.Layout)
    (claim : ℕ) (mem : ℕ → ℕ)
    (hGather : eval.gatherEnd v h bits order ≤ sources.paddingFrames)
    (hDescriptors : sources.paddingEnd demands.length ≤ sources.replaySource)
    (hLower : ∀ d ∈ demands, sources.paddingEnd demands.length ≤ d.destination)
    (hUpper : ∀ d ∈ demands, d.destination + d.width ≤ sources.replaySource)
    (hSeparate : demands.Pairwise (fun a b => a.destination + a.width ≤ b.destination))
    (hFrames : sources.replaySource + r * replay.rows.length ≤ L.frames)
    (hClaim : L.frames + r * replay.rows.length ≤ claim)
    (hClaimEnd : claim + k ≤ L.inputsEnd) (hCounters : L.inputsEnd ≤ L.counters)
    (hEnd : Fits w (L.counters + k)) (hOne : Fits w 1)
    (hActors : ∀ row ∈ replay.rows, ∀ memory,
      eval.TapeActorInputs v h bits order bank replay demands L
        (eval.tapeSource v h bits order bank replay demands sources hr mem) memory →
      (∀ j : Fin k, Fits w (memory (L.counters + j.val) + row.copies)) →
      Runs actor L w row memory)
    (hCap : Fits w (replay.rows.map Row.copies).sum) :
    let source := eval.tapeSource v h bits order bank replay demands sources hr mem
    let verdict := Fin.natAdd 32 (Checked.verdict (r := r))
    ∃ y, ExecWithin w (tapeReplayCode actor)
        (eval.tapeReplayInitial v h bits order bank replay demands sources L claim source) y
        (eval.tapeTicks v h bits order bank replay demands + Checked.ticks replay.rows k) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ m, (eval.selectParameters v h bits m).isSome) ∧
        ∀ j : Fin k, source (claim + j.val) = eval.claim v bank h bits j) ∧
      (∀ j : Fin k, y.mem (L.counters + j.val) = eval.claim v bank h bits j) ∧
      eval.TapeActorInputs v h bits order bank replay demands L source y.mem := by
  let source := eval.tapeSource v h bits order bank replay demands sources hr mem
  have hFit : Fits w (L.frames + r * replay.rows.length) := hEnd.of_le (by omega)
  obtain ⟨prepared, prepareRun, gathered, padded, frames, preserved⟩ :=
    eval.tape_exec v h bits order bank replay demands sources hr L.frames mem hGather
      hDescriptors hLower hUpper hSeparate hFrames hFit hOne
  have sourceBefore : eval.gatherEnd v h bits order ≤ sources.replaySource :=
    hGather.trans ((Nat.le_add_right ..).trans hDescriptors)
  have gatheredBefore : eval.gatherEnd v h bits order ≤ L.inputsEnd :=
    sourceBefore.trans (by omega)
  have paddedBefore : sources.replaySource ≤ L.inputsEnd := by omega
  have inputs (memory : ℕ → ℕ) (agrees : ∀ a < L.inputsEnd, memory a = prepared.mem a) :
      eval.TapeActorInputs v h bits order bank replay demands L source memory := by
    refine ⟨?_, ?_, ?_⟩
    · intro key i
      have before := (Nat.add_lt_add_left i.isLt _).trans_le
        ((eval.gatheredAddress_end v h bits order key).trans gatheredBefore)
      exact (agrees _ before).trans (gathered key i)
    · intro d hd i
      have before := (Nat.add_lt_add_left i.isLt _).trans_le
        ((hUpper d hd).trans paddedBefore)
      exact (agrees _ before).trans (padded d hd i)
    · intro a ha hg hp hf
      exact (agrees a ha).trans (preserved a hg hp hf)
  obtain ⟨checked, checkRun, bit, accept, counts, checkFrame⟩ :=
    NativeReplay.exec eval v bank h bits replay actor L claim prepared.mem hCounters hClaimEnd
      hEnd hOne hr
      (hClaim.trans (by omega)) (fun row inRows m agree => hActors row inRows m (inputs m agree))
      frames hCap
  obtain ⟨y, run, view⟩ := Frames.append_exec prepareRun checkRun
    (Checked.initial_mem L claim replay.rows.length k prepared.mem)
  have sameMemory : y.mem = checked.mem := congrArg Data.mem view
  have sameVerdict : y.regs (Fin.natAdd 32 (Checked.verdict (r := r))) =
      checked.regs Checked.verdict := congrArg (fun x => x.regs Checked.verdict) view
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Frames.start_congr _ (Checked.initial_regs L claim replay.rows.length k _ source)] at run
    exact run
  · exact sameVerdict.trans_le bit
  · have claimAgrees (j : Fin k) : prepared.mem (claim + j.val) = source (claim + j.val) := by
      exact preserved _ (Or.inr (by omega))
        (fun d hd => Or.inr ((hUpper d hd).trans (by omega))) (Or.inr (by omega))
    simpa only [sameVerdict, claimAgrees] using accept
  · intro j
    exact (congrFun sameMemory _).trans (counts j)
  · exact inputs y.mem (fun a ha => (congrFun sameMemory a).trans (checkFrame a (Or.inl ha)))

/-- Bound the complete run by the actual record, padding and map occurrence counts. -/
theorem tapeReplayTicks_le (fieldWidth paddedWidth rowClock : ℕ)
    (hFields : ∀ key, (eval.sourceLayout v h bits order).width key ≤ fieldWidth)
    (hPadded : ∀ d ∈ demands, d.width ≤ paddedWidth)
    (hRows : ∀ row ∈ replay.rows, row.clock ≤ rowClock) :
    eval.tapeTicks v h bits order bank replay demands + Checked.ticks replay.rows k ≤
      7 * (n * fieldWidth) + 13 * n + (7 * paddedWidth + 32) * demands.length +
        (rowClock + 9 * r + 5) * replay.rows.length + 14 * k + 15 := by
  have prep := eval.tapeTicks_le v h bits order bank replay demands fieldWidth paddedWidth
    hFields hPadded
  have check : (replay.rows.map fun row => row.clock + (2 * r + 5)).sum ≤
      (rowClock + 2 * r + 5) * replay.rows.length := by
    rw [Nat.mul_comm _ replay.rows.length]
    apply List.sum_map_le_length_mul
    intro row hr
    have := hRows row hr
    omega
  have combine : 7 * (r * replay.rows.length) + (rowClock + 2 * r + 5) * replay.rows.length =
      (rowClock + 9 * r + 5) * replay.rows.length := by ring
  rw [Checked.ticks_eq, NativeOccurrenceReplay.ticks_eq]
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

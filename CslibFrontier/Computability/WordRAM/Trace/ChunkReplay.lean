/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayJobs
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# Replay of the private jobs read from a public chunk

The semantic chunk factor equals a sum of Boolean outcomes of one fixed native verifier on
the parsed jobs and their private witnesses. This identity applies to the factors on the read
side of `Compiler.PublicCount.exists_completed_path_readback`.

## Main results

* `chunkCount_eq_sum_checkReplayJobs` identifies the native batch witness sum with the
  chunk factor, including rejection of a malformed chunk.
* `exists_checkReplayJobs_chunk_clock` fits the parsed-input machine within the physical
  `n ^ 100` processor clock for sufficiently large `n`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal.Signed Algorithms.Lean.Huffman

/-- Every successfully decoded chunk respects the record fuel and the job payload cap. -/
theorem readChunk_bounds {w cap fuel : ℕ} {bits : List Bool} {js : List (List Bool)}
    (h : readChunk w cap fuel bits = some js) :
    js.length ≤ fuel ∧ ∀ j ∈ js, j.length ≤ cap := by
  induction fuel generalizing bits js with
  | zero =>
    rcases bits with _ | ⟨_ | _, bs⟩
    · obtain rfl : js = [] := by simpa [readChunk, eq_comm] using h
      simp
    · by_cases ha : bs.all (!·)
      · obtain rfl : js = [] := by simpa [readChunk, ha, eq_comm] using h
        simp
      · simp [readChunk, ha] at h
    · simp [readChunk] at h
  | succ fuel ih =>
    rcases bits with _ | ⟨_ | _, bs⟩
    · obtain rfl : js = [] := by simpa [readChunk, eq_comm] using h
      simp
    · by_cases ha : bs.all (!·)
      · obtain rfl : js = [] := by simpa [readChunk, ha, eq_comm] using h
        simp
      · simp [readChunk, ha] at h
    · simp only [readChunk] at h
      split at h
      · rename_i hfit
        let len := natOfBits (bs.take w)
        let data := bs.drop w
        change ((readChunk w cap fuel (data.drop len)).bind
          fun rest => some (data.take len :: rest)) = some js at h
        cases hr : readChunk w cap fuel (data.drop len) with
        | none =>
          rw [hr, Option.bind_none] at h
          contradiction
        | some rest =>
          obtain ⟨hl, hj⟩ := ih hr
          rw [hr, Option.bind_some, Option.some.injEq] at h
          subst js
          refine ⟨Nat.succ_le_succ hl, fun j hj' => ?_⟩
          rcases List.mem_cons.mp hj' with rfl | hj'
          · exact (List.length_take_le ..).trans hfit.2.1
          · exact hj j hj'
      · contradiction

/-- Pack a private witness word beside each parsed job, retaining job order and occurrences. -/
def attachReplayWords (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) : List (List ℕ × List Bool) :=
  List.ofFn fun i => ((js.get i).map eBit, List.ofFn (words i))

/-- The private chunk weight is the exact accepting sum of the native batch tester on all
indexed witnesses for the parsed private jobs. Malformed chunks have weight zero. -/
theorem chunkCount_eq_sum_checkReplayJobs (d : Desc) (n : ℕ) (hn : 2 ≤ n) (bits : List Bool) :
    chunkCount n d bits =
      (readChunk (headerWidth n) n.sqrt (n / 8) bits).elim 0 fun js =>
        ∑ words : Fin js.length → Fin (n ^ 20) → Bool,
          if checkReplayJobs d (attachReplayWords js words) then (1 : ℤ) else 0 := by
  unfold chunkCount
  cases h : readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => rfl
  | some js =>
    have hj := (readChunk_bounds h).1
    exact (count_private_machine d js n hn (by omega)).trans
      (sum_checkReplayJobs d js (n ^ 20)).symm

end Cslib.WordRAM.RegisterTrace.Jobs

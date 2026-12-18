/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# The packed public count with blank processor rows

The verifier diagram fills its unused processor rows with the processor word of an all-false
raw chunk. `exists_packedAugmented_publicCount_blank` restates the public count identity of
`exists_packedAugmented_with_processor` for a processor whose blank word has signed count one,
so those rows leave every signed product unchanged.
-/

public section

open Turing.SignedReplay.PrivateBatch (privateWeight)

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe
open PairSweep Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- `exists_packedAugmented_with_processor`, with the same processor also counting one on the
blank raw chunk: a processor word of an all-false chunk has signed count one. Such words fill
the verifier diagram's unused processor rows. -/
theorem exists_packedAugmented_publicCount_blank (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      (∀ n, threshold ≤ n →
        Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) = 1) ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t),
        threshold ≤ n → Fits (w + 1) n.sqrt → Fits (w + 1) writerOperandBound →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → (∀ e ∈ advice, e.1.val < 2 ^ (w + 1)) →
        ∀ (base : ℕ) (rest : ℕ → ℕ),
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base rest xs y
              (streamProcessorWeight processor (w + 1) n t)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, processor, threshold, hc, hp, words, count⟩ :=
    exists_packedAugmented_with_processor d
  refine ⟨checker, processor, threshold, hc, hp, ?_, count⟩
  intro n hn
  obtain ⟨large, correct⟩ := words n hn
  exact (correct _ List.length_replicate).trans (chunkCount_zero n d)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

end

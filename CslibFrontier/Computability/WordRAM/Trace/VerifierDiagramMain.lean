/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramAcceptance
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramCount
public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedDiagramWord
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# The verifier diagram counts the native accepting multiplicity

Summing the signed contraction of the augmented verifier diagram over its exterior bits gives
the native accepting multiplicity of `exists_packedAugmented_publicCount`, for one fixed signed
checker and processor. The proof composes three identities:

* `sum_verifierDiagram_signedContraction_stream`: the diagram side is the packed graph
  contraction, summed over the inputs that agree with the input pins of the spec;
* `sum_packedAugmentedOutputCount_eq_pinned`: for `0 < t`, so is the left side of
  `exists_packedAugmented_publicCount`;
* `exists_packedAugmented_publicCount_blank`: that left side is the native multiplicity, and
  the blank processor word, which fills the unused processor rows, counts one.

The coefficient side indexes all word families by one type `BitString m`. The index pairs
`(τ, β)` of a diagram family embed into it (`sigmaBitsEmbedding`), and every other index gets a
fixed word (`padDiagramFamily`). Since `2 ^ m - 2 ^ (K + L)` is even, the padding changes
neither the signed contraction nor any wiring coefficient count modulo two.

* `exists_verifierDiagram_publicCount`: the identity over `ℤ`.
* `exists_verifierDiagram_publicCount_padded`: the padded family, modulo two.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open Cslib.Circuits.Arithmetic.ParseTable LinkerWords

section Padding

variable {K L m p n : ℕ}

end Padding

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits.Arithmetic.ParseTable
open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.PublicWiring RegisterTrace.BinaryChoice

/-- **The augmented verifier diagram counts the native accepting multiplicity.** One fixed
valid signed checker and processor serve every augmented public graph with `threshold ≤ n` and
`0 < t`: summing the signed contraction of the verifier diagram of `augmentedExteriorSpec` over
its exterior bits gives the native multiplicity of `exists_packedAugmented_publicCount`. The
threshold dominates the size bounds `hn`, `hh`, `hp` of `verifierDiagram`; the rectangle has
any number `R` of rows that holds the checker and the private processors. -/
theorem exists_verifierDiagram_publicCount (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      4096 ≤ threshold ∧ 2 * ((delimit (eDesc checker)).length + 1) ≤ threshold ∧
      16 * (eDesc processor).length + 64 ≤ threshold ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t),
        threshold ≤ n → 0 < t → Fits (w + 1) n.sqrt → Fits (w + 1) writerOperandBound →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → (∀ e ∈ advice, e.1.val < 2 ^ (w + 1)) →
        ∀ (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
          (hp : 16 * (eDesc processor).length + 64 ≤ n) (src R : ℕ) (description : ℕ → ℕ),
        let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
        ∀ hcap : (rectangle C checker processor src n R).checkerCount +
            processorCount (w + 1) n t ≤ R,
        ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
            (LinkerWords.word (verifierDiagram (augmentedExteriorSpec w n t s) hn hh hp
              (augmentedReadOutputIndex r (w + 1) n t)
              (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap τ)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, processor, T, hc, hp, hblank, hcount⟩ :=
    exists_packedAugmented_publicCount_blank d
  refine ⟨checker, processor,
    max T (max 4096 (max (2 * ((delimit (eDesc checker)).length + 1))
      (16 * (eDesc processor).length + 64))), hc, hp, by omega, by omega, by omega, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h hT ht hw hwo hpf hs ha hn hh hpp
    src R description C hcap
  have hTn : T ≤ n := (le_max_left ..).trans hT
  rw [sum_verifierDiagram_signedContraction_stream (augmentedExteriorSpec w n t s) (w + 1) t hn hh
    hpp _ _ description hcap (augmentedExteriorSpec_output_not_stream w n t s) (hblank n hTn)]
  rw [← sum_packedAugmentedOutputCount_eq_pinned emit addr sel cmp family alu w n t p s advice dst
    h checker n _ _ _ _ _ ht]
  exact hcount emit addr sel cmp family alu w n t p s advice dst h hTn hw hwo hpf hs ha _ _ _ _

end Cslib.WordRAM.Probe.NativeTraceCheck

end

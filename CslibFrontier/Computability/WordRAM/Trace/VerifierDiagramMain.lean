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

/-- Bit strings of length `k ≤ m`, padded with `false`. -/
def bitStringPad {k m : ℕ} (h : k ≤ m) : BitString k ↪ BitString m where
  toFun x i := if hi : i.val < k then x ⟨i, hi⟩ else false
  inj' x x' hx := funext fun i => by
    simpa using congrFun hx (Fin.castLE h i)

/-- The index pairs of a diagram family with `K` exterior bits and `L` link bits, as bit
strings of length `m`. -/
def sigmaBitsEmbedding {K L m : ℕ} (h : K + L ≤ m) :
    (Σ _ : BitString K, BitString L) ↪ BitString m :=
  ((Equiv.sigmaEquivProd _ _).trans (Fin.appendEquiv K L)).toEmbedding.trans (bitStringPad h)

/-- Padding the index pairs to `m` bits adds an even number of indices. -/
theorem even_card_sub_sigmaBits {K L m : ℕ} (hk : 1 ≤ K + L) (h : K + L ≤ m) :
    Even (Fintype.card (BitString m) - Fintype.card (Σ _ : BitString K, BitString L)) := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← pow_add]
  rw [Nat.even_sub (Nat.pow_le_pow_right (by decide) h), Nat.even_pow, Nat.even_pow]
  simp only [even_two, true_and]
  omega

variable {K L m p n : ℕ}

/-- The padded family of a diagram family: the words of the diagram family `Dg`, indexed by
its exterior and link bits embedded in `m` bits, and the word `w0` at every other index. -/
noncomputable def padDiagramFamily (Dg : BitString K → Diagram p n L) (h : K + L ≤ m)
    (w0 : Fin p → Fin n → Bool) : BitString m → Fin p → Fin n → Bool :=
  padFamily (sigmaBitsEmbedding h) (fun a => LinkerWords.word (Dg a.1) a.2) w0

/-- Padding a diagram family preserves its total signed contraction modulo two. -/
theorem signedContraction_padDiagramFamily_mod_two (Dg : BitString K → Diagram p n L)
    (hk : 1 ≤ K + L) (h : K + L ≤ m) (w0 : Fin p → Fin n → Bool) :
    (signedContraction (padDiagramFamily Dg h w0) : ZMod 2) =
      ((∑ τ, signedContraction (LinkerWords.word (Dg τ)) : ℤ) : ZMod 2) := by
  rw [padDiagramFamily, signedContraction_padFamily_mod_two _ _ _ (even_card_sub_sigmaBits hk h),
    PublicCount.signedContraction_diagramFamily]

/-- Padding a diagram family preserves every coefficient count of its wiring polynomial
modulo two. -/
theorem card_wiringRecords_padDiagramFamily_mod_two (Dg : BitString K → Diagram p n L)
    (hk : 1 ≤ K + L) (h : K + L ≤ m) (w0 : Fin p → Fin n → Bool) (sz : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) :
    ((checkedRecords (fun a i => parseExponent (padDiagramFamily Dg h w0 a i)) ν).card : ZMod 2) =
      (checkedRecords (fun (a : Σ _ : BitString K, BitString L) i =>
        parseExponent (LinkerWords.word (Dg a.1) a.2 i)) ν).card :=
  card_wiringRecords_padFamily_mod_two sz _ _ _ (even_card_sub_sigmaBits hk h) ν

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

/-- **The padded verifier family.** `exists_verifierDiagram_publicCount` modulo two for the
word family `padDiagramFamily Dg hm w0` indexed by `BitString m`: the words of the verifier
diagrams `Dg τ` under their link bits, embedded by `sigmaBitsEmbedding`, and the word `w0` at
every other index. The padding preserves every wiring coefficient count modulo two. -/
theorem exists_verifierDiagram_publicCount_padded (d : Desc) :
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
        let spec := augmentedExteriorSpec w n t s
        let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
        ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
            processorCount (w + 1) n t ≤ R) (m : ℕ)
          (hm : Fintype.card (spec.Site (_ + C.size)) +
            (2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8)) ≤ m)
          (w0 : Fin R → Fin n → Bool),
        let Dg := verifierDiagram spec hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap
        (Circuits.Arithmetic.ParseTable.signedContraction (padDiagramFamily Dg hm w0) : ZMod 2) =
          (((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0
              (privateWeight n d))).sum : ℤ) ∧
        ∀ (sz : ℕ) (ν : Circuits.Arithmetic.ParseTable.Param (n * 2) sz n →₀ ℕ),
          ((checkedRecords (fun a i => parseExponent (padDiagramFamily Dg hm w0 a i)) ν).card :
            ZMod 2) =
            (checkedRecords (fun (a : Σ _ : BitString _, BitString _) i =>
              parseExponent (LinkerWords.word (Dg a.1) a.2 i)) ν).card := by
  obtain ⟨checker, processor, T, hc, hp, h1, h2, h3, hmain⟩ := exists_verifierDiagram_publicCount d
  refine ⟨checker, processor, T, hc, hp, h1, h2, h3, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h hT ht hw hwo hpf hs ha hn hh hpp
    src R description C spec N hcap m hm w0 Dg
  have hpos : 0 < n / 8 := Nat.div_pos (by omega) (by decide)
  have hcount : 0 < processorCount (w + 1) n t := by
    unfold processorCount
    exact Nat.div_pos (Nat.le_add_left _ _) hpos
  have hL : 1 ≤ 2 * (consumerLayout C N.consumers).count +
      processorCount (w + 1) n t * (n / 8) := by
    have := Nat.mul_pos hcount hpos
    omega
  refine ⟨?_, fun sz ν =>
    card_wiringRecords_padDiagramFamily_mod_two Dg (le_add_left hL) hm w0 sz ν⟩
  rw [signedContraction_padDiagramFamily_mod_two Dg (le_add_left hL) hm w0,
    hmain emit addr sel cmp family alu w n t p s advice dst h hT ht hw hwo hpf hs ha hn hh hpp
      src R description hcap]

end Cslib.WordRAM.Probe.NativeTraceCheck

end

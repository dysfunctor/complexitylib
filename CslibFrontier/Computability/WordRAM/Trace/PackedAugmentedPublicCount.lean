/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicWriterOutputs
public import CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
public import CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PublicWriterOutputs

/-!
# Packed contraction of the writer's fixed output pins
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe
open PairSweep Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private noncomputable def exteriorWeight {r w n t : ℕ} (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (start : Registers 40)
    (ys : WriterRows w n t)
    (f : BitString (StreamPipeline.bitCount w n t) → ℤ)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1)) : ℤ := by
  classical
  let u := writerTicks w n t
  let k := busWidth 40 w 0 u
  let clocks := out ∘ Fin.castSucc ∘ Fin.castAdd (StreamPipeline.bitCount w n t)
  let main := clocks ∘ Fin.castAdd (u * ((40 + 2) * 1) + u * outputWidth w)
  let aux := clocks ∘ Fin.natAdd (t * ((r + 2) * 1) + t * outputWidth w + 1)
  let checks := aux ∘ Fin.castAdd (u * outputWidth w)
  exact if (∃ z, exteriorPath w t s y main = some z ∧ z.result = .halt 1) ∧
      (∀ (j : Fin u) (i : Fin (40 + 2)),
        BitString.block (BitString.block checks j) i 0 = true) ∧
      readRow (terminalRow (initialRow k start) (rowBits 40 k u ys)) = some (.halt 1) ∧
      out (Fin.last _) = true then f (out ∘ augmentedReadOutputIndex r w n t)
    else 0

/-- The packed auxiliary checker reads both clocks' checks and each private input at the
designated copy ports. The terminal tests use the two supplied chronological witnesses. -/
noncomputable def packedAugmentedOutputCount
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) : ℤ := by
  let W := w + 1
  let u := writerTicks W n t
  let start := writerInitial r W n t
  let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  exact ∑ slots : Fin u → Slot W, ∑ ys : WriterRows W n t,
    ∑ bs : BitString (StreamPipeline.bitCount W n t),
      packedGraphContraction G program width base gateSource tagBase rest
        (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
        (exteriorWeight s y start ys f)

/-- One fixed signed checker family computes the augmented public count using the
actual packed matching and fixed output copy pins of the augmented circuit. -/
theorem exists_packedAugmentedOutputCount :
    ∃ program : Desc, Signed.valid program ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t)
        (width base gateSource tagBase : ℕ) (rest : ℕ → ℕ)
        (xs : Fin t → Slot (w + 1))
        (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
        (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ),
        24 ≤ width → 2 * ((delimit (eDesc program)).length + 1) ≤ width →
        packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
          program width base gateSource tagBase rest xs y f =
          augmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h xs y f := by
  obtain ⟨program, hp, hc⟩ := exists_packedGraphContraction
  refine ⟨program, hp, ?_⟩
  classical
  intro emit addr sel cmp family alu r w n t p s advice dst h width base source tags rest xs y f
    hn hfits
  unfold packedAugmentedOutputCount augmentedOutputCount
  dsimp only
  let W := w + 1
  let u := writerTicks W n t
  let start := writerInitial r W n t
  let L := StreamPipeline.bitCount W n t
  let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  let original := graphCircuit emit addr sel cmp family alu W p t s advice
  let aux := writerClock emit addr sel cmp family alu W n t dst
  have hpoint (slots : Fin u → Slot W) (ys : WriterRows W n t) (bs : BitString L) :
      packedGraphContraction G program width base source tags rest
          (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
          (exteriorWeight s y start ys f) =
        if (∃ z, observed emit addr sel cmp family alu W p t s advice xs y = some z ∧
            z.result = .halt 1) ∧
          WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs then
          f (fun i => G.eval interpretation
            (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
            (augmentedReadOutputIndex r W n t i))
        else 0 := by
    rw [hc _ width base source tags rest _ _ hn hfits]
    let inp := Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs
    have hkeep : (G.eval interpretation inp ∘ Fin.castSucc) =
        Fin.append (Fin.append (original.eval interpretation (graphInput s xs y))
          (aux.eval interpretation (graphInput start slots ys))) bs := by
      unfold G augmentedGraphCircuit
      dsimp only
      exact eval_attachWriter_outputs original aux [] (writerSourceIndex r W t)
        (writerSource r W t (h.of_le (Nat.le_add_right _ _))) (writerReadAddress r W n t h)
        (graphInput s xs y) (graphInput start slots ys) bs
    have hmain := exteriorPath_eq_observed emit addr sel cmp family alu W p t s advice xs y
    have hclock := eval_circuitry_checks emit addr sel cmp family alu
      (word_le_busWidth 40 W 0 u) (writerInstructions dst) (graphInput start slots ys)
    have hclock' : aux.eval interpretation (graphInput start slots ys) ∘
        Fin.castAdd (u * outputWidth W) =
      (PublicClock.circuitry addr sel cmp family alu W (busWidth 40 W 0 u) u
        (word_le_busWidth 40 W 0 u) (writerInstructions dst)).eval interpretation
          (graphInput start slots ys) := hclock
    unfold exteriorWeight
    dsimp only
    refine if_congr ?_ rfl rfl
    rw [← Function.comp_assoc, hkeep]
    have hA :
        ((Fin.append (Fin.append (original.eval interpretation (graphInput s xs y))
          (aux.eval interpretation (graphInput start slots ys))) bs) ∘ Fin.castAdd L) ∘
          Fin.castAdd _ = original.eval interpretation (graphInput s xs y) := by
      funext i
      simp
    have hB :
        (((Fin.append (Fin.append (original.eval interpretation (graphInput s xs y))
          (aux.eval interpretation (graphInput start slots ys))) bs) ∘ Fin.castAdd L) ∘
          Fin.natAdd _) ∘ Fin.castAdd (u * outputWidth W) =
        aux.eval interpretation (graphInput start slots ys) ∘
          Fin.castAdd (u * outputWidth W) := by
      funext i
      simp
    rw [hA, hmain, hB, hclock']
    rfl
  by_cases hm : ∃ z, observed emit addr sel cmp family alu W p t s advice xs y = some z ∧
      z.result = .halt 1
  · rw [ite_eq_left hm]
    refine Finset.sum_congr rfl fun slots _ => Finset.sum_congr rfl fun ys _ =>
      Finset.sum_congr rfl fun bs _ => ?_
    rw [hpoint]
    exact if_congr (and_iff_right hm) rfl rfl
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun slots _ => Finset.sum_eq_zero fun ys _ =>
      Finset.sum_eq_zero fun bs _ => ?_
    rw [hpoint, ite_eq_right (fun hv => hm hv.1)]

/-- Evaluate all reserved chunk processors from the fixed stream copy wires. -/
def streamProcessorWeight (processor : Desc) (w n t : ℕ)
    (bits : BitString (StreamPipeline.bitCount w n t)) : ℤ :=
  ((blocks (n / 8) (processorCount w n t) (List.ofFn bits)).map
    (Signed.universalCount ∘ processorWord processor n)).prod

/-- Keep the counting property of the chosen processor alongside the public sum.
The verifier needs it for the blank chunks in its unused rows. -/
theorem exists_packedAugmented_with_processor (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      (∀ n, threshold ≤ n → 4096 ≤ n ∧
        ∀ bits : List Bool, bits.length = n / 8 →
          Signed.universalCount (processorWord processor n bits) = chunkCount n d bits) ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t),
        threshold ≤ n → Fits (w + 1) n.sqrt → Fits (w + 1) writerOperandBound →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → (∀ e ∈ advice, e.1.val < 2 ^ (w + 1)) →
        ∀ (base gateSource tagBase : ℕ) (rest : ℕ → ℕ),
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base gateSource tagBase rest xs y
              (streamProcessorWeight processor (w + 1) n t)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, hc, hgraph⟩ := exists_packedAugmentedOutputCount
  obtain ⟨processor, P, hp, hprivate⟩ := exists_processorWord_count d
  let head := (delimit (eDesc checker)).length
  refine ⟨checker, processor, max 4096 (max (2 * (head + 1)) P), hc, hp, ?_, ?_⟩
  · intro n hn
    have hP : P ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
    exact ⟨(le_max_left ..).trans hn, fun bits hb => (hprivate n hP bits hb).2⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h hn hw hwfields hpfields hs ha
    base gateSource tagBase rest
  let W := w + 1
  have hn' : 4096 ≤ n := (le_max_left ..).trans hn
  have hhead : 2 * (head + 1) ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hP : P ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  let f := streamProcessorWeight processor W n t
  refine Eq.trans ?_ (sum_observed_chunks d emit addr sel cmp family alu W p hpfields t s hs
    advice ha hn' hw (Signed.universalCount ∘ processorWord processor n)
    (fun bits hb => (hprivate n hP bits hb).2))
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hgraph emit addr sel cmp family alu w n t p s advice dst h n base gateSource tagBase
    rest xs y f (by omega) hhead,
    augmentedOutputCount_eq emit addr sel cmp family alu w n t p s advice dst h
      (writer_fields_fit dst hwfields) (writer_initial_fit hn' hw h) xs y f hn' hw]
  cases observed emit addr sel cmp family alu W p t s advice xs y <;> rfl

/-- The packed augmented graph and the real signed private processor words give the original
native accepting multiplicity. The processor inputs are the graph's fixed late stream pins. -/
theorem exists_packedAugmented_publicCount (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t),
        threshold ≤ n → Fits (w + 1) n.sqrt → Fits (w + 1) writerOperandBound →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → (∀ e ∈ advice, e.1.val < 2 ^ (w + 1)) →
        ∀ (base gateSource tagBase : ℕ) (rest : ℕ → ℕ),
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base gateSource tagBase rest xs y
              (streamProcessorWeight processor (w + 1) n t)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, processor, threshold, hc, hp, _, count⟩ :=
    exists_packedAugmented_with_processor d
  exact ⟨checker, processor, threshold, hc, hp, count⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

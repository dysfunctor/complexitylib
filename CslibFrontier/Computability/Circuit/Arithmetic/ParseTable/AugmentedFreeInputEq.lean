/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowAdvice
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedFreeInputSpec
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraphPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSliceGates
import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram

/-!
# The augmented free input on a window

`AugmentedFreeInput` evaluates one cell of the free input `freeDiagramInput` of
`augmentedFreeDiagram` from the window record `FreeWindowParams` of a lane, and
`AugmentedFreeInputSpec` proves its band of template literals. This file proves the other bands
and so the whole evaluator: on every cell of the window of the record, `evalAugFreeInput` is
`freeDiagramInput`.

The evaluator reads the sizes of the bands from the cache of `augmentedDagSlice` on the empty
advice slice; `augmentedDagSlice_cache_root` and the realization of the circuit by the DAG turn
them into the counts of `augmentedGraphCircuit`. The two sliced oracles that the bands read are
main's bounded queries, which give the unbounded answers once the global budgets of
`CircuitDagAugmentedBounds` meet the conditions `ArgPrevRunOk` of the argument-slot machine. On
the empty slice the terminal ports are the ports `PairSweep.upstream` of the circuit
(`augmentedDagSlice_terminalPortWith_eq_upstream`), and on the link slice `windowLinkRange` of the
record the pair words are `PairSweep.pairWords` (`augmentedDagSlice_pairWordsWith_eq_pairWords`).
Each band then matches the endpoint or the free site that `freeDiagramInput` stores there.

## Main results

* `evalAugFreeInput_eq`: on every cell of the window of a record with the advice slices of its
  window, the evaluator gives `freeDiagramInput` of `augmentedFreeDiagram`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits.Boolean Jobs PublicCount

/-- On a DAG whose children come earlier (`hD`), `AllPreNodesOk` at every node and
`AllNodesFamOk` give the conditions `ArgPrevRunOk` of the argument-slot machine with the query
`AugFamily.inputMembersBounded`. -/
private theorem argPrevRunOk_of_all {D : Dag WireExpr SubstExpr AugFamily}
    (hD : D.ChildrenEarlier) {K : DagCache} {outSteps cap preSteps : ℕ}
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K D.nodes.length outSteps cap preSteps)
    (hFam : AllNodesFamOk D K cap) :
    ArgPrevRunOk AugFamily.inputMembersBounded D K outSteps cap preSteps where
  outSteps_le j hj := (hAll j hj).1
  comp hx := (hAll _ ((hD.lt hx (by simp [DagNode.children])).trans
    (List.getElem?_eq_some_iff.1 hx).1)).2
  pi {_ _ m _} hx w _ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [AugFamily.inputMembersBounded_eq (hFam _ (List.mem_of_getElem? hx) hm)]
  balanced {_ _ _ _ m _} hx w _ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [AugFamily.inputMembersBounded_eq ((hFam _ (List.mem_of_getElem? hx)).1 hm)]
  opCap hx := (hFam _ (List.mem_of_getElem? hx)).2

/-- The length cap `augPreCap` is positive, as `buildAugmentedGraphRaw_allNodesFamOk` needs. -/
private theorem augPreCap_pos (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) :
    1 ≤ augPreCap origL writL r w n t pc adviceLen := by
  unfold augPreCap; dsimp only; omega

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
  (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)

/-- On the empty slice, the terminal-port oracle gives the port `PairSweep.upstream` of
`augmentedGraphCircuit` after all consumers. -/
private theorem augSliceTerminalPort_eq_empty_slice (hr : 0 < r) (ht : 2 ≤ t)
    (hfit : WriterFits r (w + 1) n t) {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) (wire : ℕ) :
    augSliceTerminalPort emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
        L.wireCount wire =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire L.count) := by
  dsimp only [augSliceTerminalPort]
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 [] []).1
  have hAll := buildAugmentedGraphRaw_allPreNodesOk hV.1 hV.2.1 (Dag.cache_valid _) rfl
  rw [terminalPortBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) (argPrevRunOk_of_all hV.1 hAll
    (buildAugmentedGraphRaw_allNodesFamOk (Dag.cache_valid _) (augPreCap_pos ..)))
    (hAll _ hV.2.2.1).2]
  exact augmentedDagSlice_terminalPortWith_eq_upstream emit addr sel cmp family alu w n t p dst hr
    ht hfit s advice hcount rest 0 [] [] (budget := 4) (by omega) le_rfl

/-- On the link slice `adviceLinkSliceRange` of a window of consumers, the pair-word oracle gives
the words `PairSweep.pairWords` of `augmentedGraphCircuit`. -/
private theorem augSlicePairWords_eq_slice (hr : 0 < r) (ht : 2 ≤ t)
    (hfit : WriterFits r (w + 1) n t) {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {kLo cnt k : ℕ} (hk1 : kLo ≤ k) (hk2 : k < kLo + cnt) (hk : k < L.count) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceLinkSliceRange D0 D0.cache (augmentedDagAdviceSubIdx t p) advice.length t kLo cnt
    let inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1)
      s.pc t)) ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
      (writerTicks (w + 1) n t)) + Writer.StreamPipeline.bitCount (w + 1) n t
    let vec := PairSweep.pairWords L (PairSweep.circuitConsumerMemory
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
      ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) k
    augSlicePairWords emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
        (((advice.map (·.1.val)).drop range.1).take range.2)
        (((advice.map (·.2.val)).drop range.1).take range.2) inp L.wireCount k =
      some (vec 0, vec 1, vec 2, vec 3) := by
  intro D0 range inp vec
  dsimp only [augSlicePairWords]
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length range.1 (((advice.map (·.1.val)).drop range.1).take range.2)
    (((advice.map (·.2.val)).drop range.1).take range.2)).1
  have hAll := buildAugmentedGraphRaw_allPreNodesOk hV.1 hV.2.1 (Dag.cache_valid _) rfl
  rw [pairWordsBounded_eq hV.1 hV.2.1 (Dag.cache_valid _) (argPrevRunOk_of_all hV.1 hAll
    (buildAugmentedGraphRaw_allNodesFamOk (Dag.cache_valid _) (augPreCap_pos ..)))
    (hAll _ hV.2.2.1).2]
  rw [augmentedDagSlice_pairWordsWith_eq_pairWords emit addr sel cmp family alu w n t p dst hr
    (by omega) hfit s advice (by omega) hcount rest (budget := 4) (by omega) hk1 hk2 hk le_rfl]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.PublicWiring RegisterTrace.Compiler.DagPolyTime
open RegisterTrace.Compiler.VerifierDiagram RegisterTrace.Compiler.LinkerWords
open RegisterTrace.Compiler.RowAdjacency
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Circuits.Arithmetic.ParseTable.NativeLocalJob (FreeWindowParams windowLinkRange
  windowGateRange)

/-- The incidence slot of a raw pair coordinate is the packed endpoint of its index. -/
private theorem packedIncidenceSlot_rawCoordinates_coord (program : Desc) (n count : ℕ)
    (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (x : Fin (3 * count)) :
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates 3 count x)).1.val =
      (PackedAddress.endpoint n (delimit (eDesc program)).length x.val).1 ∧
    (packedIncidenceSlot program n count hn hh (PairSweep.rawCoordinates 3 count x)).2.val =
      (PackedAddress.endpoint n (delimit (eDesc program)).length x.val).2 := by
  have h := PackedAddress.endpoint_eq_packedIncidenceSlot program n count hn hh
    (PairSweep.rawCoordinates 3 count x).1 (PairSweep.rawCoordinates 3 count x).2
  rw [PairSweep.rawCoordinates_val] at h
  exact ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩

/-- `pickPairWord` picks component `j` of a 4-tuple. -/
private theorem pickPairWord_apply (v : Fin 4 → ℕ) (j : Fin 4) :
    pickPairWord (v 0, v 1, v 2, v 3) j.val = v j := by
  fin_cases j <;> rfl

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
  (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)

/-- At the root of the empty-slice DAG, the inputs, the gates that the cache counts and the
outputs that it counts are the wires of `augmentedGraphCircuit`. -/
private theorem augEmptyDag_wireCount (hfit : WriterFits r (w + 1) n t) (base : ℕ) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst adviceV.length 0
      [] []
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    augmentedInputWidth r (w + 1) n t s.pc + D0.cache.size D0.root +
        D0.cache.outputCount D0.root = (consumerLayout C base).wireCount := by
  obtain ⟨hroot, hcache⟩ := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p s.pc
    dst adviceV.length 0 0 [] [] (adviceV.map (·.1.val)) (adviceV.map (·.2.val))
  have hsize := (augmentedDagSlice_cache_root emit addr sel cmp family alu w n t p dst s adviceV
    hfit 0 [] []).1
  have hcode := (augmentedDag_realizes emit addr sel cmp family alu w n t p s adviceV dst hfit).code
  dsimp only [augmentedDag] at hcode ⊢
  rw [hsize, hroot, hcache, (Dag.cache_valid _ _).2.1, hcode]
  exact congrArg (HAdd.hAdd _) List.length_ofFn

section Bands

variable (hfit : WriterFits r (w + 1) n t) (checker processor : Desc) (src R : ℕ)
  (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (hp : 16 * (eDesc processor).length + 64 ≤ n)
  (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
    dst hfit) n + processorCount (w + 1) n t ≤ R)
  {sz : ℕ} (ν : Param (n * 2) sz n →₀ ℕ)

/-- Band 1, the internal consumer links: on the link slice `windowLinkRange` of the window, a cell
of a consumer link holds a coordinate of the packed endpoint of its pair word. -/
private theorem evalAugBand1_eq (hr : 0 < r) (ht : 2 ≤ t) (x : FreeWindowParams) (a : ℕ)
    (hlo : x.first ≤ a) (hhi : a < x.first + x.count) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let G := consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst (by omega) hfit
      checker processor src R hn hh hp hcap
    let rL := windowLinkRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length x.first
      x.count
    a < 8 * G.count →
    evalAugBand1 emit addr sel cmp family alu p dst (delimit (eDesc checker)).length
        { x with
          w := w, n := n, t := t, pc := s.pc, adviceLen := adviceV.length, baseL := rL.1,
          addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
          valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2 }
        (augmentedInputWidth r (w + 1) n t s.pc) G.wireCount a =
      freeDiagramInput (2 * n - 1) F ν a := by
  intro C G F rL hB1
  have hR : checkerWordCount C n ≤ R := (Nat.le_add_right ..).trans hcap
  unfold evalAugBand1; dsimp only
  have hdivL : a / 4 < 2 * G.count + processorCount (w + 1) n t * (n / 8) := by omega
  rw [freeDiagramInput_of_div_lt_links (2 * n - 1) F ν a hdivL]; dsimp only
  set after : ℕ → ℕ := fun _ => 0
  have hpw := augSlicePairWords_eq_slice emit addr sel cmp family alu w n t p s adviceV dst
    hr ht hfit (L := G) rfl after (show x.first / 8 ≤ a / 8 by omega)
    (show a / 8 < x.first / 8 + ((x.first + x.count + 7) / 8 - x.first / 8) by omega) (by omega)
  let words := PairSweep.pairWords G (PairSweep.circuitConsumerMemory C G
    ((finCongr rfl).trans (PairSweep.consumerOrder C)) after)
  erw [hpw]; dsimp only
  let u : Fin (2 * G.count + processorCount (w + 1) n t * (n / 8)) × Fin 2 :=
    (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
  have hdivL1 : a / 4 < 2 * G.count := by omega
  rw [show F.diagram.endpoint u = liftSlots hR ((writtenCheckerDiagram C checker processor src n
      (by omega) hh).endpoint (⟨a / 4, hdivL1⟩, u.2)) from by
    rw [show u = (Fin.castAdd (processorCount (w + 1) n t * (n / 8)) ⟨a / 4, hdivL1⟩, u.2) from
      Prod.ext (Fin.ext rfl) rfl]
    dsimp only [F, augmentedFreeDiagram, pinnedDiagram, rectangleDiagram, id_eq]
    exact appendEndpoints_left ..]
  let eOrd := endpointOrder G.count (⟨a / 4, hdivL1⟩, u.2)
  have haddr := endpointOrder_address G.count (⟨a / 4, hdivL1⟩, u.2)
  have : eOrd.2.val < 4 := eOrd.2.isLt
  change 8 * eOrd.1.val + 2 * eOrd.2.val = 4 * (a / 4) + 2 * ((a / 2) % 2) at haddr
  let m := PairSweep.circuitConsumerMemory C G (PairSweep.consumerOrder C) after
  have hpick : pickPairWord (words (a / 8) 0, words (a / 8) 1, words (a / 8) 2, words (a / 8) 3)
      ((a / 2) % 4) = PairSweep.pairWords G m eOrd.1.val eOrd.2 := by
    simp only [words, m, show (a / 2) % 4 = eOrd.2.val by omega, show a / 8 = eOrd.1.val by omega,
      finCongr_refl]
    exact pickPairWord_apply _ eOrd.2
  erw [hpick]
  have hslot := packedIncidenceSlot_rawCoordinates_coord checker n (G.wireCount + G.count)
    (by omega) hh (PairSweep.matchedPorts G m
      (PairSweep.circuitConsumerMemory_valid C G (PairSweep.consumerOrder C) after le_rfl)
      (eOrd.1, eOrd.2))
  rw [matchedPorts_val] at hslot
  split_ifs <;> [exact hslot.1.symm; exact hslot.2.symm]

/-- Band 2, the stream links: a cell of stream link `i` holds a coordinate of the output pin of
stream bit `i` in the checker rows or of its payload slot in the processor rows. -/
private theorem evalAugBand2_eq (ht : 1 ≤ t) (x : FreeWindowParams) (a : ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let G := consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst ht hfit
      checker processor src R hn hh hp hcap
    8 * G.count ≤ a → a < 4 * (2 * G.count + processorCount (w + 1) n t * (n / 8)) →
    evalAugBand2 r (delimit (eDesc checker)).length (delimit (eDesc processor)).length
        { x with w := w, n := n, t := t } (augmentedInputWidth r (w + 1) n t s.pc) C.size G.count
        (checkerWordCount C n) a =
      freeDiagramInput (2 * n - 1) F ν a := by
  intro C G F hB1 hB2
  unfold evalAugBand2; dsimp only
  have hdivL : a / 4 < 2 * G.count + processorCount (w + 1) n t * (n / 8) := by omega
  rw [freeDiagramInput_of_div_lt_links (2 * n - 1) F ν a hdivL]; dsimp only
  let iFin : Fin (processorCount (w + 1) n t * (n / 8)) := ⟨(a - 8 * G.count) / 4, by omega⟩
  let u : Fin (2 * G.count + processorCount (w + 1) n t * (n / 8)) × Fin 2 :=
    (⟨a / 4, hdivL⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
  rw [show F.diagram.endpoint u = streamEndpoints C checker processor n
      (processorCount (w + 1) n t) R hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
      (augmentedReadOutputIndex_injective r (w + 1) n t) hcap (iFin, u.2) from by
    rw [show u = (Fin.natAdd (2 * G.count) iFin, u.2) from Prod.ext (Fin.ext (by
      change a / 4 = 2 * G.count + (a - 8 * G.count) / 4
      rw [show 8 * G.count = 4 * (2 * G.count) from Nat.mul_assoc 4 2 G.count,
        Nat.sub_mul_div, Nat.add_sub_of_le (by omega)])) rfl]
    dsimp only [F, augmentedFreeDiagram, pinnedDiagram, rectangleDiagram, id_eq]
    exact appendEndpoints_right ..]
  by_cases hep : (a / 2) % 2 = 0
  · rw [ite_eq_left hep, show u.2 = 0 from Fin.ext hep]
    split_ifs <;> rfl
  · rw [ite_eq_right hep, show u.2 = 1 from Fin.ext (by change (a / 2) % 2 = 1; omega)]
    split_ifs
    · rfl
    · rw [← processorSlotPrefix_length]; rfl

/-- Band 3 at a terminal site: the cell holds a coordinate of the packed terminal port of the
input or gate, read on the empty advice slice. -/
private theorem evalAugBand3_terminal (hr : 0 < r) (ht : 2 ≤ t) (idx : ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let G := consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers
    ∀ hidx : idx < augmentedInputWidth r (w + 1) n t s.pc + C.size,
    let c := rectangleTerminalSites C checker processor src n R (by omega) hh
      ((Nat.le_add_right ..).trans hcap) ⟨idx, hidx⟩
    let q := PackedAddress.endpoint n (delimit (eDesc checker)).length
      ((augSliceTerminalPort emit addr sel cmp family alu w n t p s.pc dst adviceV.length 0 [] []
        G.wireCount idx).getD 0)
    c.1.val = q.1 ∧ c.2.val = q.2 := by
  intro C G hidx c q
  dsimp only [q]
  rw [augSliceTerminalPort_eq_empty_slice emit addr sel cmp family alu w n t p s adviceV dst hr ht
    hfit (L := G) rfl (fun _ => 0) idx, Option.getD_some]
  have h := packedIncidenceSlot_rawCoordinates_coord checker n (G.wireCount + G.count) (by omega) hh
    (terminalFanoutPorts G (circuitConsumerMemory C G (consumerOrder C) fun _ => 0)
      (Fin.castAdd _ ⟨idx, hidx⟩))
  erw [terminalFanoutPorts_val] at h
  exact h

/-- Band 3, the free exterior sites: a cell of free site `idx` holds a coordinate of the
terminal port of an input or gate, or of the pin of a free input or free output. -/
private theorem evalAugBand3_eq (hr : 0 < r) (ht : 2 ≤ t) (x : FreeWindowParams) (a : ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit
    let G := consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst (by omega) hfit
      checker processor src R hn hh hp hcap
    let links := 2 * G.count + processorCount (w + 1) n t * (n / 8)
    4 * links ≤ a → a < 4 * (links + augmentedFreeSiteCount r (w + 1) n t s.pc C.size) →
    evalAugBand3 emit addr sel cmp family alu p dst (delimit (eDesc checker)).length
        { x with w := w, n := n, t := t, pc := s.pc, adviceLen := adviceV.length }
        (augmentedInputWidth r (w + 1) n t s.pc) C.size G.wireCount links
        (augmentedFreeInputCount r (w + 1) n t s.pc) a =
      freeDiagramInput (2 * n - 1) F ν a := by
  intro C G F links hB2 hB3
  have hR : checkerWordCount C n ≤ R := (Nat.le_add_right ..).trans hcap
  unfold evalAugBand3; dsimp only
  rw [freeDiagramInput_of_div_site (2 * n - 1) F ν a (show links ≤ a / 4 by omega)
    (show a / 4 < links + augmentedFreeSiteCount r (w + 1) n t s.pc C.size by omega)]
  set idx := a / 4 - links
  set idxFin : Fin (augmentedFreeSiteCount r (w + 1) n t s.pc C.size) := ⟨idx, by omega⟩
  set inpC := augmentedInputWidth r (w + 1) n t s.pc + C.size
  set freeIn := augmentedFreeInputCount r (w + 1) n t s.pc
  have hsite : F.site idxFin = rectangleExteriorSites (augmentedExteriorSpec w n t s) (by omega)
      hh hR (augmentedSiteEquiv w n t s C.size (by omega) idxFin) := rfl
  by_cases hTerm : idx < inpC
  · rw [ite_eq_left hTerm, hsite, augmentedSiteEquiv_apply_of_lt w n t s C.size (by omega) idxFin
      hTerm]
    simp only [rectangleExteriorSites]
    erw [ExteriorSpec.sites_terminal]
    have hc := evalAugBand3_terminal emit addr sel cmp family alu w n t p s adviceV dst hfit checker
      processor src R hn hh hcap hr ht idx hTerm
    split_ifs <;> [exact hc.1.symm; exact hc.2.symm]
  rw [ite_eq_right hTerm]
  by_cases hIn : idx < inpC + freeIn
  · rw [ite_eq_left hIn, hsite, augmentedSiteEquiv_apply_of_le_of_lt w n t s C.size (by omega)
      idxFin (Nat.le_of_not_lt hTerm) hIn]
    simp only [rectangleExteriorSites]
    erw [ExteriorSpec.sites_input]
    have hv := augmentedFreeInputEquiv_val w n t s (by omega) ⟨idx - inpC, by omega⟩
    dsimp only at hv ⊢
    rw [← hv]
    split_ifs <;> rfl
  · have : augmentedFreeSiteCount r (w + 1) n t s.pc C.size =
        inpC + freeIn + augmentedFreeOutputCount (w + 1) n t := rfl
    rw [ite_eq_right hIn, hsite, augmentedSiteEquiv_apply_of_le w n t s C.size (by omega) idxFin
      (Nat.le_of_not_lt hIn)]
    simp only [rectangleExteriorSites]
    erw [ExteriorSpec.sites_output]
    have hv := augmentedFreeOutputEquiv_val w n t s ⟨idx - (inpC + freeIn), by omega⟩
    dsimp only at hv ⊢
    rw [← hv]
    split_ifs <;> rfl

/-- **The augmented free input on a window.** Let `r` be positive, `2 ≤ t` and the writer fit, and
let `x` be any window record whose initial registers `x.origStartRow` are those of `s` and whose
query slice holds `ν` at the cell `a` if `a` is a query cell. Set its program fields to `w`, `n`,
`t`, `s.pc` and `adviceV.length`, its layout fields to `R` and `sz`, and its link and gate slices
to the rows `windowLinkRange` and `windowGateRange` of its window `[x.first, x.first + x.count)` of
`adviceV`. Then at every cell `a` of the window, `evalAugFreeInput` on that record is
`freeDiagramInput` of `augmentedFreeDiagram`. -/
theorem evalAugFreeInput_eq (hr : 0 < r) (ht : 2 ≤ t) (x : FreeWindowParams)
    (hstart : ∀ c : Fin (r + 2),
      x.origStartRow.getD c.val 0 = (columnAt c).observe (some (.next s)))
    (a : ℕ) (hlo : x.first ≤ a) (hhi : a < x.first + x.count)
    (hquery : ∀ (ha₁ : R * (2 * n - 1) * 6 + R * n ≤ a)
      (ha₂ : a < R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n),
      x.querySlice.getD (a - max x.first (R * (2 * n - 1) * 6 + R * n)) 0 =
        ν ((counterIndex (n * 2) sz n).symm ⟨a - (R * (2 * n - 1) * 6 + R * n), by omega⟩)) :
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst (by omega) hfit
      checker processor src R hn hh hp hcap
    let rL := windowLinkRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length x.first
      x.count
    let rG := windowGateRange emit addr sel cmp family alu w n t p s.pc dst adviceV.length
      (R * (2 * n - 1) * 6) n (delimit (eDesc checker)).length x.first x.count
    let y : FreeWindowParams := { x with
      w := w, n := n, t := t, pc := s.pc, adviceLen := adviceV.length, R := R, sz := sz,
      baseL := rL.1, addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
      valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
      baseG := rG.1, addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
      valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2 }
    evalAugFreeInput emit addr sel cmp family alu p dst (delimit (eDesc checker))
        (delimit (eDesc processor)) y a =
      freeDiagramInput (2 * n - 1) F ν a := by
  intro F rL rG y
  have hK := augmentedDagSlice_cache_root emit addr sel cmp family alu w n t p dst s adviceV hfit
    0 [] []
  have hW := augEmptyDag_wireCount emit addr sel cmp family alu w n t p s adviceV dst hfit
    (nativeLayout (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit)
      (checkerCircuitBase checker processor src n)).consumers
  have hlinks := F.endpoint_tape_le
  unfold evalAugFreeInput
  dsimp only [y]
  rw [hW, hK.1, hK.2, ← Nat.ceilDiv_eq_add_pred_div]
  conv_lhs => simp only [show StreamPipeline.bitCount (w + 1) n t =
    processorCount (w + 1) n t * (n / 8) from rfl]
  split_ifs with hB1 hB2 hB3 hB4 hB5 hB6
  · exact evalAugBand1_eq emit addr sel cmp family alu w n t p s adviceV dst hfit checker processor
      src R hn hh hp hcap ν hr ht y a hlo hhi hB1
  · exact evalAugBand2_eq emit addr sel cmp family alu w n t p s adviceV dst hfit checker processor
      src R hn hh hp hcap ν (by omega) y a (Nat.le_of_not_lt hB1) hB2
  · exact evalAugBand3_eq emit addr sel cmp family alu w n t p s adviceV dst hfit checker processor
      src R hn hh hp hcap ν hr ht y a (Nat.le_of_not_lt hB2) hB3
  · rw [freeDiagramInput, diagramImage.rest (2 * n - 1) F.endpointSlot F.diagram.literal ν a
      (Nat.le_of_not_lt hB3), NativeVerifier.inputMemory_blank (2 * n - 1) _ ν a hB4]
  · have h5 := evalAugBand5_eq emit addr sel cmp family alu w n t p s adviceV dst hfit (by omega)
      checker processor src R hn hh hp hcap ν y hstart x.first x.count a hlo hhi
      (Nat.le_of_not_lt hB4) hB5
    simp only [consumerLayout_wireCount] at h5 ⊢
    exact h5
  · rw [hquery (Nat.le_of_not_lt hB5) hB6]
    let idx : Fin (counterSpan (n * 2) sz n) := ⟨a - (R * (2 * n - 1) * 6 + R * n), by omega⟩
    have haQ : a = R * (2 * n - 1) * 6 + R * n + (counterIndex (n * 2) sz n
        ((counterIndex (n * 2) sz n).symm idx)).val := by
      rw [Equiv.apply_symm_apply]; dsimp only [idx]; omega
    conv_rhs => rw [haQ]
    exact (diagramImage.query (2 * n - 1) F.endpointSlot F.diagram.literal ν hlinks _).symm
  · exact (diagramImage.zero (2 * n - 1) F.endpointSlot F.diagram.literal ν hlinks a
      (by omega)).symm

end Bands

end Cslib.WordRAM.Probe.NativeTraceCheck

end

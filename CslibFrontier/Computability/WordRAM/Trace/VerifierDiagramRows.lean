/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
public import CslibFrontier.Computability.WordRAM.Trace.VerifierExteriorSpec
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import Mathlib.Tactic.FinCases

/-!
# The verifier diagram of the full checker rectangle

The compiled rectangle diagram leaves three kinds of cells unlinked that the verifier must
control. These are the terminal ports of the circuit's inputs and gates, the exterior input cell
of every circuit input, and the exterior output cell of every non-stream output. The verifier
diagram pins some of the boundary cells (`ExteriorSpec`) and assigns one guessed bit to each
remaining exterior site.

* `rectangleInputCell`, `rectangleOutputCell`, `rectangleTerminalSites`: the three kinds of cells.
  They are pairwise distinct and, apart from the stream outputs, unlinked.
* `verifierDiagram`: pin the rectangle diagram, then assign the exterior sites.
* `augmentedExteriorSpec`: the pins of the augmented public graph. These are the two public
  start rows, the halt status and value of the last row of both clocks, and the acceptance
  outputs. The stream outputs are linked, so their pins are inert.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section Cells

variable {a o : ℕ} (C : Circuit signature a o) (checker processor : Desc) (src n R : ℕ)

/-- The exterior input cell of each circuit input, in the full rectangle. -/
def rectangleInputCell (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    Fin a ↪ LinkerWords.Slot R n :=
  (Function.Embedding.inl.trans (checkerBoundary C checker processor src n R hn hh)).trans
    (liftSlots hR)

/-- The exterior output cell of each circuit output, in the full rectangle. -/
def rectangleOutputCell (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    Fin o ↪ LinkerWords.Slot R n :=
  (Function.Embedding.inr.trans (checkerBoundary C checker processor src n R hn hh)).trans
    (liftSlots hR)

/-- The terminal ports of the circuit's inputs and gates. The terminal ports of the outputs are
excluded: the graph checks force them to `false`. -/
def rectangleTerminalSites (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (description : ℕ → ℕ) (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    Fin (a + C.size) ↪ LinkerWords.Slot R n :=
  (Fin.castAddEmb o).trans
    (rectangleTerminalPorts C checker processor src n R hn hh description hR)

/-- Lifted incidence slots with different ports are different. -/
private theorem lift_incidence_port {p count : ℕ} (P : (Fin count × Fin 3) ↪ LinkerWords.Slot p n)
    {R : ℕ} (hR : p ≤ R) {v v' : Fin count} {i j : Fin 3}
    (h : liftSlots hR (P (v, i)) = liftSlots hR (P (v', j))) : i = j :=
  congrArg Prod.snd (P.injective ((liftSlots hR).injective h))

variable {C checker processor src n R}

private theorem rectangleTerminalSites_third (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (description : ℕ → ℕ)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (w : Fin (a + C.size)) :
    ∃ v, rectangleTerminalSites C checker processor src n R hn hh description hR w =
      liftSlots hR (packedIncidenceSlot checker n _ hn hh (v, 2)) := by
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  let G := consumerLayout C N.consumers
  let m := circuitConsumerMemory C G (consumerOrder C) (consumersAfterRows C N description)
  obtain ⟨v, hv⟩ := packedTerminalFanoutPorts_third G m checker n hn hh (Fin.castAdd o w)
  exact ⟨v, congrArg (liftSlots hR) hv⟩

private theorem rectangleInputCell_zero (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (i : Fin a) :
    ∃ v, rectangleInputCell C checker processor src n R hn hh hR i =
      liftSlots hR (packedIncidenceSlot checker n _ hn hh (v, 0)) :=
  ⟨_, rfl⟩

private theorem rectangleOutputCell_one (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (j : Fin o) :
    ∃ v, rectangleOutputCell C checker processor src n R hn hh hR j =
      liftSlots hR (packedIncidenceSlot checker n _ hn hh (v, 1)) :=
  ⟨_, rfl⟩

theorem rectangleTerminalSites_ne_inputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (description : ℕ → ℕ)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (w : Fin (a + C.size))
    (i : Fin a) :
    rectangleTerminalSites C checker processor src n R hn hh description hR w ≠
      rectangleInputCell C checker processor src n R hn hh hR i := by
  obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh description hR w
  obtain ⟨v', hv'⟩ := rectangleInputCell_zero hn hh hR i
  rw [hv, hv']
  intro h
  exact absurd (lift_incidence_port n _ hR h) (by decide)

theorem rectangleTerminalSites_ne_outputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (description : ℕ → ℕ)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (w : Fin (a + C.size))
    (j : Fin o) :
    rectangleTerminalSites C checker processor src n R hn hh description hR w ≠
      rectangleOutputCell C checker processor src n R hn hh hR j := by
  obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh description hR w
  obtain ⟨v', hv'⟩ := rectangleOutputCell_one hn hh hR j
  rw [hv, hv']
  intro h
  exact absurd (lift_incidence_port n _ hR h) (by decide)

theorem rectangleInputCell_ne_outputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) (i : Fin a) (j : Fin o) :
    rectangleInputCell C checker processor src n R hn hh hR i ≠
      rectangleOutputCell C checker processor src n R hn hh hR j := by
  obtain ⟨v, hv⟩ := rectangleInputCell_zero hn hh hR i
  obtain ⟨v', hv'⟩ := rectangleOutputCell_one hn hh hR j
  rw [hv, hv']
  intro h
  exact absurd (lift_incidence_port n _ hR h) (by decide)

/-- A boundary cell is linked in the full rectangle only if it is the source of a stream
link, that is, the exterior cell of a stream output. -/
private theorem boundary_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (q : Fin a ⊕ Fin o) (hq : ∀ i, q ≠ .inr (pins i)) :
    liftSlots ((Nat.le_add_right ..).trans hcap)
        (checkerBoundary C checker processor src n R (by omega) hh q) ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        description hcap).endpoint := by
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  have hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  let A := writtenCheckerDiagram C checker processor src n R (by omega) hh description
  let left := A.endpoint.trans (liftSlots hR)
  let right := streamEndpoints C checker processor n N.consumers count R hn hh hp pins hpin hcap
  let x := liftSlots hR (checkerBoundary C checker processor src n R (by omega) hh q)
  have hsplit : x ∈ Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins
      hpin description hcap).endpoint ↔ x ∈ Set.range left ∨ x ∈ Set.range right := by
    dsimp only [rectangleDiagram, id_eq]
    rw [appendEndpoints_mem]
  change x ∉ _
  rw [hsplit]
  rintro (⟨z, hz⟩ | ⟨⟨i, j⟩, hj⟩)
  · exact checkerBoundary_not_linked C checker processor src n R (by omega) hh description q
      ⟨z, (liftSlots hR).injective hz⟩
  · fin_cases j
    · have he : right (i, 0) = liftSlots hR
          (checkerBoundary C checker processor src n R (by omega) hh (.inr (pins i))) := by
        apply Prod.ext <;> apply Fin.ext <;> rfl
      change right (i, 0) = x at hj
      rw [he] at hj
      exact hq i ((checkerBoundary C checker processor src n R (by omega) hh).injective
        ((liftSlots hR).injective hj)).symm
    · have hrow := (checkerBoundary C checker processor src n R (by omega) hh q).1.isLt
      have hb := (finalStreamLink_bounds C checker processor n count hn hh hp pins i).2.1
      have hpos := congrArg (fun s : LinkerWords.Slot R n => s.1.val) hj
      change (finalStreamLink C checker processor n count (by omega) hh pins
        i).privateProcessor = (checkerBoundary C checker processor src n R (by omega) hh
          q).1.val at hpos
      exact hrow.not_ge (hpos ▸ hb)

/-- No exterior input cell is linked in the full rectangle. -/
theorem rectangleInputCell_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R) (i : Fin a) :
    rectangleInputCell C checker processor src n R (by omega) hh
        ((Nat.le_add_right ..).trans hcap) i ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        description hcap).endpoint :=
  boundary_not_linked hn hh hp pins hpin description hcap (.inl i) fun _ => Sum.inl_ne_inr

/-- The exterior output cell of every non-stream output is unlinked in the full rectangle. -/
theorem rectangleOutputCell_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R) (j : Fin o)
    (hj : j ∉ Set.range pins) :
    rectangleOutputCell C checker processor src n R (by omega) hh
        ((Nat.le_add_right ..).trans hcap) j ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        description hcap).endpoint :=
  boundary_not_linked hn hh hp pins hpin description hcap (.inr j) fun i he =>
    hj ⟨i, (Sum.inr_injective he).symm⟩

end Cells

section Diagram

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The exterior sites of the full rectangle for a spec: the terminal ports of the inputs and
gates, then the free input and output cells. -/
def rectangleExteriorSites (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (description : ℕ → ℕ)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    spec.Site (a + C.size) ↪ LinkerWords.Slot R n :=
  spec.sites (rectangleTerminalSites C checker processor src n R hn hh description hR)
    (rectangleInputCell C checker processor src n R hn hh hR)
    (rectangleOutputCell C checker processor src n R hn hh hR)
    (rectangleTerminalSites_ne_inputCell hn hh description hR)
    (rectangleTerminalSites_ne_outputCell hn hh description hR)
    (rectangleInputCell_ne_outputCell hn hh hR)

/-- The cell-level pins of a spec in the full rectangle. -/
noncomputable def rectanglePin (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    LinkerWords.Slot R n → Option Bool :=
  spec.pin (rectangleInputCell C checker processor src n R hn hh hR)
    (rectangleOutputCell C checker processor src n R hn hh hR)

/-- The verifier diagram: the compiled rectangle diagram with the spec's pins, and with the
bits `τ` assigned to the exterior sites in the order of `Fintype.equivFin`. By
`assignedDiagram_reindex`, any other order gives the same family of diagrams. -/
noncomputable def verifierDiagram (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size)))) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    LinkerWords.Diagram R n (2 * (consumerLayout C N.consumers).count + count * (n / 8)) :=
  let hR := (Nat.le_add_right ..).trans hcap
  ExteriorChoices.assignedDiagram
    (pinnedDiagram
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap)
      (rectanglePin spec (by omega) hh hR))
    ((Fintype.equivFin _).symm.toEmbedding.trans
      (rectangleExteriorSites spec (by omega) hh description hR)) τ

/-- Every exterior site is unlinked, provided the spec leaves no stream output free. -/
theorem rectangleExteriorSites_not_linked (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins)
    (x : spec.Site (a + C.size)) :
    rectangleExteriorSites spec (by omega) hh description ((Nat.le_add_right ..).trans hcap) x ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        description hcap).endpoint := by
  rcases x with w | i | j
  · rw [rectangleExteriorSites, ExteriorSpec.sites_terminal]
    exact rectangleTerminalPorts_not_linked C checker processor src n R count hn hh hp pins hpin
      description hcap (Fin.castAdd o w)
  · rw [rectangleExteriorSites, ExteriorSpec.sites_input]
    exact rectangleInputCell_not_linked hn hh hp pins hpin description hcap i.val
  · rw [rectangleExteriorSites, ExteriorSpec.sites_output]
    exact rectangleOutputCell_not_linked hn hh hp pins hpin description hcap j.val
      (hfree j.val j.property)

end Diagram

section Augmented

open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Jobs.Writer RegisterTrace RegisterTrace.Compiler.PublicWiring

/-- Pins of `t` flattened rows of `r + 2` words of `k` bits: the status and value words of the
last row read `1`, and every other bit is free. -/
def haltRowPins (r k t : ℕ) : Fin (t * ((r + 2) * k)) → Option Bool :=
  BitString.blocksEquiv.symm fun j => BitString.blocksEquiv.symm fun c b =>
    if j.val + 1 = t ∧ c.val < 2 then some ((BitString.equivFin k).symm 1 b) else none

/-- Pins of one clock's input `graphInput`: the public start row is pinned, the guessed rows
carry the halt pins of their last row, and the slot bits are free. -/
def clockInputPins {r k : ℕ} (S t : ℕ) (start : Row r k) :
    Fin (clockWidth (rowWidth r k) S t) → Option Bool :=
  Fin.append (Fin.append (fun i => some (packedRow start i)) (haltRowPins r k t)) fun _ => none

/-- The pins of the augmented public graph `augmentedGraphCircuit`.

* Inputs: both public start rows and the halt words of both clocks' last rows are pinned; the
  remaining row bits, the slot bits and the stream bits are free.
* Outputs: the check bits and final verdict of the main clock, the check bits of the auxiliary
  clock and the overall verdict are pinned to `true`. The event blocks are free. The stream
  outputs are pinned to `false`; they are linked, so this pin never reaches a word. -/
def augmentedExteriorSpec {r : ℕ} (w n t : ℕ) (s : Registers r) :
    ExteriorSpec
      ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
        clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
          (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t)
      (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
        (writerTicks (w + 1) n t * ((40 + 2) * 1) +
          writerTicks (w + 1) n t * outputWidth (w + 1))) +
        StreamPipeline.bitCount (w + 1) n t + 1) where
  input := Fin.append (Fin.append
      (clockInputPins ((w + 1) + 1) t (initialRow (busWidth r (w + 1) s.pc t) s))
      (clockInputPins ((w + 1) + 1) (writerTicks (w + 1) n t)
        (initialRow (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
          (writerInitial r (w + 1) n t))))
    fun _ => none
  output := Fin.append (Fin.append (Fin.append
      (Fin.append (Fin.append (fun _ => some true) fun _ => none) fun _ => some true)
      (Fin.append (fun _ => some true) fun _ => none))
    fun _ => some false) fun _ => some true

/-- The augmented spec leaves no stream output free. -/
theorem augmentedExteriorSpec_output_not_stream {r : ℕ} (w n t : ℕ) (s : Registers r) (j)
    (hj : (augmentedExteriorSpec w n t s).output j = none) :
    j ∉ Set.range (augmentedReadOutputIndex r (w + 1) n t) := by
  rintro ⟨i, rfl⟩
  unfold augmentedExteriorSpec augmentedReadOutputIndex Fin.castSucc at hj
  dsimp only at hj
  rw [Fin.append_left, Fin.append_right] at hj
  exact Option.some_ne_none _ hj

/-- Every exterior site of the augmented verifier diagram is unlinked. -/
theorem augmentedExteriorSites_not_linked (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
    (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R) (x : spec.Site (_ + C.size)),
      rectangleExteriorSites spec (by omega) hh description ((Nat.le_add_right ..).trans hcap) x ∉
        Set.range (rectangleDiagram C checker processor src n R (processorCount (w + 1) n t) hn
          hh hp (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) description hcap).endpoint :=
  fun hcap => rectangleExteriorSites_not_linked _ hn hh hp _ _ description hcap
    (augmentedExteriorSpec_output_not_stream w n t s)

end Augmented

end Cslib.WordRAM.Probe.NativeTraceCheck

end

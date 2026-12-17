/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CompleteGraphLabels
public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
public import CslibFrontier.Computability.WordRAM.Trace.TerminalFanoutPorts
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import all CslibFrontier.Computability.WordRAM.Trace.TerminalFanoutPorts
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
import Mathlib.Tactic.FinCases

/-! # Terminal fan-out ports of the full physical rectangle -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.ConsumerIngress

private def consumersAfterRows {a o : ℕ} (C : Circuit signature a o) (N : NativeLayout)
    (description : ℕ → ℕ) : ℕ → ℕ :=
  (afterRows (C.size + o)
    (RegisterTrace.Compiler.ConsumerIngress.initial N.rows N.consumers a
      (C.size + o) description)).mem

/-- Physical third slots for the final upstream value of each original wire in the
full checker-and-private rectangle. -/
def rectangleTerminalPorts {a o : ℕ} (C : Circuit signature a o) (checker processor : Desc)
    (src n R : ℕ) (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (description : ℕ → ℕ) (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    Fin (a + C.size + o) ↪ LinkerWords.Slot R n := by
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  let G := consumerLayout C N.consumers
  let after := consumersAfterRows C N description
  let m := circuitConsumerMemory C G (consumerOrder C) after
  exact (packedTerminalFanoutPorts G m checker n hn hh).trans (liftSlots hR)

/-- The third port of a checker record uses the original rectangle numbering. -/
def rectangleThirdPort {a o : ℕ} (C : Circuit signature a o) (checker processor : Desc)
    (src n R : ℕ) (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R)
    (v : Fin (a + C.size + o + (orderedConsumers C).length)) : LinkerWords.Slot R n :=
  liftSlots hR (packedIncidenceSlot checker n _ hn hh (v, 2))

private theorem appendEndpoints_mem {a b : ℕ} {β : Type*}
    (left : (Fin a × Fin 2) ↪ β) (right : (Fin b × Fin 2) ↪ β)
    (h : ∀ l r, left l ≠ right r) (x : β) :
    x ∈ Set.range (appendEndpoints left right h) ↔
      x ∈ Set.range left ∨ x ∈ Set.range right := by
  constructor
  · rintro ⟨⟨i, j⟩, he⟩
    induction i using Fin.addCases with
    | left i =>
      rw [appendEndpoints_left] at he
      exact .inl ⟨(i, j), he⟩
    | right i =>
      rw [appendEndpoints_right] at he
      exact .inr ⟨(i, j), he⟩
  · rintro (⟨⟨i, j⟩, he⟩ | ⟨⟨i, j⟩, he⟩)
    · exact ⟨(Fin.castAdd b i, j), (appendEndpoints_left _ _ h i j).trans he⟩
    · exact ⟨(Fin.natAdd a i, j), (appendEndpoints_right _ _ h i j).trans he⟩

/-- A checker third port is free in the actual full matching precisely when it
comes from the terminal upstream table. Stream links use only the second port
of a designated output and private payload slots. -/
theorem rectangleDiagram_unmatched_third_iff {a o : ℕ} (C : Circuit signature a o)
    (checker processor : Desc) (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (v : Fin (a + C.size + o + (orderedConsumers C).length)) :
    let hR : (rectangle C checker processor src n R).checkerCount ≤ R :=
      (Nat.le_add_right ..).trans hcap
    let x := rectangleThirdPort C checker processor src n R (by omega) hh hR v
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    x ∉ Set.range D.endpoint ↔
      ∃! w,
        rectangleTerminalPorts C checker processor src n R (by omega) hh description hR w = x := by
  intro hR x D
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  let G := consumerLayout C N.consumers
  let A := writtenCheckerDiagram C checker processor src n R (by omega) hh description
  let left := A.endpoint.trans (liftSlots hR)
  let right := streamEndpoints C checker processor n N.consumers count R
    hn hh hp pins hpin hcap
  let place := packedIncidenceSlot checker n (G.wireCount + G.count) (by omega) hh
  have hx : x = liftSlots hR (place (v, 2)) := rfl
  have hright : x ∉ Set.range right := by
    rintro ⟨⟨i, j⟩, hj⟩
    fin_cases j
    · have he : right (i, 0) = liftSlots hR (place (outputVertex C (pins i) N.consumers, 1)) := by
        apply Prod.ext <;> apply Fin.ext <;> rfl
      change right (i, 0) = x at hj
      rw [he, hx] at hj
      have hf := congrArg Prod.snd (place.injective ((liftSlots hR).injective hj))
      have hv := congrArg Fin.val hf
      change 1 = 2 at hv
      omega
    · have hrow := (place (v, 2)).1.isLt
      have hb := (finalStreamBounds C checker processor n N.consumers count hn hh hp pins i).2.1
      have hpos := congrArg (fun s : LinkerWords.Slot R n => s.1.val) hj
      change (finalStreamLink C checker processor n N.consumers count (by omega) hh pins
        i).privateProcessor = (place (v, 2)).1.val at hpos
      exact hrow.not_ge (hpos ▸ hb)
  have hsplit : x ∈ Set.range D.endpoint ↔ x ∈ Set.range left ∨ x ∈ Set.range right := by
    dsimp only [D, rectangleDiagram, id_eq]
    rw [appendEndpoints_mem]
  rw [hsplit, or_iff_left hright]
  rw [hx]
  let after := consumersAfterRows C N description
  let m := circuitConsumerMemory C G (consumerOrder C) after
  let table := circuitConsumerMemory_valid C G (consumerOrder C) after le_rfl
  let E := matchedPackedPorts G m table checker n (by omega) hh
  let e := LinkerWords.endpointOrder G.count
  have hleft : liftSlots hR (place (v, 2)) ∈ Set.range left ↔ place (v, 2) ∈ Set.range E := by
    constructor
    · rintro ⟨z, hz⟩
      change liftSlots hR (E (e z)) = liftSlots hR (place (v, 2)) at hz
      exact ⟨e z, (liftSlots hR).injective hz⟩
    · rintro ⟨z, hz⟩
      refine ⟨e.symm z, ?_⟩
      change liftSlots hR (E (e (e.symm z))) = liftSlots hR (place (v, 2))
      rw [e.apply_symm_apply, hz]
  rw [hleft, packed_unmatched_third_port_iff G m table checker n (by omega) hh v]
  constructor
  · rintro ⟨w, hw⟩
    let T := rectangleTerminalPorts C checker processor src n R (by omega) hh description hR
    have he : T w = liftSlots hR (place (v, 2)) := congrArg (liftSlots hR) hw
    exact ⟨w, he, fun y hy => T.injective (hy.trans he.symm)⟩
  · rintro ⟨w, hw, _⟩
    exact ⟨w, (liftSlots hR).injective hw⟩

/-- The actual linker over the full rectangle never changes a terminal fan-out slot. -/
theorem rectangleTerminalPorts_not_linked {a o : ℕ} (C : Circuit signature a o)
    (checker processor : Desc) (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (w : Fin (a + C.size + o)) :
    let hR : (rectangle C checker processor src n R).checkerCount ≤ R :=
      (Nat.le_add_right ..).trans hcap
    rectangleTerminalPorts C checker processor src n R (by omega) hh description hR w ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        description hcap).endpoint := by
  intro hR
  let J := rectangle C checker processor src n R
  let N := nativeLayout C J.circuitBase
  let G := consumerLayout C N.consumers
  let after := consumersAfterRows C N description
  let m := circuitConsumerMemory C G (consumerOrder C) after
  obtain ⟨v, hv⟩ := packedTerminalFanoutPorts_third G m checker n (by omega) hh w
  let T := rectangleTerminalPorts C checker processor src n R (by omega) hh description hR
  have he : T w = rectangleThirdPort C checker processor src n R (by omega) hh hR v :=
    congrArg (liftSlots hR) hv
  change T w ∉ _
  rw [he]
  apply (rectangleDiagram_unmatched_third_iff C checker processor src n R count hn hh hp pins
    hpin description hcap v).mpr
  exact ⟨w, he, fun z hz => T.injective (hz.trans he.symm)⟩

end Cslib.WordRAM.Probe.NativeTraceCheck

end

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
import Mathlib.Tactic.FinCases

/-! # Live exterior ports of the emitted checker rectangle -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Jobs
open RegisterTrace.Jobs.CheckerPins

private def boundaryIncidence {n o : ℕ} (C : Circuit signature n o) (base : ℕ) :
    Fin n ⊕ Fin o ↪
      Fin ((consumerLayout C base).wireCount + (consumerLayout C base).count) × Fin 3 where
  toFun
    | .inl i => (⟨i.val, by have := i.isLt; change i.val < n + C.size + o + _; omega⟩, 0)
    | .inr i => (⟨n + C.size + i.val, by
        have := i.isLt
        change n + C.size + i.val < n + C.size + o + _
        omega⟩, 1)
  inj' a b h := by
    have hp := congrArg (fun z => z.1.val) h
    have hq := congrArg (fun z => z.2.val) h
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (Fin.ext hp)
    · change 0 = 1 at hq
      omega
    · change 1 = 0 at hq
      omega
    · apply congrArg Sum.inr
      apply Fin.ext
      change n + C.size + i.val = n + C.size + j.val at hp
      omega

/-- The exterior input of an input vertex and exterior copy of an output vertex retain their
distinct physical coordinates in the original rectangle numbering. -/
def checkerBoundary {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) :
    Fin n ⊕ Fin o ↪ LinkerWords.Slot (rectangle C checker processor src width R).checkerCount
      width :=
  let L := rectangle C checker processor src width R
  let N := nativeLayout C L.circuitBase
  (boundaryIncidence C N.consumers).trans (packedIncidenceSlot checker width _ hn hh)

/-- Circuit inputs use field nine of their original input records. -/
theorem checkerBoundary_input_address {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) (i : Fin n) :
    let L := rectangle C checker processor src width R
    LinkerWords.address L.checkerBase
      (checkerBoundary C checker processor src width R hn hh (.inl i)) =
      pinAddress L.checkerBase width (delimit (eDesc checker)).length i.val 9 := by
  rfl

/-- Designated outputs use field ten of the original circuit output copy records. -/
theorem checkerBoundary_output_address {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) (i : Fin o) :
    let L := rectangle C checker processor src width R
    LinkerWords.address L.checkerBase
      (checkerBoundary C checker processor src width R hn hh (.inr i)) =
      pinAddress L.checkerBase width (delimit (eDesc checker)).length (n + C.size + i.val) 10 := by
  rfl

private theorem boundary_not_pair {n o : ℕ} (C : Circuit signature n o)
    (base : ℕ) (rest : ℕ → ℕ) (q : Fin n ⊕ Fin o)
    (i : Fin (consumerLayout C base).count) (j : Fin 4) :
    let G := consumerLayout C base
    let c := boundaryIncidence C base q
    pairWords G (circuitConsumerMemory C G (consumerOrder C) rest) i.val j ≠
      3 * c.1.val + c.2.val := by
  intro G c
  let m := circuitConsumerMemory C G (consumerOrder C) rest
  have ht := circuitConsumerMemory_valid C G (consumerOrder C) rest le_rfl
  have hu := (upstream_bound G m _ i.val (ht.wire i.val i.isLt) i.isLt.le).2
  have ho := (circuitConsumerMemory_pair C G (consumerOrder C) rest i).2
  change upstream G m (m (G.useBase + 2 * i.val)) i.val % 3 = 2 at hu
  change m (G.useBase + 2 * i.val + 1) = circuitOwner C (consumerOrder C i) at ho
  have hi : c.1.val < G.wireCount := by
    rcases q with q | q
    · have hq := q.isLt
      change q.val < n + C.size + o
      omega
    · have hq := q.isLt
      change n + C.size + q.val < n + C.size + o
      omega
  have hf := c.2.isLt
  fin_cases j
  · change upstream G m (m (G.useBase + 2 * i.val)) i.val ≠ 3 * c.1.val + c.2.val
    rcases q with q | q
    · change _ ≠ 3 * q.val
      omega
    · change _ ≠ 3 * (n + C.size + q.val) + 1
      omega
  · change 3 * (G.wireCount + i.val) ≠ 3 * c.1.val + c.2.val
    omega
  · change 3 * (G.wireCount + i.val) + 1 ≠ 3 * c.1.val + c.2.val
    omega
  · change m (G.useBase + 2 * i.val + 1) ≠ 3 * c.1.val + c.2.val
    rw [ho]
    rcases he : consumerOrder C i with ⟨g, a⟩ | z
    · have hg := g.isLt
      have ha := a.isLt.trans_le (arity_le_two (C.program.lines g).op)
      rcases q with q | q
      · have hq := q.isLt
        change 3 * (n + g.val) + a.val ≠ 3 * q.val
        omega
      · change 3 * (n + g.val) + a.val ≠ 3 * (n + C.size + q.val) + 1
        omega
    · rcases q with q | q
      · have hq := q.isLt
        change 3 * (n + C.size + z.val) ≠ 3 * q.val
        omega
      · change 3 * (n + C.size + z.val) ≠ 3 * (n + C.size + q.val) + 1
        omega

/-- None of the designated exterior ports is an endpoint of an internal pair emitted by
the compiler. Thus exterior input, witness and stream values can be set independently. -/
theorem checkerBoundary_not_linked {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) (description : ℕ → ℕ)
    (q : Fin n ⊕ Fin o) :
    checkerBoundary C checker processor src width R hn hh q ∉
      Set.range (writtenCheckerDiagram C checker processor src width R hn hh
        description).endpoint := by
  rintro ⟨u, hu⟩
  unfold writtenCheckerDiagram at hu
  dsimp only [LinkerWords.packedDiagram, Function.Embedding.trans_apply] at hu
  unfold checkerBoundary at hu
  dsimp only [Function.Embedding.trans_apply] at hu
  apply (packedIncidenceSlot checker width _ hn hh).injective at hu
  have hr := congrArg (fun v => 3 * v.1.val + v.2.val) hu
  simp only [Equiv.toEmbedding_apply, rawCoordinates_val] at hr
  exact boundary_not_pair C _ _ q _ _ hr

/-- The native linker preserves the exact exterior cells, regardless of their literal values. -/
theorem checkerBoundary_install {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (description mem : ℕ → ℕ) (q : Fin n ⊕ Fin o) :
    let J := rectangle C checker processor src width R
    let N := nativeLayout C J.circuitBase
    let a := LinkerWords.address J.checkerBase
      (checkerBoundary C checker processor src width R hn hh q)
    let D := writtenCheckerDiagram C checker processor src width R hn hh description
    ∀ bits : BitString (2 * (consumerLayout C N.consumers).count),
      LinkerWords.install D J.checkerBase mem bits a = mem a := by
  intro J N a D bits
  have h : a ∉ Set.range (LinkerWords.address J.checkerBase ∘ D.endpoint) := by
    rintro ⟨u, hu⟩
    exact checkerBoundary_not_linked C checker processor src width R hn hh description q
      ⟨u, LinkerWords.address_injective J.checkerBase hu⟩
  rw [LinkerWords.install, Function.extend_apply' _ _ _ h]

end Cslib.WordRAM.Probe.NativeTraceCheck

end

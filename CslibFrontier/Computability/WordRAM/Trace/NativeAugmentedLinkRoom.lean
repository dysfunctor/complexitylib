/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline

/-! # Space for the augmented graph's private links in the emitted endpoint tape -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Jobs.Writer Jobs.CheckerPins PublicCount
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open OutputBuses PublicWiring EventOutput PublicControl Probe RowAdjacency

private theorem orderedConsumers_output_le {a o : ℕ} (C : Circuit signature a o) :
    o ≤ (orderedConsumers C).length := by
  simp only [orderedConsumers, List.length_append, List.length_ofFn]
  omega

private theorem tag_count_ge {a o : ℕ} (C : Circuit signature a o) (ops tags : ℕ) :
    o + (orderedConsumers C).length ≤ (TagTape.circuitLayout C ops tags).count := by
  change o + (orderedConsumers C).length ≤ a + C.size + o + (orderedConsumers C).length
  omega

private theorem writerTicks_stream_le (w n t : ℕ) :
    StreamPipeline.bitCount w n t ≤ writerTicks w n t := by
  have hbits : StreamPipeline.bitCount w n t ≤ 2 * (w + 1) * t + n / 8 := by
    unfold StreamPipeline.bitCount processorCount
    exact Nat.div_mul_le_self _ _
  have hstep : 2 * (w + 1) ≤ 16 * w + 54 := by omega
  have ht := Nat.mul_le_mul_right t hstep
  unfold writerTicks
  omega

/-- After the public checker words have been built, the reserved stream-to-private link
records fit immediately after the existing pairs, in the former checker tag region. -/
theorem augmentedGraph_streamLinks_fit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)
    (h : WriterFits r (w + 1) n t) (base : ℕ) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let N := nativeLayout C base
    N.pairs + 8 * (consumerLayout C N.consumers).count +
        4 * StreamPipeline.bitCount (w + 1) n t ≤ N.pins := by
  intro C N
  let b := StreamPipeline.bitCount (w + 1) n t
  let u := writerTicks (w + 1) n t
  have hbu : b ≤ u := writerTicks_stream_le _ _ _
  have hout := orderedConsumers_output_le C
  have htag : 4 * b ≤ (TagTape.circuitLayout C N.opcodes N.tags).count := by
    change (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1 +
      (u * ((40 + 2) * 1) + u * outputWidth (w + 1)) + b + 1) ≤
        (orderedConsumers C).length at hout
    have hcount := tag_count_ge C N.opcodes N.tags
    omega
  change N.tags + 4 * b ≤ N.tags + (TagTape.circuitLayout C N.opcodes N.tags).count
  exact Nat.add_le_add_left htag _

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

end

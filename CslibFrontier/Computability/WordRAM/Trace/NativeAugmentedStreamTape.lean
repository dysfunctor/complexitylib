/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeAugmentedLinkRoom
public import CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
public import CslibFrontier.Computability.WordRAM.Trace.NativeStreamLinks
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeStreamLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.PackedPinSweep
import all CslibFrontier.Computability.WordRAM.Trace.PackedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline

import Mathlib.Tactic.FinCases

/-! # Append the private stream endpoints to the actual native pair tape -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.OutputBuses RegisterTrace.Compiler.PublicWiring
open RegisterTrace.Compiler.RowAdjacency RegisterTrace.Compiler.PublicControl
open RegisterTrace.Compiler.EventOutput
open scoped Nat

/-- The complete emitted rectangle and its internal endpoint tape survive reuse of the
compilation-only tag cells. -/
theorem WrittenRectangle.reuseTags {a o : ℕ} {C : Circuit signature a o}
    {checker processor : Desc} {src width R : ℕ} {hn : 24 ≤ width}
    {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width}
    {description old new : ℕ → ℕ}
    (hw : WrittenRectangle C checker processor src width R hn hh description old)
    (hmem : let J := rectangle C checker processor src width R
      let N := nativeLayout C J.circuitBase
      ∀ a, a < N.tags ∨ N.pins ≤ a → new a = old a) :
    WrittenRectangle C checker processor src width R hn hh description new := by
  exact hw.congr fun a ha => hmem a (ha.imp_right And.left)

/-- Appending the stream records preserves the exact rectangle, the frame outside
the tag interval, and bounded words. -/
theorem streamLinksAfterRectangle_exec_frame (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (W start R w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)
    (h : WriterFits r (w + 1) n t) (checker processor : Desc) (description mem : ℕ → ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (hwidth : Fits W n) :
    let u := writerTicks (w + 1) n t
    let b := StreamPipeline.bitCount (w + 1) n t
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let J := rectangle C checker processor start n R
    let N := nativeLayout C J.circuitBase
    let count := processorCount (w + 1) n t
    let pins : Fin (count * (n / 8)) → _ := augmentedReadOutputIndex r (w + 1) n t
    let firstPin := (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (u * ((40 + 2) * 1) + u * outputWidth (w + 1))
    let L := ExteriorWrite.batchLayout C checker processor n N.consumers count N.tags firstPin
    let link := finalStreamLink C checker processor n N.consumers count (by omega) hh pins
    packedProcessorCount C (w + 1) n t ≤ R →
    Fits W (J.checkerBase + R * n) →
    WrittenRectangle C checker processor start n R (by omega) hh description mem →
    ∃ y, ExecWithin W ExteriorWrite.batchCode (ExteriorWrite.batchInitial L mem) y (41 * b + 2) ∧
      WrittenRectangle C checker processor start n R (by omega) hh description y.mem ∧
      (∀ (i : Fin b) (j : Fin 4), y.mem (N.tags + 4 * i.val + j.val) =
        ExteriorWrite.linkWords (link i) j) ∧
      (∀ a, a < N.tags ∨ N.tags + 4 * b ≤ a → y.mem a = mem a) ∧
      ∀ a, Fits W (mem a) → Fits W (y.mem a) := by
  intro u b C J N count pins firstPin L link hbudget hfit hw
  let V := (consumerLayout C N.consumers).wireCount + (consumerLayout C N.consumers).count
  have hroom : N.tags + 4 * b ≤ N.pins :=
    augmentedGraph_streamLinks_fit emit addr sel cmp family alu w n t p s advice dst h J.circuitBase
  have hworkers : V ⌈/⌉ (n / 24) + count ≤ R := hbudget
  have hN : Fits W N.pins := hfit.of_le (Nat.le_add_right ..)
  have hV : V ≤ N.pins := by
    change V ≤ N.tags + V
    exact Nat.le_add_left ..
  have hW : Fits W (V ⌈/⌉ (n / 24) + count) :=
    hfit.of_le (hworkers.trans ((Nat.le_mul_of_pos_right R (by omega)).trans (Nat.le_add_left ..)))
  have hpin (i : Fin (count * (n / 8))) : (pins i).val = firstPin + i.val :=
    augmentedReadOutputIndex_val r (w + 1) n t i
  obtain ⟨y, hy, hlinks, hmem⟩ := ExteriorWrite.batchCode_exec W C checker processor n N.consumers
    count N.tags firstPin hn hh hp pins hpin mem hwidth (hN.of_le hV) hW (hN.of_le hroom)
  refine ⟨y, hy, hw.reuseTags (fun a ha => hmem a (ha.imp_right (hroom.trans ·))),
    hlinks, hmem, ?_⟩
  intro a ha
  by_cases hframe : a < N.tags ∨ N.tags + 4 * b ≤ a
  · rwa [hmem a hframe]
  let i : Fin b := ⟨(a - N.tags) / 4, by omega⟩
  let j : Fin 4 := ⟨(a - N.tags) % 4, Nat.mod_lt _ (by decide)⟩
  have hidx : a = N.tags + 4 * i.val + j.val := by
    dsimp only [i, j]
    omega
  have hBounds := exteriorLink_bounds C checker processor n N.consumers count hn hh hp
    (pins i) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hword (f : Fin 4) : Fits W (ExteriorWrite.linkWords (link i) f) := by
    fin_cases f
    · exact hW.of_le (hBounds.1.le.trans (Nat.le_add_right ..))
    · exact hwidth.of_le hBounds.2.2.2.1.le
    · exact hW.of_le hBounds.2.2.1.le
    · exact hwidth.of_le hBounds.2.2.2.2.le
  rw [hidx, hlinks i j]
  exact hword j

/-- On the actual augmented graph, append all reserved stream-to-private links directly
behind its internal pairs. The exact signed checker and private frames, and the old
pairs, still satisfy the emitter's original specification. -/
theorem streamLinksAfterRectangle_exec (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (W start R w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)
    (h : WriterFits r (w + 1) n t) (checker processor : Desc) (description mem : ℕ → ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (hwidth : Fits W n) :
    let u := writerTicks (w + 1) n t
    let b := StreamPipeline.bitCount (w + 1) n t
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let J := rectangle C checker processor start n R
    let N := nativeLayout C J.circuitBase
    let count := processorCount (w + 1) n t
    let pins : Fin (count * (n / 8)) → _ := augmentedReadOutputIndex r (w + 1) n t
    let firstPin := (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (u * ((40 + 2) * 1) + u * outputWidth (w + 1))
    let L := ExteriorWrite.batchLayout C checker processor n N.consumers count N.tags firstPin
    let link := finalStreamLink C checker processor n N.consumers count (by omega) hh pins
    packedProcessorCount C (w + 1) n t ≤ R →
    Fits W (J.checkerBase + R * n) →
    WrittenRectangle C checker processor start n R (by omega) hh description mem →
    ∃ y, ExecWithin W ExteriorWrite.batchCode (ExteriorWrite.batchInitial L mem) y (41 * b + 2) ∧
      WrittenRectangle C checker processor start n R (by omega) hh description y.mem ∧
      ∀ (i : Fin b) (j : Fin 4), y.mem (N.tags + 4 * i.val + j.val) =
        ExteriorWrite.linkWords (link i) j := by
  intro u b C J N count pins firstPin L link hbudget hfit hw
  obtain ⟨y, hy, hrect, hlink, _, _⟩ :=
    streamLinksAfterRectangle_exec_frame emit addr sel cmp family alu W start R w n t
      p s advice dst h checker processor description mem hn hh hp hwidth hbudget hfit hw
  exact ⟨y, hy, hrect, hlink⟩

end Cslib.WordRAM.Probe.NativeTraceCheck

end

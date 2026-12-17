/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedPinRecord
public import CslibFrontier.Computability.WordRAM.Trace.PreparedPublicRectangle
public import CslibFrontier.Probability.PMF.Uniform
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PreparedGraphCheckers
import all CslibFrontier.Computability.WordRAM.Trace.PreparedNativeGraph

/-! # Native linking of the generated public checker rectangle -/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Cslib.Probability Circuits Circuits.Boolean
open RegisterTrace.BinaryChoice RegisterTrace.Compiler
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler.ConsumerIngress RegisterTrace.Compiler.PairSweep
open RegisterTrace.Jobs.CheckerPins
open scoped Nat

/-- The checker's literal template before the exterior and linker bits are supplied. -/
def checkerLiteral {n o : ℕ} (C : Circuit signature n o) (checker : Desc)
    (width gateSource tagBase : ℕ) (s : ℕ × ℕ) : Bool :=
  let records := checkerRecords C gateSource tagBase
  ((((checkerWords checker width records).map
    (List.map (Sum.elim id (fun _ => false))))[s.1]?).bind
    (fun word => word[s.2]?)).getD false

/-- The matching in the actual native endpoint tape on its canonical literal checker words. -/
def writtenCheckerDiagram {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width) (description : ℕ → ℕ) :
    let L := rectangle C checker processor src width R
    let N := nativeLayout C L.circuitBase
    LinkerWords.Diagram L.checkerCount width (2 * (consumerLayout C N.consumers).count) := by
  dsimp only
  let L := rectangle C checker processor src width R
  let N := nativeLayout C L.circuitBase
  let G := consumerLayout C N.consumers
  let after := (afterRows (C.size + o)
    (RegisterTrace.Compiler.ConsumerIngress.initial N.rows N.consumers n
      (C.size + o) description)).mem
  let m := circuitConsumerMemory C G (consumerOrder C) after
  let h := circuitConsumerMemory_valid C G (consumerOrder C) after le_rfl
  exact LinkerWords.packedDiagram G m h checker width hn hh fun s =>
    checkerLiteral C checker width N.opcodes N.tags (s.1.val, s.2.val)

/-- The exact linker clock is bounded by twice the number of allocated physical cells,
plus the two fixed loop instructions. -/
theorem writtenCheckerLinker_time_le {n o : ℕ} (C : Circuit signature n o)
    (checker processor : Desc) (src width R : ℕ) (hn : 24 ≤ width) :
    let L := rectangle C checker processor src width R
    let N := nativeLayout C L.circuitBase
    L.checkerCount ≤ R →
    LinkerWords.ticks (2 * (consumerLayout C N.consumers).count) ≤ 2 * (R * width) + 2 := by
  intro L N hR
  let G := consumerLayout C N.consumers
  have hcap : 0 < width / 24 := by omega
  have hcount : G.wireCount + G.count ≤ (width / 24) * L.checkerCount := by
    change G.wireCount + G.count ≤ (width / 24) * ((G.wireCount + G.count) ⌈/⌉ (width / 24))
    simpa only [Nat.nsmul_eq_mul] using le_smul_ceilDiv hcap (b := G.wireCount + G.count)
  have h₁ := Nat.mul_le_mul_left 24 hcount
  rw [← Nat.mul_assoc] at h₁
  have h₂ : 24 * (width / 24) ≤ width := by omega
  have h₃ := Nat.mul_le_mul h₂ hR
  rw [Nat.mul_comm width R] at h₃
  change 20 * (2 * G.count) + 2 ≤ _
  omega

end Cslib.WordRAM.Probe.NativeTraceCheck

end

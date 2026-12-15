/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RectangularWireGather
public import CslibFrontier.Computability.WordRAM.Trace.BatcherSequentialJoin
public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import all CslibFrontier.Computability.WordRAM.Trace.RecordGeneration
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import all CslibFrontier.Computability.WordRAM.Trace.RectangularWireGather

/-!
# Native removal of the nonpayload columns from public memory wire tapes
-/

public section

namespace Cslib.WordRAM.Probe.NativePayload

open Circuits Circuits.Boolean BitonicSort
open RegisterTrace.Compiler.PairSweep.DescriptorRelocation.BatcherTraversal

/-- The actual payload projection used between the sorter and the adjacent-row test. -/
def payloadCircuit {n : ℕ} (d k r : ℕ) (c : Circuit signature n (arity d * (k + r))) :
    Circuit signature n (2 ^ d * r) := (Circuit.wiring signature (payloadPin d k r)).comp c

/-- Sorter output followed by the actual payload projection of the local memory checker. -/
def sortedPayload (d a w : ℕ) :
    Circuit signature (arity d * ((a + d) + ((a + (w + w)) + 1)))
      (2 ^ d * ((a + (w + w)) + 1)) :=
  payloadCircuit d (a + d) ((a + (w + w)) + 1)
    (bitonicSortCircuit (Fin.castAdd ((a + (w + w)) + 1)) d true)

/-- The local memory checker consists of the sorted payload followed by the adjacent predicate. -/
theorem traceCheck_factor (d a w : ℕ) :
    traceCheck d a w = (adjacentCheck (2 ^ d) a w).toCircuit.comp (sortedPayload d a w) := by
  unfold traceCheck sortedPayload payloadCircuit
  rfl

/-- Drop the first `k` key references of every root record. -/
@[expose] def payloadLayout (d k r source target : ℕ) : RectangularWireGather.Layout :=
  ⟨source + k, k + r, r, 2 ^ d, target⟩

private theorem payloadWire {n : ℕ} (d k r : ℕ) (c : Circuit signature n (arity d * (k + r)))
    (i : Fin (2 ^ d * r)) :
    ((payloadCircuit d k r c).outputs i).toNat = (c.outputs (payloadPin d k r i)).toNat := by
  simp [payloadCircuit, Circuit.comp, Circuit.wiring, Function.comp_def]

/-- Gather the exact payload feed of the local predicate from the native sorter's compact root. -/
theorem payload_exec {n : ℕ} (W d k r dst : ℕ) (c : Circuit signature n (arity d * (k + r)))
    (R : Region) (mem : ℕ → ℕ) (hImage : RegionImage c R mem)
    (hSep : RectangularWireGather.Separated (payloadLayout d k r R.base dst))
    (hSrc : Fits W (RectangularWireGather.sourceEnd (payloadLayout d k r R.base dst)))
    (hDst : Fits W (dst + 2 ^ d * r)) :
    ∃ y, Exec W RectangularWireGather.code
        (RectangularWireGather.initial (payloadLayout d k r R.base dst) mem) y
        (11 * (2 ^ d * r) + 2) ∧
      (∀ i : Fin (2 ^ d * r),
        y.mem (dst + i.val) = ((payloadCircuit d k r c).outputs i).toNat) ∧
      ∀ a, a < dst ∨ dst + 2 ^ d * r ≤ a → y.mem a = mem a := by
  obtain ⟨y, he, hOut, hFrame⟩ := RectangularWireGather.code_exec W
    (payloadLayout d k r R.base dst) mem hSep hSrc hDst
  refine ⟨y, he, ?_, hFrame⟩
  intro i
  have hi : y.mem (dst + i.val) =
      mem (RectangularWireGather.sourceAt (payloadLayout d k r R.base dst) i.val) :=
    hOut i.val i.isLt
  rw [hi, payloadWire, ← hImage.compact]
  congr 1
  rw [payloadPin_val]
  dsimp only [RectangularWireGather.sourceAt, payloadLayout]
  omega

end Cslib.WordRAM.Probe.NativePayload

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean

/-- The pure live-probe projection at the memory-check input of the physical clock. -/
def probeProjection {n : ℕ} (checks t w : ℕ)
    (out : Circuit signature n (checks + t * outputWidth w)) :
    Circuit signature n (t * probeWidth w) :=
  (Circuit.wiring signature (probePins checks t w)).comp out

/-- Select the exact live probes, advancing past the extra clock outputs in each record. -/
@[expose] def probeLayout (checks t w source target : ℕ) : RectangularWireGather.Layout :=
  ⟨source + checks, outputWidth w, probeWidth w, t, target⟩

/-- Materialize the actual live-probe feed from the physical clock's designated output tape. -/
theorem probe_exec {n : ℕ} (W checks t w src dst : ℕ)
    (out : Circuit signature n (checks + t * outputWidth w)) (mem : ℕ → ℕ)
    (hImage : ∀ i : Fin (checks + t * outputWidth w),
      mem (src + i.val) = (out.outputs i).toNat)
    (hSep : RectangularWireGather.Separated (probeLayout checks t w src dst))
    (hSrc : Fits W (RectangularWireGather.sourceEnd (probeLayout checks t w src dst)))
    (hDst : Fits W (dst + t * probeWidth w)) :
    ∃ y, Exec W RectangularWireGather.code
        (RectangularWireGather.initial (probeLayout checks t w src dst) mem) y
        (11 * (t * probeWidth w) + 2) ∧
      (∀ i : Fin (t * probeWidth w),
        y.mem (dst + i.val) = ((probeProjection checks t w out).outputs i).toNat) ∧
      ∀ a, a < dst ∨ dst + t * probeWidth w ≤ a → y.mem a = mem a := by
  obtain ⟨y, he, hOut, hFrame⟩ := RectangularWireGather.code_exec W
    (probeLayout checks t w src dst) mem hSep hSrc hDst
  refine ⟨y, he, ?_, hFrame⟩
  intro i
  have hWire : ((probeProjection checks t w out).outputs i).toNat =
      (out.outputs (probePins checks t w i)).toNat := by
    simp [probeProjection, Circuit.comp, Circuit.wiring, Function.comp_def]
  have hi : y.mem (dst + i.val) =
      mem (RectangularWireGather.sourceAt (probeLayout checks t w src dst) i.val) :=
    hOut i.val i.isLt
  rw [hi, hWire, ← hImage, probePins_val]
  congr 1
  dsimp only [RectangularWireGather.sourceAt, probeLayout]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

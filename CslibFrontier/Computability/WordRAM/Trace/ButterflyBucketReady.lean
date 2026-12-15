/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan

/-!
# Readiness of the physically clipped bucket descriptor

The native inactive-row scan needs only the packet extent, the fixed
prefix extent and the end of the clipped literal tape. The first and
last copied words follow from the physical bucket interval.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan

open Layers Clock

/-- The actual packet and the ends of the two literal ranges imply every native accessor
bound for the physical inactive-row scan, including lanes with an empty clipped tape. -/
theorem physical_ready {h low t r k w m base : ℕ} (v : Position h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (fixedAt tape : ℕ) :
    let pre := (Clock.literals h low t advice).length
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G := physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) → Fits m (fixedAt + plen) →
    Fits m (tape + slice.length * w) → Ready G L m := by
  intro pre width P E G pad first plen L slice timeFit room fixedEnd tapeEnd
  have slots : P.slots = (SlotDirection.cells h low + h) * width := rfl
  have memFit : Fits m (base + 2 * ((SlotDirection.cells h low + h) * width)) :=
    room.of_le (by rw [← slots]; omega)
  have eReady : BucketEvents.Ready E m :=
    BucketEvents.physical_ready (low := low) (r := r) (k := k) (w := w) (base := base)
      v timeFit memFit
  have rows_le : G.rows ≤ E.rows := Nat.min_le_left ..
  have rows_inactive : G.rows ≤ pre - E.time := Nat.min_le_right ..
  have hChron : G.chron ≤ G.stride := Nat.le_add_right ..
  have hSource : Fits m (G.source + G.rows * G.stride) :=
    eReady.sourceEnd.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ rows_le) _)
  have hWidth : L.commandStart + 3 = E.chron := by
    change plen + 1 + (w + 1) + w + 3 = plen + ((w + 1 + w) + 1 + 3)
    omega
  have hPre : pre = pad + advice.length := by
    simp only [pre, Clock.literals, List.length_append, List.length_replicate, List.length_map, pad]
  have hLen : slice.length = LiteralSlices.count pad advice.length E.time E.rows :=
    Clock.bucketAdvice_length h low t advice v.2
  refine ⟨hChron, hSource, ?_⟩
  intro j hj
  let i := E.time + j
  have hInto : E.time ≤ i := Nat.le_add_right ..
  have hBefore : i < E.time + E.rows := Nat.add_lt_add_left (hj.trans_le rows_le) _
  have hInactive : i < pre := by omega
  refine ⟨fixedEnd, ?_, eReady.timeEnd.of_le hBefore.le, ?_, ?_⟩
  · rw [hWidth]
    exact eReady.wordWidth.of_le (Nat.le_add_right ..)
  · intro hp
    change pad ≤ i at hp
    change pad + first ≤ i
    have hFirst : first ≤ i - pad :=
      (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right hInto _)
    omega
  · intro hp
    change pad ≤ i at hp
    have hAddress : pad + (i - pad) = i := Nat.add_sub_of_le hp
    have hIn : first ≤ i - pad ∧ i - pad < first + slice.length := by
      rw [hLen]
      apply LiteralSlices.mem_iff.mpr
      exact ⟨by omega, hAddress.symm ▸ hInto, hAddress.symm ▸ hBefore⟩
    apply tapeEnd.of_le
    change tape + (i - (pad + first) + 1) * w ≤ tape + slice.length * w
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan

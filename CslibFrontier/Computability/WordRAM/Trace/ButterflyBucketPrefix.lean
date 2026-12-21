/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorLoop

/-!
# Native launch and layer verification in a cursor-zero bucket

One read-only program checks the four physical port buffers, the launch payload,
the predecessor copies, and the ordinary scheduled updates. Its verdict exposes
the two remaining tests on the chronological and sorter fields of the terminal row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketPrefix

open Layers Probe

/-- Run the launch and ordinary-layer checks on disjoint register banks. -/
def code : Code .exact 163 :=
  BucketLaunch.both BucketLaunch.code ComparatorLoop.code
    BucketLaunch.verdict ComparatorLoop.verdict

/-- The conjunction of launch and ordinary-layer acceptance. -/
def verdict : Fin 163 := Fin.natAdd 82 ComparatorLoop.verdict

/-- One native prefix checks the padding of the actual ports, the launch rows and the complete
scheduled history, including the carry copies. The chronological and sorted-memory tests can read
the same unchanged terminal rows after this prefix. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G := BucketLiterals.Scan.physical v low r k w base pre
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let copies := P.outBase true + SlotDirection.cells h low * width
    let last := P.outBase false + (SlotDirection.cells h low - 1) * width
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m code
        (BucketLaunch.pair (BucketLaunch.initial P (h * width) copies last E G L mem)
          (ComparatorLoop.initial v low r k w base mem)) y
        (55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
          31 * (G.rows * G.chron) +
          ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
        Clock.localRows pre cap start v.2 issued
          (Clock.recoverTicks pre cap.le v.2 src) = src ∧
        Neighbors.checks (Clock.physicalSchedule h low r k w) (fun _ => src) v.2 selected
          (Butterfly.selected mask ((finRotate _).symm v.1) inc)) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src copies last
    room timeFit literalReady ho hi fixed image
  have hOne : Fits m 1 := room.of_le (by omega)
  have B := ComparatorPlan.bounds_of_room h low r k w base m timeFit room
  obtain ⟨a, ha, hma, hba, hva⟩ :=
    BucketLaunch.exec v hv advice cover dense start fixedAt tape mem out inc
      room timeFit literalReady ho hi fixed image
  obtain ⟨b, hb, hmb, hbb, hvb⟩ := ComparatorLoop.exec v B mem out inc ho hi
  have hInit := BucketLaunch.initial_mem P (h * width) copies last E G L mem
  obtain ⟨y, run, hm, hbit, hy⟩ := BucketLaunch.both_exec BucketLaunch.verdict
    ComparatorLoop.verdict hOne ha hb hInit.symm (hma.trans hInit.symm) hmb hba hbb
  refine ⟨y, ?_, hm.trans hInit, hbit, hy.trans ?_⟩
  · apply run.mono
    change 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      31 * (G.rows * G.chron) + 13 +
      (ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 2) + 1 ≤ _
    omega
  · have hLayers := ComparatorLoop.checksAt_iff_layers v out inc
    dsimp only at hLayers
    rw [hva, hvb, hLayers]
    unfold Neighbors.checks
    tauto

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketPrefix

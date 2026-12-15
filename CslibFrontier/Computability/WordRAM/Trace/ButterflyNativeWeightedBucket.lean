/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBucket

/-!
# Native realization of the weighted cursor-zero coefficient tensor

One deterministic native program checks launch, scheduled updates,
chronology and sorted memory, then multiplies their binary verdicts by the
actual terminal coefficient weight. The entire initialized packet is
preserved for subsequent uses.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Layers Clock Probe

private def memoryTerminal : Code .exact 201 :=
  BucketLaunch.both SortedMemoryBucket.code BucketTerminal.code
    SortedMemoryBucket.verdict BucketTerminal.verdict

private abbrev memoryVerdict : Fin 201 := Fin.natAdd 182 BucketTerminal.verdict

/-- Native Boolean realization of the full zero-cursor coefficient tensor. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 1936 :=
  BucketLaunch.both (BucketReplay.code p) memoryTerminal BucketReplay.verdict memoryVerdict

/-- Native realization using the selected executable instruction fetch. -/
def codeWith (lookup : Code .exact 7) : Code .exact 1936 :=
  BucketLaunch.both (BucketReplay.codeWith lookup) memoryTerminal BucketReplay.verdict memoryVerdict

/-- Embedded instructions reproduce the original weighted verifier. -/
theorem codeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    codeWith (Chronological.Fetch.Backend.embedded p).program = code p := by
  simp only [codeWith, code, BucketReplay.codeWith_embedded]

/-- Final verdict of the weighted bucket. -/
abbrev verdict : Fin 1936 := Fin.natAdd 1735 (Fin.natAdd 182 BucketTerminal.verdict)

/-- Runtime fetch shares the same memory as the other read-only verifiers. -/
noncomputable def initialWith {h w : ℕ} (dispatch : Chronological.Fetch.Backend)
    (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) : Data 1936 :=
  BucketLaunch.pair
    (BucketReplay.initialWith dispatch v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch)
    (BucketLaunch.pair
      (SortedMemoryBucket.initial (SortedMemoryGeometry.layout v low r k w base)
        h low r k w mem memoryScratch)
      (BucketTerminal.initial v low r k w base fixedAt t mem))

/-- The complete memory image is shared by the three read-only component programs. -/
noncomputable def initial {h w : ℕ} (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) : Data 1936 :=
  BucketLaunch.pair
    (BucketReplay.initial v low t r k base fixedAt tape advice mem
      offsetScratch columnScratch eventScratch)
    (BucketLaunch.pair
      (SortedMemoryBucket.initial (SortedMemoryGeometry.layout v low r k w base)
        h low r k w mem memoryScratch)
      (BucketTerminal.initial v low r k w base fixedAt t mem))

/-- Embedded instructions reproduce the original weighted verifier's template. -/
theorem initialWith_embedded {q h w : ℕ} (p : List (Jobs.Instruction .exact q))
    (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) :
    initialWith (Chronological.Fetch.Backend.embedded p) v low t r k base fixedAt tape advice mem
        offsetScratch columnScratch eventScratch memoryScratch =
      initial v low t r k base fixedAt tape advice mem
        offsetScratch columnScratch eventScratch memoryScratch := by
  simp only [initialWith, initial, BucketReplay.initialWith_embedded]

/-- The program returns exactly the physical coefficient-network tensor at cursor zero
on the prepared four-port, fixed-register and clipped advice image. -/
theorem exec_with {h low t r k w m base : ℕ} (dispatch : Chronological.Fetch.Backend)
    (v : Position h) (hv : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) (bits : Arc h → Port h low r k w → Bool) :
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
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let launchCost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      31 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
    let columnCost := 110 * k + 3 * dispatch.ticks + 11 * (w + 1) + 533
    let eventCost :=
      88 * k + 3 * dispatch.ticks + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 503
    let replayCost := launchCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
      (2 ^ low * eventCost + 2) + 1) + 1
    let memoryCost := 2 ^ low * (22 * (w + 1) + 33 * w + 170) + 2
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
    Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
    Fits m (fixedAt + plen) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    dispatch.Sound m p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
    (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m (codeWith dispatch.program)
        (initialWith dispatch v low t r k base fixedAt tape advice mem
          offsetScratch columnScratch eventScratch memoryScratch) y
        (replayCost + (memoryCost + (22 * k + 10) + 1) + 1) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧
      y.regs verdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        cap cmp control alu p start BucketTerminal.haltOne).tensor v bits := by
  intro pre cap width P E G pad first plen L slice out inc launchCost columnCost eventCost
    replayCost memoryCost hRoom hTime hLiteral hFixed hR hk hw hBudget hK h13 sound ho hi hf hTape
  classical
  have hOne := h13.of_le (by decide : 1 ≤ 13)
  have hPacket : Fits m (base + 4 * P.slots) := hRoom.of_le (Nat.le_add_right ..)
  obtain ⟨a, ha, ham, hab, hav⟩ := BucketReplay.exec_with dispatch v hv cmp control alu p advice
    cover dense start fixedAt tape mem offsetScratch columnScratch eventScratch out inc
      hRoom hTime hLiteral
      hFixed hR hk hw hBudget hK h13 sound ho hi hf hTape
  obtain ⟨b, hb, hbm, hbb, hbv⟩ := SortedMemoryBucket.exec (base := base) v mem memoryScratch
    out inc hTime hPacket hw ho hi
  obtain ⟨c, hc, hcm, hcb, hcv⟩ := BucketTerminal.exec (base := base) v hv pre cap start fixedAt
    mem out hPacket hTime hk hFixed ho hf
  let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
  let outs := Butterfly.selected mask v.1 out
  let ins := Butterfly.selected mask ((finRotate _).symm v.1) inc
  let src := FreeInput.input outs
  let literal := Clock.issuedLiteral (low := low) E.time pad first slice
  let route := Butterfly.checks mask (fun _ _ => true) v out inc
  let localOK := Clock.BucketChecks pre cap cmp control alu p start v.2 literal outs ins
  let enabled := route ∧ localOK
  let weight := Clock.lastWeight pre cap start BucketTerminal.haltOne v.2
    (Clock.recoverTicks pre cap.le v.2 src)
  let tensor := (Clock.physicalNetwork (Clock.literals h low t advice)
    cap cmp control alu p start BucketTerminal.haltOne).tensor v bits
  have hTests :
      (a.regs BucketReplay.verdict = 1 ∧ b.regs SortedMemoryBucket.verdict = 1) ↔ enabled := by
    rw [hav, hbv]
    simp only [enabled, route, localOK, Clock.BucketChecks, literal, outs, ins, mask,
      Chronological.Bucket.edge, SortedMemoryGeometry.edge, Function.comp_def]
    tauto
  have hWeight : c.regs BucketTerminal.verdict = weight := hcv
  have hTensor : tensor = if enabled then weight else 0 := by
    change (Clock.physicalNetwork (Clock.literals h low t advice)
      cap cmp control alu p start BucketTerminal.haltOne).tensor v bits = _
    rw [Clock.tensor_eq_issuedBucket advice cover cmp control alu p start BucketTerminal.haltOne
      v hv bits, Clock.weightedBucket_eq_checks]
    by_cases hr : route
    · have hr' : Butterfly.checks mask (fun _ _ => true) v out inc := hr
      rw [ite_eq_left hr']
      change (if localOK then weight else 0) = _
      simp only [enabled, hr, true_and]
    · have hr' : ¬ Butterfly.checks mask (fun _ _ => true) v out inc := hr
      rw [ite_eq_right hr']
      simp only [enabled, hr, false_and, ite_false]
  have hInitB := SortedMemoryBucket.initial_mem (SortedMemoryGeometry.layout v low r k w base)
    h low r k w mem memoryScratch
  have hInitC := BucketTerminal.initial_mem v low r k w base fixedAt t mem
  obtain ⟨d, hd, hdm, hdb, hdv⟩ := BucketLaunch.both_exec
    SortedMemoryBucket.verdict BucketTerminal.verdict hOne hb hc
      (hInitC.trans hInitB.symm) (hbm.trans hInitB.symm) (hcm.trans hInitC.symm) hbb hcb
  have hInitA := BucketReplay.initial_mem_with dispatch v low t r k base fixedAt tape advice mem
    offsetScratch columnScratch eventScratch
  obtain ⟨y, hy, hm, hbit, hval⟩ := BucketLaunch.both_exec BucketReplay.verdict memoryVerdict
    hOne ha hd (hInitB.trans hInitA.symm) (ham.trans hInitA.symm) hdm hab hdb
  have ht : y.regs verdict = 1 ↔ enabled ∧ weight = 1 := by
    exact hval.trans <| (and_congr Iff.rfl hdv).trans <|
      and_assoc.symm.trans (and_congr hTests (congrArg (· = 1) hWeight).to_iff)
  have hyBound : y.regs verdict ≤ 1 := hbit
  refine ⟨y, hy, hm.trans hInitA, hyBound, ?_⟩
  change y.regs verdict = tensor
  rw [hTensor]
  by_cases he : enabled
  · rw [ite_eq_left he]
    by_cases hw' : weight = 1
    · rw [hw']
      exact ht.mpr ⟨he, hw'⟩
    · have hY : y.regs verdict ≠ 1 := fun h => hw' (ht.mp h).2
      have hWB : weight ≤ 1 := hWeight ▸ hcb
      have hyZero : y.regs verdict = 0 := by omega
      have hWeightZero : weight = 0 := by omega
      exact hyZero.trans hWeightZero.symm
  · rw [ite_eq_right he]
    have hY : y.regs verdict ≠ 1 := fun h => he (ht.mp h).1
    have hyZero : y.regs verdict = 0 := by omega
    exact hyZero
/-- The program returns exactly the physical coefficient-network tensor at cursor zero
on the prepared four-port, fixed-register and clipped advice image. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : RowAdjacency.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) (eventScratch : Data 238)
    (memoryScratch : Data 89) (bits : Arc h → Port h low r k w → Bool) :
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
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let launchCost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      31 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 126) + 16
    let columnCost := 110 * k + 9 * p.length + 11 * (w + 1) + 545
    let eventCost := 88 * k + 9 * p.length + 11 * (w + 1) + 16 * EventOutput.probeWidth w + 515
    let replayCost := launchCost + (((r + 2) * (2 ^ low * columnCost + 560) + 2) +
      (2 ^ low * eventCost + 2) + 1) + 1
    let memoryCost := 2 ^ low * (22 * (w + 1) + 33 * w + 170) + 2
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
    Fits m (2 ^ (h + low)) → BucketLiterals.Scan.Ready G L m →
    Fits m (fixedAt + plen) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Chronological.Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ ins ∈ p, Chronological.Fetch.FitsFields m (fields (some ins))) →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
    (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m (code p)
        (initial v low t r k base fixedAt tape advice mem
          offsetScratch columnScratch eventScratch memoryScratch) y
        (replayCost + (memoryCost + (22 * k + 10) + 1) + 1) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧
      y.regs verdict = (Clock.physicalNetwork (Clock.literals h low t advice)
        cap cmp control alu p start BucketTerminal.haltOne).tensor v bits := by
  intro pre cap width P E G pad first plen L slice out inc launchCost columnCost eventCost
    replayCost memoryCost hRoom hTime hLiteral hFixed hR hk hw hBudget hK h13 hFits ho hi hf hTape
  obtain ⟨y, hr, hm, hb, hv'⟩ := exec_with (base := base)
    (Chronological.Fetch.Backend.embedded p) v hv cmp control alu p advice cover dense start fixedAt
      tape mem offsetScratch columnScratch eventScratch memoryScratch bits hRoom hTime hLiteral
      hFixed hR hk hw hBudget hK h13 (Chronological.Fetch.Backend.embedded_sound p mem hFits)
        ho hi hf hTape
  rw [codeWith_embedded, initialWith_embedded] at hr
  have hColumn : 110 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) + 533 = columnCost := by
    dsimp only [columnCost]
    omega
  have hEvent : 88 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) +
      16 * EventOutput.probeWidth w + 503 = eventCost := by
    dsimp only [eventCost]
    omega
  simp only [Chronological.Fetch.Backend.embedded, hColumn, hEvent] at hr
  exact ⟨y, hr, hm, hb, hv'⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

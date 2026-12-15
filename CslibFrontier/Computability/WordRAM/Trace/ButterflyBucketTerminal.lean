/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedBucket
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyClockWitnesses
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan

/-!
# Native terminal weight of a cursor-zero bucket

The terminal coefficient weight is one for a halt returning one. Other
buckets have weight one. The final bucket reads the two actual source-row
header words, using the fixed initial row when the public clock is empty.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal

open Layers Clock RowAdjacency Chronological.Prepare

/-- The terminal weight used by the physical coefficient network. -/
@[expose] def haltOne {r : ℕ} : Result r → ℕ
  | .halt val => (decide (val = 1)).toNat
  | _ => 0

private def last (h low : ℕ) : Lane h × Offset low :=
  Batcher.coordinates h low (Clock.finalPos h low)

private abbrev control : Fin 3 → Fin 19 := Fin.natAdd 16
private abbrev final : Fin 19 := control 0
private abbrev one : Fin 19 := control 1
private abbrev status : Fin 19 := Fin.castAdd 3 Chronological.Header.status
private abbrev value : Fin 19 := Fin.castAdd 3 Chronological.Header.value

/-- Boolean word equal to the coefficient terminal weight. -/
abbrev verdict : Fin 19 := Fin.natAdd 16 (2 : Fin 3)

private def yes : Code .exact 19 := .op (.const verdict 1)
private def no : Code .exact 19 := .op (.const verdict 0)

private def compare : Code .exact 19 :=
  .branch (.eq status one) (.branch (.eq value one) yes no) no

/-- Read and test the header only in the final bucket. -/
def code : Code .exact 19 :=
  .branch (.eq final one) (.seq (pairCode Chronological.Header.code
    (.op (.copy (1 : Fin 3) (1 : Fin 3)))) compare) yes

private def controlInput (isFinal : Bool) (mem : ℕ → ℕ) : Data 3 :=
  ⟨![isFinal.toNat, 1, 0], mem⟩

private def headerInput (atWord k : ℕ) (isFinal : Bool) (mem : ℕ → ℕ) : Data 19 :=
  BucketLaunch.pair (Chronological.Header.initial atWord k mem) (controlInput isFinal mem)

private theorem compare_exec {m : ℕ} (x : Data 19) (hOne : Fits m 1) (hConst : x.regs one = 1) :
    ExecWithin m compare x (x.set verdict
      (if x.regs status = 1 ∧ x.regs value = 1 then 1 else 0)) 4 := by
  wram_exec [compare, yes, no, hConst, hOne] <;> simp_all

private theorem row_weight {r k : ℕ} (row : Row r k) :
    (readRow row).elim 0 haltOne =
      if (row .status).val = 1 ∧ (row .value).val = 1 then 1 else 0 := by
  unfold readRow
  generalize (row .status).val = s
  rcases s with _ | _ | _ | n
  · rfl
  · by_cases he : (row .value).val = 1 <;> simp [haltOne, he]
  · rfl
  · rfl

private theorem read_exec {m r k w : ℕ} (atWord : ℕ) (isFinal : Bool) (mem : ℕ → ℕ)
    (before : BitString (tickWidth r k w)) (room : Fits m (atWord + k + k)) (width : k ≤ m)
    (hOne : Fits m 1) (image : PackedFieldScan.bits mem atWord ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    ∃ y, ExecWithin m code (headerInput atWord k isFinal mem) y (22 * k + 10) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict =
        if isFinal then (readRow (rowPart before)).elim 0 haltOne else 1) := by
  let x := headerInput atWord k isFinal mem
  cases isFinal
  · have hGuard : ¬ (Cond.eq final one).Holds x := by
      change ¬ (0 : ℕ) = 1
      decide
    let y := x.set verdict 1
    have run : ExecWithin m code x y 3 :=
      ExecWithin.branch_neg hGuard (ExecWithin.const hOne)
    have hy : y.regs verdict = 1 := Data.set_regs_self _ _ _
    exact ⟨y, run.mono (by omega), rfl, hy.le, hy⟩
  · obtain ⟨a, ha, ham, hs, hv⟩ := Chronological.Header.exec_row atWord mem before room width image
    let t := controlInput true mem
    let b := BucketLaunch.pair a t
    have hGuard : (Cond.eq final one).Holds x := by
      change (1 : ℕ) = 1
      rfl
    have hConst : b.regs one = 1 := rfl
    have bs : b.regs status = (rowPart before .status).val := by
      simpa only [b, BucketLaunch.pair, Fin.addCases_left] using hs
    have bv : b.regs value = (rowPart before .value).val := by
      simpa only [b, BucketLaunch.pair, Fin.addCases_left] using hv
    have runA : ExecWithin m (pairCode Chronological.Header.code (.op (.copy (1 : Fin 3) 1)))
        x b (22 * k + 5) :=
      pair_exec (T := 22 * k + 4) (U := 1) ha (ExecWithin.copy_self (d := (1 : Fin 3)))
        rfl ham rfl
    let y := b.set verdict (if b.regs status = 1 ∧ b.regs value = 1 then 1 else 0)
    have hy : y.regs verdict = if b.regs status = 1 ∧ b.regs value = 1 then 1 else 0 :=
      Data.set_regs_self _ _ _
    have runB := compare_exec b hOne hConst
    refine ⟨y, (ExecWithin.branch_pos hGuard (runA.seq runB)).mono (by omega), ham, ?_, ?_⟩
    · rw [hy]
      split <;> decide
    · rw [hy, bs, bv, row_weight]
      rfl

private theorem recovered_row {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (start : Row r k) (l : Lane h)
    (src : Offset low → BitString (tickWidth r k w + memoryWidth h low w)) (o : Offset low) :
    field pre cap (@Tick.row r k w) (fun _ => start) l (recoverTicks pre cap l src) o =
      if pre ≤ (Batcher.row l o).val ∧ (Batcher.row l o).val < pre + t then
        rowPart (src o ∘ Fin.castAdd (memoryWidth h low w)) else start := by
  unfold field
  split
  · rename_i ho
    have he : position pre cap ⟨(Batcher.row l o).val - pre, by omega⟩ = Batcher.row l o := by
      apply Fin.ext
      change pre + ((Batcher.row l o).val - pre) = _
      omega
    simp [ho, recoverTicks, he, Batcher.coordinates_row, Tick.row]
  · rename_i ho
    simp [ho]

private noncomputable def sourceWord {h low r k w : ℕ} (v : Position h) (ticks : ℕ)
    (start : Row r k) (out : Bool → Port h low r k w → Bool) : BitString (tickWidth r k w) :=
  if ticks = 0 then pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  else
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask (physicalSchedule h low r k w))
      v.1 out)
    src (last h low).2 ∘ Fin.castAdd (memoryWidth h low w)

private theorem weight_eq {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (v : Position h) (start : Row r k) (out : Bool → Port h low r k w → Bool) :
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask (physicalSchedule h low r k w))
      v.1 out)
    lastWeight pre cap start haltOne v.2 (recoverTicks pre cap.le v.2 src) =
      if v.2 = (last h low).1 then (readRow (rowPart (sourceWord v t start out))).elim 0 haltOne
      else 1 := by
  intro src
  unfold lastWeight
  change (if v.2 = (last h low).1 then
    (readRow (field pre cap.le (@Tick.row r k w) (fun _ => start) v.2
      (recoverTicks pre cap.le v.2 src) (last h low).2)).elim 0 haltOne else 1) = _
  split
  · rename_i he
    have qr : (Batcher.row v.2 (last h low).2).val = 2 ^ (h + low) - 1 := by
      rw [he]
      exact congrArg Fin.val ((Batcher.coordinates h low).symm_apply_apply (Clock.finalPos h low))
    rw [recovered_row]
    by_cases ht : t = 0
    · have hn : ¬(pre ≤ (Batcher.row v.2 (last h low).2).val ∧
          (Batcher.row v.2 (last h low).2).val < pre + t) := by omega
      rw [ite_eq_right hn, sourceWord, ite_eq_left ht, row_pack]
    · have hWindow : pre ≤ (Batcher.row v.2 (last h low).2).val ∧
          (Batcher.row v.2 (last h low).2).val < pre + t := by
        have := Nat.two_pow_pos (h + low)
        omega
      rw [ite_eq_left hWindow, sourceWord, ite_eq_right ht]
  · rfl

private def address {h : ℕ} (v : Position h) (low r k w base fixedAt t : ℕ) : ℕ :=
  if t = 0 then fixedAt
  else (BucketEvents.physical v.1 v.2 low r k w base).row (last h low).2.val

/-- Prepare the final header address and the public final-lane flag. -/
def initial {h : ℕ} (v : Position h) (low r k w base fixedAt t : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  headerInput (address v low r k w base fixedAt t) k (decide (v.2 = (last h low).1)) mem

/-- Terminal-weight initialization preserves the shared memory. -/
@[simp] theorem initial_mem {h : ℕ} (v : Position h) (low r k w base fixedAt t : ℕ)
    (mem : ℕ → ℕ) : (initial v low r k w base fixedAt t mem).mem = mem := by
  rw [initial, headerInput, BucketLaunch.pair]
  rfl

/-- Read the native terminal weight directly from its occupied layer-zero source words. -/
theorem exec {h low t r k w base m : ℕ} (v : Position h) (hv : v.1.val = 0)
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : Row r k) (fixedAt : ℕ)
    (mem : ℕ → ℕ) (out : Bool → Port h low r k w → Bool) :
    let width := tickWidth r k w + memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask (physicalSchedule h low r k w))
      v.1 out)
    Fits m (base + 4 * P.slots) → Fits m (2 ^ (h + low)) → k ≤ m →
    Fits m (fixedAt + ((r + 2) * k + (w + 1))) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ j : Fin ((r + 2) * k + (w + 1)),
      mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
    ∃ y, ExecWithin m code (initial v low r k w base fixedAt t mem) y (22 * k + 10) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      y.regs verdict = lastWeight pre cap start haltOne v.2 (recoverTicks pre cap.le v.2 src) := by
  intro width P src hRoom hTime hk hFixed hu hf
  let q := last h low
  let E := BucketEvents.physical v.1 v.2 low r k w base
  let atWord := address v low r k w base fixedAt t
  let before := sourceWord v t start out
  have hTwo : k + k ≤ (r + 2) * k := by
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul_right k (by omega)
  have hHeader : Fits m (atWord + k + k) := by
    by_cases ht : t = 0
    · simp only [atWord, address, ht, ite_true]
      exact hFixed.of_le (by omega)
    · have packet : P.slots = (SlotDirection.cells h low + h) * width := rfl
      have bounds := BucketEvents.physical_ready (low := low) (r := r) (k := k) (w := w)
        (base := base) v hTime (hRoom.of_le (by rw [← packet]; omega))
      have hW : k + k ≤ E.width := by
        refine hTwo.trans ?_
        change (r + 2) * k ≤ tickWidth r k w + memoryWidth h low w
        rw [tickWidth]
        omega
      have hEnd := Nat.mul_le_mul_right E.width q.2.isLt
      rw [Nat.succ_mul] at hEnd
      simp only [atWord, address, ht, ite_false]
      apply bounds.sourceEnd.of_le
      change E.source + q.2.val * E.width + k + k ≤ E.source + 2 ^ low * E.width
      omega
  have image : PackedFieldScan.bits mem atWord ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
    funext j
    let u := Fin.castAdd (w + 1) j
    by_cases ht : t = 0
    · have h : mem (fixedAt + j.val) = (packedRow start j).toNat := by
        simpa only [u, BucketLiterals.fixedWord, Fin.append_left, Fin.val_castAdd] using hf u
      simp only [PackedFieldScan.bits, atWord, address, ht, ite_true, h, before, sourceWord,
        Function.comp_apply, pack, Fin.append_left]
      cases packedRow start j <;> rfl
    · let b : Fin width := Fin.castAdd (memoryWidth h low w)
        (Fin.castAdd (EventOutput.outputWidth w) u)
      have h := BucketEvents.source_read (base := base) v hv mem out q.2 b hu
      have h' : mem (E.row q.2.val + j.val) = (src q.2 b).toNat := h
      have ha : atWord = E.row q.2.val := by
        simp only [atWord, address, ht, ite_false, E, q]
      have hb : before (Fin.castAdd (EventOutput.outputWidth w) u) = src q.2 b := by
        simp only [before, sourceWord, ht, ite_false, Function.comp_apply, src, b, q]
      rw [PackedFieldScan.bits, ha, h']
      change decide ((src q.2 b).toNat = 1) = before (Fin.castAdd (EventOutput.outputWidth w) u)
      rw [hb]
      cases src q.2 b <;> rfl
  obtain ⟨y, hy, hm, hbit, hw⟩ := read_exec atWord (decide (v.2 = q.1)) mem before hHeader hk
    (hTime.of_le (Nat.two_pow_pos _)) image
  refine ⟨y, hy, hm, hbit, ?_⟩
  have hWeight := weight_eq pre cap v start out
  change lastWeight pre cap start haltOne v.2 (recoverTicks pre cap.le v.2 src) = _ at hWeight
  rw [hWeight]
  simpa only [decide_eq_true_eq, before, q] using hw

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal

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

private theorem row_weight {r k : ℕ} (row : PublicWiring.Row r k) :
    (readRow row).elim 0 haltOne =
      if (row .status).val = 1 ∧ (row .value).val = 1 then 1 else 0 := by
  unfold readRow
  by_cases he : (row .value).val = 1 <;>
    rcases (row .status).val with _ | _ | _ | _ <;> simp [haltOne, he]

private theorem read_exec {m r k w : ℕ} (atWord : ℕ) (isFinal : Bool) (mem : ℕ → ℕ)
    (before : BitString (tickWidth r k w)) (room : Fits m (atWord + k + k)) (width : k ≤ m)
    (hOne : Fits m 1) (image : PackedFieldScan.bits mem atWord ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    ∃ y, ExecWithin m code (headerInput atWord k isFinal mem) y (22 * k + 10) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict =
        if isFinal then (readRow (rowPart before)).elim 0 haltOne else 1) := by
  apply WP.exists_execWithin
  cases isFinal
  · have h0 : (headerInput atWord k false mem).regs final = 0 := rfl
    have h1 : (headerInput atWord k false mem).regs one = 1 := rfl
    wram_exec [code, yes, hOne, h0, h1]
    exact ⟨rfl, by simp, by simp⟩
  · obtain ⟨a, ha, ham, hs, hv⟩ := Chronological.Header.exec_row atWord mem before room width image
    let b := BucketLaunch.pair a (controlInput true mem)
    have runA : ExecWithin m (pairCode Chronological.Header.code (.op (.copy (1 : Fin 3) 1)))
        (headerInput atWord k true mem) b (22 * k + 5) :=
      pair_exec (T := 22 * k + 4) (U := 1) ha (ExecWithin.copy_self (d := (1 : Fin 3)))
        rfl ham rfl
    refine WP.branch_eq (show (headerInput atWord k true mem).regs final = 1 from rfl)
      (show (headerInput atWord k true mem).regs one = 1 from rfl)
      (fun _ => WP.seq (WP.of_execWithin runA ?_)) fun h => absurd rfl h
    have hbs : b.regs status = (rowPart before .status).val := by
      simp only [b, BucketLaunch.pair, Fin.addCases_left, hs]
    have hbv : b.regs value = (rowPart before .value).val := by
      simp only [b, BucketLaunch.pair, Fin.addCases_left, hv]
    wram_exec [compare, yes, no, hOne, hbs, hbv, show b.regs one = 1 from rfl] <;>
      simp_all [row_weight, show b.mem = mem from ham]

private theorem recovered_row {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h)
    (src : Offset low → BitString (tickWidth r k w + memoryWidth h low w)) (o : Offset low) :
    field pre cap (@Tick.row r k w) (fun _ => start) l (recoverTicks pre cap l src) o =
      if pre ≤ (Batcher.row l o).val ∧ (Batcher.row l o).val < pre + t then
        rowPart (src o ∘ Fin.castAdd (memoryWidth h low w)) else start := by
  unfold field
  dsimp only
  split_ifs with ho
  · have he : position pre cap ⟨(Batcher.row l o).val - pre, by omega⟩ = Batcher.row l o :=
      Fin.ext (by dsimp [position]; omega)
    simp [recoverTicks, he, Batcher.coordinates_row, Tick.row]
  · rfl

private noncomputable def sourceWord {h low r k w : ℕ} (v : Position h) (ticks : ℕ)
    (start : PublicWiring.Row r k) (out : Bool → Port h low r k w → Bool) :
    BitString (tickWidth r k w) :=
  if ticks = 0 then pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  else
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask (physicalSchedule h low r k w))
      v.1 out)
    src (last h low).2 ∘ Fin.castAdd (memoryWidth h low w)

private theorem weight_eq {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (v : Position h) (start : PublicWiring.Row r k) (out : Bool → Port h low r k w → Bool) :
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
  split_ifs with he
  · have qr : (Batcher.row v.2 (last h low).2).val = 2 ^ (h + low) - 1 :=
      he ▸ congrArg Fin.val ((Batcher.coordinates h low).symm_apply_apply (Clock.finalPos h low))
    rw [recovered_row]
    by_cases ht : t = 0
    · rw [ite_eq_right (by omega), sourceWord, ite_eq_left ht, row_pack]
    · have := Nat.two_pow_pos (h + low)
      rw [ite_eq_left (by omega), sourceWord, ite_eq_right ht]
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
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : PublicWiring.Row r k) (fixedAt : ℕ)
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
  have hTwo : k + k ≤ (r + 2) * k :=
    Nat.two_mul k ▸ Nat.mul_le_mul_right k (by omega)
  have hHeader : Fits m (atWord + k + k) := by
    by_cases ht : t = 0
    · simpa only [atWord, address, ht, ite_true] using hFixed.of_le (by omega)
    · have bounds := BucketEvents.physical_ready (low := low) (r := r) (k := k) (w := w)
        (base := base) v hTime (hRoom.of_le (by dsimp [P, RelayScan.physical, width]; omega))
      have hW : k + k ≤ E.width := hTwo.trans (by
        change (r + 2) * k ≤ tickWidth r k w + memoryWidth h low w
        rw [tickWidth]
        omega)
      have hEnd : q.2.val * E.width + E.width ≤ 2 ^ low * E.width :=
        Nat.succ_mul q.2.val E.width ▸ Nat.mul_le_mul_right E.width q.2.isLt
      simp only [atWord, address, ht, ite_false]
      exact bounds.sourceEnd.of_le (by
        change E.source + q.2.val * E.width + k + k ≤ E.source + 2 ^ low * E.width
        omega)
  have ofNat {n : ℕ} {b : Bool} (h : n = b.toNat) : decide (n = 1) = b := by
    cases b <;> simp [h]
  have image : PackedFieldScan.bits mem atWord ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
    funext j
    let u := Fin.castAdd (w + 1) j
    by_cases ht : t = 0
    · simpa only [PackedFieldScan.bits, atWord, address, ht, ite_true, before, sourceWord,
        Function.comp_apply, pack, Fin.append_left] using
        ofNat (by
          simpa only [u, BucketLiterals.fixedWord, Fin.append_left, Fin.val_castAdd] using hf u)
    · let b : Fin width := Fin.castAdd (memoryWidth h low w)
        (Fin.castAdd (EventOutput.outputWidth w) u)
      simpa only [PackedFieldScan.bits, atWord, address, ht, ite_false, before, sourceWord,
        Function.comp_apply, src, b, q, E, u, Fin.val_castAdd] using
        ofNat (BucketEvents.source_read (base := base) v hv mem out q.2 b hu)
  obtain ⟨y, hy, hm, hbit, hw⟩ := read_exec atWord (decide (v.2 = q.1)) mem before hHeader hk
    (hTime.of_le (Nat.two_pow_pos _)) image
  exact ⟨y, hy, hm, hbit, (weight_eq pre cap v start out).symm ▸
    by simpa only [decide_eq_true_eq, before, q] using hw⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal

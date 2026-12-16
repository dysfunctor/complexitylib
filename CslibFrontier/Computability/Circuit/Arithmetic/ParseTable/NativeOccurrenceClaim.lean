/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceReplay
public import CslibFrontier.Computability.WordRAM.ArrayCompare
import CslibFrontier.Computability.WordRAM.ClearExact
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits

/-!
# Verify the dense exponent claim of a mixed occurrence tape

Clear one common counter bank, replay the actual heterogeneous tape, and
compare every filled count with the supplied claim. Rejected rows cannot
pass the final conjunction even if the numeric claim happens to match.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Checked

open Cslib.WordRAM

variable {r k : ℕ}

/-- The clear, replay and compare register allocations. -/
abbrev registers (r : ℕ) := 4 + ((r + 5) + 8)

private abbrev clearBank : Fin 4 → Fin (registers r) := Fin.castAdd ((r + 5) + 8)
private abbrev scanBank (i : Fin (r + 5)) : Fin (registers r) :=
  Fin.natAdd 4 (Fin.castAdd 8 i)
private abbrev compareBank (i : Fin 8) : Fin (registers r) :=
  Fin.natAdd 4 (Fin.natAdd (r + 5) i)

/-- The checked result is stored in the claim-comparison verdict register. -/
abbrev verdict : Fin (registers r) := Fin.natAdd 4 (Fin.natAdd (r + 5) ArrayCompare.verdict)

private def joint : Code .exact (registers r) :=
  .op (.exactBin .mul verdict (scanBank NativeOccurrenceReplay.verdict) verdict)

/-- The same fixed verifier checks the complete physical row tape and public claim. -/
def code (A : Actor r) : Code .exact (registers r) :=
  .seq (ClearExact.code.rename clearBank) <|
  .seq ((NativeOccurrenceReplay.code A).rename scanBank) <|
  .seq (ArrayCompare.code.rename compareBank) joint

/-- The counter region, register-frame start, and dense claim address are public inputs. -/
def initial (L : Layout) (claim count k : ℕ) (mem : ℕ → ℕ) : Data (registers r) :=
  ⟨fun i => Fin.addCases (ClearExact.input L.counters k mem).regs
    (Fin.addCases (NativeOccurrenceReplay.initial (r := r) L.frames count mem).regs
      (ArrayCompare.initial L.counters claim k mem).regs) i, mem⟩

/-- The replay initializes only registers. -/
theorem initial_mem (L : Layout) (claim count k : ℕ) (mem : ℕ → ℕ) :
    (initial (r := r) L claim count k mem).mem = mem := by rfl

/-- Public replay arguments determine the registers independently of memory. -/
theorem initial_regs (L : Layout) (claim count k : ℕ) (mem mem' : ℕ → ℕ) :
    (initial (r := r) L claim count k mem).regs = (initial (r := r) L claim count k mem').regs := by
  rfl

private theorem scan_inj : (scanBank (r := r)).Injective :=
  (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)

private theorem compare_inj : (compareBank (r := r)).Injective :=
  (Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)

/-- The clear and comparison clocks on top of the actual mixed visit costs. -/
@[expose] def ticks {k : ℕ} (xs : List (Row r k)) (bankSize : ℕ) : ℕ :=
  NativeOccurrenceReplay.ticks xs + 14 * bankSize + 5

/-- Clear the common bank, execute mixed rows and compare the global claim
with the exact accumulated exponents. Every pass uses the existing fixed code. -/
theorem exec {w k : ℕ} (A : Actor r) (L : Layout) (claim : ℕ) (xs : List (Row r k))
    (mem : ℕ → ℕ) (hOrder : L.inputsEnd ≤ L.counters) (hClaim : claim + k ≤ L.inputsEnd)
    (hEnd : Fits w (L.counters + k)) (hOne : Fits w 1)
    (hFrames : L.frames + r * xs.length ≤ L.inputsEnd)
    (hReady : ∀ o ∈ xs, ∀ m, (∀ a < L.inputsEnd, m a = mem a) →
      (∀ j : Fin k, Fits w (m (L.counters + j.val) + o.copies)) → Runs A L w o m)
    (hWords : ∀ (i : Fin xs.length) (j : Fin r),
      mem (L.frames + r * i.val + j.val) = xs[i.val].words j)
    (hCap : Fits w (xs.map Row.copies).sum) :
    ∃ y, ExecWithin w (code A) (initial L claim xs.length k mem) y (ticks xs k) ∧
      y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ (∀ o ∈ xs, o.selected.isSome) ∧
        ∀ e : Fin k, mem (claim + e.val) = count xs e) ∧
      (∀ e : Fin k, y.mem (L.counters + e.val) = count xs e) ∧
      ∀ a, a < L.inputsEnd ∨ L.counters + k ≤ a → y.mem a = mem a := by
  let x : Data (registers r) := initial L claim xs.length k mem
  have hClearView : x.comap clearBank = ClearExact.input L.counters k mem := by
    refine Data.ext (funext fun i => ?_) rfl
    simp only [x, initial, Data.comap_regs, Fin.addCases_left]
  obtain ⟨a, ha, haMem⟩ := ClearExact.exec L.counters k mem hEnd
  let z := a.extend clearBank x
  have clearRun : ExecWithin w (ClearExact.code.rename clearBank) x z (4 * k + 2) :=
    ExecWithin.rename (Fin.castAdd_injective 4 ((r + 5) + 8)) (hClearView.symm ▸ ha.within)
  have hFrameClear (p : ℕ) (hp : p < L.inputsEnd ∨ L.counters + k ≤ p) : a.mem p = mem p := by
    rw [haMem]
    exact clear_of_not_owns (show ¬(L.counters ≤ p ∧ p < L.counters + k) by omega)
  have hZero (e : Fin k) : a.mem (L.counters + e.val) = 0 := by
    rw [haMem]
    exact clear_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left e.isLt _⟩
  have hFrameWords (i : Fin xs.length) (j : Fin r) :
      a.mem (L.frames + r * i.val + j.val) = xs[i.val].words j := by
    have width := Nat.mul_le_mul_left r (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at width
    rw [hFrameClear _ (Or.inl (by omega)), hWords i j]
  obtain ⟨b, hb, hbBit, hbVerdict, hbCounts, hbFrame⟩ :=
    NativeOccurrenceReplay.exec A L xs a.mem (by fits) hFrames
      (fun o ho m hm => hReady o ho m fun p hp => (hm p hp).trans (hFrameClear p (Or.inl hp)))
      hFrameWords (fun e => by rw [hZero, Nat.zero_add]; exact hCap)
  have hScanView : z.comap scanBank = NativeOccurrenceReplay.initial L.frames xs.length a.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs,
      Data.extend_regs_of_forall_ne a x _ (fun j => by fin_index [clearBank, scanBank])]
    simp only [x, initial, scanBank, Fin.addCases_right, Fin.addCases_left]
    rfl
  let t := b.extend scanBank z
  have scanRun : ExecWithin w ((NativeOccurrenceReplay.code A).rename scanBank) z t
      (NativeOccurrenceReplay.ticks xs) :=
    ExecWithin.rename scan_inj (hScanView.symm ▸ hb)
  have tCounts (e : Fin k) : t.mem (L.counters + e.val) = count xs e := by
    rw [Data.extend_mem, hbCounts, hZero, Nat.zero_add]
  have tFrame (p : ℕ) (hp : p < L.inputsEnd ∨ L.counters + k ≤ p) : t.mem p = mem p :=
    (hbFrame p hp).trans (hFrameClear p hp)
  obtain ⟨c, hc, hcMem, hcBit, hcVerdict⟩ :=
    ArrayCompare.exec L.counters claim k t.mem hEnd (by fits)
  have hCompareView : t.comap compareBank = ArrayCompare.initial L.counters claim k t.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs,
      Data.extend_regs_of_forall_ne b z _ (fun j => by fin_index [scanBank, compareBank]),
      Data.extend_regs_of_forall_ne a x _ (fun j => by fin_index [clearBank, compareBank])]
    simp only [x, initial, compareBank, Fin.addCases_right]
    rfl
  let v := c.extend compareBank t
  have compareRun : ExecWithin w (ArrayCompare.code.rename compareBank) t v (10 * k + 2) :=
    ExecWithin.rename compare_inj (hCompareView.symm ▸ hc)
  have hLocalBit : v.regs (scanBank NativeOccurrenceReplay.verdict) =
      b.regs NativeOccurrenceReplay.verdict := by
    rw [Data.extend_regs_of_forall_ne c t _
      (fun i => by fin_index [compareBank, scanBank, NativeOccurrenceReplay.verdict])]
    exact Data.extend_regs_of_eq scan_inj b z _ _ rfl
  have hClaimBit : v.regs verdict = c.regs ArrayCompare.verdict :=
    Data.extend_regs_of_eq compare_inj c t _ _ rfl
  let result := b.regs NativeOccurrenceReplay.verdict * c.regs ArrayCompare.verdict
  let y := v.set verdict result
  have hBound : result ≤ 1 := Nat.mul_le_mul hbBit hcBit
  have hJoint : ExecWithin w joint v y 1 := by
    apply ExecWithin.op
    rw [Op.eval_exactBin, hLocalBit, hClaimBit]
    exact Data.put_of_fits (hOne.of_le hBound)
  have hVerdict : y.regs verdict = result := by
    simp only [y, Data.set_regs, Function.update_self]
  have yt : y.mem = t.mem := hcMem
  have hCompare : c.regs ArrayCompare.verdict = 1 ↔
      ∀ e : Fin k, mem (claim + e.val) = count xs e := by
    let P (i : Fin k) := t.mem (L.counters + i.val) = t.mem (claim + i.val)
    rw [hcVerdict, ← Fin.forall_iff (p := P)]
    exact forall_congr' fun e => by
      dsimp only [P]; rw [tCounts, tFrame _ (Or.inl (by omega)), eq_comm]
  refine ⟨y, (clearRun.seq (scanRun.seq (compareRun.seq hJoint))).mono (by unfold ticks; omega),
    hVerdict.symm ▸ hBound, ?_, by simpa only [yt] using tCounts, by simpa only [yt] using tFrame⟩
  rw [hVerdict, ← hbVerdict, ← hCompare]
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨ha, hc⟩ => by simp [result, ha, hc]⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Checked

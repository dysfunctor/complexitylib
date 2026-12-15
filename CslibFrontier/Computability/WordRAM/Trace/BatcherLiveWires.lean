/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BatcherNativeSchedule
public import CslibFrontier.Computability.WordRAM.Trace.BatcherOutputs
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Physical live-wire feed and scatter for a scheduled Batcher pair
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.LiveWires

open Circuits Circuits.Boolean BatcherSchedule

/-- Linear position in the live-wire tape from which a local compare-exchange input is read. -/
@[expose] def position (p : Comparison) {r : ℕ} (i : Fin (r + r)) : ℕ :=
  Fin.addCases (fun j : Fin r => (p.1.base + p.2) * r + j.val)
    (fun j => (p.1.base + p.1.pairs + p.2) * r + j.val) i

/-- Both records selected by the schedule lie in the original live-wire tape. -/
theorem position_lt {d r index : ℕ} {p : Comparison} {up : Bool}
    (h : sortAt d 0 up index = some p) (i : Fin (r + r)) :
    position p i < BitonicSort.arity d * r := by
  obtain ⟨_, hlo, hhi⟩ := sortAt_bounds _ _ _ _ _ h
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hb := Nat.mul_le_mul_right r (show p.1.base + p.2 + 1 ≤ BitonicSort.arity d by omega)
    rw [Nat.succ_mul] at hb
    have := j.isLt
    simp only [position, Fin.addCases_left]
    omega
  · have hb := Nat.mul_le_mul_right r
      (show p.1.base + p.1.pairs + p.2 + 1 ≤ BitonicSort.arity d by omega)
    rw [Nat.succ_mul] at hb
    have := j.isLt
    simp only [position, Fin.addCases_right]
    omega

private abbrev readPtr : Fin 6 := 0
private abbrev writePtr : Fin 6 := 1
private abbrev remain : Fin 6 := 2
private abbrev zero : Fin 6 := 3
private abbrev one : Fin 6 := 4
private abbrev value : Fin 6 := 5

private def copyStep : Code .exact 6 :=
  .seq (.op (.load value readPtr)) <|
  .seq (.op (.store writePtr value)) <|
  .seq (.op (.exactBin .add readPtr readPtr one)) <|
  .seq (.op (.exactBin .add writePtr writePtr one)) (.op (.exactBin .sub remain remain one))

private def copyRange : Code .exact 6 := .loop (.lt zero remain) copyStep

private def copyInitial (src dst count : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  ⟨![src, dst, count, 0, 1, 0], mem⟩

private def copied (x : Data 6) : Data 6 :=
  let word := x.mem (x.regs readPtr)
  ((((x.set value word).write (x.regs writePtr) word).set readPtr (x.regs readPtr + 1)).set
    writePtr (x.regs writePtr + 1)).set remain (x.regs remain - 1)

private theorem copyStep_exec (w : ℕ) (x : Data 6)
    (h1 : x.regs one = 1) (hr : Fits w (x.regs readPtr + 1))
    (hw : Fits w (x.regs writePtr + 1)) (hc : Fits w (x.regs remain - 1))
    (hp : 1 ≤ x.regs remain) :
    Exec w copyStep x (copied x) 5 := by
  refine WP.Exact.exec ?_
  wram_exec [copyStep, h1, hr, hw, hc, hp]
  rfl

private theorem copyRange_exec (w count : ℕ) (x : Data 6)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (hc : x.regs remain = count)
    (hr : Fits w (x.regs readPtr + count)) (hw : Fits w (x.regs writePtr + count))
    (hsep : x.regs readPtr + count ≤ x.regs writePtr) :
    ∃ y, Exec w copyRange x y (7 * count + 2) ∧
      (∀ i < count, y.mem (x.regs writePtr + i) = x.mem (x.regs readPtr + i)) ∧
      ∀ a, a < x.regs writePtr ∨ x.regs writePtr + count ≤ a → y.mem a = x.mem a := by
  induction count generalizing x with
  | zero =>
    exact ⟨x, Exec.loop_exit (by simp [Cond.Holds, h0, hc]),
      fun i h => (Nat.not_lt_zero i h).elim, fun _ _ => rfl⟩
  | succ count ih =>
    let z := copied x
    have hs : z.regs readPtr = x.regs readPtr + 1 := rfl
    have hd : z.regs writePtr = x.regs writePtr + 1 := rfl
    have hl : z.regs remain = count := by
      change x.regs remain - 1 = count
      omega
    have hz : z.mem = Function.update x.mem (x.regs writePtr) (x.mem (x.regs readPtr)) := rfl
    obtain ⟨y, hrun, hcopy, hframe⟩ := ih z h0 h1 hl
      (hr.of_le (by rw [hs]; omega)) (hw.of_le (by rw [hd]; omega)) (by rw [hs, hd]; omega)
    have hstep := copyStep_exec w x h1 (hr.of_le (by omega)) (hw.of_le (by omega))
      (hr.of_le (by omega)) (by omega)
    have hg : (Cond.lt zero remain).Holds x := by simp [Cond.Holds, h0, hc]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show 7 * (count + 1) + 2 = 5 + (7 * count + 2) + 2 by omega]
      exact Exec.loop_iter hg hstep hrun
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, Nat.add_zero, hframe _ (.inl (by rw [hd]; omega)), hz,
          Function.update_self]
      | succ i =>
        have hi' : i < count := by omega
        have ha : x.regs readPtr + 1 + i ≠ x.regs writePtr := by omega
        have ht := hcopy i hi'
        rw [hd, hs, hz, Function.update_of_ne ha] at ht
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using ht
    · intro a ha
      have he : a ≠ x.regs writePtr := by rcases ha with h | h <;> omega
      rw [hframe a (by rw [hd]; exact ha.imp (by omega) (by omega)), hz,
        Function.update_of_ne he]

private abbrev leftBank : Fin 6 ↪ Fin 12 := Fin.castAddEmb 6
private abbrev rightBank : Fin 6 ↪ Fin 12 := Fin.natAddEmb 6

/-- Copy both physical record wire lists into one consecutive compare-exchange feed. -/
def gatherCode : Code .exact 12 :=
  .seq (copyRange.rename leftBank) (copyRange.rename rightBank)

/-- Initialize the gather from the scheduled record addresses and record width. -/
def gatherInitial (p : Comparison) (r live feed : ℕ) (mem : ℕ → ℕ) : Data 12 :=
  ⟨Fin.append (copyInitial (live + (p.1.base + p.2) * r) feed r mem).regs
    (copyInitial (live + (p.1.base + p.1.pairs + p.2) * r) (feed + r) r mem).regs, mem⟩

/-- The physical gather uses precisely the live wire at either selected record and bit.
Only the consecutive pair feed changes. -/
theorem gatherCode_exec (w d r rank live feed : ℕ) (up : Bool) (p : Comparison)
    (mem : ℕ → ℕ) (hp : sortAt d 0 up rank = some p)
    (hsep : live + BitonicSort.arity d * r ≤ feed) (haddr : Fits w (feed + (r + r))) :
    ∃ y, Exec w gatherCode (gatherInitial p r live feed mem) y (14 * r + 4) ∧
      (∀ j : Fin (r + r), y.mem (feed + j.val) = mem (live + position p j)) ∧
      ∀ a, a < feed ∨ feed + (r + r) ≤ a → y.mem a = mem a := by
  let x := gatherInitial p r live feed mem
  let lo := live + (p.1.base + p.2) * r
  let hi := live + (p.1.base + p.1.pairs + p.2) * r
  have ha₀ : lo + r ≤ feed := by
    have hh := (sortAt_bounds d 0 up rank p hp).2
    have he := Nat.mul_le_mul_right r (show p.1.base + p.2 + 1 ≤ BitonicSort.arity d by omega)
    rw [Nat.succ_mul] at he
    dsimp only [lo]
    omega
  have ha₁ : hi + r ≤ feed := by
    have hh := (sortAt_bounds d 0 up rank p hp).2.2
    have he := Nat.mul_le_mul_right r
      (show p.1.base + p.1.pairs + p.2 + 1 ≤ BitonicSort.arity d by omega)
    rw [Nat.succ_mul] at he
    dsimp only [hi]
    omega
  have hf₀ : Fits w (lo + r) := haddr.of_le (by omega)
  have hf₁ : Fits w (hi + r) := haddr.of_le (by omega)
  have hd₀ : Fits w (feed + r) := haddr.of_le (by omega)
  have hd₁ : Fits w (feed + r + r) := haddr.of_le (by omega)
  let a := copyInitial lo feed r mem
  let b := copyInitial hi (feed + r) r mem
  have hA : x.comap leftBank = a := by
    ext i : 2
    · exact Fin.append_left _ _ i
    · rfl
  have hB : x.comap rightBank = b := by
    ext i : 2
    · exact Fin.append_right _ _ i
    · rfl
  obtain ⟨u, hu, huv, hum⟩ := copyRange_exec w r a rfl rfl rfl hf₀ hd₀ ha₀
  let z := u.extend leftBank x
  have hz : z.comap rightBank = copyInitial hi (feed + r) r u.mem := by
    ext j : 2
    · have hj : 6 ≤ (rightBank j).val := Nat.le_add_right _ _
      exact (Data.extend_castLE_regs_of_le (hrs := by decide) u x (rightBank j) hj).trans
        (congrArg (fun y : Data 6 => y.regs j) hB)
    · rfl
  obtain ⟨v, hv, hvv, hvm⟩ := copyRange_exec w r (copyInitial hi (feed + r) r u.mem)
    rfl rfl rfl hf₁ hd₁ (by change hi + r ≤ feed + r; omega)
  change ∀ i < r, v.mem (feed + r + i) = u.mem (hi + i) at hvv
  let y := v.extend rightBank z
  have hu' : Exec w (copyRange.rename leftBank) x z (7 * r + 2) :=
    Exec.rename leftBank.injective (by rw [hA]; exact hu)
  have hv' : Exec w (copyRange.rename rightBank) z y (7 * r + 2) :=
    Exec.rename rightBank.injective (by rw [hz]; exact hv)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show 14 * r + 4 = (7 * r + 2) + (7 * r + 2) by omega]
    exact hu'.seq hv'
  · intro j
    refine Fin.addCases (fun col => ?_) (fun col => ?_) j
    · simp only [position, Fin.addCases_left, Fin.val_castAdd, ← Nat.add_assoc]
      change v.mem (feed + col.val) = mem (lo + col.val)
      exact (hvm _ (.inl (by change _ < feed + r; have := col.isLt; omega))).trans
        (huv col.val col.isLt)
    · simp only [position, Fin.addCases_right, Fin.val_natAdd, ← Nat.add_assoc]
      change v.mem (feed + r + col.val) = mem (hi + col.val)
      rw [hvv col.val col.isLt]
      rw [hum _ (.inl (by change hi + col.val < feed; have := col.isLt; omega))]
      rfl
  · intro a ha
    exact (hvm a (ha.imp (by change _ → a < feed + r; omega)
      (by change _ → feed + r + r ≤ a; omega))).trans
      (hum a (ha.imp_right (by change _ → feed + r ≤ a; omega)))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation.LiveWires

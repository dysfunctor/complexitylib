/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native chronological predecessor header

The private verifier packs the status and the PC or return value directly from
the predecessor's two physical words. The same code reads the fixed initial
row, the preceding local terminal row, or the incoming carry.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Header

open Layers Clock

private abbrev aBank : Fin 8 → Fin 16 := Fin.castAdd 8
private abbrev bBank : Fin 8 → Fin 16 := Fin.natAdd 8

/-- Pack the two adjacent fields without modifying their bit tape. -/
def code : Code .exact 16 :=
  .seq (PackedFieldScan.code.rename aBank) (PackedFieldScan.code.rename bBank)

/-- The address and width initialize both read banks. -/
def initial (base k : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  BucketLaunch.pair (PackedFieldScan.initial base k mem) (PackedFieldScan.initial (base + k) k mem)

/-- Decoded predecessor status. -/
abbrev status : Fin 16 := Fin.castAdd 8 PackedFieldScan.value

/-- Decoded predecessor PC or return value. -/
abbrev value : Fin 16 := Fin.natAdd 8 PackedFieldScan.value

/-- Both native readers preserve the entire memory, including cells outside the two fields. -/
theorem exec {m k : ℕ} (base : ℕ) (mem : ℕ → ℕ)
    (room : Fits m (base + k + k)) (width : k ≤ m) :
    ∃ y, ExecWithin m code (initial base k mem) y (22 * k + 4) ∧ y.mem = mem ∧
      y.regs status = (BitString.equivFin k (PackedFieldScan.bits mem base k)).val ∧
      y.regs value = (BitString.equivFin k (PackedFieldScan.bits mem (base + k) k)).val := by
  obtain ⟨a, ha, hm, hs, _, _⟩ := PackedFieldScan.exec base k mem
    (room.of_le (Nat.le_add_right ..)) width
  obtain ⟨c, hc, hcm, hv, _, _⟩ := PackedFieldScan.exec (base + k) k mem room width
  refine ⟨_, (BucketLaunch.seq_exec ha hc hm.symm).mono (by omega), hcm, ?_, ?_⟩
  · simpa only [Fin.addCases_left] using hs
  · simpa only [Fin.addCases_right] using hv

/-- A column of the chronological prefix is the corresponding addressed physical word. -/
theorem block_read {r k w base : ℕ} (mem : ℕ → ℕ) (before : BitString (tickWidth r k w))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) (j : Fin (r + 2)) :
    PackedFieldScan.bits mem (base + j.val * k) k =
      BitString.block
        (before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) j := by
  funext b
  have hb := congrFun image (finProdFinEquiv (j, b))
  simpa only [PackedFieldScan.bits, BitString.block_apply, finProdFinEquiv_apply_val,
    Nat.mul_comm k j.val, Nat.add_comm b.val (j.val * k), Nat.add_assoc] using hb

/-- The native header is exactly the header used by the chronological transition. -/
theorem exec_row {m r k w : ℕ} (base : ℕ) (mem : ℕ → ℕ)
    (before : BitString (tickWidth r k w))
    (room : Fits m (base + k + k)) (width : k ≤ m)
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    ∃ y, ExecWithin m code (initial base k mem) y (22 * k + 4) ∧ y.mem = mem ∧
      y.regs status = (rowPart before .status).val ∧
      y.regs value = (rowPart before .value).val := by
  obtain ⟨y, hy, hm, hs, hv⟩ := exec base mem room width
  have h₀ := block_read mem before image (0 : Fin (r + 2))
  have h₁ := block_read mem before image (0 : Fin (r + 1)).succ
  simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at h₀
  simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul] at h₁
  exact ⟨y, hy, hm, hs.trans (congrArg (fun b => (BitString.equivFin k b).val) h₀),
    hv.trans (congrArg (fun b => (BitString.equivFin k b).val) h₁)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Header

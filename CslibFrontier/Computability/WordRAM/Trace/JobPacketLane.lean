/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobPacketArguments
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Compute the packet's clipping numbers from the public lane -/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket

/-- After lane arithmetic the verified scalar writer uses the low ten registers. -/
abbrev argumentBank : Fin 10 ↪ Fin 12 :=
  ⟨Fin.castAdd 2, Fin.castAdd_injective 10 2⟩

/-- The original public dimensions give the lane number and two bit lengths, and
the logical program length is supplied separately from the copied description length. -/
@[expose] def laneInput (mem : ℕ → ℕ)
    (metadataBase bits length width lane low height source t : ℕ) : Data 12 :=
  ⟨![metadataBase, bits, length, width, lane, low, height, source, t, 0, 0, 0], mem⟩

private abbrev unit : Fin 12 := 10
private abbrev work : Fin 12 := 11

/-- Compute the clipped lane base, capacity, and initial padding in the same bank
that will write the actual request arguments. -/
def laneCode : Code .exact 12 :=
  .seq (.op (.const unit 1)) <|
  .seq (.op (.exactBin .add work 6 5)) <|
  .seq (.op (.exactBin .shiftLeft 6 unit work)) <|
  .seq (.op (.exactBin .add work 2 8)) <|
  .seq (.op (.exactBin .sub 6 6 work)) <|
  .seq (.op (.exactBin .shiftLeft 5 unit 5)) <|
  .seq (.op (.exactBin .mul 4 4 5)) <|
  .seq (.op (.const 8 0)) (.op (.const 9 0))

/-- Exact nine-tick evaluation of the public lane geometry. It supplies all six
clipping arguments from the physical clock, width, lane and source address. -/
theorem lane_exec {w : ℕ} (mem : ℕ → ℕ)
    (metadataBase bits length lane low height source t : ℕ)
    (hGrid : Fits w (2 ^ (height + low))) (hCover : length + t ≤ 2 ^ (height + low))
    (hLane : lane < 2 ^ height) :
    let x := laneInput mem metadataBase bits length w lane low height source t
    let cap := 2 ^ low
    let args : Args := ⟨length, w, lane * cap, cap, 2 ^ (height + low) - (length + t), source⟩
    ∃ y, Exec w laneCode x y 9 ∧ y.comap argumentBank = argumentInput mem metadataBase bits args ∧
      y.mem = mem ∧ Fits w (args.base + args.size) := by
  intro x cap args
  have hSub : Fits w (2 ^ (height + low) - (length + t)) :=
    hGrid.of_le (Nat.sub_le ..)
  have hWidth : Fits w (height + low) := hGrid.of_le Nat.lt_two_pow_self.le
  have hTotal : Fits w (length + t) := hGrid.of_le hCover
  have hCap : Fits w cap := hGrid.of_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hLaneEnd : lane * cap + cap ≤ 2 ^ (height + low) := by
    rw [← Nat.succ_mul, pow_add]
    exact Nat.mul_le_mul_right _ hLane
  have hStart : Fits w (lane * cap) := hGrid.of_le ((Nat.le_add_right ..).trans hLaneEnd)
  have hOne : Fits w 1 := hCap.of_le (Nat.succ_le_of_lt (Nat.two_pow_pos low))
  have hZero := fits_zero w
  have hPow : 1 <<< (height + low) = 2 ^ (height + low) := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hSmallPow : 1 <<< low = cap := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, cap]
  let y : Data 12 :=
    ⟨![metadataBase, bits, length, w, lane * cap, cap, 2 ^ (height + low) - (length + t),
      source, 0, 0, 1, length + t], mem⟩
  refine ⟨y, ?_, ?_, rfl, hGrid.of_le hLaneEnd⟩
  · have hx0 : x.regs 2 = length := rfl
    have hx1 : x.regs 4 = lane := rfl
    have hx2 : x.regs 5 = low := rfl
    have hx3 : x.regs 6 = height := rfl
    have hx4 : x.regs 8 = t := rfl
    wram_exec [laneCode, hx0, hx1, hx2, hx3, hx4, hWidth, hTotal, hCap, hGrid, hStart, hSub,
      hCover, hZero, hOne, hPow, hSmallPow]
    apply Data.ext
    · funext i
      fin_cases i <;> simp [x, y, laneInput, unit, work, cap]
    · rfl
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

/-- Install the lane geometry and the packet in the compressor's full program. -/
def lanePacketCode {r : ℕ} (bank : Fin 12 ↪ Fin r) (pc ret : ℕ) :
    List (Instruction .exact r) :=
  ((laneCode.rename bank).assemble pc).map Instruction.native ++
    codeWithArgs (argumentBank.trans bank) (pc + laneCode.size) ret

end Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket

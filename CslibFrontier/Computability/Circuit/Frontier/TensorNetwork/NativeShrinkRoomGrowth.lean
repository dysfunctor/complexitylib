/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkArithmeticGrowth
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockOutput

/-!
# Capacity growth through all shrinking levels of a block

The table-dependent coefficients absorb the number of children and width expansion at each
fixed degree. The common variable factor is volume times the square of the initial width plus one.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep

variable {K : Type}

def kernelMass (n suffix width : ℕ) := (n * 2 ^ suffix) * (width + 1) ^ 2

def headRate (S : ShrinkGrid K) (port : ℕ) (js : List ℕ) (j out : ℕ) :=
  2 ^ laneBits port 0 js * largest (arithmeticRates S j out)

def childFactor (S : ShrinkGrid K) (j : ℕ) := 2 ^ tagBits (2 ^ j) * (S.fieldFactor + 1) ^ 2

def roomRate (S : ShrinkGrid K) (port : ℕ) : List ℕ → ℕ → ℕ
  | [], j => headRate S port [] j (2 ^ port)
  | next :: js, j => headRate S port (next :: js) j (2 ^ next) + 2 ^ tagBits (2 ^ next) +
      childFactor S j * roomRate S port js next

private theorem head_le (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ) (n j out R base : ℕ)
    (pos : 0 < n) :
    largest (arithmetic S n j (laneBits port suffix js) out R base) ≤
      base + kernelMass n suffix R * headRate S port js j out := by
  refine (arithmetic_le S n j _ out R base pos).trans_eq ?_
  rw [laneBits_eq, pow_add]
  dsimp only [kernelMass, headRate]
  ring

private theorem mass_child (S : ShrinkGrid K) (n j suffix R : ℕ) :
    kernelMass (n * 2 ^ tagBits (2 ^ j)) suffix ((R + 1) * S.fieldFactor) ≤
      kernelMass n suffix R * childFactor S j := by
  have le : (R + 1) * S.fieldFactor + 1 ≤ (R + 1) * (S.fieldFactor + 1) := by
    rw [Nat.mul_succ]
    omega
  calc
    _ ≤ ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ suffix) * ((R + 1) * (S.fieldFactor + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
    _ = _ := by dsimp only [kernelMass, childFactor]; ring

/-- A single scalar bound covers every nested arithmetic and allocation check of the block. -/
theorem room_le (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ) (n j : ℕ)
    (c : Cursor) (pos : 0 < n) :
    let endArena := finalArena S port suffix js n j c
    room S port suffix js n j c ≤ endArena.routes + endArena.count +
      kernelMass n suffix c.widthBound * roomRate S port js j := by
  intro endArena
  have start : c.base ≤ endArena.routes := (final_layout S port suffix js n j c).2.2
  induction js generalizing n j c with
  | nil =>
    have head := head_le S port suffix [] n j (2 ^ port) c.widthBound c.base pos
    apply max_le _ (Nat.le_add_right ..)
    exact head.trans (Nat.add_le_add_right (start.trans (Nat.le_add_right ..)) _)
  | cons next js ih =>
    let tail := laneBits port suffix js
    let d := advance S c n j next tail
    let count := n * 2 ^ tagBits (2 ^ j)
    let M := kernelMass n suffix c.widthBound
    let factor := childFactor S j
    let unit := roomRate S port js next
    let first := headRate S port (next :: js) j (2 ^ next)
    let tags := 2 ^ tagBits (2 ^ next)
    have pos' : 0 < count := Nat.mul_pos pos (Nat.two_pow_pos _)
    have dm : kernelMass count suffix d.widthBound ≤ M * factor :=
      mass_child S n j suffix c.widthBound
    have low : d.base ≤ endArena.routes := (final_layout S port suffix js count next d).2.2
    have head := head_le S port suffix (next :: js) n j (2 ^ next) c.widthBound c.base pos
    have stages := ih count next d pos' low
    have rest : room S port suffix js count next d ≤
        endArena.routes + endArena.count + M * (factor * unit) := by
      calc
        _ ≤ endArena.routes + endArena.count + kernelMass count suffix d.widthBound * unit := stages
        _ ≤ endArena.routes + endArena.count + (M * factor) * unit :=
          Nat.add_le_add_left (Nat.mul_le_mul_right unit dm) _
        _ = _ := by rw [Nat.mul_assoc]
    have tagBound : tags ≤ M * tags :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos pos (Nat.two_pow_pos _)) (by positivity))
    change max _ (max d.base (max tags _)) ≤ endArena.routes + endArena.count +
      M * (first + tags + factor * unit)
    change _ ≤ c.base + M * first at head
    simp only [Nat.mul_add]
    exact max_le (head.trans (by omega))
      (max_le (by omega) (max_le (by omega) (rest.trans (by omega))))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

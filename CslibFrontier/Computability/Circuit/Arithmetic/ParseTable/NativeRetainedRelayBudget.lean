/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRetainedOldFactors
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
import CslibFrontier.Computability.WordRAM.Turing.Overhead
import CslibFrontier.Tactic.Fits

/-! # The public border bounds pay for the retained original relay checks -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly Butterfly.Clock Butterfly.Layers Butterfly.NativeWeightedBucket
open Butterfly.Chronological.Fetch Turing.MultiTapeTM
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

private theorem relayWords_fit {h low r k w W : ℕ} (pos : Position h)
    (ports : Fin 4 → BitString (inputPortSize h low r k w))
    (room : Fits W (relayBase + 8 * inputPortSize h low r k w + 2 * (h + low))) :
    InputFits W (relayWords pos ports) := by
  let width := tickWidth r k w + memoryWidth h low w
  let port := inputPortSize h low r k w
  let L := RelayScan.physical pos.1 low width relayBase
  have widthPos : 0 < width := relay_width_pos h low r k w
  have cursor := pos.1.isLt
  have previous := ((finRotate _).symm pos.1).isLt
  have cellsLe : SlotDirection.cells h low ≤ port :=
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ widthPos)
  have widthLe : width ≤ port :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < SlotDirection.cells h low + h)
  have gridLe : 2 ^ low ≤ SlotDirection.cells h low :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have register (j : Fin 25) : Fits W ((RelayScan.initial L (fun _ => 0)).regs j) := by
    fin_cases j <;>
      dsimp [RelayScan.initial, L, RelayScan.physical, relayBase] <;>
      fits
  constructor
  · rw [relayWords_length]
    dsimp only [relayBase] at room
    fits
  · intro word present
    unfold relayWords at present
    rcases List.mem_append.mp present with initial | payload
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp initial
      exact register j
    · obtain ⟨i, _, atPort⟩ := List.mem_flatMap.mp payload
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp atPort
      cases ports i j <;> fits

/-- The same public border profile as the original bucket verifier pays for every retained
relay request, independently of the four port words it receives. -/
theorem relayBudget_of_border {n R h low t k w recordCap fieldGain : ℕ}
    (profile : BorderBucketBounds n R h low t k w recordCap fieldGain)
    (pos : Position h) (ports : Fin 4 → BitString (inputPortSize h low 115 k w)) :
    RelayBudget n (2 * w + 16) h low k w (relayWords pos ports) := by
  let W := 2 * w + 16
  let port := inputPortSize h low 115 k w
  let words := relayWords pos ports
  let ticks := 55 * port + 58
  have wide : Fits W (relayBase + 8 * port + 2 * (h + low)) := by
    apply Fits.mono (w := w + 5) _ (by omega)
    have bound := profile.geometry
    have positive := Nat.two_pow_pos w
    change 8 * port + 2 * (h + low) < 2 ^ w at bound
    change 26 + 8 * port + 2 * (h + low) < 2 ^ (w + 5)
    rw [pow_add, show (2 : ℕ) ^ 5 = 32 from rfl]
    omega
  have input : InputFits W words := relayWords_fit pos ports wide
  have room : Fits W (relayBase + 4 * port + 2 * (h + low)) :=
    wide.of_le (by omega)
  have cells : words.length ≤ n ^ 2 := by
    rw [show words.length = 25 + 4 * port from relayWords_length pos ports]
    have budget := profile.cells
    change 1937 + 6 * port + 4 * (program.map Jobs.Instruction.native).length ≤ n ^ 2 at budget
    omega
  have clock : ticks ≤ n ^ 2 := by
    have budget := profile.ticks
    change 3878 + 3000 * (117 * port) ≤ n ^ 2 at budget
    dsimp only [ticks]
    omega
  have wordWidth : W + 1 ≤ n := profile.wordWidth
  have argc := length_encList_le_of_inputFits input
  have nativeClock := length_encNat_le_self ticks
  have enough : 16 ≤ n := profile.ambient
  have leSquare : n ≤ n ^ 2 := by nlinarith
  have squareLeCube : n ^ 2 ≤ n ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have body : (encList encNat words).length ≤ 3 * n ^ 3 := calc
    _ ≤ words.length * (2 * W + 1) := argc
    _ ≤ n ^ 2 * (3 * n) := Nat.mul_le_mul cells (by omega)
    _ = _ := by ring
  have header : 2 * W + 1 + (2 * (encNat ticks).length + 1) ≤ 6 * n ^ 3 := by
    have small : 2 * W + 1 + (2 * (encNat ticks).length + 1) ≤ 6 * n ^ 2 := by omega
    exact small.trans (Nat.mul_le_mul_left _ squareLeCube)
  have enc : (RelayScan.requestEncoding (W, ticks, words)).length ≤ 9 * n ^ 3 := by
    simp only [RelayScan.requestEncoding, length_encProd, encUnary_apply, List.length_replicate]
    omega
  have square : 9 ≤ n ^ 2 := by nlinarith
  have encoded : (RelayScan.requestEncoding (W, ticks, words)).length ≤ n ^ 18 := calc
    _ ≤ 9 * n ^ 3 := enc
    _ ≤ n ^ 2 * n ^ 3 := Nat.mul_le_mul_right _ square
    _ = n ^ 5 := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 18)
  exact ⟨room, input, cells, clock, wordWidth, encoded⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeRetainedOldFactors

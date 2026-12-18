/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import Mathlib.Tactic.FinCases

/-!
# Boundary and non-vacuity witnesses for `WordSize.BitStream`

Concrete plain-import witnesses covering the exported slice, single-word, and multi-limb routines
without unfolding opaque programs (`packedEndCode` and `maskTailCode` are exercised transitively by
`WordSize.AddressSpace.ResizeWord`). Exercises zero-slack ceiling counts, exact end-of-word and
end-of-address-space slice loads and stores (`bOff + k = w₂` with `base + wOff + 1 = 2 ^ w₂`), empty
slices (`k = 0`, including `w₂ = 0`), zero-width logical words (`w₁ = 0`), non-aligned single-word
crossings, odd-width multi-limb load and store using `width_le_three_mul_half`, and transport along
`Basis.Simulates.exactStandard`.
-/

namespace CslibFrontierTests.WordRAMWordSizeBitStream

open Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.Multiword
open Cslib.DataStructure.Dictionary.WordRAM

example :
    packedWords 4 3 4 = 3 ∧ packedWords 1 2 4 = 1 ∧ packedWords 2 2 4 = 1 ∧
      packedWords 0 5 3 = 0 ∧ packedWords 1 5 3 = 2 ∧ packedWords 4 0 4 = 0 := by
  decide

-- Exact address-space boundary for `readSliceCode` (`bOff + k = w₂`, `base + wOff + 1 = 16`).
example :
    let x : Data 10 := ⟨![15, 0, 0, 15, 0, 2, 0, 0, 0, 2], fun a => if a = 15 then 0b1101 else 0⟩
    ∃ y, ExecBounded 4 16 (readSliceCode.mapSimulates Basis.Simulates.exactStandard) x y 30 ∧
      y.regs 2 = 0b11 := by
  intro x
  obtain ⟨y, hy, _, _, _, _, _, hy2⟩ := readSliceCode_execBounded
    (base := 15) (wOff := 0) (bOff := 2) (k := 2) (w₂ := 4) (L := 16) (x := x) (by decide)
    ⟨fun i => by fin_cases i <;> decide, fun a => by dsimp only [x]; split_ifs <;> decide⟩
    rfl rfl rfl (fun _ => ⟨by decide, by decide, fun h => absurd h (by decide)⟩)
  exact ⟨y, hy.mapSimulates Basis.Simulates.exactStandard, by rw [hy2]; decide⟩

-- Exact address-space boundary for `writeSliceCode` (`bOff + k = w₂`, `base + wOff + 1 = 16`).
example :
    let x : Data 10 :=
      ⟨![15, 0, 0b10, 15, 0, 2, 0, 0, 0, 2], fun a => if a = 15 then 0b1101 else 0⟩
    ∃ y, ExecBounded 4 16 writeSliceCode x y 40 ∧ y.mem 15 = 0b1001 ∧ y.mem 16 = 0 := by
  intro x
  obtain ⟨y, hy, hym, _⟩ := writeSliceCode_execBounded
    (base := 15) (wOff := 0) (bOff := 2) (k := 2) (w₂ := 4) (val := 0b10) (L := 16) (x := x)
    (by decide)
    ⟨fun i => by fin_cases i <;> decide, fun a => by dsimp only [x]; split_ifs <;> decide⟩
    rfl rfl rfl rfl (fun _ => ⟨by decide, by decide, fun h => absurd h (by decide)⟩)
  exact ⟨y, hy, by rw [hym]; decide, by rw [hym]; decide⟩

-- Empty slices (`k = 0`) touch no memory even at `w₂ = 0` and frontier `L = 0`.
example :
    let x : Data 10 := ⟨fun _ => 0, fun _ => 0⟩
    (∃ y, ExecBounded 0 0 readSliceCode x y 30 ∧ y.mem = x.mem ∧ y.regs 2 = 0) ∧
      (∃ y, ExecBounded 0 0 writeSliceCode x y 40 ∧ y.mem = x.mem) := by
  intro x
  have hx : x.Bounded 0 := ⟨fun _ => Nat.two_pow_pos 0, fun _ => Nat.two_pow_pos 0⟩
  obtain ⟨yr, hyr, hrm, _, _, _, _, hr2⟩ := readSliceCode_execBounded
    (base := 0) (wOff := 0) (bOff := 0) (k := 0) (w₂ := 0) (L := 0) (x := x)
    le_rfl hx rfl rfl rfl (fun h => absurd h (by decide))
  obtain ⟨yw, hyw, hwm, _⟩ := writeSliceCode_execBounded
    (base := 0) (wOff := 0) (bOff := 0) (k := 0) (w₂ := 0) (val := 0) (L := 0) (x := x)
    le_rfl hx rfl rfl rfl rfl (fun h => absurd h (by decide))
  exact ⟨⟨yr, hyr, hrm, by rw [hr2]; decide⟩,
    ⟨yw, hyw, by simpa [BitPackedArray.writeBitSlice] using hwm⟩⟩

-- Empty slices (`k = 0`) at positive physical width `w₂ = 4` also succeed under frontier `L = 0`.
example :
    let x : Data 10 := ⟨![15, 0, 7, 15, 0, 3, 0, 0, 0, 0], fun _ => 0⟩
    (∃ y, ExecBounded 4 0 readSliceCode x y 30 ∧ y.mem = x.mem ∧ y.regs 2 = 0) ∧
      (∃ y, ExecBounded 4 0 writeSliceCode x y 40 ∧ y.mem = x.mem) := by
  intro x
  have hx : x.Bounded 4 := ⟨fun i => by fin_cases i <;> decide, fun _ => Nat.two_pow_pos 4⟩
  obtain ⟨yr, hyr, hrm, _, _, _, _, hr2⟩ := readSliceCode_execBounded
    (base := 15) (wOff := 0) (bOff := 3) (k := 0) (w₂ := 4) (L := 0) (x := x)
    (by decide) hx rfl rfl rfl (fun h => absurd h (by decide))
  obtain ⟨yw, hyw, hwm, _⟩ := writeSliceCode_execBounded
    (base := 15) (wOff := 0) (bOff := 3) (k := 0) (w₂ := 4) (val := 7) (L := 0) (x := x)
    (by decide) hx rfl rfl rfl rfl (fun h => absurd h (by decide))
  exact ⟨⟨yr, hyr, hrm, by rw [hr2]; decide⟩,
    ⟨yw, hyw, by simpa [BitPackedArray.writeBitSlice] using hwm⟩⟩

-- Zero logical width (`w₁ = 0`) executes under tight empty frontier `base + 0 = 2`.
example :
    let x : Data 10 := ⟨![2, 3, 0, 0, 0, 0, 0, 0, 0, 0], fun _ => 0⟩
    (∃ y, ExecBounded 4 2 readWordSingleCode x y 43 ∧ y.regs 2 = 0 ∧ y.mem = x.mem) ∧
      (∃ y, ExecBounded 4 2 writeWordSingleCode x y 53 ∧ PackedMem 2 4 0 4 (fun _ => 0) y.mem) := by
  intro x
  have hx : x.Bounded 4 := ⟨fun i => by fin_cases i <;> decide, fun _ => Nat.two_pow_pos 4⟩
  have hpack : PackedMem 2 4 0 4 (fun _ => 0) x.mem := packedMem_zero (by decide) fun _ _ _ => rfl
  obtain ⟨yr, hyr, hrm, _, _, hr2⟩ := readWordSingleCode_execBounded
    (base := 2) (S := 4) (w₁ := 0) (w₂ := 4) (idx := 3) (x := x)
    (by decide) (by decide) (by decide) (by decide) hx rfl rfl rfl
  obtain ⟨yw, hyw, hwm, _⟩ := writeWordSingleCode_execBounded
    (base := 2) (S := 4) (w₁ := 0) (w₂ := 4) (idx := 3) (val := 0) (x := x)
    (by decide) (by decide) (by decide) (by decide) hx rfl rfl rfl rfl
  have hsrc : Function.update (fun _ : ℕ => 0) 3 0 = fun _ => 0 := by
    funext i
    simp
  exact ⟨⟨yr, hyr, hr2.trans (hpack.read_eq 3 (by decide)), hrm⟩,
    ⟨yw, hyw, hwm ▸ hsrc ▸ hpack.write (by decide) (by decide) (by decide)⟩⟩

-- Non-aligned crossing in `writeWordSingleCode` (entry `1` spans bits `[3, 6)` in words `2, 3`).
example :
    let x : Data 10 := ⟨![2, 1, 5, 0, 0, 0, 0, 0, 0, 3], fun _ => 0⟩
    ∃ y, ExecBounded 4 5 writeWordSingleCode x y 53 ∧
      PackedMem 2 4 3 4 (Function.update (fun _ => 0) 1 5) y.mem ∧
      y.mem 5 = 0 := by
  intro x
  have hpack : PackedMem 2 4 3 4 (fun _ => 0) x.mem := packedMem_zero (by decide) fun _ _ _ => rfl
  obtain ⟨y, hy, hym, _⟩ := writeWordSingleCode_execBounded
    (base := 2) (S := 4) (w₁ := 3) (w₂ := 4) (idx := 1) (val := 5) (x := x)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by fin_cases i <;> decide, fun _ => Nat.two_pow_pos 4⟩ rfl rfl rfl rfl
  exact ⟨y, hy, hym ▸ hpack.write (by decide) (by decide) (by decide),
    hym ▸ writeWord_outside (S := 4) (by decide) x.mem (by decide) 5 (Or.inr (by decide))⟩

-- Non-aligned crossing in `readWordSingleCode` reading concrete entry `1 = 5` across words `2, 3`.
example :
    let mem := writeWord 2 3 4 (fun _ => 0) 1 5
    let x : Data 10 := ⟨![2, 1, 0, 0, 0, 0, 0, 0, 0, 3], mem⟩
    ∃ y, ExecBounded 4 5 readWordSingleCode x y 43 ∧ y.regs 2 = 5 ∧ y.mem = mem := by
  intro mem x
  have hpack : PackedMem 2 4 3 4 (Function.update (fun _ => 0) 1 5) mem :=
    (packedMem_zero (by decide) fun _ _ _ => rfl).write (by decide) (by decide) (by decide)
  obtain ⟨y, hy, hym, _, _, hy2⟩ := readWordSingleCode_execBounded
    (base := 2) (S := 4) (w₁ := 3) (w₂ := 4) (idx := 1) (x := x)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by fin_cases i <;> decide, fun _ => writeWord_lt_two_pow (by decide) _ _ (by decide)⟩
    rfl rfl rfl
  exact ⟨y, hy, hy2.trans (hpack.read_eq 1 (by decide)), hym⟩

-- Odd physical width `w₂ = 3` multi-limb read (`w₁ = 5 ≤ 2 * 3`, `d = 6` limbs, entry `1 = 21`).
example :
    let d := 3 * 2
    let mem := writeWord 0 5 3 (fun _ => 0) 1 21
    let x : Data (14 + d) :=
      ⟨fun i => if i.val = 1 then 1 else if i.val = 10 then 5 else 0, mem⟩
    ∃ y, ExecBounded 3 4 (readWordLimbsCode d) x y (51 * d + 18) ∧
      Bounded (radix 3) y (limbRegs d) ∧
      value (radix 3) y (limbRegs d) = 21 := by
  intro d mem x
  obtain ⟨y, hy, _, _, _, _, hbd, hval⟩ := readWordLimbsCode_execBounded
    (d := d) (base := 0) (S := 2) (w₁ := 5) (w₂ := 3) (idx := 1) (x := x)
    (by decide) (width_le_three_mul_half (C := 2) (by decide) (by decide))
    (by decide) (by decide)
    ⟨fun i => by dsimp only [x]; split_ifs <;> decide,
      fun _ => writeWord_lt_two_pow (by decide) _ _ (by decide)⟩
    rfl rfl rfl
  exact ⟨y, hy, hbd, hval.trans (readWord_writeWord_self (by decide) _ 1 (by decide))⟩

-- Odd physical width `w₂ = 3` multi-limb write round-trip.
example :
    let d := 3 * 2
    let x : Data (14 + d) :=
      ⟨fun i => if i.val = 1 then 1 else if i.val = 10 then 5 else if i.val = 14 then 1
        else if i.val = 16 then 1 else 0, fun _ => 0⟩
    ∃ y, ExecBounded 3 4 (writeWordLimbsCode d) x y (61 * d + 18) ∧
      readWord 0 5 3 y.mem 1 = value (radix 3) x (limbRegs d) ∧
      y.mem 4 = 0 := by
  intro d x
  have hval : value (radix 3) x (limbRegs d) < 2 ^ 5 := by decide
  obtain ⟨y, hy, hym, _⟩ := writeWordLimbsCode_execBounded
    (d := d) (base := 0) (S := 2) (w₁ := 5) (w₂ := 3) (idx := 1) (x := x)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by dsimp only [x]; split_ifs <;> decide, fun _ => by dsimp only [x]; decide⟩
    (fun g hg => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg; fin_cases i <;> decide)
    rfl rfl rfl
  exact ⟨y, hy, hym ▸ readWord_writeWord_self (by decide) _ 1 hval,
    hym ▸ writeWord_outside (S := 2) (by decide) _ (by decide) _ (Or.inr (by decide))⟩

end CslibFrontierTests.WordRAMWordSizeBitStream

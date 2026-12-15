/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
public import CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.WordRAM.RegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSplitGuessFields
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import Mathlib.Tactic.FinCases

/-!
# Generate one public packing row from the live volume and incoming width

A ceiling-logarithm scan computes the literal field length. Division by the public block
width and two fixed multipliers give the shrinking and refresh word counts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.PackingRow

open WordRAM BlockTables Geometry ShrinkVertexStep
open RegisterRow

private abbrev bank : Fin 3 → Fin 18 := Fin.castAdd 15
private abbrev vol : Fin 18 := 3
private abbrev window : Fin 18 := 4
private abbrev gUnit : Fin 18 := 5
private abbrev iUnit : Fin 18 := 6
private abbrev scale : Fin 18 := 7
private abbrev mReg : Fin 18 := 8
private abbrev zReg : Fin 18 := 9
private abbrev source : Fin 18 := 10
private abbrev second : Fin 18 := 13
private abbrev bReg : Fin 18 := 1

private def setup : Code .exact 18 := ram_exact[
  scale ← vol / window; mReg ← scale * gUnit; zReg ← scale * iUnit;
  second ← mReg * bReg; second ← source + second]

private def cols : List (Fin 16) :=
  [10, 11, 8, 1, 14, 2, 14, 14, 14, 14, 14, 14, 14, 14,
    13, 12, 9, 1, 14, 2, 14, 14, 14, 14, 14, 14, 14, 14]

def code : Code .exact 18 :=
  .seq (ExactLog.clog2Loop.rename bank) (.seq setup (RegisterRow.code cols))

@[expose] def initial (q growth volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  ⟨![q, growth, 1, volume, block, ug, ur, 0, 0, 0, src, g, raw, 0, 0, 0, dst, 1], mem⟩

@[expose] def computed (q b volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  let s := volume / block
  ⟨Fin.append (![q, b, 1, volume, block, ug, ur, s, s * ug, s * ur, src, g, raw,
    src + s * ug * b, 0, 0] : Fin 16 → ℕ) (![dst, 1] : Fin 2 → ℕ), mem⟩

private theorem computed_prefix (q b volume block ug ur src g raw dst dst' : ℕ) (mem : ℕ → ℕ)
    (i : Fin 16) :
    (computed q b volume block ug ur src g raw dst mem).regs (i.castAdd 2) =
      (computed q b volume block ug ur src g raw dst' mem).regs (i.castAdd 2) := by
  simp only [computed, Fin.append_left]

/-- The live row contains both native packing banks, with their actual lengths and pointer split. -/
theorem exec {w : ℕ} (q growth volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ)
    (blockPos : 0 < block) (qRoom : Fits w (q + 1)) (bRoom : Fits w (growth + Nat.clog 2 q))
    (volRoom : Fits w volume) (gRoom : Fits w (volume / block * ug))
    (rRoom : Fits w (volume / block * ur))
    (bitRoom : Fits w (src + volume / block * ug * (growth + Nat.clog 2 q)))
    (rowRoom : Fits w (dst + 28)) :
    let b := growth + Nat.clog 2 q
    let m := volume / block * ug
    let z := volume / block * ur
    let row := (NativeSplitGuess.initial src g raw m z b (fun _ => 0)).regs
    ∃ y, ExecWithin w code (initial q growth volume block ug ur src g raw dst mem) y
        (5 * Nat.clog 2 q + 64) ∧ (InputWords.mk _ row).At dst y.mem ∧
      y.regs 1 = b ∧ y.regs 8 = m ∧ y.regs 9 = z ∧ y.regs 13 = src + m * b ∧
      y.regs = (computed (if q = 0 then 0 else 1) b volume block ug ur src g raw
        (dst + 28) mem).regs ∧
      ∀ a, a < dst ∨ dst + 28 ≤ a → y.mem a = mem a := by
  intro b m z row
  let x := initial q growth volume block ug ur src g raw dst mem
  let q' := if q = 0 then 0 else 1
  let after := initial q' b volume block ug ur src g raw dst mem
  have log := ExactLog.clog2Loop_exec q (x := x.comap bank) (acc := growth) rfl rfl rfl qRoom bRoom
  let small := ExactLog.clog2LoopData q growth (x.comap bank)
  have mapped := log.rename (Fin.castAdd_injective 3 15)
  have same : small.extend bank x = after := by
    refine Data.ext ?_ ?_
    swap
    · rw [Data.extend_mem]
      rfl
    funext i
    by_cases hi : i.val < 3
    · let j : Fin 3 := ⟨i.val, hi⟩
      have eq : i = bank j := Fin.ext rfl
      rw [eq, Data.extend_regs_of_eq (Fin.castAdd_injective 3 15) small x j _ rfl]
      exact (show ∀ k : Fin 3, small.regs k = after.regs (bank k) by
        intro k; fin_cases k <;> rfl) j
    · rw [Data.extend_regs_of_forall_ne small x i (fun j eq => by
        have v := congrArg Fin.val eq
        change j.val = i.val at v
        omega)]
      fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  change Exec w _ x (small.extend bank x) _ at mapped
  rw [same] at mapped
  let y := computed q' b volume block ug ur src g raw dst mem
  have mass := volRoom.of_le (Nat.div_le_self volume block)
  have bits := bitRoom.of_le (Nat.le_add_left ..)
  have prep : Exec w setup after y 5 := by
    apply WP.Exact.exec
    wram_exec [setup, after, initial, blockPos, mass, gRoom, rRoom, bits, bitRoom, b]
    · refine Data.ext (funext fun i => ?_) rfl
      fin_cases i <;> rfl
    · exact blockPos.ne'
    · exact mass
    · exact gRoom
    · exact rRoom
    · exact bits
    · exact bitRoom
  obtain ⟨endState, store, bytes, sameRegs, lastDst, lastOne⟩ :=
    RegisterRow.exec cols y rfl rowRoom
  have entries : RegisterRow.words y cols = List.ofFn row := by rfl
  rw [entries] at bytes
  change endState.mem = ScratchInput.installPrefix mem ((List.ofFn row).getD · 0) dst 28 at bytes
  refine ⟨endState, (mapped.within.seq (prep.within.seq store)).mono (by
    change _ + (5 + (2 * 28 + 1)) ≤ _; omega), ?_, sameRegs 1, sameRegs 8, sameRegs 9,
    sameRegs 13, ?_, ?_⟩
  · intro i
    rw [bytes, ScratchInput.installPrefix_read i.isLt]
    exact ofFn_getD row i
  · funext i
    refine Fin.addCases (m := 16) (n := 2) (fun j => ?_) (fun j => ?_) i
    · exact (sameRegs j).trans (computed_prefix ..)
    · fin_cases j
      · exact lastDst
      · exact lastOne
  · intro a ha
    rw [bytes, ScratchInput.installPrefix_outside ha]

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Quotienting the physical volume recovers the multiplicities of both input tapes. -/
theorem counts (suffix n : ℕ) :
    let volume := n * 2 ^ laneBits T.port suffix T.degrees
    let block := 2 ^ laneBits T.port 0 T.degrees
    volume / block * guessUnit T = BitInput.gCount T suffix n ∧
      volume / block * indexUnit T = BitInput.iCount T suffix n := by
  intro volume block
  have factor : volume = n * 2 ^ suffix * block := by
    dsimp only [volume, block]
    rw [laneBits_eq T.port suffix, pow_add]
    ring
  have gs := guessRows_scale T.port suffix n ((T.degrees.headD T.port) :: T.degrees.tail) 1
  have rs := beforeRefresh_scale T.degrees n 1
  rw [Nat.mul_one] at gs rs
  rw [factor, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  simp only [BitInput.gCount, BitInput.iCount, guessUnit, indexUnit, gs, rs]
  constructor <;> ring

/-- Generate the public argument row used by the binary decoder at the live dimensions. -/
theorem stage_exec {w : ℕ} (suffix n W src g raw dst : ℕ) (mem : ℕ → ℕ)
    (qRoom : Fits w (W + 1 + 1)) (bRoom : Fits w (stageBits T W))
    (volRoom : Fits w (n * 2 ^ laneBits T.port suffix T.degrees))
    (gRoom : Fits w (BitInput.gCount T suffix n)) (rRoom : Fits w (BitInput.iCount T suffix n))
    (bitRoom : Fits w (src + BitInput.gCount T suffix n * stageBits T W))
    (rowRoom : Fits w (dst + 28)) :
    let m := BitInput.gCount T suffix n
    let z := BitInput.iCount T suffix n
    let b := stageBits T W
    let x := initial (W + 1) (growthBits T) (n * 2 ^ laneBits T.port suffix T.degrees)
      (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src g raw dst mem
    let row := (NativeSplitGuess.initial src g raw m z b (fun _ => 0)).regs
    ∃ y, ExecWithin w code x y (5 * Nat.clog 2 (W + 1) + 64) ∧
      (InputWords.mk _ row).At dst y.mem ∧ y.regs 1 = b ∧ y.regs 8 = m ∧
      y.regs 9 = z ∧ y.regs 13 = src + m * b ∧
      y.regs = (computed 1 b (n * 2 ^ laneBits T.port suffix T.degrees)
        (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src g raw
        (dst + 28) mem).regs ∧
      ∀ a, a < dst ∨ dst + 28 ≤ a → y.mem a = mem a := by
  obtain ⟨gm, iz⟩ := counts T suffix n
  have h := exec (w := w) (W + 1) (growthBits T) (n * 2 ^ laneBits T.port suffix T.degrees)
    (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src g raw dst mem
    (Nat.two_pow_pos _) qRoom bRoom volRoom (gm ▸ gRoom) (iz ▸ rRoom) (gm ▸ bitRoom) rowRoom
  simpa only [gm, iz, stageBits, Nat.add_one_ne_zero, ite_false] using h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.PackingRow

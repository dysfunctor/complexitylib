/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBitPackingRow
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import CslibFrontier.Computability.WordRAM.ExactNotation
import Mathlib.Tactic.FinCases

/-!
# Generate the public packing rows throughout a shrinking iteration

The lower bank writes a row. Six additional registers carry the public dimensions across
visits so that every pointer and width for the next row is calculated by the same program.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.PackingRows

open WordRAM BlockTables Geometry ShrinkVertexStep

private abbrev q : Fin 24 := 0
private abbrev b : Fin 24 := 1
private abbrev unit : Fin 24 := 2
private abbrev volume : Fin 24 := 3
private abbrev scale : Fin 24 := 7
private abbrev m : Fin 24 := 8
private abbrev z : Fin 24 := 9
private abbrev src : Fin 24 := 10
private abbrev g : Fin 24 := 11
private abbrev raw : Fin 24 := 12
private abbrev second : Fin 24 := 13
private abbrev zero : Fin 24 := 14
private abbrev saved : Fin 24 := 18
private abbrev growth : Fin 24 := 19
private abbrev factor : Fin 24 := 20
private abbrev divReg : Fin 24 := 21
private abbrev left : Fin 24 := 22

private def advance : Code .exact 24 := ram_exact[
  src ← z * b; src ← second + src; g ← g + m; raw ← raw + z;
  saved ← factor * saved; saved ← saved + unit; q ← saved; b ← growth;
  volume ← volume / divReg; scale ← zero; m ← zero; z ← zero; second ← zero; left ← left - unit]

def code : Code .exact 24 :=
  .loop (.lt zero left) (.seq (PackingRow.code.rename (Fin.castAdd 6)) advance)

@[expose] def controls (q growth factor divide count : ℕ) : Fin 6 → ℕ :=
  ![q, growth, factor, divide, count, 0]

@[expose] def initial (q growth volume block ug ur src g raw dst factor divide count : ℕ)
    (mem : ℕ → ℕ) : Data 24 :=
  NativeOrdered.banks (PackingRow.initial q growth volume block ug ur src g raw dst mem)
    (controls q growth factor divide count)

private theorem advance_exec {w : ℕ}
    (Q B G V block ug ur S A R dst f d k : ℕ) (mem : ℕ → ℕ)
    (pos : 0 < d) (nextQ : Fits w (f * Q + 1)) (volRoom : Fits w V)
    (srcRoom : Fits w (S + (V / block * ug + V / block * ur) * B))
    (gRoom : Fits w (A + V / block * ug)) (rRoom : Fits w (R + V / block * ur))
    (countRoom : Fits w k) :
    let fromRow := NativeOrdered.banks (PackingRow.computed 1 B V block ug ur S A R dst mem)
      (controls Q G f d (k + 1))
    let toRow := initial (f * Q + 1) G (V / d) block ug ur
      (S + (V / block * ug + V / block * ur) * B) (A + V / block * ug)
      (R + V / block * ur) dst f d k mem
    Exec w advance fromRow toRow 14 := by
  intro x y
  let m' := V / block * ug
  let z' := V / block * ur
  have addr : S + m' * B + z' * B = S + (m' + z') * B := by ring
  have whole : Fits w (S + m' * B + z' * B) := addr ▸ srcRoom
  have part := whole.of_le (Nat.le_add_left ..)
  have mul := nextQ.of_le (Nat.le_succ _)
  have vol := volRoom.of_le (Nat.div_le_self V d)
  apply WP.Exact.exec
  wram_exec [advance]
  · refine Data.ext (funext fun i => ?_) rfl
    fin_cases i <;> first | rfl | exact addr
  all_goals first
    | exact pos.ne'
    | exact mul
    | exact nextQ
    | exact whole
    | exact part
    | exact gRoom
    | exact rRoom
    | exact vol
    | exact countRoom
    | exact Nat.le_add_left 1 k

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}

omit [Field K] [DecidableEq D] in
theorem seed_fits {w W depth : ℕ} (room : stageBits T W + depth * growthBits T + 2 ≤ w) :
    Fits w ((W + 2) * (T.fieldGrowth + 1) ^ depth) := by
  let l := Nat.clog 2 (W + 1)
  let g := growthBits T
  have base : W + 2 ≤ 2 ^ (l + 1) := by
    have le : W + 1 ≤ 2 ^ l := Nat.le_pow_clog one_lt_two _
    rw [pow_succ]
    omega
  have step : T.fieldGrowth + 1 ≤ 2 ^ g := Nat.le_pow_clog one_lt_two _
  have bound := Nat.mul_le_mul base (Nat.pow_le_pow_left step depth)
  have exp : l + 1 + g * depth < w := by
    change g + l + depth * g + 2 ≤ w at room
    rw [Nat.mul_comm g depth]
    omega
  apply bound.trans_lt
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right one_lt_two exp

/-- Write every 28-word packing row into the caller's original memory. The code and the
number of live registers are independent of the depth. -/
theorem exec (v : T.Valid) {w r depth n W S A R dst ceiling : ℕ} (mem : ℕ → ℕ)
    (width : stageBits T W + depth * growthBits T ≤ ceiling) (ceilingFits : Fits w ceiling)
    (seedRoom : Fits w ((W + 2) * (T.fieldGrowth + 1) ^ depth))
    (volRoom : Fits w (n * 2 ^ T.inputLanes r depth))
    (srcRoom : Fits w (S + guessBitCharge T r depth n W))
    (gRoom : Fits w (A + guessSize T r depth n)) (rRoom : Fits w (R + indexSize T r depth n))
    (rowRoom : Fits w (dst + 28 * depth)) (countRoom : Fits w depth) :
    let x := initial (W + 1) (growthBits T) (n * 2 ^ T.inputLanes r depth)
      (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) S A R dst T.fieldGrowth
      (divisor T.degrees) depth mem
    ∃ y, ExecWithin w code x y ((5 * ceiling + 80) * depth + 2) ∧
      (BitInput.rows T r depth n W S A R).At dst y.mem ∧
      ∀ i, i < dst ∨ dst + 28 * depth ≤ i → y.mem i = mem i := by
  induction depth generalizing n W S A R dst mem with
  | zero =>
    intro x
    exact ⟨x, ExecWithin.loop_exit (by change ¬0 < 0; omega), fun i => i.elim0, fun _ _ => rfl⟩
  | succ k ih =>
    intro x
    let suffix := T.inputLanes r k
    let n' := T.nextBases n
    let W' := T.fieldGrowth * (W + 1)
    let V := n * 2 ^ laneBits T.port suffix T.degrees
    let V' := n' * 2 ^ suffix
    let block := 2 ^ laneBits T.port 0 T.degrees
    let m' := BitInput.gCount T suffix n
    let z' := BitInput.iCount T suffix n
    let b' := stageBits T W
    let H := (m' + z') * b'
    let d := divisor T.degrees
    have dp : 0 < d := Nat.zero_lt_two.trans v.positions
    have smaller : V / d = V' := by
      change (n * 2 ^ laneBits T.port suffix T.degrees) / d = _
      rw [T.positions_eq n suffix, Nat.mul_div_cancel _ dp]
    have wBound : b' ≤ ceiling := (Nat.le_add_right ..).trans width
    have tailWidth : stageBits T W' + k * growthBits T ≤ ceiling := by
      have h := stageBits_next T W
      change stageBits T W' ≤ b' + growthBits T at h
      rw [Nat.succ_mul] at width
      omega
    let f := T.fieldGrowth
    have posPow (j : ℕ) : 0 < (f + 1) ^ j := by positivity
    have seed : Fits w (W + 1 + 1) := seedRoom.of_le (Nat.le_mul_of_pos_right _ (posPow _))
    have nextSeed : Fits w ((W' + 2) * (f + 1) ^ k) := by
      have step : W' + 2 ≤ (W + 2) * (f + 1) := by dsimp [W', f]; nlinarith
      apply seedRoom.of_le
      exact (Nat.mul_le_mul_right ((f + 1) ^ k) step).trans_eq (by rw [pow_succ]; ring)
    have nextQ : Fits w (W' + 1) :=
      nextSeed.of_le ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (posPow _)))
    change Fits w (S + (H + guessBitCharge T r k n' W')) at srcRoom
    change Fits w (A + (m' + guessSize T r k n')) at gRoom
    change Fits w (R + (z' + indexSize T r k n')) at rRoom
    rw [← Nat.add_assoc] at srcRoom gRoom rRoom
    have srcHead := srcRoom.of_le (Nat.le_add_right ..)
    have gHead := gRoom.of_le (Nat.le_add_right ..)
    have rHead := rRoom.of_le (Nat.le_add_right ..)
    have rowEnd : dst + 28 * (k + 1) = (dst + 28) + 28 * k := by ring
    rw [rowEnd] at rowRoom
    obtain ⟨a, head, contents, _, _, _, _, regs, frame⟩ :=
      PackingRow.stage_exec T suffix n W S A R dst mem seed (ceilingFits.of_le wBound) volRoom
        (gHead.of_le (Nat.le_add_left ..)) (rHead.of_le (Nat.le_add_left ..))
        (srcHead.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right b' (Nat.le_add_right ..)) S))
        (rowRoom.of_le (Nat.le_add_right ..))
    obtain ⟨gm, iz⟩ := PackingRow.counts T suffix n
    change V / block * guessUnit T = m' at gm
    change V / block * indexUnit T = z' at iz
    have hp := NativeOrdered.banks_exec head (controls (W + 1) (growthBits T) f d (k + 1))
    have startEq : a = PackingRow.computed 1 b' V block (guessUnit T) (indexUnit T)
        S A R (dst + 28) a.mem := Data.ext regs rfl
    have next := advance_exec (W + 1) b' (growthBits T) V block (guessUnit T) (indexUnit T)
      S A R (dst + 28) f d k a.mem dp nextQ volRoom (by simpa only [gm, iz] using srcHead)
      (by simpa only [gm] using gHead) (by simpa only [iz] using rHead)
      (countRoom.of_le (Nat.le_succ _))
    rw [← startEq] at next
    rw [gm, iz, smaller] at next
    have tailVol : Fits w V' := volRoom.of_le (smaller ▸ Nat.div_le_self V d)
    obtain ⟨last, later, tail, outside⟩ :=
      ih a.mem tailWidth nextSeed tailVol srcRoom gRoom rRoom rowRoom
        (countRoom.of_le (Nat.le_succ _))
    have active : (Cond.lt zero left).Holds x := by change 0 < k + 1; omega
    have run := ExecWithin.loop_iter active (hp.seq next.within) later
    refine ⟨last, run.mono ?_, InputWords.append_of_at ?_ tail, ?_⟩
    · have small : Nat.clog 2 (W + 1) ≤ ceiling := (Nat.le_add_left ..).trans wBound
      rw [Nat.mul_succ]
      omega
    · intro j
      have lt : j.val < 28 := j.isLt
      exact (outside _ (.inl (Nat.add_lt_add_left lt dst))).trans (contents j)
    · intro i hi
      rw [outside i (by omega)]
      exact frame i (by omega)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.PackingRows

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAdmissionBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission


/-! # Address bounds for the diagonal verifier's four memory regions -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-- The master work bound simultaneously controls the fixed frames and the variable arena. -/
theorem diagonal_layout_bounds (L : DiagonalLayout)
    (wc h baseMax haloMax digits per C n clock : ℕ)
    (hn : n ≤ clock) (hw : 40 ≤ wc)
    (hWin : L.winCap = n) (hLane : L.laneCap = n) :
    let V := h * 2 ^ h
    let windows := diagonalWindowBudget wc h n L.adviceLen L.h
    let overhead := diagonalSegmentOverhead baseMax wc L.Kcard digits haloMax
    let arena := diagonalArenaBudget L.J L.E L.qDir L.Rc overhead windows
    let W := diagonalWork L.J L.E L.G L.Rc L.deg L.qDir baseMax haloMax wc L.Kcard digits V per C
    1000 * (wc + 1) ^ 4 * W ≤ clock / 4 →
    100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) ≤ clock / 16 →
    L.tier3Base + V * (wc + 1) + 12 * L.J + 8 ≤ clock ∧
      L.arenaBase + arena ≤ 4 * clock := by
  intro V windows overhead arena W hwork hadvice
  let B := baseMax + haloMax + (wc + 1) + (L.deg + 1) * (L.qDir + 1) +
    L.Kcard * (digits + 1) + 1
  have hB : L.J * B ≤ W := by unfold W diagonalWork; unfold B; omega
  have hV : V * (wc + 1) ≤ W := by
    have ha := Nat.mul_le_mul_left V (show wc + 1 ≤ per + C + wc + 1 by omega)
    unfold W diagonalWork
    omega
  have hv := (Nat.le_mul_of_pos_right V (Nat.succ_pos wc)).trans hV
  have hAll : L.G + L.Rc + L.E * L.qDir + 1 ≤ W := by unfold W diagonalWork; omega
  have hJ : L.J ≤ W := (Nat.le_mul_of_pos_right L.J (show 0 < B by unfold B; omega)).trans hB
  have hE : L.E ≤ W := by
    rw [show L.E = L.J * L.deg from Nat.mul_right_comm L.outB L.deg _]
    have hd : L.deg + 1 ≤ (L.deg + 1) * (L.qDir + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul_left L.J (show L.deg ≤ B by unfold B; omega)).trans hB
  have hK : L.Kcard * L.J ≤ W := by
    rw [Nat.mul_comm]
    have hk : L.Kcard ≤ L.Kcard * (digits + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul_left L.J (show L.Kcard ≤ B by unfold B; omega)).trans hB
  have hW : 1000 * W ≤ clock / 4 :=
    le_trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right _ (by positivity))) hwork
  have ha : L.adviceLen ≤ clock / 16 := by
    have h₁ := Nat.le_mul_of_pos_left L.adviceLen (show 0 < 6 * n + 144 by omega)
    exact h₁.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hadvice)
  have hq : L.h + 2 ≤ L.adviceLen := Nat.le_add_left ..
  have htier : L.tier3Base + V * (wc + 1) + 12 * L.J + 8 ≤ clock := by
    have hg : L.guardBits = L.G + L.E * L.qDir + L.Rc := rfl
    simp only [DiagonalLayout.tier3Base, DiagonalLayout.startBase, DiagonalLayout.widthBase,
      DiagonalLayout.cBBase, DiagonalLayout.cABase, DiagonalLayout.mBase,
      DiagonalLayout.dest, DiagonalLayout.base, NativeColumnGuess.words, hg]
    omega
  have har : arena ≤ 1000 * W + 6 * windows + 0 := by
    have hi := Nat.mul_le_mul_left L.J (issue_numeric baseMax haloMax wc L.deg L.qDir
      L.Kcard digits)
    rw [Nat.mul_left_comm L.J 12] at hi
    change L.J * overhead ≤ 12 * (L.J * B) at hi
    unfold arena diagonalArenaBudget
    rw [Nat.mul_assoc 2 L.E]
    omega
  have hc := clock_arithmetic wc h n L.adviceLen L.h W 0 arena 0 clock hw hq hv
    (Nat.zero_le _) har (by simpa only [zero_add] using hwork) hadvice
  refine ⟨htier, ?_⟩
  simp only [DiagonalLayout.arenaBase, DiagonalLayout.recsBase, DiagonalLayout.laneBuf,
    DiagonalLayout.winBuf, hWin, hLane]
  omega

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

/-- The shifted decision bound covers both the public tape and the entire serialized bank. -/
theorem diagonal_admission_data_fits {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) (i t : Params) (extra workBase r k W wc : ℕ)
    (hf : Fits wc (shiftedBound T i t extra workBase r k W)) :
    Fits wc (shiftedSource workBase (k + 1) +
      guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W) ∧
    ∀ x ∈ List.ofFn (shiftedInitRegs T i t extra workBase r k W), Fits wc x := by
  let s := shiftedState T i t workBase r (k + 1) W
  have part := Capacity.entry hf
  constructor
  · have low : s.shapes ≤ s.cursor.base :=
      ButterflyRoot.DecisionRoot.shapes_le_cursor T.grid _ _ _ _ _
    have room := (show Fits wc s.cursor.base from part 4).of_le low
    exact room.of_le ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  · simp only [List.forall_mem_ofFn_iff, shiftedInitRegs, shiftedBodyState, NativeOrdered.banks,
      decisionRegs]
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    refine ⟨Capacity.entry (part 7), ?_⟩
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨Capacity.entry (part 8), Capacity.entry (part 9)⟩

/-- Admission fields of the word-size certificate, including the two entry tables. -/
theorem diagonal_admission_fits {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params) (extra per workBase r k W wc C e n R : ℕ)
    (hadm : DiagonalAdmissionAt T i t extra per C e workBase r k W)
    (hwidth : stageBits T W + (k + 1) * growthBits T + 2 ≤ wc) :
    let h := T.inputLanes r (k + 1)
    let V := h * 2 ^ h
    let stages := shiftedLayoutStages T i t workBase r k W
    let Wmax := shiftedMaxWidth T i t workBase r k W
    workBase + V * (wc + 1) ≤ n * R →
    Fits wc (C * (n * R * (wc + 1) ^ 2 + 1) *
      (h + (k + 1) + Capacity.width T (k + 1) W + T.outputBases (k + 1) h + 10) ^ e) →
    Fits wc (shiftedBound T i t extra workBase r k W) ∧
    Fits wc (shiftedSource workBase (k + 1) +
      guessBitCharge T r (k + 1) h W) ∧
    (∀ j : Fin stages.length,
      Fits wc (stages[j.val].1 + 8 * stages[j.val].2) ∧
      Fits wc (stages[j.val].2 * (41 * Wmax ^ 2))) ∧
    (∀ x ∈ List.ofFn (shiftedInitRegs T i t extra workBase r k W), Fits wc x) ∧
    (∀ p ∈ stages, Fits wc p.1 ∧ Fits wc p.2) := by
  intro h V stages Wmax hbase hf
  obtain ⟨hb, _, _, hstage⟩ := hadm
  have hg : growthBits T ≤ (k + 1) * growthBits T := Nat.le_mul_of_pos_left _ (by omega)
  have hB : workBase + V * (stageBits T W + growthBits T + 1) ≤ n * R * (wc + 1) ^ 2 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left V (by omega)) workBase).trans
      (hbase.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hf' : Fits wc (C * (workBase + V * (stageBits T W + growthBits T + 1) + 1) *
      (h + (k + 1) + Capacity.width T (k + 1) W + T.outputBases (k + 1) h + 2 + 1) ^ e) := by
    apply hf.of_le
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.add_le_add_right hB 1))
      (Nat.pow_le_pow_left (by omega) e)
  have hb' := hf'.of_le hb
  obtain ⟨hs, hi⟩ := diagonal_admission_data_fits T i t extra workBase r k W wc hb'
  refine ⟨hb', hs, ?_, hi, ?_⟩
  · intro j
    have hm := hstage _ (List.getElem_mem j.isLt)
    exact ⟨hf'.of_le hm.1, hf'.of_le hm.2⟩
  · intro p hp
    have hp' := hf'.of_le (hstage p hp).1
    exact ⟨hp'.of_le (by omega), hp'.of_le (by omega)⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

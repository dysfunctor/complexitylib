/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGatherCost
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierLayout
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGatherCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalSegmentCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck

/-! # Concrete clock of the diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.GuessFrame
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open NativeFixedTallyCartier

/-- The quantity inside the common clock multiplier of the diagonal resource theorem. -/
def diagonalWork (J E G Rc deg qDir baseMax haloMax wc card digits volume per C : ℕ) : ℕ :=
  J * (baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1) +
    volume * (per + C + wc + 1) + G + Rc + E * qDir + 1

private theorem layoutScan_ticks (l : List ℕ) :
    LayoutScan.ticks l = 51 * l.sum + 19 * l.length + 6 := by
  unfold LayoutScan.ticks
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    omega

/-- Time spent admitting the tape and checking its directory. -/
theorem diagonal_admission_ticks {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params)
    (extra per workBase r k W E qDir Rc C wc : ℕ)
    (hreg : decisionRegs T i t extra ≤ wc)
    (hstages : (k + 1) * T.degrees.length ≤ wc) :
    let h := T.inputLanes r (k + 1)
    let V := h * 2 ^ h
    let G := guessBitCharge T r (k + 1) h W
    let step := DecisionRoot.ticksPerPosition T i t per W
    decisionClock T i t per workBase r k W ≤ V * step →
    ((shiftedLayoutStages T i t workBase r k W).map Prod.snd).sum ≤ C * (V + 1) →
    AdmissionAndDirectory.ticks T i t extra per workBase r k W E qDir Rc ≤
      7 * G + 21 * wc + V * step + 51 * (C * (V + 1)) +
        E * (8 * qDir + 13) + 8 * Rc + 47 := by
  intro h V G step hclock hsum
  simp only [AdmissionAndDirectory.ticks, shiftedLayoutStages, CopyBits.ticks, LoadBank.ticks,
    layoutScan_ticks, DirectoryPrefix.ticks, List.length_map,
    length_iterationLayoutStages] at hsum ⊢
  dsimp only [G, h] at *
  omega

private theorem gather_numeric {baseMax haloMax wc deg qDir card digits h r : ℕ}
    (hr : r ≤ h) (hh : h ≤ wc + 1) :
    41 * (h - r) + 43 * r + 7 * (4 * baseMax + 2) + 16 * haloMax +
      (deg + deg) * (7 * qDir + 36) + 190 ≤
    300 * (baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
  rw [show deg * 7 * qDir = 7 * (deg * qDir) by ring, Nat.mul_assoc 300 deg]
  omega

private theorem issue_numeric (baseMax haloMax wc deg qDir card digits : ℕ) :
    diagonalSegmentOverhead baseMax wc card digits haloMax ≤
    12 * (baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1) := by
  unfold diagonalSegmentOverhead
  rw [show card * (8 * digits + 4) = 8 * (card * digits) + 4 * card by ring,
    Nat.mul_succ card]
  omega

/-- The non-window parts of the tail fit a constant multiple of the unscaled work. -/
theorem diagonal_tail_clock_le
    (outB deg r h G Rc qDir baseMax haloMax wc card digits per C admT windows entryT : ℕ)
    (ho : 0 < outB) (hr : r ≤ h) (hh : h ≤ wc + 1) (hh' : 2 ≤ h) :
    let J := outB * 2 ^ r
    let E := outB * deg * 2 ^ r
    let V := h * 2 ^ h
    let overhead := diagonalSegmentOverhead baseMax wc card digits haloMax
    let arena := diagonalArenaBudget J E qDir Rc overhead windows
    let gather := diagonalGatherBudget outB r (h - r) deg qDir Rc baseMax haloMax windows
    let W := diagonalWork J E G Rc deg qDir baseMax haloMax wc card digits V per C
    admT ≤ 7 * G + 21 * wc + V * per + 51 * (C * (V + 1)) +
      E * (8 * qDir + 13) + 8 * Rc + 47 →
    LocalGuardTail.tailClock digits card J (guardBitCount G outB deg r qDir Rc)
        admT gather (diagonalIssueBudget J arena) entryT ≤
      1000 * W + 6 * windows + entryT := by
  intro J E V overhead arena gather W hadm
  let B := baseMax + haloMax + (wc + 1) + (deg + 1) * (qDir + 1) + card * (digits + 1) + 1
  have hB : J * B ≤ W := by
    dsimp only [W, diagonalWork, B]
    omega
  have hV : V * (per + C + wc + 1) ≤ W := by
    dsimp only [W, diagonalWork]
    omega
  have hAll : G + Rc + E * qDir + 1 ≤ W := by
    dsimp only [W, diagonalWork]
    omega
  have hJ : J ≤ W := (Nat.le_mul_of_pos_right J (by
      dsimp only [B]
      omega)).trans hB
  have hout : outB ≤ J := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hEW : E ≤ W := by
    have h1 : deg ≤ B := (Nat.le_add_right deg 1).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < qDir + 1)).trans (by
        dsimp only [B]
        omega))
    have h2 := (Nat.mul_le_mul_left J h1).trans hB
    rwa [show J * deg = E by
      dsimp only [J, E]
      ring] at h2
  have hK : card * J * (digits + 1) ≤ W := Nat.mul_comm card J ▸ Nat.mul_assoc J card _ ▸
    (Nat.mul_le_mul_left J (by
      dsimp only [B]
      omega)).trans hB
  have hK' : card ≤ card * J := Nat.le_mul_of_pos_right _ (ho.trans_le hout)
  have hVpos : 0 < V := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hc := Nat.le_mul_of_pos_left C hVpos
  have hw := Nat.le_mul_of_pos_left wc hVpos
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hV
  rw [Nat.mul_succ C, Nat.mul_comm C V, Nat.mul_add E,
    Nat.mul_left_comm E 8, Nat.mul_comm E 13] at hadm
  have hg : gather ≤ 344 * W + windows := by
    have := Nat.mul_left_comm J 300 B ▸ Nat.mul_le_mul_left J
      (gather_numeric (baseMax := baseMax) (haloMax := haloMax) (deg := deg) (qDir := qDir)
        (card := card) (digits := digits) hr hh)
    dsimp only [gather, diagonalGatherBudget]
    dsimp only [J, E] at hB hJ hout hEW hAll this ⊢
    omega
  have hi : arena ≤ 20 * W + windows := by
    have := Nat.mul_left_comm J 12 B ▸
      Nat.mul_le_mul_left J (issue_numeric baseMax haloMax wc deg qDir card digits)
    dsimp only [arena, diagonalArenaBudget, overhead]
    rw [Nat.mul_assoc 2 E]
    omega
  rw [Nat.mul_succ] at hK
  have hk₁ : (7 * digits + 9) * (card * J) ≤ 9 * W := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm digits]
    omega
  have hk₂ : card * (6 * J + 22) ≤ 28 * W := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm card 22]
    omega
  simp only [LocalGuardTail.tailClock, LocalGuardTail.branchClock, PackedWords.ticks,
    FixedClaimFieldTally.ticks, diagonalIssueBudget, guardBitCount]
  dsimp only [E] at hadm hAll hEW ⊢
  omega

private theorem clock_arithmetic (wc h n a q W entryT tail front clock : ℕ)
    (hw : 40 ≤ wc) (ha : q + 2 ≤ a) (hv : h * 2 ^ h ≤ W)
    (hfront : front ≤ 200 * (wc + 1) * a)
    (htail : tail ≤ 1000 * W + 6 * diagonalWindowBudget wc h n a q + entryT)
    (hwork : entryT + 1000 * (wc + 1) ^ 4 * W ≤ clock / 4)
    (hadvice : 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * a) ≤ clock / 16) :
    max (10 * (q + 2) + 3) (front + tail + 2) + 2 ≤ clock := by
  let A := (6 * n + 144) * a
  have hA : a ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hwin : diagonalWindowBudget wc h n a q ≤
      40000 * (wc + 1) ^ 2 * W + 15000 * (wc + 1) ^ 2 * A := by
    unfold diagonalWindowBudget
    exact (Nat.mul_le_mul_left _ (by omega : 8 * (h * 2 ^ h) + 2 * A + q ≤ 8 * W + 3 * A)).trans_eq
      (by ring)
  have hscaled : (1000 + 240000 * (wc + 1) ^ 2) * W ≤ 1000 * (wc + 1) ^ 4 * W :=
    Nat.mul_le_mul_right W <| by
      have h1 : 1 ≤ (wc + 1) ^ 2 := by nlinarith
      have := Nat.mul_le_mul_right ((wc + 1) ^ 2) (Nat.pow_le_pow_left (by omega : 40 ≤ wc + 1) 2)
      rw [show (wc + 1) ^ 4 = (wc + 1) ^ 2 * (wc + 1) ^ 2 by ring]
      omega
  have hscaled' : (90000 * (wc + 1) ^ 2 + 200 * (wc + 1)) * A ≤ 100000 * (wc + 1) ^ 4 * A :=
    Nat.mul_le_mul_right A <| by
      have h2 := Nat.pow_le_pow_right (by omega : 0 < wc + 1) (by decide : 2 ≤ 4)
      have h1 : wc + 1 ≤ (wc + 1) ^ 4 := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < wc + 1) (by decide : 1 ≤ 4)
      omega
  have hfa := hfront.trans (Nat.mul_le_mul_left _ hA)
  have hmin := Nat.le_mul_of_pos_left A (show 0 < 200 * (wc + 1) by omega)
  rw [Nat.add_mul, Nat.mul_assoc 240000] at hscaled
  rw [Nat.add_mul, Nat.mul_assoc 90000] at hscaled'
  rw [Nat.mul_assoc 40000, Nat.mul_assoc 15000] at hwin
  change 100000 * (wc + 1) ^ 4 * A ≤ clock / 16 at hadvice
  omega

private theorem copy_clock_le (L : DiagonalLayout) (wc : ℕ) :
    PackedWords.ticks wc (NativeColumnGuess.words L.h) +
      NativeColumnGuessCopy.ticks L.h L.copyLayout ≤ 200 * (wc + 1) * L.adviceLen := by
  simp only [PackedWords.ticks, NativeColumnGuess.words, NativeColumnGuessCopy.ticks,
    NativeColumnGuess.ticks, DescriptionCopy.Append.ticks,
    DescriptionCopy.Append.Layout.activeWords,
    DescriptionCopy.Append.Layout.descriptionWords, DiagonalLayout.copyLayout,
    DiagonalLayout.adviceLen]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-- The padded description, all seven tail stages and the rejection branch fit the same clock. -/
theorem diagonal_verifier_clock (L : DiagonalLayout)
    (wc h baseMax haloMax digits per C admT entryT clock : ℕ)
    (n : ℕ) (ho : 0 < L.outB) (hr : L.r ≤ h) (hh : h ≤ wc + 1) (hh' : 2 ≤ h)
    (hw : 40 ≤ wc) :
    let V := h * 2 ^ h
    let windows := diagonalWindowBudget wc h n L.adviceLen L.h
    let overhead := diagonalSegmentOverhead baseMax wc L.Kcard digits haloMax
    let arena := diagonalArenaBudget L.J L.E L.qDir L.Rc overhead windows
    let gather := diagonalGatherBudget L.outB L.r (h - L.r) L.deg L.qDir L.Rc
      baseMax haloMax windows
    let W := diagonalWork L.J L.E L.G L.Rc L.deg L.qDir baseMax haloMax wc L.Kcard digits V per C
    admT ≤ 7 * L.G + 21 * wc + V * per + 51 * (C * (V + 1)) +
      L.E * (8 * L.qDir + 13) + 8 * L.Rc + 47 →
    entryT + 1000 * (wc + 1) ^ 4 * W ≤ clock / 4 →
    100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) ≤ clock / 16 →
    max (10 * (L.h + 2) + 3)
      (PackedWords.ticks wc (NativeColumnGuess.words L.h) +
        NativeColumnGuessCopy.ticks L.h L.copyLayout +
        LocalGuardTail.tailClock digits L.Kcard L.J L.guardBits admT gather
          (diagonalIssueBudget L.J arena) entryT + 2) + 2 ≤ clock := by
  intro V windows overhead arena gather W hadm hwork hadvice
  have hv : V ≤ W := by
    have := Nat.le_mul_of_pos_right V (by omega : 0 < per + C + wc + 1)
    dsimp only [W, diagonalWork]
    omega
  exact clock_arithmetic wc h n L.adviceLen L.h W entryT _ _ clock hw (Nat.le_add_left ..)
    hv (copy_clock_le L wc) (diagonal_tail_clock_le L.outB L.deg L.r h L.G L.Rc L.qDir baseMax
      haloMax wc L.Kcard digits per C admT windows entryT ho hr hh hh' hadm) hwork hadvice

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

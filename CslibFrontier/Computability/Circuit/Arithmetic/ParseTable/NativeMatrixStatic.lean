/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeMatrixTallyCartier
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalTallyBounds

/-! # Matrix tally in the static region of the diagonal verifier

The two variable-size scalar and field blocks contain the nine-word scan header
and the serialized matrix bits. Other blocks retain their existing formats.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM CompressorMatrix

/-- The varying-prime implementation stores only matrix entry bits. -/
@[expose] def TallyData.matrix {s d : ℕ}
    (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (b width : ℕ) : TallyData s where
  eval t := paths (List.ofFn fun i => select (rows i) (t i)).flatten j j
  extra := 31 * (tableWords rows b width).length
  q := 0
  oneCode := 0
  scalars J ca cfg := scanHeader s J ca (cfg + 9) b width j
  table := tableWords rows b width

namespace LocalGuardTail

/-- After the gather and issuance stages, the scan may reuse three scratch
registers from the gather bank. Its header register is the original one. -/
@[expose] def bankMatrix (rAdm rCartier : ℕ) : Fin 19 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨22 + j.val, by dsimp only [qRegs]; omega⟩,
    fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

theorem bankMatrix_zero (rAdm rCartier : ℕ) :
    bankMatrix rAdm rCartier 0 = bankTally rAdm rCartier 0 := rfl

theorem bankMatrix_ne_entry (rAdm rCartier : ℕ) (i : Fin 19) (k : Fin rCartier) :
    bankMatrix rAdm rCartier i ≠ bankEntry rAdm rCartier k := by
  intro h
  have := congrArg Fin.val h
  simp [bankMatrix, bankEntry, callerReg] at this
  omega

/-- The program is independent of the matrix dimension, the field and the input length. -/
@[expose] def matrixCode (rAdm rCartier : ℕ) : TallyCode rAdm rCartier where
  branch := branchCode (bankMatrix rAdm rCartier)
  size := (prepare.rename (bankMatrix rAdm rCartier)).size + 45
  length := branchCode_length (bankMatrix rAdm rCartier)

/-- Evaluate the diagonal entry of the selected product, allowing for the scan
time of the matrix table in addition to the field-tally clock. -/
@[expose] def matrixSpec {w rAdm rCartier s d b width J cfg : ℕ}
    (tcfg : TailCfg) (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (hrows : TableFits rows b width) :
    TallySpec (matrixCode rAdm rCartier) w s J tcfg where
  eval := (TallyData.matrix rows j b width).eval
  extra := (TallyData.matrix rows j b width).extra
  Ready mem :=
    Fits w (tcfg.tallyCfgPtr + 3) ∧ mem (tcfg.tallyCfgPtr + 3) = cfg ∧ Fits w (cfg + 8) ∧
    (∀ k < 9, mem (cfg + k) = (scanHeader s J tcfg.cABase (cfg + 9) b width j).getD k 0) ∧
    Fits w d ∧ Fits w b ∧ Fits w (cfg + 9 + (tableWords rows b width).length) ∧
    Fits w (tcfg.cABase + s * J) ∧
    (∀ k, ∀ hk : k < (tableWords rows b width).length,
      mem (cfg + 9 + k) = (tableWords rows b width)[k])
  weight := by
    intro pc entryPc fuel budget program x t f value hPlaced hcfg hReady hJ hFit ht hClock hr next
    obtain ⟨htop, hptr, hf, h, hd, hb, htab, hca, hread⟩ := hReady
    refine CompressorMatrix.branchCode_weight program x f value (bankMatrix rAdm rCartier)
      rows j t (bankEntry rAdm rCartier) hPlaced hcfg htop hptr hf h hrows hJ hd hb
      htab hca hFit hread ht (bankMatrix_ne_entry rAdm rCartier) ?_ hr next
    have hscan := scanClock_le rows b J width (Nat.zero_lt_of_lt j.isLt) hrows.pos
    dsimp only [TallyData.matrix] at hClock
    rw [NativeFixedTallyCartier.FixedClaimFieldTally.ticks, Nat.mul_add] at hClock
    rw [Nat.mul_add] at hscan
    omega

end LocalGuardTail

namespace TallyData

open LocalGuardTail Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

variable {s d w p : ℕ}
  (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d) (b width : ℕ)

private theorem matrix_words_fit (inp : StaticRegionInput)
    (hs : 0 < s) (hb : 0 < b) (hw : 0 < width)
    (hc : Fits w (inp.cABase + s * inp.J)) (hbits : Fits w b)
    (hf : Fits w (inp.topPtr +
      (packStaticRegion ((matrix rows j b width).install inp)).rawWords.length)) :
    let m := (matrix rows j b width).install inp
    (∀ v ∈ m.scalars, Fits w v) ∧ (∀ v ∈ m.fieldTbl, Fits w v) := by
  refine ⟨scanHeader_fits rows j hs hb hw hc
    (hf.of_le ((matrix rows j b width).install inp).table_end) hbits, ?_⟩
  exact fun _ hv => hbits.of_le ((le_one_of_mem_tableWords rows hv).trans hb)

/-- Each read of the matrix tally is a read of the same installed static input. -/
theorem matrix_valid
    (hrows : TableFits rows b width) (hs : 0 < s) (hb : 0 < b)
    (hbits : Fits w b) : (matrix rows j b width).Valid matrixCode w := by
  intro rA rC inp data out _ hCA hEnd
  refine ⟨matrixSpec (cfg := inp.scanBase) out.tcfg rows j hrows, rfl, rfl, ?_⟩
  intro mem h
  have ht : Fits w (inp.scanBase + 9 + (tableWords rows b width).length) :=
    hEnd.of_le data.table_end
  have hd : Fits w d := (matrix_words_fit rows j b width inp hs hb hrows.pos hCA hbits hEnd).1 d
    (by simp [install, matrix, scanHeader])
  refine ⟨?_, h.tallyStored.2.2.2.1, ht.of_le (by omega), ?_, hd, hbits, ht, hCA, h.fieldTblMem⟩
  · change Fits w (inp.topPtr + 68 + 3)
    exact hEnd.of_le ((Nat.add_le_add_left (by decide : 68 + 3 ≤ 95) inp.topPtr).trans h.hdrEnd)
  · intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show k < (scanHeader s inp.J out.tcfg.cABase (inp.scanBase + 9) b width j).length from hk)]
    exact h.scalarsMem ⟨k, hk⟩

/-- A nine-word header and the scan time suffice for a matrix tally at any width
that holds the prime. The choice of that width is independent of the machine. -/
theorem matrix_supplied {K : Type} [Field K] [ScalarIndex K] [Fact p.Prime] {budget : ℕ}
    (rows : Fin (ScalarIndex.size K) → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (hlen : ∀ i, (rows i).length = w)
    (hbound : ∀ i, ∀ m ∈ rows i, ∀ u v, m u v < p)
    (hred : Reduces (ScalarIndex.scalar (K := K)) rows j p w)
    (hp : Nat.clog 2 p ≤ width) (hw : 0 < w)
    (hb : 9 + 31 * (tableWords rows w width).length ≤ budget) :
    Supplied K matrixCode p w budget := by
  have hs : 0 < ScalarIndex.size K := Nat.zero_lt_of_lt (ScalarIndex.number (0 : K)).isLt
  have hfit : Fits w w := Nat.lt_two_pow_self
  have hpw := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hp
  have hwidth := (Nat.clog_pos Nat.one_lt_two (Fact.out : p.Prime).one_lt).trans_le hp
  have hrows : TableFits rows w width := by
    refine ⟨hlen, hwidth, ?_⟩
    intro i e u v
    have he : e.val < (rows i).length := by rw [hlen]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
    exact (hbound _ _ (List.getElem_mem he) u v).trans_le hpw
  refine ⟨matrix rows j w width, matrix_valid rows j w width hrows hs hw hfit, ?_, hred⟩
  refine ⟨Nat.zero_le _, hs, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · intro J ca addr
    change 9 ≤ _
    omega
  · simp only [matrix]
    omega
  · exact (Nat.le_add_left ..).trans hb
  · exact fun inp hc hf _ => matrix_words_fit rows j w width inp hs hw hwidth hc hfit hf

end TallyData

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

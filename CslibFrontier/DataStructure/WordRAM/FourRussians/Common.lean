/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild
import CslibFrontier.Computability.WordRAM.FourRussians.BankLowering
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Shared Four-Russians Data-Structure Lowering Infrastructure

`O(qTab)` bank-span calculation (`bankSpanCode`, `bankSpanTime`), auxiliary register frame layout
and lowering interface (`subAuxCount`, `subLcReg`, `subLfReg`, `subBaseReg`, `subWReg`,
`subFrontierReg`, `subEnvReg`, `subScrReg`, `MixedSubLower`), and reusable full-word parameter
setup, bank-building, and lowering-context helpers (`initFullWordParamsCode`,
`buildBankCode_sub_execBounded`, `exists_mixed_lower`, `exists_fw_lower`) shared by the
address-space Four-Russians elimination modules in
`CslibFrontier.DataStructure.WordRAM.FourRussians.AddressSpace`.

## Main definitions

- `bankSpanCode`, `bankSpanTime`: `O(qTab)` register-only code computing table and scratch memory
  spans and its instruction bound.
- `subAuxCount`, `subLcReg`, `subLfReg`, `subBaseReg`, `subWReg`, `subFrontierReg`, `subEnvReg`,
  `subScrReg`: auxiliary register frame layout for lowered subroutines.
- `MixedSubLower`: bundled lowering witness for a `MixedOpFamily` against a `BankSpec` into
  `Basis.standard` code.
- `initFullWordParamsCode`: full-word parameter setup setting `(Lc, Lf, w) := (0, w, w)`.

## Main results

- `bankSpanCode_execWithin`, `bankSpanCode_not_readsWidth`, `bankSpanCode_isRegOnly`:
  `bankSpanCode` computes `B.tableWords` and `B.scrWords` in `bankSpanTime qTab` steps using only
  register instructions (no memory writes or width reads).
- `subEnvReg_inj`, `subScrReg_inj`, `subScr_ne_left`, `subScr_ne_env`, `sub_lt5_ne_env`,
  `sub_lt5_ne_scr`, `bankSpan_regs_inj`: injectivity and disjointness lemmas for the auxiliary
  register frame and the nine registers passed to `bankSpanCode`.
- `initFullWordParamsCode_execWithin`, `buildBankCode_sub_execBounded`, `exists_mixed_lower`,
  `exists_fw_lower`: parameter-setup, frame-instantiated bank-building, and shared mixed `(Lc, Lf)`
  and `L = w` lowering-context lemmas.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians

/-! ## §1. `O(qTab)` Bank-Span Computation (`bankSpanCode`) -/

private def bankSpanStep {qTab r : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r) (t : Fin qTab) : Code .standard r :=
  .seq (bankCapCode B t (scr 0) rLc rLf (scr 3) (scr 4))
    (.seq (.op (.bin .add (scr 1) (scr 0) (scr 2)))
      (.seq (.op (.bin .shiftLeft (scr 3) (scr 2) (scr 1)))
        (.seq (.op (.bin .add rTabW rTabW (scr 3)))
          (.seq (.op (.const (scr 4) B.cMax))
            (.seq (.op (.bin .mul (scr 1) (scr 4) (scr 1)))
              (.seq (.op (.bin .shiftLeft (scr 3) (scr 2) (scr 1)))
                (.branch (.lt rScrW (scr 3)) (.op (.copy rScrW (scr 3))) .skip)))))))

private def bankSpanAux {qTab r : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r) : (m : ℕ) → m ≤ qTab → Code .standard r
  | 0, _ => .skip
  | m + 1, hm => .seq (bankSpanAux B rLc rLf rTabW rScrW scr m (by omega))
      (bankSpanStep B rLc rLf rTabW rScrW scr ⟨m, hm⟩)

/-- Reg-only `O(qTab)` code writing `B.tableWords Lc Lf` into `rTabW` and `B.scrWords Lc Lf`
into `rScrW` (`0` writes). -/
def bankSpanCode {qTab r : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r) : Code .standard r :=
  .seq (.op (.const rTabW 0))
    (.seq (.op (.const rScrW 0))
      (.seq (.op (.const (scr 2) 1))
        (bankSpanAux B rLc rLf rTabW rScrW scr qTab le_rfl)))

/-- `bankSpanCode` never inspects the machine word width. -/
theorem bankSpanCode_not_readsWidth {qTab r : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r) :
    ¬(bankSpanCode B rLc rLf rTabW rScrW scr).ReadsWidth := by
  have haux : ∀ m hm, ¬(bankSpanAux B rLc rLf rTabW rScrW scr m hm).ReadsWidth := fun m hm => by
    induction m with
    | zero => exact id
    | succ m ih =>
      simp only [bankSpanAux, Code.ReadsWidth, bankSpanStep, bankCapCode, not_or]
      refine ⟨ih _, ?_, by
        simp only [Op.ReadsWidth, Op.bin, reduceCtorEq, not_false_eq_true, and_self]⟩
      split_ifs
      · exact not_false
      · simp only [Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or, reduceCtorEq,
          not_false_eq_true, and_self]
  simp only [bankSpanCode, Code.ReadsWidth, Op.ReadsWidth, not_or]
  exact ⟨not_false, not_false, not_false, haux qTab le_rfl⟩

/-- Worst-case instruction count of `bankSpanCode` (`O(qTab)`). -/
@[expose] def bankSpanTime (qTab : ℕ) : ℕ := 13 * qTab + 3

private theorem bankSpanStep_execWithin {qTab r w : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r)
    (hdis : Function.Injective ![rLc, rLf, rTabW, rScrW, scr 0, scr 1, scr 2, scr 3, scr 4])
    {t : Fin qTab} {x : Data r} {Lc Lf accT accS : ℕ}
    (hLc : x.regs rLc = Lc) (hLf : x.regs rLf = Lf) (hT : x.regs rTabW = accT)
    (hS : x.regs rScrW = accS) (hs2 : x.regs (scr 2) = 1) (hw0 : B.w₀ ≤ w)
    (hcap : B.cMax * (B.cap Lc Lf t + 1) < w)
    (ht_fit : Fits w (accT + 2 ^ (B.cap Lc Lf t + 1))) :
    ∃ y, ExecWithin w (bankSpanStep B rLc rLf rTabW rScrW scr t) x y 13 ∧
      y.mem = x.mem ∧ y.regs rTabW = accT + 2 ^ (B.cap Lc Lf t + 1) ∧
      y.regs rScrW = max accS (2 ^ (B.cMax * (B.cap Lc Lf t + 1))) ∧
      y.regs rLc = Lc ∧ y.regs rLf = Lf ∧ y.regs (scr 2) = 1 ∧
      ∀ reg, reg ≠ rTabW → reg ≠ rScrW → (∀ j, scr j ≠ reg) → y.regs reg = x.regs reg := by
  let v : Fin 9 → Fin r := ![rLc, rLf, rTabW, rScrW, scr 0, scr 1, scr 2, scr 3, scr 4]
  have hne (i j : Fin 9) (hij : i ≠ j := by decide) : v i ≠ v j := fun h => hij (hdis h)
  have hs_map (j : Fin 5) : scr j = v ⟨j.val + 4, by omega⟩ := by fin_cases j <;> rfl
  have _hs_inj : Function.Injective scr := fun _ _ h => Fin.ext <|
    Nat.add_right_cancel (congrArg Fin.val (hdis ((hs_map _).symm.trans (h.trans (hs_map _)))))
  have hne_s (j : Fin 5) (i : Fin 9) (_hi : i.val < 4 := by decide) : scr j ≠ v i :=
    hs_map j ▸ hne ⟨j.val + 4, by omega⟩ i (Fin.ne_of_val_ne (by dsimp only
                                                                 omega))
  have _hsT : ∀ j, scr j ≠ rTabW := fun j => hne_s j 2
  have _hsS : ∀ j, scr j ≠ rScrW := fun j => hne_s j 3
  have _hsL : ∀ j, scr j ≠ rLc := fun j => hne_s j 0
  have _hsF : ∀ j, scr j ≠ rLf := fun j => hne_s j 1
  have _hTS : rTabW ≠ rScrW := hne 2 3
  have _hLT : rLc ≠ rTabW := hne 0 2
  have _hLS : rLc ≠ rScrW := hne 0 3
  have _hFT : rLf ≠ rTabW := hne 1 2
  have _hFS : rLf ≠ rScrW := hne 1 3
  have h1 : B.cap Lc Lf t + 1 < w :=
    (Nat.le_mul_of_pos_left _ ((Nat.succ_pos _).trans_le B.hc2)).trans_lt hcap
  have _hf_c1 : Fits w (B.cap Lc Lf t + 1) := h1.trans Nat.lt_two_pow_self
  have _hf_p1 : Fits w (2 ^ (B.cap Lc Lf t + 1)) := Nat.pow_lt_pow_right Nat.one_lt_two h1
  have _hf_cm : Fits w B.cMax :=
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hcap).trans Nat.lt_two_pow_self
  have _hf_mc : Fits w (B.cMax * (B.cap Lc Lf t + 1)) := hcap.trans Nat.lt_two_pow_self
  have _hf_ps : Fits w (2 ^ (B.cMax * (B.cap Lc Lf t + 1))) :=
    Nat.pow_lt_pow_right Nat.one_lt_two hcap
  obtain ⟨y0, hy0, hm0, hcap0, hp0⟩ := bankCapCode_execBounded (L := 0) B t (scr 0)
    rLc rLf (scr 3) (scr 4) hw0 (hne 4 8) (hne 7 1) hLc hLf
    (Nat.lt_of_le_of_lt (Nat.le_succ _) _hf_c1)
  have hs20 : y0.regs (scr 2) = 1 := (hp0 (scr 2) (hne 6 4) (hne 6 7) (hne 6 8)).trans hs2
  have hT0 : y0.regs rTabW = accT := (hp0 rTabW (hne 2 4) (hne 2 7) (hne 2 8)).trans hT
  have hS0 : y0.regs rScrW = accS := (hp0 rScrW (hne 3 4) (hne 3 7) (hne 3 8)).trans hS
  dsimp only [bankSpanStep]
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin hy0.toExecWithin ?_))
  wram_exec [hcap0, hs20, hT0, hS0, Nat.shiftLeft_eq, one_mul]
  · exact ⟨hm0, by wram_simp, by wram_simp [Nat.max_eq_right hc.le],
      Eq.trans (by wram_simp) ((hp0 rLc (hne 0 4) (hne 0 7) (hne 0 8)).trans hLc),
      Eq.trans (by wram_simp) ((hp0 rLf (hne 1 4) (hne 1 7) (hne 1 8)).trans hLf),
      by wram_simp [hs20], fun reg hT' hS' hs' =>
        Eq.trans (by wram_simp) (hp0 reg (hs' 0).symm (hs' 3).symm (hs' 4).symm)⟩
  · exact ⟨hm0, by wram_simp, by wram_simp [hS0, Nat.max_eq_left (Nat.le_of_not_lt hc)],
      Eq.trans (by wram_simp) ((hp0 rLc (hne 0 4) (hne 0 7) (hne 0 8)).trans hLc),
      Eq.trans (by wram_simp) ((hp0 rLf (hne 1 4) (hne 1 7) (hne 1 8)).trans hLf),
      by wram_simp [hs20], fun reg hT' hS' hs' =>
        Eq.trans (by wram_simp) (hp0 reg (hs' 0).symm (hs' 3).symm (hs' 4).symm)⟩

private theorem bankSpanAux_execWithin {qTab r w : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r)
    (hdis : Function.Injective ![rLc, rLf, rTabW, rScrW, scr 0, scr 1, scr 2, scr 3, scr 4])
    {x : Data r} {Lc Lf : ℕ} (hLc : x.regs rLc = Lc) (hLf : x.regs rLf = Lf)
    (hT : x.regs rTabW = 0) (hS : x.regs rScrW = 0) (hs2 : x.regs (scr 2) = 1)
    (hw0 : B.w₀ ≤ w) (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hfit : Fits w (B.tableWords Lc Lf)) (m : ℕ) (hm : m ≤ qTab) :
    ∃ y, ExecWithin w (bankSpanAux B rLc rLf rTabW rScrW scr m hm) x y (13 * m) ∧
      y.mem = x.mem ∧
      y.regs rTabW = ∑ t : Fin qTab, (if t.val < m then 2 ^ (B.cap Lc Lf t + 1) else 0) ∧
      y.regs rScrW = (Finset.univ.filter fun t : Fin qTab => t.val < m).sup
        (fun t => 2 ^ (B.cMax * (B.cap Lc Lf t + 1))) ∧
      y.regs rLc = Lc ∧ y.regs rLf = Lf ∧ y.regs (scr 2) = 1 ∧
      ∀ reg, reg ≠ rTabW → reg ≠ rScrW → (∀ j, scr j ≠ reg) → y.regs reg = x.regs reg := by
  induction m with
  | zero => exact ⟨x, ⟨0, Nat.zero_le _, .skip⟩, rfl,
      by simp only [hT, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero],
      by simp only [hS, Nat.not_lt_zero, Finset.filter_false, Finset.sup_empty, Nat.bot_eq_zero],
      hLc, hLf, hs2, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨y1, hy1, hm1, hT1, hS1, hL1, hF1, h21, hpres1⟩ := ih (by omega)
    let t : Fin qTab := ⟨m, hm⟩
    have hsplit := (prefixSum_step (fun s : Fin qTab => 2 ^ (B.cap Lc Lf s + 1)) m hm).symm
    have hfit' : Fits w ((∑ s : Fin qTab, if s.val < m then 2 ^ (B.cap Lc Lf s + 1) else 0) +
        2 ^ (B.cap Lc Lf t + 1)) :=
      hfit.of_le (hsplit ▸ Finset.sum_le_sum fun s _ => by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _)
    obtain ⟨y2, hy2, hm2, hT2, hS2, hL2, hF2, h22, hpres2⟩ := bankSpanStep_execWithin B rLc rLf
      rTabW rScrW scr hdis hL1 hF1 hT1 hS1 h21 hw0 (hcap t) hfit'
    have hf : Finset.univ.filter (fun s : Fin qTab => s.val < m + 1) =
        insert t (Finset.univ.filter fun s : Fin qTab => s.val < m) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t]
      omega
    exact ⟨y2, (hy1.seq hy2).mono (by omega), hm2.trans hm1, hT2.trans hsplit,
      by rw [hS2, hf, Finset.sup_insert, max_comm], hL2, hF2, h22,
      fun reg hT' hS' hs => (hpres2 reg hT' hS' hs).trans (hpres1 reg hT' hS' hs)⟩

/-- `bankSpanCode` executes only register instructions (no loads, stores, or randomness). -/
theorem bankSpanCode_isRegOnly {qTab r : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r) :
    IsRegOnlyCode (bankSpanCode B rLc rLf rTabW rScrW scr) := by
  have haux : ∀ m hm, IsRegOnlyCode (bankSpanAux B rLc rLf rTabW rScrW scr m hm) := fun m hm => by
    induction m with
    | zero => exact trivial
    | succ m ih =>
      dsimp only [bankSpanAux, bankSpanStep, IsRegOnlyCode, IsRegOnlyOp, Op.bin]
      refine ⟨ih _, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      dsimp only [bankCapCode]
      split_ifs
      · exact trivial
      · exact ⟨trivial, trivial, trivial, trivial⟩
  exact ⟨trivial, trivial, trivial, haux qTab le_rfl⟩

/-- Execute `bankSpanCode` to write `B.tableWords Lc Lf` into `rTabW` and `B.scrWords Lc Lf` into
`rScrW` within `bankSpanTime qTab` steps, with zero memory writes. -/
theorem bankSpanCode_execWithin {qTab r w : ℕ} (B : BankSpec qTab)
    (rLc rLf rTabW rScrW : Fin r) (scr : Fin 5 → Fin r)
    (hdis : Function.Injective ![rLc, rLf, rTabW, rScrW, scr 0, scr 1, scr 2, scr 3, scr 4])
    {x : Data r} {Lc Lf : ℕ} (hLc : x.regs rLc = Lc) (hLf : x.regs rLf = Lf)
    (hw0 : B.w₀ ≤ w) (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hfit : Fits w (B.tableWords Lc Lf)) :
    ∃ y, ExecWithin w (bankSpanCode B rLc rLf rTabW rScrW scr) x y (bankSpanTime qTab) ∧
      y.mem = x.mem ∧ y.regs rTabW = B.tableWords Lc Lf ∧ y.regs rScrW = B.scrWords Lc Lf ∧
      ∀ reg, reg ≠ rTabW → reg ≠ rScrW → (∀ j, scr j ≠ reg) → y.regs reg = x.regs reg := by
  have _hf1 : Fits w 1 :=
    Nat.one_lt_two_pow_iff.mpr (Nat.one_le_iff_ne_zero.mp (B.hr1.trans (B.hrw.le.trans hw0)))
  let v : Fin 9 → Fin r := ![rLc, rLf, rTabW, rScrW, scr 0, scr 1, scr 2, scr 3, scr 4]
  have hne (i j : Fin 9) (hij : i ≠ j := by decide) : v i ≠ v j := fun h => hij (hdis h)
  let x3 := ((x.set rTabW 0).set rScrW 0).set (scr 2) 1
  wram_exec [bankSpanCode]
  obtain ⟨y, hy, hm, hT, hS, _, _, _, hpres⟩ := bankSpanAux_execWithin (x := x3) B rLc rLf rTabW
    rScrW scr hdis
    ((Data.set_regs_of_ne (hne 0 6) _).trans
      ((Data.set_regs_of_ne (hne 0 3) _).trans ((Data.set_regs_of_ne (hne 0 2) _).trans hLc)))
    ((Data.set_regs_of_ne (hne 1 6) _).trans
      ((Data.set_regs_of_ne (hne 1 3) _).trans ((Data.set_regs_of_ne (hne 1 2) _).trans hLf)))
    ((Data.set_regs_of_ne (hne 2 6) _).trans
      ((Data.set_regs_of_ne (hne 2 3) _).trans (Function.update_self _ _ _)))
    ((Data.set_regs_of_ne (hne 3 6) _).trans (Function.update_self _ _ _))
    (Function.update_self _ _ _) hw0 hcap hfit qTab le_rfl
  exact WP.of_execWithin hy ⟨by
      simp only [bankSpanTime]
      omega, hm,
    by simpa only [BankSpec.tableWords, Fin.isLt, ↓reduceIte] using hT,
    hS.trans (congrArg (fun s : Finset (Fin qTab) =>
      s.sup fun t => 2 ^ (B.cMax * (B.cap Lc Lf t + 1)))
      (Finset.filter_true_of_mem fun t _ => t.isLt)),
    fun reg h1 h2 hs => (hpres reg h1 h2 hs).trans
      ((Data.set_regs_of_ne (hs 2).symm _).trans
        ((Data.set_regs_of_ne h2 _).trans (Data.set_regs_of_ne h1 _)))⟩

/-! ## §2. Auxiliary Register Layout & Lowering Interface -/

/-- Auxiliary register count added for lowered subroutines: `5` scalars
(`Lc, Lf, base, w, frontier`), `4 * qTab + 1` table-bank metadata slots, and `mScr` scratch
registers. -/
@[expose] def subAuxCount (qTab mScr : ℕ) : ℕ := 5 + ((4 * qTab + 1) + mScr)

/-- Auxiliary register holding the compatibility-table capacity `Lc`. -/
@[expose] def subLcReg (r_ds qTab mScr : ℕ) : Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds, Nat.lt_add_of_pos_right (by
    dsimp only [subAuxCount]
    omega)⟩
/-- Auxiliary register holding the friendly-table capacity `Lf`. -/
@[expose] def subLfReg (r_ds qTab mScr : ℕ) : Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 1, by
    dsimp only [subAuxCount]
    omega⟩
/-- Auxiliary register holding the table-bank base address `tabBase`. -/
@[expose] def subBaseReg (r_ds qTab mScr : ℕ) : Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 2, by
    dsimp only [subAuxCount]
    omega⟩
/-- Auxiliary register holding the machine word width `w`. -/
@[expose] def subWReg (r_ds qTab mScr : ℕ) : Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 3, by
    dsimp only [subAuxCount]
    omega⟩
/-- Auxiliary register holding the end-of-bank frontier `tabBase + space'`. -/
@[expose] def subFrontierReg (r_ds qTab mScr : ℕ) : Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 4, by
    dsimp only [subAuxCount]
    omega⟩
/-- Auxiliary register holding sub-table bank environment word `u`. -/
@[expose] def subEnvReg (r_ds qTab mScr : ℕ) (u : Fin (4 * qTab + 1)) :
    Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 5 + u.val, by
    dsimp only [subAuxCount]
    omega⟩
/-- Auxiliary scratch register `j` within the `n`-register sub-frame bounded by `mScr`. -/
@[expose] def subScrReg (r_ds qTab mScr : ℕ) {n : ℕ} (_ : n ≤ mScr) (j : Fin n) :
    Fin (r_ds + subAuxCount qTab mScr) :=
  ⟨r_ds + 5 + (4 * qTab + 1) + j.val, by
    dsimp only [subAuxCount]
    omega⟩

@[local simp] private theorem subLc_val (r q m : ℕ) : (subLcReg r q m).val = r := rfl
@[local simp] private theorem subLf_val (r q m : ℕ) : (subLfReg r q m).val = r + 1 := rfl
@[local simp] private theorem subW_val (r q m : ℕ) : (subWReg r q m).val = r + 3 := rfl
@[local simp] private theorem subEnv_val (r q m : ℕ) (u : Fin (4 * q + 1)) :
    (subEnvReg r q m u).val = r + 5 + u.val := rfl
@[local simp] private theorem subScr_val (r q m n : ℕ) (h : n ≤ m) (j : Fin n) :
    (subScrReg r q m h j).val = r + 5 + (4 * q + 1) + j.val := rfl

/-- `subEnvReg` is injective on the `4 * qTab + 1` bank-environment indices. -/
theorem subEnvReg_inj {r_ds qTab mScr : ℕ} :
    Function.Injective (subEnvReg r_ds qTab mScr) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- `subScrReg` is injective on the active scratch indices. -/
theorem subScrReg_inj {r_ds qTab mScr n : ℕ} (hn : n ≤ mScr) :
    Function.Injective (subScrReg r_ds qTab mScr hn) := fun _ _ h =>
  Fin.ext (by
    have hv := congrArg Fin.val h
    simp only [subScr_val] at hv
    omega)

/-- Scratch registers are disjoint from lifted data-structure registers. -/
theorem subScr_ne_left {r_ds qTab mScr n : ℕ} (hn : n ≤ mScr) (j : Fin n)
    (k : Fin r_ds) : subScrReg r_ds qTab mScr hn j ≠ Fin.castAdd (subAuxCount qTab mScr) k :=
  Fin.ne_of_val_ne (by
    simp only [subScr_val, Fin.val_castAdd]
    omega)

/-- Scratch registers are disjoint from bank-environment registers. -/
theorem subScr_ne_env {r_ds qTab mScr n : ℕ} (hn : n ≤ mScr) (j : Fin n)
    (u : Fin (4 * qTab + 1)) : subScrReg r_ds qTab mScr hn j ≠ subEnvReg r_ds qTab mScr u :=
  Fin.ne_of_val_ne (by
    simp only [subScr_val, subEnv_val]
    omega)

/-- Registers below `r + 5` are distinct from every bank-environment register `subEnvReg`. -/
theorem sub_lt5_ne_env {r q m : ℕ} {a : Fin (r + subAuxCount q m)} (ha : a.val < r + 5)
    (u : Fin (4 * q + 1)) : a ≠ subEnvReg r q m u :=
  Fin.ne_of_val_ne (by
    simp only [subEnv_val]
    omega)

/-- Registers below `r + 5` are distinct from every scratch register `subScrReg`. -/
theorem sub_lt5_ne_scr {r q m n : ℕ} (hn : n ≤ m) {a : Fin (r + subAuxCount q m)}
    (ha : a.val < r + 5) (j : Fin n) : a ≠ subScrReg r q m hn j :=
  Fin.ne_of_val_ne (by
    simp only [subScr_val]
    omega)

/-- Bundled lowering witness for a `MixedOpFamily` against a `BankSpec qTab`. -/
structure MixedSubLower (F : MixedOpFamily) (qTab nScr K aMax w₀ : ℕ) where
  /-- Computable prefix-table bank specification backing the lowered operations. -/
  B : BankSpec qTab
  /-- Macro compiler emitting standard Word-RAM code for each extended operation index `i`. -/
  emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
    Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'
  /-- Emitted operation code never inspects the machine word width. -/
  hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth
  /-- Emitted operation code contains no `Op.store`. -/
  hstoreFree : ∀ {r'} env i rk rx dst scr, (emitOp (r' := r') env i rk rx dst scr).StoreFree
  /-- Frontier-bounded correctness contract for `emitOp` against any valid represented bank. -/
  hstep : ∀ {r' w' Lc' Lf'} (bank : TableBank StorageBackend.wordAligned qTab)
    (env : Fin (4 * qTab + 1) → Fin r') (i : Fin (F.qCompat + F.qFriendly))
    (rk rx dst : Fin r') (scr : Fin nScr → Fin r') (d : Data r') (v : ℕ),
    bank.ops = B.subOps → bank.caps = B.cap Lc' Lf' → bank.Ok w' → bank.Rep d.mem →
    max (aMax * Lf') w₀ ≤ w' → Function.Injective scr →
    (∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u) →
    d.Bounded w' → d.regs ∘ env = bank.env →
    (F.toBasis .standard (some Lc') (some Lf')).interp w' (.inr i) ![d.regs rk, d.regs rx] =
      some v →
    ∃ y, ExecBounded w' bank.tableEnd (emitOp env i rk rx dst scr) d y K ∧
      y.mem = d.mem ∧ y.regs dst = v ∧
      ∀ reg, reg ≠ dst → (∀ j, scr j ≠ reg) → y.regs reg = d.regs reg

/-! ## §3. Parameter Setup, Bank Building, and Lowering Contexts -/

/-- Set `(Lc, Lf, w) := (0, w, w)` using one `.width` instruction (3 steps). -/
@[expose] def initFullWordParamsCode (r_ds qTab mScr : ℕ) :
    Code .standard (r_ds + subAuxCount qTab mScr) :=
  .seq (.op (.const (subLcReg r_ds qTab mScr) 0))
    (.seq (.op (Op.width (subWReg r_ds qTab mScr)))
      (.op (.copy (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr))))

/-- Execute `initFullWordParamsCode` in `3` steps, setting `(Lc, Lf, w) := (0, w, w)`. -/
theorem initFullWordParamsCode_execWithin {r_ds qTab mScr w : ℕ}
    (x : Data (r_ds + subAuxCount qTab mScr)) :
    ∃ y, ExecWithin w (initFullWordParamsCode r_ds qTab mScr) x y 3 ∧
      y.mem = x.mem ∧ y.regs (subLcReg r_ds qTab mScr) = 0 ∧
      y.regs (subLfReg r_ds qTab mScr) = w ∧ y.regs (subWReg r_ds qTab mScr) = w ∧
      ∀ reg, reg ≠ subLcReg r_ds qTab mScr → reg ≠ subLfReg r_ds qTab mScr →
        reg ≠ subWReg r_ds qTab mScr → y.regs reg = x.regs reg := by
  wram_exec [initFullWordParamsCode]
  exact ⟨rfl, by wram_simp [subLc_val, subLf_val, subW_val],
    by wram_simp, by wram_simp [subLf_val, subW_val], fun _ _ _ _ => by wram_simp⟩

/-- Distinctness of the nine registers passed to `bankSpanCode`: `[subLcReg, subLfReg, s0, slot3]`
and `s2..s6`, where `slot3` is either `subFrontierReg` or `s1`. -/
theorem bankSpan_regs_inj {r_ds qTab mScr : ℕ} (hm7 : 7 ≤ mScr)
    (slot3 : Fin (r_ds + subAuxCount qTab mScr))
    (h3 : slot3 = subFrontierReg r_ds qTab mScr ∨
      slot3 = subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩) :
    Function.Injective ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr,
      subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩, slot3,
      subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨3, by omega⟩,
      subScrReg r_ds qTab mScr hm7 ⟨4, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨5, by omega⟩,
      subScrReg r_ds qTab mScr hm7 ⟨6, by omega⟩] := fun a b h => by
  rcases h3 with rfl | rfl
  · let vals : Fin 9 → ℕ := fun i =>
      if i.val < 2 then r_ds + i.val else if i.val = 3 then r_ds + 4 else
        r_ds + 5 + (4 * qTab + 1) + (if i.val = 2 then 0 else i.val - 2)
    have hval (i : Fin 9) : (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr,
        subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩, subFrontierReg r_ds qTab mScr,
        subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨3, by omega⟩,
        subScrReg r_ds qTab mScr hm7 ⟨4, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨5, by omega⟩,
        subScrReg r_ds qTab mScr hm7 ⟨6, by omega⟩] i).val = vals i := by fin_cases i <;> rfl
    have hv := (hval a).symm.trans ((congrArg Fin.val h).trans (hval b))
    dsimp only [vals] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)
  · let vals : Fin 9 → ℕ := fun i =>
      if i.val < 2 then r_ds + i.val else r_ds + 5 + (4 * qTab + 1) + (i.val - 2)
    have hval (i : Fin 9) : (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr,
        subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩,
        subScrReg r_ds qTab mScr hm7 ⟨2, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨3, by omega⟩,
        subScrReg r_ds qTab mScr hm7 ⟨4, by omega⟩, subScrReg r_ds qTab mScr hm7 ⟨5, by omega⟩,
        subScrReg r_ds qTab mScr hm7 ⟨6, by omega⟩] i).val = vals i := by fin_cases i <;> rfl
    have hv : vals a = vals b := (hval a).symm.trans ((congrArg Fin.val h).trans (hval b))
    dsimp only [vals] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)

/-- Execute `buildBankCode` on the canonical auxiliary register frame (`subEnvReg`, `subBaseReg`,
`subLcReg`, `subLfReg`, `subWReg`, and `subScrReg`). -/
theorem buildBankCode_sub_execBounded {qTab r_ds mScr w tabBase Lc Lf : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hfit_ext : Fits w (tabBase + B.extraWords Lc Lf))
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hBase : x.regs (subBaseReg r_ds qTab mScr) = tabBase)
    (hLc : x.regs (subLcReg r_ds qTab mScr) = Lc)
    (hLf : x.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x.regs (subWReg r_ds qTab mScr) = w)
    (hzero : ∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf →
      x.mem a = 0) :
    ∃ y, ExecBounded w (tabBase + B.extraWords Lc Lf)
        (buildBankCode B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
          (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
          (subScrReg r_ds qTab mScr hmB)) x y (B.buildTime Lc Lf) ∧
      y.regs ∘ subEnvReg r_ds qTab mScr = (B.bank tabBase w Lc Lf).env ∧
      (B.bank tabBase w Lc Lf).Rep y.mem ∧
      (∀ a, tabBase + B.tableWords Lc Lf ≤ a → a < tabBase + B.extraWords Lc Lf → y.mem a = 0) ∧
      (∀ a, a < tabBase ∨ tabBase + B.extraWords Lc Lf ≤ a → y.mem a = x.mem a) ∧
      y.regs (subBaseReg r_ds qTab mScr) = tabBase ∧ y.regs (subLcReg r_ds qTab mScr) = Lc ∧
      y.regs (subLfReg r_ds qTab mScr) = Lf ∧ y.regs (subWReg r_ds qTab mScr) = w ∧
      ∀ reg, (∀ u, subEnvReg r_ds qTab mScr u ≠ reg) →
        (∀ j, subScrReg r_ds qTab mScr hmB j ≠ reg) → y.regs reg = x.regs reg := by
  have hlt (k : ℕ) (hk : k < 5) : r_ds + k < r_ds + 5 := Nat.add_lt_add_left hk r_ds
  exact buildBankCode_execBounded B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
    (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
    (subScrReg r_ds qTab mScr hmB) hw0 hfit_ext hprog subEnvReg_inj (subScrReg_inj hmB)
    (fun u j => (subScr_ne_env hmB j u).symm)
    (fun u => ⟨(sub_lt5_ne_env (hlt 2 (by decide)) u).symm,
      (sub_lt5_ne_env (hlt 0 (by decide)) u).symm, (sub_lt5_ne_env (hlt 1 (by decide)) u).symm,
      (sub_lt5_ne_env (hlt 3 (by decide)) u).symm⟩)
    (fun j => ⟨(sub_lt5_ne_scr hmB (hlt 2 (by decide)) j).symm,
      (sub_lt5_ne_scr hmB (hlt 0 (by decide)) j).symm,
      (sub_lt5_ne_scr hmB (hlt 1 (by decide)) j).symm,
      (sub_lt5_ne_scr hmB (hlt 3 (by decide)) j).symm⟩)
    hBase hLc hLf hW hzero

/-- Shared mixed `(Lc, Lf)` lowering context construction parameterized by `buildOff`
(constant overhead added to `buildTime Lc Lf + bankSpanTime qTab + mScr`). -/
theorem exists_mixed_lower (F : MixedOpFamily) {ε : ℝ} (hε : 0 < ε) (buildOff : ℕ) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : nScr ≤ mScr),
      (∀ Lc Lf, L.B.tableWords Lc Lf ≤ L.B.extraWords Lc Lf ∧
        ((L.B.extraWords Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + buildOff : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Lf ≤ w := by
  obtain ⟨L₀, hsf⟩ := F.exists_lowering_wordAligned hε
  obtain ⟨C_sum, hsum⟩ := L₀.size_bound
  let B := mixedBankSpec L₀
  let mScr := max B.buildScr L₀.nScr
  let L : MixedSubLower F L₀.qTab L₀.nScr L₀.K L₀.aMax L₀.w₀ :=
    ⟨B, L₀.emitOp, L₀.not_readsWidth, hsf, fun bank env i rk rx dst scr d v ho hc hok hrep haw =>
      L₀.execBounded bank env i rk rx dst scr d v ho
        (hc.trans (funext fun t => (L₀.subCap_eq _ _ t).symm)) hok hrep haw⟩
  let extraBuild := bankSpanTime L₀.qTab + mScr + buildOff
  refine ⟨L₀.qTab, L₀.nScr, L₀.K, L₀.aMax, L₀.cMax, L₀.w₀, L, mScr,
    2 * C_sum + B.buildCostConst * (C_sum + 1) + extraBuild, mixedWMin L₀,
    le_max_left _ _, le_max_right _ _,
    fun Lc Lf => ⟨Nat.le_add_right _ _, by
      simpa only [L, B, extraBuild, Nat.add_assoc] using
        sum_pow_bound_extra_build L₀ hsum extraBuild Lc Lf⟩,
    fun {w Lf} haw => ?_⟩
  obtain ⟨hw0, hw0B, _, hprog⟩ := mixedWMin_bounds L₀ ((le_max_right _ _).trans haw)
  exact ⟨max_le ((le_max_left _ _).trans haw) hw0, hw0B, hprog,
    (Nat.le_mul_of_pos_left Lf L₀.one_le_aMax).trans ((le_max_left _ _).trans haw)⟩

/-- Shared full-word `L = w` lowering context construction parameterized by `buildOff`
(constant overhead added to `buildTime 0 w + bankSpanTime qTab + mScr`). -/
theorem exists_fw_lower (F : MixedOpFamily) (hfull : ∀ j, FullWordFriendly (F.friendly j))
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) (buildOff : ℕ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (_ : L.B.buildScr ≤ mScr) (_ : 1 ≤ mScr) (_ : nScr ≤ mScr),
      1 ≤ C_bd ∧ (∀ w, L.B.tableWords 0 w ≤ L.B.extraWords 0 w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((L.B.extraWords 0 w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((L.B.buildTime 0 w + bankSpanTime qTab + mScr + buildOff : ℕ) : ℝ) ≤
          (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w → w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by positivity)
  obtain ⟨L₀, ha1, hsf⟩ := F.exists_lowering_widthOne_wordAligned hfull hε
  obtain ⟨C_sum, hsum⟩ := L₀.size_bound
  let B := mixedBankSpec L₀
  let mScr := max B.buildScr L₀.nScr
  have hmB : B.buildScr ≤ mScr := le_max_left _ _
  have hm1 : 1 ≤ mScr := Nat.le_trans (by decide : 1 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let L : MixedSubLower F L₀.qTab L₀.nScr L₀.K 1 L₀.w₀ := ⟨B, L₀.emitOp,
    L₀.not_readsWidth, hsf, fun bank env i rk rx dst scr d v ho hc hok hrep haw' =>
      L₀.execBounded bank env i rk rx dst scr d v ho (by
        rw [hc]
        exact funext fun t => (L₀.subCap_eq _ _ t).symm)
        hok hrep (by simpa only [ha1, one_mul] using haw')⟩
  let extraBuild := bankSpanTime L₀.qTab + mScr + buildOff
  let C₀ := 2 * C_sum + B.buildCostConst * (C_sum + 1) + extraBuild
  have hc1 : 1 ≤ 3 * (C₀ + 1) := by omega
  have hbd := sum_pow_bound_extra_build L₀ hsum extraBuild
  refine ⟨L₀.qTab, L₀.nScr, L₀.K, L₀.w₀, L, mScr, 3 * (C₀ + 1), mixedWMin L₀, hmB, hm1,
    le_max_right _ _, hc1, fun _ => Nat.le_add_right _ _, fun {w M} hw_log => ?_,
    fun {w} hwm => ?_⟩
  · obtain ⟨hex_bd, hbd_bd⟩ := hbd 0 w
    have hstep {y : ℕ} (hy : (y : ℝ) ≤ (C₀ : ℝ) * (1 + (2 : ℝ) ^ (ε * w))) :
        (y : ℝ) ≤ ((3 * (C₀ + 1) : ℕ) : ℝ) * (max M 1 : ℝ) ^ δ :=
      bound_of_logWidth hδ hw_log (hy.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ C₀) (by positivity)))
    exact ⟨hstep (by simpa only [L, B, ε, Nat.mul_zero, pow_zero] using hex_bd),
      hstep (by simpa only [L, B, C₀, extraBuild, ε, Nat.mul_zero, pow_zero,
        Nat.add_assoc] using hbd_bd)⟩
  · obtain ⟨hw0, hw0B, _, hprog⟩ := mixedWMin_bounds L₀ hwm
    exact ⟨hw0, hw0B, hprog⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def dsTestBankSpec : BankSpec 1 where
  cMax := 2
  hc2 := le_rfl
  rSplit := 1
  w₀ := 2
  hr1 := le_rfl
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := Fin.forall_fin_one.mpr (by decide)
  subOps := fun _ _ _ => 0
  nRegs := fun _ => 1
  prog := fun _ => [.halt 0]
  hnw := fun _ ⟨_, hw, hw2⟩ => by
    rcases List.mem_singleton.mp hw with rfl
    exact hw2
  hrun := fun _ _ _ => ⟨1, Nat.one_le_two_pow, Executes.of_run (fuel := 1) rfl⟩

private example :
    let scr : Fin 5 → Fin 9 := fun j => ⟨j.val + 4, by omega⟩
    let x0 : Data 9 := ⟨fun i => if i.val = 0 then 1 else 0, fun _ => 0⟩
    ∃ y, ExecWithin 8 (bankSpanCode dsTestBankSpec 0 1 2 3 scr) x0 y (bankSpanTime 1) ∧
      y.mem = x0.mem ∧ y.regs 2 = 4 ∧ y.regs 3 = 16 ∧ y.regs 2 ≠ x0.regs 2 := by
  intro scr x0
  have hid (i : Fin 9) : ![(0 : Fin 9), 1, 2, 3, scr 0, scr 1, scr 2, scr 3, scr 4] i = i := by
    fin_cases i <;> rfl
  have hdis : Function.Injective ![(0 : Fin 9), 1, 2, 3, scr 0, scr 1, scr 2, scr 3, scr 4] :=
    fun a b h => (hid a).symm.trans (h.trans (hid b))
  obtain ⟨y, hy, hm, h2, h3, _⟩ := bankSpanCode_execWithin (w := 8) dsTestBankSpec 0 1 2 3 scr hdis
    (x := x0) (Lc := 1) (Lf := 0) rfl rfl (by decide) (by decide) (by decide)
  exact ⟨y, hy, hm, h2, h3, fun hne => absurd (h2.symm.trans hne) (by decide)⟩

private example :
    let x0 : Data (2 + subAuxCount 1 7) := ⟨fun _ => 0, fun _ => 0⟩
    ∃ y, ExecWithin 8 (initFullWordParamsCode 2 1 7) x0 y 3 ∧ y.mem = x0.mem ∧
      y.regs (subLcReg 2 1 7) = 0 ∧ y.regs (subLfReg 2 1 7) = 8 ∧
      y.regs (subWReg 2 1 7) = 8 ∧ y ≠ x0 := by
  intro x0
  obtain ⟨y, hy, hm, hlc, hlf, hw, _⟩ := initFullWordParamsCode_execWithin (r_ds := 2)
    (qTab := 1) (mScr := 7) (w := 8) x0
  exact ⟨y, hy, hm, hlc, hlf, hw,
    fun heq => absurd (hw.symm.trans (congrArg (fun d => d.regs (subWReg 2 1 7)) heq)) (by decide)⟩

end Cslib.DataStructure.WordRAM.FourRussians

/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursor
import CslibFrontier.DataStructure.WordRAM.FourRussians.DualTableCursorPhase1

/-!
# Concrete Lowering, `FullWordFriendly`, and `DualTableCursor` Client Tests

Exercises `LookupTableFriendly.toLookupTableCompatible`, `MixedOpFamily.exists_lowering`,
`FullWordFriendly`, and `MixedOpFamily.exists_lowering_widthOne` (in the `Lf = w` width-1 regime
for the non-constant operation `idBitOp`) by building concrete `StorageBackend.wordAligned` table
banks, checking the table-size bounds, and executing `L.emitOp` via `L.execBounded` to recover
exact bit-op outputs; also exercises `DualTableCursor` initialization (`cursorInitCode_execBounded`,
`clearScrRegs_execBounded`, width-blindness), phase-0 clearing (`cursorPhase0Code_execBounded`),
phase-1 evaluation/writeback (`cursorPhase1Aux_execBounded`), single-tick/full-build completion
(`cursorTickCode_execBounded`, `cursorStepKCode_execBounded`, `cursorTicks_complete`,
`DualBankSlot.activeRep_of_shadowUpdate`, and `copyBank_execBounded`) against cursor fixtures.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussiansExtended

open Cslib.WordRAM Cslib.WordRAM.FourRussians

private def sampleMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![popcountBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly

example :
    (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨0, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 1 ∧
      (sampleMixedFamily.toBasis .standard (some 4) (some 4)).interp 16
        (.inr ⟨1, by simp [sampleMixedFamily]⟩) ![4, 13] =
      some 3 := by
  simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
  decide

private def idBitOp : BitOp := fun _ x => x.val

private theorem idBitOp_fullWordFriendly : FullWordFriendly idBitOp := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun _ _ => ?_⟩
  refine ⟨0, 1, 0, 3, 0, 1, 2, .op (.copy 2 1), by decide, trivial,
    by simp [Code.ReadsWidth, Op.ReadsWidth], fun L w x d _ _ _ hX => ?_⟩
  dsimp only [capBitOps, Cslib.Program.Code.map]
  exact ⟨d.set 2 x.val, hX ▸ ExecWithin.copy,
    by simp only [Data.set, Function.update_self, idBitOp]⟩

private def idMixedFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 1
  compat := ![countZerosBitOp]
  friendly := ![idBitOp]
  compat_ok i := by
    fin_cases i
    exact countZerosBitOp_lookupTableCompatible
  friendly_ok j := by
    fin_cases j
    exact idBitOp_fullWordFriendly.toLookupTableFriendly

private noncomputable def bankOffset {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bankOffset L Lc Lf t +
      if h : t < L.qTab then 2 ^ (L.subCap Lc Lf ⟨t, h⟩ + 1) else 0

private theorem bankOffset_mono {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf : ℕ) :
    ∀ {i j : ℕ}, i ≤ j → bankOffset L Lc Lf i ≤ bankOffset L Lc Lf j
  | _, 0, hij => by
    obtain rfl : _ = 0 := Nat.le_zero.mp hij
    exact le_rfl
  | i, j + 1, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (bankOffset_mono L Lc Lf (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private theorem bankOffset_le_mul_two_pow {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf B : ℕ}
    (hB : ∀ t, L.subCap Lc Lf t + 1 ≤ B) :
    ∀ n, n ≤ L.qTab → bankOffset L Lc Lf n ≤ n * 2 ^ B
  | 0, _ => by simp [bankOffset]
  | n + 1, hn => by
    have hlt : n < L.qTab := hn
    have hstep : 2 ^ (L.subCap Lc Lf ⟨n, hlt⟩ + 1) ≤ 2 ^ B :=
      Nat.pow_le_pow_right two_pos (hB ⟨n, hlt⟩)
    have hprev := bankOffset_le_mul_two_pow L hB n hlt.le
    calc
      bankOffset L Lc Lf (n + 1) = bankOffset L Lc Lf n + 2 ^ (L.subCap Lc Lf ⟨n, hlt⟩ + 1) := by
        simp [bankOffset, hlt]
      _ ≤ n * 2 ^ B + 2 ^ B := Nat.add_le_add hprev hstep
      _ = (n + 1) * 2 ^ B := by ring

private theorem bankOffset_lt_two_pow {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ} (hw : 1 ≤ w)
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (hw_q : 2 * L.qTab ≤ w) :
    Fits w (bankOffset L Lc Lf L.qTab) := by
  have hc2 := L.two_le_cMax
  have hB : ∀ t, L.subCap Lc Lf t + 1 ≤ (w - 1) / 2 := fun t => by
    have h2 : 2 * (L.subCap Lc Lf t + 1) ≤ w - 1 := by
      have := (Nat.mul_le_mul_right _ hc2).trans_lt (hcw t)
      omega
    omega
  have hsum := bankOffset_le_mul_two_pow L hB L.qTab le_rfl
  have hpow : L.qTab + (w - 1) / 2 < w := by omega
  calc
    bankOffset L Lc Lf L.qTab ≤ L.qTab * 2 ^ ((w - 1) / 2) := hsum
    _ < 2 ^ L.qTab * 2 ^ ((w - 1) / 2) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = 2 ^ (L.qTab + (w - 1) / 2) := (pow_add 2 _ _).symm
    _ < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hpow

private theorem bankOffset_unique {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf a : ℕ} {t₁ t₂ : Fin L.qTab}
    (h1 : bankOffset L Lc Lf t₁.val < a ∧ a < bankOffset L Lc Lf (t₁.val + 1))
    (h2 : bankOffset L Lc Lf t₂.val < a ∧ a < bankOffset L Lc Lf (t₂.val + 1)) : t₁ = t₂ := by
  by_contra hne
  rcases Nat.lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
  · have := bankOffset_mono L Lc Lf (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_eq_add_one] at this
    omega
  · exact hne (Fin.ext heq)
  · have := bankOffset_mono L Lc Lf (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_eq_add_one] at this
    omega

private noncomputable def bankMem {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf a : ℕ) : ℕ :=
  if h : ∃ t : Fin L.qTab,
      bankOffset L Lc Lf t.val < a ∧ a < bankOffset L Lc Lf (t.val + 1) then
    let t := Classical.choose h
    let idx := a - bankOffset L Lc Lf t.val
    let k := Nat.log 2 idx
    let xv := idx - 2 ^ k
    if hk : xv < 2 ^ k then L.subOps t k ⟨xv, hk⟩ else 0
  else 0

private theorem bankMem_read_eq {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf : ℕ}
    (t : Fin L.qTab) {k : ℕ} (hk : k ≤ L.subCap Lc Lf t) (x : Fin (2 ^ k)) :
    bankMem L Lc Lf (bankOffset L Lc Lf t.val + prefixIndex k x.val) = L.subOps t k x := by
  let a := bankOffset L Lc Lf t.val + prefixIndex k x.val
  have h1 : 1 ≤ prefixIndex k x.val :=
    Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
  have hlt_sub : prefixIndex k x.val < 2 ^ (L.subCap Lc Lf t + 1) := prefixIndex_lt hk x.isLt
  have hstep : bankOffset L Lc Lf (t.val + 1) =
      bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) := by
    simp [bankOffset, t.isLt]
  change bankMem L Lc Lf a = L.subOps t k x
  have hidx : a - bankOffset L Lc Lf t.val = 2 ^ k + x.val := by simp [a, prefixIndex]
  have hlog : Nat.log 2 (2 ^ k + x.val) = k := by
    refine (Nat.log_eq_iff (Or.inr (by omega))).mpr ⟨by omega, ?_⟩
    rw [pow_succ']
    omega
  dsimp only [bankMem]
  split_ifs with hex hk_lt
  · have hch : Classical.choose hex = t :=
      bankOffset_unique L (Classical.choose_spec hex) ⟨by omega, by omega⟩
    have hxv : 2 ^ k + x.val - 2 ^ k = x.val := Nat.add_sub_cancel_left _ _
    have hres : ∀ (t' : Fin L.qTab) (_ : t' = t) (k' : ℕ) (_ : k' = k) (xv' : ℕ)
        (_ : xv' = x.val) (hfin : xv' < 2 ^ k'), L.subOps t' k' ⟨xv', hfin⟩ = L.subOps t k x := by
      rintro _ rfl _ rfl _ rfl _
      rfl
    exact hres _ hch _ (by rw [hch, hidx, hlog]) _ (by rw [hch, hidx, hlog, hxv]) _
  · have hch : Classical.choose hex = t :=
      bankOffset_unique L (Classical.choose_spec hex) ⟨by omega, by omega⟩
    rw [hch, hidx, hlog, Nat.add_sub_cancel_left] at hk_lt
    exact (hk_lt x.isLt).elim
  · exact (hex ⟨t, by omega, by omega⟩).elim

private theorem bankMem_bounded {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ}
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (a : ℕ) : Fits w (bankMem L Lc Lf a) := by
  dsimp only [bankMem]
  split_ifs with h hk
  · set t := Classical.choose h
    have ht : bankOffset L Lc Lf t.val < a ∧ a < bankOffset L Lc Lf (t.val + 1) :=
      Classical.choose_spec h
    have hstep : bankOffset L Lc Lf (t.val + 1) =
        bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) := by
      simp [bankOffset, t.isLt]
    have hidx_pos : a - bankOffset L Lc Lf t.val ≠ 0 := by omega
    have h2k_lt : 2 ^ Nat.log 2 (a - bankOffset L Lc Lf t.val) < 2 ^ (L.subCap Lc Lf t + 1) :=
      lt_of_le_of_lt (Nat.pow_log_le_self 2 hidx_pos) (by omega)
    have hk_le : Nat.log 2 (a - bankOffset L Lc Lf t.val) ≤ L.subCap Lc Lf t :=
      Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h2k_lt)
    have hc_lt : L.cMax * (Nat.log 2 (a - bankOffset L Lc Lf t.val) + 1) < w :=
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk_le)).trans_lt (hcw t)
    exact ((L.subOps_compatible t).output_lt _ _).trans (Nat.pow_lt_pow_right Nat.one_lt_two hc_lt)
  · exact fits_zero w
  · exact fits_zero w

private noncomputable def mkBank {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf w : ℕ) :
    TableBank StorageBackend.wordAligned L.qTab where
  layouts t := ⟨bankOffset L Lc Lf t.val, 2 ^ (L.subCap Lc Lf t + 1), w, w⟩
  caps := L.subCap Lc Lf
  ops := L.subOps
  tableEnd := bankOffset L Lc Lf L.qTab

private theorem mkBank_ok {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w : ℕ} (hw : 1 ≤ w)
    (hcw : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w) (hw_q : 2 * L.qTab ≤ w) :
    (mkBank L Lc Lf w).Ok w := by
  refine ⟨bankOffset_lt_two_pow L hw hcw hw_q, fun t => ?_⟩
  have hc2 := L.two_le_cMax
  have hcap_lt : L.subCap Lc Lf t + 1 < w := (Nat.le_mul_of_pos_left _ (by omega)).trans_lt (hcw t)
  have hstep : bankOffset L Lc Lf t.val + 2 ^ (L.subCap Lc Lf t + 1) ≤
      bankOffset L Lc Lf L.qTab := by
    simpa [bankOffset, t.isLt] using bankOffset_mono L Lc Lf t.isLt
  refine ⟨rfl, ?_, rfl, hcap_lt⟩
  rw [StorageBackend.wordAligned_ok]
  exact ⟨hw, le_rfl, hstep⟩

private theorem mkBank_rep {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) (Lc Lf w : ℕ) :
    (mkBank L Lc Lf w).Rep (bankMem L Lc Lf) := fun t k x hk => by
  rw [StorageBackend.wordAligned_read]
  exact bankMem_read_eq L t hk x

private theorem exec_mixed_client {F : MixedOpFamily}
    (L : MixedLowering F StorageBackend.wordAligned (1 / 2)) {Lc Lf w v : ℕ}
    (i : Fin (F.qCompat + F.qFriendly)) (k : ℕ) (x : Fin (2 ^ k))
    (haw : max (L.aMax * Lf) L.w₀ ≤ w) (hcw : L.cMax * (Lc + 1) < w) (hw_q : 2 * L.qTab ≤ w)
    (hkf : Fits w k) (hxf : Fits w x.val)
    (hi : (F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) ![k, x.val] = some v) :
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let bank := mkBank L Lc Lf w
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![k, x.val, 0] (fun _ => 0))
        mem := bankMem L Lc Lf }
    ∃ y, ExecBounded w bank.tableEnd (L.emitOp env i rk rx dst scr) d y L.K ∧
      y.mem = d.mem ∧ y.regs dst = v := by
  intro N bank env rk rx dst scr d
  have hsub_lt : ∀ t, L.cMax * (L.subCap Lc Lf t + 1) < w := fun t =>
    L.cMax_subCap_lt Lc Lf w t haw hcw
  have hw1 : 1 ≤ w := L.one_le_rSplit.trans (L.rSplit_lt_w₀.le.trans ((le_max_right _ _).trans haw))
  have hok := mkBank_ok L hw1 hsub_lt hw_q
  have hscr : Function.Injective scr := fun _ _ h =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)
  have hdis : ∀ j, scr j ≠ rk ∧ scr j ≠ rx ∧ scr j ≠ dst ∧ ∀ u, scr j ≠ env u := fun j => by
    refine ⟨Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_,
        fun u => Fin.ne_of_val_ne ?_⟩
    · simp only [scr, rk, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
      omega
    · simp only [scr, rx, Fin.val_natAdd, Fin.val_castAdd, Fin.val_one]
      omega
    · simp only [scr, dst, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · have hu := u.isLt
      simp only [scr, env, Fin.val_natAdd, Fin.val_castAdd]
      omega
  have hd : d.Bounded w := ⟨fun reg => by
    dsimp only [d]
    by_cases h1 : reg.val < 4 * L.qTab + 1
    · rw [show reg = Fin.castAdd (3 + L.nScr) ⟨reg.val, h1⟩ from Fin.ext rfl,
        Fin.addCases_left]
      exact bank.env_bounded hok _
    · let v : Fin (3 + L.nScr) := ⟨reg.val - (4 * L.qTab + 1), by omega⟩
      rw [show reg = Fin.natAdd (4 * L.qTab + 1) v from Fin.ext (by simp [v]; omega),
        Fin.addCases_right]
      by_cases h2 : v.val < 3
      · rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ v.val = 2) with hv | hv | hv
        · rw [show v = Fin.castAdd L.nScr 0 from Fin.ext hv, Fin.addCases_left]
          exact hkf
        · rw [show v = Fin.castAdd L.nScr 1 from Fin.ext hv, Fin.addCases_left]
          exact hxf
        · rw [show v = Fin.castAdd L.nScr 2 from Fin.ext hv, Fin.addCases_left]
          exact fits_zero w
      · rw [show v = Fin.natAdd 3 ⟨v.val - 3, by omega⟩ from Fin.ext (by simp; omega),
          Fin.addCases_right]
        exact fits_zero w, bankMem_bounded L hsub_lt⟩
  have henv : d.regs ∘ env = bank.env := funext fun u => by
    dsimp only [d, env, Function.comp_apply]
    rw [Fin.addCases_left]
  have hrk : d.regs rk = k := by
    dsimp only [d, rk]
    rw [Fin.addCases_right, Fin.addCases_left]
    rfl
  have hrx : d.regs rx = x.val := by
    dsimp only [d, rx]
    rw [Fin.addCases_right, Fin.addCases_left]
    rfl
  obtain ⟨y, hy, hym, hyd, _⟩ := L.execBounded bank env i rk rx dst scr d v rfl rfl hok
    (mkBank_rep L Lc Lf w) haw hscr hdis hd henv (by simpa only [hrk, hrx] using hi)
  exact ⟨y, hy, hym, hyd⟩

-- One width-independent compatible program, tested against every two-bit population count.
example :
    ∃ (c r : ℕ) (p : Program .standard r), 2 ≤ c ∧ ¬p.ReadsWidth ∧
      (∀ k (x : Fin (2 ^ k)), ∃ t ≤ 2 ^ (c * (k + 1)),
        Executes (c * (k + 1)) p (.init [k, x.val]) (popcountBitOp k x) t) ∧
      ∀ x : Fin 4, ∃ t ≤ 2 ^ (c * 3),
        Executes (c * 3) p (.init [2, x.val]) (![0, 1, 1, 2] x) t := by
  obtain ⟨c, hc2, r, p, hnw, hrun⟩ :=
    popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly.toLookupTableCompatible
  refine ⟨c, r, p, hc2, hnw, hrun, ?_⟩
  intro x
  have hpop : ∀ y : Fin 4, popcountBitOp 2 y = ![0, 1, 1, 2] y := by
    simp only [popcountBitOp]
    decide
  rw [← hpop x]
  exact hrun 2 x

example :
    let L := Classical.choice (sampleMixedFamily.exists_lowering StorageBackend.wordAligned
      (by norm_num : (0 : ℝ) < 1 / 2))
    let w := max (4 * L.aMax) (max L.w₀ (max (L.cMax * 3 + 1) (2 * L.qTab)))
    let bank := mkBank L 2 4 w
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![2, 3, 0] (fun _ => 0))
        mem := bankMem L 2 4 }
    (∃ C : ℕ, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap 2 4 t + 1) * 2 ^ (L.cMax * (L.subCap 2 4 t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * 2) + (2 : ℝ) ^ ((1 / 2 : ℝ) * 4))) ∧
      (∃ y₀, ExecBounded w bank.tableEnd (L.emitOp env ⟨0, by decide⟩ rk rx dst scr) d y₀ L.K ∧
        y₀.mem = d.mem ∧ y₀.regs dst = 0) ∧
      (∃ y₁, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d y₁ L.K ∧
        y₁.mem = d.mem ∧ y₁.regs dst = 2) := by
  intro L w bank N env rk rx dst scr d
  have haw : max (L.aMax * 4) L.w₀ ≤ w :=
    max_le (Nat.mul_comm L.aMax 4 ▸ le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hcw : L.cMax * (2 + 1) < w := by
    have : L.cMax * 3 + 1 ≤ w :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hw_q : 2 * L.qTab ≤ w :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2w : 2 < w := by nlinarith [L.two_le_cMax, hcw]
  have hkf : Fits w 2 := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right Nat.one_lt_two h2w)
  have hxf : Fits w 3 := (by decide : 3 < 2 ^ 2).trans (Nat.pow_lt_pow_right Nat.one_lt_two h2w)
  have hi0 : (sampleMixedFamily.toBasis .standard (some 2) (some 4)).interp w
      (.inr ⟨0, by decide⟩) ![2, 3] = some 0 := by
    simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
    decide
  have hi1 : (sampleMixedFamily.toBasis .standard (some 2) (some 4)).interp w
      (.inr ⟨1, by decide⟩) ![2, 3] = some 2 := by
    simp only [sampleMixedFamily, MixedOpFamily.toBasis, extendBitOps]
    decide
  exact ⟨⟨L.size_bound.choose, L.size_bound.choose_spec 2 4⟩,
    exec_mixed_client L ⟨0, by decide⟩ 2 ⟨3, by decide⟩ haw hcw hw_q hkf hxf hi0,
    exec_mixed_client L ⟨1, by decide⟩ 2 ⟨3, by decide⟩ haw hcw hw_q hkf hxf hi1⟩

example :
    have hfull : ∀ j : Fin 1, FullWordFriendly (idMixedFamily.friendly j) := fun j => by
      fin_cases j
      exact idBitOp_fullWordFriendly
    let L := (idMixedFamily.exists_lowering_widthOne StorageBackend.wordAligned hfull
      (by norm_num : (0 : ℝ) < 1 / 2)).choose
    let w := max 4 (max L.w₀ (max (L.cMax + 1) (2 * L.qTab)))
    let bank := mkBank L 0 w w
    let N := (4 * L.qTab + 1) + (3 + L.nScr)
    let env : Fin (4 * L.qTab + 1) → Fin N := fun u => Fin.castAdd (3 + L.nScr) u
    let rk : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 0)
    let rx : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 1)
    let dst : Fin N := Fin.natAdd (4 * L.qTab + 1) (Fin.castAdd L.nScr 2)
    let scr : Fin L.nScr → Fin N := fun j => Fin.natAdd (4 * L.qTab + 1) (Fin.natAdd 3 j)
    let d13 : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![w, 13, 0] (fun _ => 0))
        mem := bankMem L 0 w }
    let d5 : Data N :=
      { regs := Fin.addCases bank.env (Fin.addCases ![w, 5, 0] (fun _ => 0))
        mem := bankMem L 0 w }
    L.aMax = 1 ∧ max w L.w₀ ≤ w ∧
      (∃ C : ℕ, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap 0 w t + 1) * 2 ^ (L.cMax * (L.subCap 0 w t + 1)) : ℕ) : ℝ) ≤
        (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * 0) + (2 : ℝ) ^ ((1 / 2 : ℝ) * w))) ∧
      (∃ y₁, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d13 y₁ L.K ∧
        y₁.mem = d13.mem ∧ y₁.regs dst = 13) ∧
      (∃ y₂, ExecBounded w bank.tableEnd (L.emitOp env ⟨1, by decide⟩ rk rx dst scr) d5 y₂ L.K ∧
        y₂.mem = d5.mem ∧ y₂.regs dst = 5) := by
  intro hfull L w bank N env rk rx dst scr d13 d5
  have ha1 : L.aMax = 1 :=
    (idMixedFamily.exists_lowering_widthOne StorageBackend.wordAligned hfull
      (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec
  have haw : max (L.aMax * w) L.w₀ ≤ w := by
    rw [ha1, one_mul]
    exact max_le le_rfl ((le_max_left _ _).trans (le_max_right _ _))
  have hcw : L.cMax * (0 + 1) < w := by
    have : L.cMax + 1 ≤ w := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hw_q : 2 * L.qTab ≤ w :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h4w : 4 ≤ w := le_max_left _ _
  have hwf : Fits w w := Nat.lt_two_pow_self
  have h13w : Fits w 13 := (by decide : 13 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos h4w)
  have h5w : Fits w 5 := (by decide : 5 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos h4w)
  have hidx : (⟨1, by decide⟩ : Fin (idMixedFamily.qCompat + idMixedFamily.qFriendly)) =
      Fin.natAdd 1 (0 : Fin 1) := Fin.ext rfl
  have hi13 : (idMixedFamily.toBasis .standard (some 0) (some w)).interp w
      (.inr ⟨1, by decide⟩) ![w, 13] = some 13 := by
    rw [hidx]
    simp only [idMixedFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases_right, idBitOp,
      Option.all_some, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dite_eq_left_of_eq_true (eq_true ⟨decide_eq_true le_rfl, h13w⟩)]
  have hi5 : (idMixedFamily.toBasis .standard (some 0) (some w)).interp w
      (.inr ⟨1, by decide⟩) ![w, 5] = some 5 := by
    rw [hidx]
    simp only [idMixedFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases_right, idBitOp,
      Option.all_some, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [dite_eq_left_of_eq_true (eq_true ⟨decide_eq_true le_rfl, h5w⟩)]
  exact ⟨ha1, max_le le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    ⟨L.size_bound.choose, L.size_bound.choose_spec 0 w⟩,
    exec_mixed_client L ⟨1, by decide⟩ w ⟨13, h13w⟩ haw hcw hw_q hwf h13w hi13,
    exec_mixed_client L ⟨1, by decide⟩ w ⟨5, h5w⟩ haw hcw hw_q hwf h5w hi5⟩

section CursorTests

open Cslib.DataStructure.WordRAM.FourRussians

private def dcpProg : Program .standard 1 :=
  [.op (.const 0 3), .halt 0]

private theorem dcpBank_hnw (_ : Fin 1) : ¬dcpProg.ReadsWidth := fun ⟨_, hi, hrw⟩ => by
  rcases List.mem_cons.mp hi with rfl | hi'
  · exact hrw
  · rcases List.mem_singleton.mp hi' with rfl
    exact hrw

private theorem dcpBank_hrun (_ : Fin 1) (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ time ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) dcpProg (State.init [k, x.val]) 3 time := by
  have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hf3 : Fits (2 * (k + 1)) 3 := lt_of_lt_of_le (by decide) h4
  refine ⟨2, by omega, Executes.of_run (fuel := 2) ?_⟩
  simp only [run, step, State.init, dcpProg, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Op.eval, Data.put, hf3, ↓reduceIte, Data.set_regs,
    Function.update_self]
  rfl

private def dcpBank : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := by decide
  subOps := fun _ _ _ => 3
  nRegs := fun _ => 1
  prog := fun _ => dcpProg
  hnw := dcpBank_hnw
  hrun := dcpBank_hrun

private def dcpRegs : CursorRegs dcpBank 37 where
  emb := Fin.castLEEmb (by decide)

private theorem dcpCtx_hdis :
    dcpRegs.DisjointInputs ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩ :=
  fun i =>
    have hi : i.val < 33 := i.isLt
    ⟨Fin.ne_of_val_ne (show i.val ≠ 33 by omega), Fin.ne_of_val_ne (show i.val ≠ 34 by omega),
      Fin.ne_of_val_ne (show i.val ≠ 35 by omega), Fin.ne_of_val_ne (show i.val ≠ 36 by omega)⟩

private def dcpCtx : CursorCtx dcpBank dcpRegs 8 30 10 0 0 where
  rShadowBase := ⟨33, by decide⟩
  rLc := ⟨34, by decide⟩
  rLf := ⟨35, by decide⟩
  rW := ⟨36, by decide⟩
  hw0 := by decide
  hle := by decide
  hfit := by decide
  hprog := fun s => (Fin.eq_zero s).symm ▸ by decide
  hdis := dcpCtx_hdis

private def dcpScratchData : Data 37 where
  regs r :=
    if r = ⟨33, by decide⟩ then 10
    else if r = ⟨36, by decide⟩ then 8
    else if r = dcpRegs.scr ⟨0, by decide⟩ then 99
    else 0
  mem a := if a = 20 then 5 else 0

private def dcpEmptyBankSpec : BankSpec 0 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := Fin.elim0
  slack := Fin.elim0
  hsl := fun i => i.elim0
  subOps := fun i => i.elim0
  nRegs := fun i => i.elim0
  prog := fun i => i.elim0
  hnw := fun i => i.elim0
  hrun := fun i => i.elim0

private def dcpEmptyRegs : CursorRegs dcpEmptyBankSpec 32 where
  emb := Fin.castLEEmb (by decide)

private def dcpState (phase pc r0 mem12 : ℕ) : Data 37 where
  regs r :=
    if r = dcpRegs.rPhase then phase
    else if r = (dcpRegs.scr ∘ bankEmb dcpBank ⟨0, by decide⟩) (Fin.natAdd 1 0) then pc
    else if r = (dcpRegs.scr ∘ bankEmb dcpBank ⟨0, by decide⟩) (Fin.castAdd 16 ⟨0, by decide⟩)
      then r0
    else if r = dcpRegs.env 0 then 10
    else if r = dcpRegs.env 1 then 2
    else if r = dcpRegs.env 2 then 2
    else if r = dcpRegs.env 3 then 8
    else if r = dcpRegs.env 4 then 12
    else if r = ⟨33, by decide⟩ then 10
    else if r = ⟨36, by decide⟩ then 8
    else if r = dcpRegs.rPowK then 1
    else if r = dcpRegs.rScrLen then 4
    else 0
  mem a := if a = 12 then mem12 else if a = 25 then 7 else 0

private theorem dcpPhase1Run (initM : ℕ → ℕ) (pc r0 rem : ℕ) (ev : Data 1) (hev : ev.Bounded 2)
    (hpc : pc < 2) (hrem : rem ≤ 4)
    (hrr0 : (dcpState 1 pc r0 2).regs ((dcpRegs.scr ∘ bankEmb dcpBank 0)
      (Fin.castAdd 16 (0 : Fin 1))) = ev.regs 0) (hem : ev.mem = (Data.init (r := 1) [0, 0]).mem)
    (hr : Runs 2 dcpProg ⟨pc, ev⟩ ⟨1, (Data.init (r := 1) [0, 0]).set 0 3⟩ rem)
    (hrpc : (dcpState 1 pc r0 2).regs
      ((dcpRegs.scr ∘ bankEmb dcpBank 0) (Fin.natAdd 1 0)) = pc) (hr08 : r0 < 256)
    (hinit : ∀ a, a < 10 ∨ 16 ≤ a → (dcpState 1 pc r0 2).mem a = initM a) :
    ∃ z tl, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl)
        (dcpState 1 pc r0 2) z 46 ∧
      tl + 1 ≤ cursorTicksLeft dcpBank 0 0 0 0 0 1 rem 0 ∧ dcpCtx.inv initM tl z := by
  have hif {p : Prop} [Decidable p] {a b : ℕ} (hb : b < 2 ^ 8) (ha : a < 2 ^ 8 := by decide) :
      (if p then a else b) < 2 ^ 8 := by split_ifs <;> assumption
  have hb : (dcpState 1 pc r0 2).Bounded 8 :=
    ⟨fun _ => hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif (hif
      (by decide)))))))))) hr08) (by omega)), fun _ => hif (hif (by decide))⟩
  have hm0 : ∀ a < 4, (dcpState 1 pc r0 2).mem (12 + a) = ev.mem a := fun a ha => by
    rw [hem]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 1)
    (remEval := rem) (clearCur := 0) dcpCtx hb rfl rfl rfl rfl
    (funext fun u => by fin_cases u <;> rfl) hinit (fun _ _ _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ => by omega) (fun _ _ _ => by omega) (fun _ _ => by omega)
    (Or.inr (Or.inl ⟨rfl, ev, pc, hev, hpc, hrem, hrpc, rfl, Fin.forall_fin_one.mpr hrr0,
      hm0, fun _ (h1 : 16 ≤ _) (h2 : _ < 16) => by omega, ⟨_, _⟩, hr, rfl⟩))
  exact (cursorPhase1Aux_execBounded dcpCtx (t := 0) 1 le_rfl (by decide) hinv rfl rfl rfl).imp
    fun _ ⟨tl, hz, htl, hi⟩ => ⟨tl, hz.mono (by decide), htl, hi⟩

example :
    ∃ y, ExecBounded 8 20
        ((clearRangeCode (B := .standard) (N := dcpBank.buildScr) 0
          dcpBank.buildScr (Nat.zero_add _).le).rename dcpRegs.scr)
        dcpScratchData y dcpBank.buildScr ∧
      y.regs (dcpRegs.scr ⟨0, by decide⟩) = 0 ∧
      y.regs ⟨33, by decide⟩ = 10 ∧ y.mem 20 = 5 ∧ y.regs ≠ dcpScratchData.regs := by
  obtain ⟨y, hy, hmy, hy0, hyp⟩ :=
    clearScrRegs_execBounded dcpBank dcpRegs dcpScratchData (w := 8) (L := 20)
  have hkeep : y.regs ⟨33, by decide⟩ = 10 := (hyp ⟨33, by decide⟩ fun j => by
    have hj : j.val < 17 := j.isLt
    exact Fin.ne_of_val_ne (by
      change 4 * 1 + 1 + 11 + j.val ≠ 33
      omega)).trans (by decide)
  exact ⟨y, hy, hy0 ⟨0, by decide⟩, hkeep, hmy ▸ rfl, fun heq =>
    absurd ((hy0 ⟨0, by decide⟩).symm.trans (congrFun heq _)) (show (0 : ℕ) ≠ 99 by decide)⟩

example :
    ¬(cursorInitCode dcpBank dcpRegs
      ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩).ReadsWidth ∧
    ¬(cursorTickCode dcpBank dcpRegs ⟨34, by decide⟩ ⟨35, by decide⟩).ReadsWidth ∧
    ¬(cursorStepKCode dcpBank dcpRegs ⟨34, by decide⟩ ⟨35, by decide⟩
      dcpRegs.rTmp0 dcpRegs.rTmp1 dcpRegs.rTmp2).ReadsWidth ∧
    ∃ y ticksLeft,
      ExecBounded 8 16 (cursorInitCode dcpBank dcpRegs
        ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩) dcpScratchData y 24 ∧
      y.regs (dcpRegs.env 0) = 10 ∧ y.regs (dcpRegs.env 1) = 2 ∧
      y.regs (dcpRegs.env 4) = 12 ∧ y.mem = dcpScratchData.mem ∧ y.mem 20 = 5 ∧
      y.regs ≠ dcpScratchData.regs ∧
      ticksLeft ≤ dcpBank.totalTicks 0 0 ∧
      CursorInv dcpBank dcpRegs
        ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩
        ⟨10, 8, 0, 0⟩ dcpScratchData.mem ticksLeft y := by
  have hx : dcpScratchData.Bounded 8 :=
    ⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [dcpScratchData]
      split_ifs <;> decide⟩
  have hzero : ∀ a, 10 + dcpBank.tableWords 0 0 ≤ a →
      a < 10 + dcpBank.extraWords 0 0 → dcpScratchData.mem a = 0 := fun a _ ha => by
    have hlt : a < 16 := ha
    exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
  obtain ⟨y, tl, hy, hym, htl, hinv, _⟩ := cursorInitCode_execBounded dcpBank dcpRegs
    ⟨33, by decide⟩ ⟨34, by decide⟩ ⟨35, by decide⟩ ⟨36, by decide⟩
    (w := 8) (L := 16) (shadowBase := 10) (Lc := 0) (Lf := 0) (by decide) (by decide)
    (fun t => by
      fin_cases t
      decide) dcpCtx_hdis hx rfl rfl rfl rfl hzero
  have ⟨_, _, _, _, _, henv, _, _⟩ := hinv
  have he0 : y.regs (dcpRegs.env 0) = 10 :=
    (congrFun henv (Fin.castAdd 1 ⟨0, by decide⟩)).trans ((dcpBank.bank 10 8 0 0).env_layout 0 0)
  have he1 : y.regs (dcpRegs.env 1) = 2 :=
    (congrFun henv (Fin.castAdd 1 ⟨1, by decide⟩)).trans ((dcpBank.bank 10 8 0 0).env_layout 0 1)
  have he4 : y.regs (dcpRegs.env 4) = 12 :=
    (congrFun henv (Fin.natAdd 4 0)).trans (dcpBank.bank 10 8 0 0).env_end
  exact ⟨cursorInitCode_not_readsWidth _ _ _ _ _ _, cursorTickCode_not_readsWidth _ _ _ _,
    cursorStepKCode_not_readsWidth _ _ _ _ _ _ _, y, tl, hy, he0, he1, he4,
    hym, hym ▸ rfl,
    fun heq => absurd (he0.symm.trans (congrFun heq _)) (show (10 : ℕ) ≠ 0 by decide), htl, hinv⟩

example :
    let d0 : Data 32 :=
      { regs := fun r => if r = ⟨28, by decide⟩ then 10 else if r = ⟨31, by decide⟩ then 8 else 0,
        mem := fun _ => 0 }
    ∃ y ticksLeft,
      ExecBounded 8 16 (cursorInitCode dcpEmptyBankSpec dcpEmptyRegs
        ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩) d0 y 11 ∧
      ticksLeft = 0 ∧ y.regs dcpEmptyRegs.rDone = 1 ∧ y.regs ≠ d0.regs ∧
      CursorInv dcpEmptyBankSpec dcpEmptyRegs
        ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩
        ⟨10, 8, 0, 0⟩ d0.mem ticksLeft y := by
  intro d0
  have hdis : dcpEmptyRegs.DisjointInputs ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨30, by decide⟩
      ⟨31, by decide⟩ := fun i => by
    have hi : i.val < 28 := i.isLt
    exact ⟨Fin.ne_of_val_ne (show i.val ≠ 28 by omega), Fin.ne_of_val_ne (show i.val ≠ 29 by omega),
      Fin.ne_of_val_ne (show i.val ≠ 30 by omega), Fin.ne_of_val_ne (show i.val ≠ 31 by omega)⟩
  have hx : d0.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun _ => Nat.two_pow_pos 8⟩
  obtain ⟨y, tl, hy, _, htl, hinv, _⟩ := cursorInitCode_execBounded dcpEmptyBankSpec dcpEmptyRegs
    ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨30, by decide⟩ ⟨31, by decide⟩
    (w := 8) (L := 16) (shadowBase := 10) (Lc := 0) (Lf := 0)
    (by decide) (by decide) (fun t => t.elim0) hdis hx rfl rfl rfl rfl (fun _ _ _ => rfl)
  have ⟨_, _, _, _, _, _, _, hdoneOr⟩ := hinv
  have hdone : y.regs dcpEmptyRegs.rDone = 1 :=
    hdoneOr.elim (fun h => h.1) fun ⟨_, t, _⟩ => t.elim0
  exact ⟨y, tl, hy, Nat.eq_zero_of_le_zero (htl.trans_eq (Fin.sum_univ_zero _)), hdone,
    fun heq => absurd (hdone.symm.trans (congrFun heq _)) (show (1 : ℕ) ≠ 0 by decide), hinv⟩

example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    ∃ z₁ tl₁, ExecBounded 8 30 (cursorPhase0Code dcpBank dcpRegs) (dcpState 0 0 0 0) z₁
        (dcpBank.buildScr + 12) ∧ tl₁ + 1 ≤ 10 ∧ z₁.mem 25 = 7 ∧ dcpCtx.inv initM tl₁ z₁ := by
  intro initM
  have hb : (dcpState 0 0 0 0).Bounded 8 :=
    ⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [dcpState]
      split_ifs <;> decide⟩
  have hzero : ∀ a, 10 + dcpBank.tableWords 0 0 ≤ a → a < 10 + dcpBank.extraWords 0 0 →
      (dcpState 0 0 0 0).mem a = 0 := fun a _ ha => by
    have : dcpBank.extraWords 0 0 = 6 := by decide
    dsimp only [dcpState]
    split_ifs <;> omega
  have hinit0 : ∀ a, a < 10 ∨ 16 ≤ a → (dcpState 0 0 0 0).mem a = initM a := fun a _ => by
    dsimp only [dcpState, initM]
    split_ifs <;> omega
  have hinv := cursorInv_active_mk (initMem := initM) (t := 0) (k := 0) (xVal := 0) (phase := 0)
    (remEval := 0) (clearCur := 0) dcpCtx hb rfl rfl rfl rfl
    (funext fun u => by fin_cases u <;> rfl) hinit0
    (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Or.inl ⟨rfl, hzero⟩)
  obtain ⟨z₁, tl₁, hz₁, htl₁, hi₁⟩ := cursorPhase0Code_execBounded dcpCtx hinv rfl rfl
  have ⟨_, _, _, _, _, _, hout, _⟩ := hi₁
  exact ⟨z₁, tl₁, hz₁, htl₁, hout 25 (Or.inr (by decide)), hi₁⟩

example :
    let initM : ℕ → ℕ := fun a => if a = 25 then 7 else 0
    (∃ z₂ tl₂, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl) (dcpState 1 0 0 2) z₂
        46 ∧ tl₂ + 1 ≤ 6 ∧ z₂.mem 25 = 7 ∧ dcpCtx.inv initM tl₂ z₂) ∧
    (∃ z₃ tl₃, ExecBounded 8 30 (cursorPhase1Aux dcpBank dcpRegs 1 le_rfl) (dcpState 1 1 3 2) z₃
        46 ∧ tl₃ + 1 ≤ 5 ∧ z₃.mem 11 = 3 ∧ z₃.mem 25 = 7 ∧
        z₃.mem ≠ (dcpState 1 1 3 2).mem) := by
  intro initM
  let d0 : Data 1 := Data.init [0, 0]
  let d1 : Data 1 := d0.set 0 3
  have hd0 : d0.Bounded 2 := initPair_bounded (cMax := 2) (k := 0) (by decide) (by decide)
  have hstep : Next 2 dcpProg ⟨0, d0⟩ ⟨1, d1⟩ := by
    simp only [Next, step, dcpProg, List.getElem?_cons_zero, Op.eval, Data.put,
      show Fits 2 3 by decide, ↓reduceIte, d1]
  have hinit (pc r0 : ℕ) a (ha : a < 10 ∨ 16 ≤ a) : (dcpState 1 pc r0 2).mem a = initM a := by
    dsimp only [dcpState, initM]
    split_ifs <;> omega
  obtain ⟨z₂, tl₂, hz₂, htl₂, hi₂⟩ := dcpPhase1Run initM 0 0 1 d0 hd0 (by decide) (by decide)
    rfl rfl (.single hstep) rfl (by decide) (hinit 0 0)
  obtain ⟨z₃, tl₃, hz₃, htl₃, hi₃⟩ := dcpPhase1Run initM 1 3 0 d1 (hd0.set (by decide))
    (by decide) (by decide) rfl rfl (.refl _) rfl (by decide) (hinit 1 3)
  have ⟨_, _, _, _, _, _, hout₂, _⟩ := hi₂
  have ⟨_, _, _, _, _, _, hout₃, hd₃⟩ := hi₃
  have h11 : z₃.mem 11 = 3 := by
    rcases hd₃ with ⟨_, _, hrep, _⟩ | ⟨_, t, k, xv, _, r', _, _, _, _, _, _, _, _, hk, hx, hte,
        _, _, _, hbd⟩
    · exact (StorageBackend.wordAligned_read _ _ _).symm.trans (hrep 0 0 0 (by decide))
    · have h0 := Nat.le_zero.mp ((by decide : dcpBank.cap 0 0 0 = 0) ▸ Fin.eq_zero t ▸ hk)
      obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := ⟨Fin.eq_zero t, h0, Nat.lt_one_iff.mp (h0 ▸ hx)⟩
      have : cursorTicksLeft dcpBank 0 0 0 0 0 1 0 0 = 5 := by decide
      have hlt (n : ℕ) : 5 ≤ n → n ≤ tl₃ → z₃.mem 11 = 3 := fun _ _ => by omega
      rcases hbd with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, hm11, _⟩
      · exact hlt 10 (by decide) (hte ▸ (Nat.le_add_right 10 _).trans (Nat.le_add_right _ _))
      · exact hlt (r' + 5) (by omega) (hte ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · exact hm11
  exact ⟨⟨z₂, tl₂, hz₂, htl₂, hout₂ 25 (Or.inr (by decide)), hi₂⟩, ⟨z₃, tl₃, hz₃, htl₃, h11,
    hout₃ 25 (Or.inr (by decide)),
    fun h => absurd (h11.symm.trans (congrFun h 11)) (show (3 : ℕ) ≠ 0 by decide)⟩⟩

private def dcpRegs40 : CursorRegs dcpBank 40 where
  emb := Fin.castLEEmb (by decide)

private def dcpInit40 : Data 40 where
  regs r :=
    if r.val = 33 then 10 else if r.val = 36 then 8 else if r.val = 37 then 32 else 0
  mem a := if a = 3 then 3 else 0

private def dcpSlot : DualBankSlot dcpBank where
  activeBase := 2
  wordWidth := 8
  activeLc := 0
  activeLf := 0
  shadowBase := 10
  shadowLc := 0
  shadowLf := 0

private def dcpReg40 (k : ℕ) (hk : k < 40 := by decide) : Fin 40 := ⟨k, hk⟩

example :
    ∃ yDone : Data 40,
      yDone.regs dcpRegs40.rDone = 1 ∧ yDone.mem 11 = 3 ∧ yDone.mem 12 = 0 ∧
      yDone.mem ≠ dcpInit40.mem ∧ dcpSlot.activeBank.Rep yDone.mem := by
  have hdis : dcpRegs40.DisjointInputs (dcpReg40 33) (dcpReg40 34) (dcpReg40 35) (dcpReg40 36) :=
    fun i =>
      have hi : i.val < 33 := Nat.lt_of_lt_of_le i.isLt (by decide)
      ⟨Fin.ne_of_val_ne (Nat.ne_of_lt hi),
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hi (by decide))),
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hi (by decide))),
        Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hi (by decide)))⟩
  have hact_init : dcpSlot.activeBank.Rep dcpInit40.mem := fun t k x hk => by
    obtain rfl : t = 0 := Fin.ext (by omega)
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl : x = 0 := Fin.ext (by omega)
    dsimp only [DualBankSlot.activeBank, BankSpec.bank, dcpSlot]
    rw [StorageBackend.wordAligned_read, show dcpBank.tableOffset 0 0 0 = 0 from by decide]
    decide
  have hx : dcpInit40.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun a => by
    dsimp only [dcpInit40]
    split_ifs <;> decide⟩
  obtain ⟨y0, tl0, _, _, htl0_tot, hy0_inv, hy0_reg⟩ := cursorInitCode_execBounded dcpBank
    dcpRegs40 (dcpReg40 33) (dcpReg40 34) (dcpReg40 35) (dcpReg40 36) (w := 8) (L := 16)
    (shadowBase := 10) (Lc := 0) (Lf := 0) (by decide) (by decide)
    (Fin.forall_fin_one.mpr (by decide)) hdis hx rfl rfl rfl rfl fun a _ _ => by
      dsimp only [dcpInit40]
      split_ifs <;> omega
  have hprog : ∀ s, (dcpBank.prog s).length ≤ 2 ^ 8 := Fin.forall_fin_one.mpr (by decide)
  obtain ⟨y1, tl1, _, htl1, hy1_inv, hy1_reg⟩ := cursorTickCode_execBounded (L := 16)
    dcpBank dcpRegs40 (dcpReg40 33) (dcpReg40 34) (dcpReg40 35) (dcpReg40 36)
    (by decide) (by decide) (by decide) hprog hdis hy0_inv
  have haux_in : ∀ reg ∈ [dcpReg40 38, dcpReg40 39],
      reg ≠ dcpReg40 33 ∧ reg ≠ dcpReg40 34 ∧ reg ≠ dcpReg40 35 ∧ reg ≠ dcpReg40 36 :=
    fun reg hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide
  have haux_emb : ∀ reg ∈ [dcpReg40 37, dcpReg40 38, dcpReg40 39],
      ∀ i, dcpRegs40.emb i ≠ reg := fun reg hr i => by
    have hi : i.val < 33 := Nat.lt_of_lt_of_le i.isLt (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_trans hi (by decide)))
  have htot_le : dcpBank.totalTicks 0 0 ≤ 32 := by decide
  have h37_emb := haux_emb (dcpReg40 37) (by simp only [List.mem_cons, true_or])
  have hy1_steps : y1.regs (dcpReg40 37) = 32 :=
    (hy1_reg _ h37_emb).trans ((hy0_reg _ h37_emb).trans (by decide))
  obtain ⟨y2, tl2, _, htl2, hy2_inv, hy2_reg⟩ := cursorStepKCode_execBounded (L := 16)
    dcpBank dcpRegs40 (dcpReg40 33) (dcpReg40 34) (dcpReg40 35) (dcpReg40 36)
    (dcpReg40 37) (dcpReg40 38) (dcpReg40 39) (by decide) (by decide) (by decide) hprog hdis
    (by decide) haux_in haux_emb hy1_steps hy1_inv
  have hy2_steps : y2.regs (dcpReg40 37) = 32 :=
    (hy2_reg _ h37_emb (by decide) (by decide)).trans hy1_steps
  obtain ⟨yDone, _, hyDone_rep, hyDone_done, hyDone_zero, hyDone_frame, _⟩ := cursorTicks_complete
    (L := 16) dcpBank dcpRegs40 (dcpReg40 33) (dcpReg40 34) (dcpReg40 35) (dcpReg40 36)
    (dcpReg40 37) (dcpReg40 38) (dcpReg40 39) (by decide) (by decide) (by decide) hprog hdis
    (by decide) haux_in haux_emb hy2_steps (by split_ifs at htl1 <;> omega) hy2_inv
  have hm11 : yDone.mem 11 = 3 := by
    have h := hyDone_rep 0 0 0 (by decide)
    dsimp only [BankSpec.bank] at h
    rw [StorageBackend.wordAligned_read, (by decide : dcpBank.tableOffset 0 0 0 = 0)] at h
    exact h
  exact ⟨yDone, hyDone_done, hm11, hyDone_zero 12 (by decide) (by decide),
    fun heq => absurd (hm11.symm.trans (congrFun heq 11)) (by decide),
    dcpSlot.activeRep_of_shadowUpdate (Or.inl (by decide)) hact_init hyDone_frame⟩

private def dcpSwapActiveEnv : Fin 5 → Fin 12 := fun u => ⟨u.val, by omega⟩
private def dcpSwapShadowEnv : Fin 5 → Fin 12 := fun u => ⟨5 + u.val, by omega⟩

private def dcpSwapInitData : Data 12 where
  regs r :=
    if h : 5 ≤ r.val ∧ r.val < 10 then
      dcpSlot.shadowBank.env ⟨r.val - 5, by omega⟩
    else 0
  mem a := if a = 11 then 3 else 0

example :
    ¬(copyBank (B := .standard) dcpSwapShadowEnv dcpSwapActiveEnv (dcpSwapActiveEnv 0)).ReadsWidth ∧
    ((copyBank (B := .standard) dcpSwapShadowEnv dcpSwapActiveEnv (dcpSwapActiveEnv 0)).eval
        8 20 dcpSwapInitData).map
      (fun p => (p.2, List.ofFn (fun u : Fin 5 => p.1.regs (dcpSwapActiveEnv u)),
        p.1.mem 11)) = some (6, [10, 2, 2, 8, 12], 3) ∧
    ∃ y, ExecBounded 8 20
        (copyBank (B := .standard) dcpSwapShadowEnv dcpSwapActiveEnv (dcpSwapActiveEnv 0))
        dcpSwapInitData y 6 ∧ y.mem = dcpSwapInitData.mem ∧
        y.regs ∘ dcpSwapActiveEnv = dcpSlot.shadowBank.env ∧
        dcpSlot.shadowBank.Rep y.mem ∧ y.regs ≠ dcpSwapInitData.regs := by
  have hact_inj : Function.Injective dcpSwapActiveEnv := fun a b hab =>
    Fin.ext (congrArg (Fin.val (n := 12)) hab)
  have hdis : ∀ u v, dcpSwapShadowEnv u ≠ dcpSwapActiveEnv v := fun u v heq => by
    have := congrArg Fin.val heq
    dsimp only [dcpSwapActiveEnv, dcpSwapShadowEnv] at this
    omega
  have hx_env : dcpSwapInitData.regs ∘ dcpSwapShadowEnv = dcpSlot.shadowBank.env :=
    funext fun u => by fin_cases u <;> decide
  have hx_rep : dcpSlot.shadowBank.Rep dcpSwapInitData.mem := fun t k x hk => by
    obtain rfl : t = 0 := Fin.ext (by omega)
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl : x = 0 := Fin.ext (by omega)
    dsimp only [DualBankSlot.shadowBank, BankSpec.bank, dcpSlot]
    rw [StorageBackend.wordAligned_read, show dcpBank.tableOffset 0 0 0 = 0 from by decide]
    decide
  obtain ⟨y, hy_ex, hy_mem, hy_env, _⟩ := copyBank_execBounded (B := .standard)
    dcpSwapShadowEnv dcpSwapActiveEnv (dcpSwapActiveEnv 0) hact_inj hdis 8 20 dcpSwapInitData
  have hy_env' : y.regs ∘ dcpSwapActiveEnv = dcpSlot.shadowBank.env :=
    (funext hy_env).trans hx_env
  have h10 : y.regs (dcpSwapActiveEnv 0) = 10 := (congrFun hy_env' 0).trans (by decide)
  have h0 : dcpSwapInitData.regs (dcpSwapActiveEnv 0) = 0 := by decide
  exact ⟨copyBank_not_readsWidth _ _ _, by decide, y, hy_ex, hy_mem, hy_env',
    hy_mem ▸ hx_rep, fun heq => absurd (congrFun heq (dcpSwapActiveEnv 0)) (by omega)⟩

end CursorTests

end CslibFrontierTests.WordRAMFourRussiansExtended

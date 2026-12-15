/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorFieldTally
public import CslibFrontier.Computability.WordRAM.Trace.JobEmission
public import CslibFrontier.Computability.WordRAM.Trace.NativeMultiplicity
public import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Loop
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FixedEntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryCount
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.List.GetD

/-!
# Fixed-before-`n` native field-claim tally and Cartier entry block (`D5a`)

This module replaces the `n`-dependent unrolled `CompressorBinaryTallyImage`,
`CompressorFieldTally.code`, `TorusEntryInput.code`, and `FixedTorusEntryLaw` blocks with two
constant-size exact-basis WordRAM blocks fixed before `n`:

1. `FixedClaimFieldTally.code : Code .exact 16` reads a 9-word static `TallyCfg` header from
   memory, sums each row of the flat claim array `cA` in a register with zero memory writes,
   evaluates `(φ (∏ i, s i ^ ∑ j, cA (i * J + j))).val` via the pre-stored field tables, and
   branches via the binary multiplicity gate `FixedClaimFieldTally.branchCode`.
2. `exists_fixed_cartier_entry` composes `BitFrame.Loop.code`, `GuessFrame.Loop.code`, and
   `exists_fixed_publicTorusEntry_pipeline` from a 7-word static `CartierCfg` header, producing a
   single constant-size `Code .exact r` with exact `ExecRandLaw`, `AtDepth`, and Cartier mass.
   The common tally interface in `NativeLocalGuardJobColumn` composes the two blocks.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

open FiniteField.Laurent

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability
open Cslib.FieldTheory.Finite (redExp redExp_le redExp_le_self pow_redExp_eq)
open Cslib.Circuits.Arithmetic.ParseTable CartierRow
open Cslib.Circuits.Arithmetic.ParseTable.CompressorFieldTally
open Turing.MultiTapeTM

/-! ### Part 1: Fixed-before-`n` field-claim tally (`Code .exact 16`) -/

namespace FixedClaimFieldTally

private theorem redExp_lt {q : ℕ} (hq : 2 ≤ q) (t : ℕ) : redExp q t < q :=
  Nat.lt_of_le_of_lt (redExp_le (by omega)) (by omega)

/-- 9-word static header read by `FixedClaimFieldTally.code`. -/
structure TallyCfg where
  /-- Base of the row-major `K × J` claim array `cA`. -/
  cABase : ℕ
  /-- Number of jobs `J` (columns). -/
  J : ℕ
  /-- Number of scalars `K` (rows). -/
  K : ℕ
  /-- Base of the pre-stored length-`K` scalar code array. -/
  scalarsPtr : ℕ
  /-- Base of the `q × q` power table. -/
  powPtr : ℕ
  /-- Base of the `q × q` multiplication table. -/
  mulPtr : ℕ
  /-- Base of the length-`q` additive coordinate table `φ`. -/
  phiPtr : ℕ
  /-- Code `(enc 1).val` of the field multiplicative unit. -/
  oneCode : ℕ
  /-- Field cardinality `q = Fintype.card K`. -/
  q : ℕ

/-- The 9 header words stored contiguously at `cfgPtr`. -/
@[expose] def TallyCfg.words (cfg : TallyCfg) : List ℕ :=
  [cfg.cABase, cfg.J, cfg.K, cfg.scalarsPtr, cfg.powPtr, cfg.mulPtr, cfg.phiPtr, cfg.oneCode,
    cfg.q]

/-- Memory holds `cfg` at `[cfgPtr, cfgPtr + 9)`. -/
@[expose] def TallyCfg.Stored (mem : ℕ → ℕ) (cfgPtr : ℕ) (cfg : TallyCfg) : Prop :=
  mem cfgPtr = cfg.cABase ∧
  mem (cfgPtr + 1) = cfg.J ∧
  mem (cfgPtr + 2) = cfg.K ∧
  mem (cfgPtr + 3) = cfg.scalarsPtr ∧
  mem (cfgPtr + 4) = cfg.powPtr ∧
  mem (cfgPtr + 5) = cfg.mulPtr ∧
  mem (cfgPtr + 6) = cfg.phiPtr ∧
  mem (cfgPtr + 7) = cfg.oneCode ∧
  mem (cfgPtr + 8) = cfg.q

theorem TallyCfg.Stored.of_read {mem : ℕ → ℕ} {cfgPtr : ℕ} {cfg : TallyCfg}
    (h : ∀ k < 9, mem (cfgPtr + k) = cfg.words.getD k 0) :
    cfg.Stored mem cfgPtr := by
  refine ⟨h 0 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)

theorem TallyCfg.Stored.of_agree {mem mem' : ℕ → ℕ} {cfgPtr : ℕ} {cfg : TallyCfg}
    (h : cfg.Stored mem cfgPtr) (hAg : ∀ j, cfgPtr ≤ j → j < cfgPtr + 9 → mem' j = mem j) :
    cfg.Stored mem' cfgPtr := by
  simpa (disch := omega) only [TallyCfg.Stored, hAg] using h

/-- Input register holding `cfgPtr` on entry; becomes the running `cA` cursor inside the loop. -/
abbrev cfgReg : Fin 16 := 0
private abbrev cAPtr : Fin 16 := 0
private abbrev jCount : Fin 16 := 1
private abbrev remK : Fin 16 := 2
private abbrev scalPtr : Fin 16 := 3
private abbrev powReg : Fin 16 := 4
private abbrev mulReg : Fin 16 := 5
private abbrev phiReg : Fin 16 := 6
/-- Result register: holds the running field code, and at exit `(φ (∏ ...)).val ∈ {0, 1}`. -/
abbrev result : Fin 16 := 7
private abbrev qReg : Fin 16 := 8
private abbrev qSub1 : Fin 16 := 9
/-- Register holding constant `0` at exit (returned on rejected branch). -/
abbrev zeroReg : Fin 16 := 10
/-- Register holding constant `1` at exit (bound of the fair coin draw). -/
abbrev unitReg : Fin 16 := 11
private abbrev expReg : Fin 16 := 12
private abbrev remJ : Fin 16 := 13
private abbrev tmp : Fin 16 := 14
private abbrev valReg : Fin 16 := 15

private def initA : Code .exact 16 := ram_exact[
  zeroReg ← #0; unitReg ← #1;
  tmp ← cfgReg + unitReg; jCount ← *tmp;
  tmp ← tmp + unitReg; remK ← *tmp;
  tmp ← tmp + unitReg; scalPtr ← *tmp;
  tmp ← tmp + unitReg; powReg ← *tmp
]

private def initB : Code .exact 16 := ram_exact[
  tmp ← tmp + unitReg; mulReg ← *tmp;
  tmp ← tmp + unitReg; phiReg ← *tmp;
  tmp ← tmp + unitReg; result ← *tmp;
  tmp ← tmp + unitReg; qReg ← *tmp;
  qSub1 ← qReg - unitReg;
  cAPtr ← *cfgReg
]

private def sumBody : Code .exact 16 := ram_exact[
  tmp ← *cAPtr; expReg ← expReg + tmp; cAPtr ← cAPtr + unitReg; remJ ← remJ - unitReg
]

private def sumLoop : Code .exact 16 :=
  .seq ram_exact[expReg ← zeroReg; remJ ← jCount] (.loop (.lt zeroReg remJ) sumBody)

private def reduceCode : Code .exact 16 :=
  .branch (.eq expReg zeroReg) (.op (.copy tmp tmp))
    ram_exact[expReg ← expReg - unitReg; expReg ← expReg % qSub1; expReg ← expReg + unitReg]

private def stepPow : Code .exact 16 := ram_exact[
  valReg ← *scalPtr; scalPtr ← scalPtr + unitReg;
  tmp ← valReg * qReg; tmp ← tmp + expReg; tmp ← tmp + powReg; valReg ← *tmp
]

private def stepMul : Code .exact 16 := ram_exact[
  tmp ← result * qReg; tmp ← tmp + valReg; tmp ← tmp + mulReg; result ← *tmp;
  remK ← remK - unitReg
]

private def stepField : Code .exact 16 := .seq stepPow stepMul

private def outerBody : Code .exact 16 :=
  .seq sumLoop (.seq reduceCode stepField)

private def finishCode : Code .exact 16 := ram_exact[
  tmp ← phiReg + result; result ← *tmp
]

/-- Single constant-size exact-basis field-claim tally program, fixed before `n`. -/
def code : Code .exact 16 :=
  .seq (.seq initA initB) (.seq (.loop (.lt zeroReg remK) outerBody) finishCode)

/-- Worst-case instruction bound of `FixedClaimFieldTally.code` for `K` scalars and `J` jobs. -/
@[expose] def ticks (K J : ℕ) : ℕ := K * (6 * J + 22) + 25

/-- Loop invariant for the outer loop of `FixedClaimFieldTally.code`. -/
private structure OuterState (x : Data 16) (cfg : TallyCfg) (ca sc rem a : ℕ) : Prop where
  hCA : x.regs cAPtr = ca
  hJ : x.regs jCount = cfg.J
  hRem : x.regs remK = rem
  hSc : x.regs scalPtr = sc
  hPow : x.regs powReg = cfg.powPtr
  hMul : x.regs mulReg = cfg.mulPtr
  hPhi : x.regs phiReg = cfg.phiPtr
  hAcc : x.regs result = a
  hQ : x.regs qReg = cfg.q
  hQ1 : x.regs qSub1 = cfg.q - 1
  hZ : x.regs zeroReg = 0
  hU : x.regs unitReg = 1

/-- Running product code over `m` consecutive rows of width `J` starting at `(ca, sc)`. -/
private def rowAccum (mem : ℕ → ℕ) (q pow mul J : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a => a
  | m + 1, ca, sc, a =>
    let exp := ∑ j : Fin J, mem (ca + j.val)
    rowAccum mem q pow mul J m (ca + J) (sc + 1)
      (stepCode mem q pow mul a (mem sc) exp)

private theorem exec_sumLoop_aux {w : ℕ} (x : Data 16) (n ca acc : ℕ)
    (hCA : x.regs cAPtr = ca) (hRem : x.regs remJ = n) (hExp : x.regs expReg = acc)
    (hZ : x.regs zeroReg = 0) (hU : x.regs unitReg = 1)
    (hCAFit : Fits w (ca + n))
    (hSumFit : Fits w (acc + ∑ j : Fin n, x.mem (ca + j.val))) :
    ∃ y, ExecWithin w (.loop (.lt zeroReg remJ) sumBody) x y (6 * n + 2) ∧
      y.mem = x.mem ∧
      y.regs cAPtr = ca + n ∧
      y.regs expReg = acc + ∑ j : Fin n, x.mem (ca + j.val) ∧
      (∀ r : Fin 16, r ≠ cAPtr → r ≠ expReg → r ≠ remJ → r ≠ tmp → y.regs r = x.regs r) := by
  induction n generalizing x ca acc with
  | zero =>
    have hstop : ¬ (Cond.lt zeroReg remJ).Holds x := by
      change ¬ x.regs zeroReg < x.regs remJ; omega
    exact ⟨x, ExecWithin.loop_exit hstop, rfl, by simpa using hCA, by simpa using hExp,
      fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have hgo : (Cond.lt zeroReg remJ).Holds x := by
      change x.regs zeroReg < x.regs remJ; omega
    have hSplit : (∑ j : Fin (n + 1), x.mem (ca + j.val)) =
        x.mem ca + ∑ j : Fin n, x.mem (ca + 1 + j.val) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    have hSumFit' : Fits w (acc + x.mem ca + ∑ j : Fin n, x.mem (ca + 1 + j.val)) := by
      simpa only [hSplit, Nat.add_assoc] using hSumFit
    have hExp1 : Fits w (acc + x.mem ca) := hSumFit'.of_le (Nat.le_add_right ..)
    have hCA1 : Fits w (ca + 1) := hCAFit.of_le (by omega)
    have hRem1 : Fits w n := hCAFit.of_le (by omega)
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    let x1 := (((x.set tmp (x.mem ca)).set expReg (acc + x.mem ca)).set cAPtr (ca + 1)).set
      remJ n
    have hStep : ExecWithin w sumBody x x1 4 := by
      wram_exec [sumBody, x1, hCA, hRem, hExp, hU, hExp1, hCA1, hRem1, hsub]
    have hx1CA : x1.regs cAPtr = ca + 1 := by wram_simp [x1]
    have hx1Rem : x1.regs remJ = n := by wram_simp [x1]
    have hx1Exp : x1.regs expReg = acc + x.mem ca := by wram_simp [x1]
    have hx1Z : x1.regs zeroReg = 0 := by wram_simp [x1, hZ]
    have hx1U : x1.regs unitReg = 1 := by wram_simp [x1, hU]
    have hx1Mem : x1.mem = x.mem := rfl
    obtain ⟨y, hy, hyMem, hyCA, hyExp, hyPres⟩ :=
      ih x1 (ca + 1) (acc + x.mem ca) hx1CA hx1Rem hx1Exp hx1Z hx1U
        (by simpa only [Nat.add_assoc, Nat.add_comm 1] using hCAFit) (hx1Mem ▸ hSumFit')
    refine ⟨y, (ExecWithin.loop_iter hgo hStep hy).mono (by omega), hyMem.trans hx1Mem,
      by omega, ?_, fun r h1 h2 h3 h4 => ?_⟩
    · rw [hyExp, hx1Mem, hSplit, Nat.add_assoc]
    · rw [hyPres r h1 h2 h3 h4]
      simp only [x1, Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_of_ne h4]

private theorem exec_outerBody {w : ℕ} (cfg : TallyCfg) (x : Data 16) (ca sc rem a : ℕ)
    (st : OuterState x cfg ca sc (rem + 1) a)
    (hq : 2 ≤ cfg.q) (ha : a < cfg.q) (hs : x.mem sc < cfg.q)
    (hPowT : ∀ s < cfg.q, ∀ e < cfg.q, x.mem (s * cfg.q + e + cfg.powPtr) < cfg.q)
    (hPowFit : Fits w (cfg.q * cfg.q + cfg.powPtr))
    (hMulFit : Fits w (cfg.q * cfg.q + cfg.mulPtr))
    (hCAFit : Fits w (ca + cfg.J))
    (hScFit : Fits w (sc + 1))
    (hRemFit : Fits w rem)
    (hSumFit : Fits w (∑ j : Fin cfg.J, x.mem (ca + j.val))) :
    ∃ y, ExecWithin w outerBody x y (6 * cfg.J + 20) ∧ y.mem = x.mem ∧
      OuterState y cfg (ca + cfg.J) (sc + 1) rem
        (stepCode x.mem cfg.q cfg.powPtr cfg.mulPtr a (x.mem sc)
          (∑ j : Fin cfg.J, x.mem (ca + j.val))) := by
  let x0 := (x.set expReg 0).set remJ cfg.J
  have hInitSum : ExecWithin (B := .exact) w ram_exact[expReg ← zeroReg; remJ ← jCount] x x0 2 := by
    wram_exec [x0, st.hZ, st.hJ]
  have hx0CA : x0.regs cAPtr = ca := by wram_simp [x0, st.hCA]
  have hx0Rem : x0.regs remJ = cfg.J := by wram_simp [x0]
  have hx0Exp : x0.regs expReg = 0 := by wram_simp [x0]
  have hx0Z : x0.regs zeroReg = 0 := by wram_simp [x0, st.hZ]
  have hx0U : x0.regs unitReg = 1 := by wram_simp [x0, st.hU]
  have hx0Mem : x0.mem = x.mem := rfl
  obtain ⟨y1, hy1, hy1Mem, hy1CA, hy1Exp, hy1Pres⟩ :=
    exec_sumLoop_aux x0 cfg.J ca 0 hx0CA hx0Rem hx0Exp hx0Z hx0U hCAFit
      (by simpa only [hx0Mem, Nat.zero_add] using hSumFit)
  have hSumExec : ExecWithin w sumLoop x y1 (6 * cfg.J + 4) :=
    (hInitSum.seq hy1).mono (by omega)
  set exp := ∑ j : Fin cfg.J, x.mem (ca + j.val)
  have hy1Exp' : y1.regs expReg = exp := by simpa only [hx0Mem, Nat.zero_add] using hy1Exp
  have summed : OuterState y1 cfg (ca + cfg.J) sc (rem + 1) a := by
    constructor <;> wram_simp [hy1CA, hy1Pres, x0, st.hJ, st.hRem, st.hSc, st.hPow,
      st.hMul, st.hPhi, st.hAcc, st.hQ, st.hQ1, st.hZ, st.hU]
  -- Reduce expReg in place
  have hRedLt : redExp cfg.q exp < cfg.q := redExp_lt hq exp
  have hRedFit : Fits w (redExp cfg.q exp) := hSumFit.of_le (redExp_le_self cfg.q exp)
  have hRedStep : ∃ y2, ExecWithin w reduceCode y1 y2 5 ∧ y2.mem = y1.mem ∧
      y2.regs expReg = redExp cfg.q exp ∧
      (∀ r : Fin 16, r ≠ expReg → r ≠ tmp → y2.regs r = y1.regs r) := by
    by_cases he0 : exp = 0
    · have hc : (Cond.eq expReg zeroReg).Holds y1 := by
        exact hy1Exp'.trans (he0.trans summed.hZ.symm)
      have hcopy : ExecWithin (B := .exact) w (.op (.copy tmp tmp)) y1 y1 1 :=
        ExecWithin.copy_self
      refine ⟨y1, (ExecWithin.branch_pos hc hcopy).mono (by omega), rfl, ?_, fun _ _ _ => rfl⟩
      simp [hy1Exp', redExp, he0]
    · have hc : ¬ (Cond.eq expReg zeroReg).Holds y1 := by
        change ¬ y1.regs expReg = y1.regs zeroReg
        rwa [hy1Exp', summed.hZ]
      have hsubFit : Fits w (exp - 1) := hSumFit.of_le (Nat.sub_le _ _)
      have hq1Pos : cfg.q - 1 ≠ 0 := by omega
      have hmodFit : Fits w ((exp - 1) % (cfg.q - 1)) :=
        hSumFit.of_le ((Nat.mod_le _ _).trans (Nat.sub_le _ _))
      have hRedEq : (exp - 1) % (cfg.q - 1) + 1 = redExp cfg.q exp := by
        simp [redExp, he0]
      let y2 := ((y1.set expReg (exp - 1)).set expReg ((exp - 1) % (cfg.q - 1))).set expReg
        (redExp cfg.q exp)
      have hbr : ExecWithin w
          ram_exact[expReg ← expReg - unitReg; expReg ← expReg % qSub1; expReg ← expReg + unitReg]
          y1 y2 3 := by
        wram_exec [y2, hy1Exp', summed.hU, summed.hQ1, hsubFit, hq1Pos, hmodFit, hRedEq,
          hRedFit]
      refine ⟨y2, (ExecWithin.branch_neg hc hbr).mono (by omega), rfl, by wram_simp [y2], ?_⟩
      intro r hr _
      simp only [y2, Data.set_regs, Function.update_of_ne hr]
  obtain ⟨y2, hy2, hy2Mem, hy2Exp, hy2Pres⟩ := hRedStep
  have hy2Mem' : y2.mem = x.mem := hy2Mem.trans hy1Mem
  -- Step field lookup
  set sVal := x.mem sc
  set pw := x.mem (sVal * cfg.q + redExp cfg.q exp + cfg.powPtr)
  have hpwLt : pw < cfg.q := hPowT sVal hs (redExp cfg.q exp) hRedLt
  have fits {base u v : ℕ} (room : Fits w (cfg.q * cfg.q + base))
      (hu : u < cfg.q) (hv : v < cfg.q) : Fits w (u * cfg.q + v + base) := by
    rw [Nat.mul_comm u]
    exact room.of_le (Nat.add_le_add_right (Nat.mul_add_lt_mul_of_lt_of_lt hu hv).le _)
  have fPow := fits hPowFit (show sVal < cfg.q from hs) hRedLt
  have fMul := fits hMulFit ha hpwLt
  have fSQE := fPow.of_le (Nat.le_add_right ..)
  have fSQ := fSQE.of_le (Nat.le_add_right ..)
  have fAQP := fMul.of_le (Nat.le_add_right ..)
  have fAQ := fAQP.of_le (Nat.le_add_right ..)
  have hsubR : rem + 1 - 1 = rem := Nat.add_sub_cancel rem 1
  have hPowExec : ∃ y2a, ExecWithin w stepPow y2 y2a 6 ∧ y2a.mem = x.mem ∧
      y2a.regs valReg = pw ∧ y2a.regs scalPtr = sc + 1 ∧
      (∀ r : Fin 16, r ≠ valReg → r ≠ scalPtr → r ≠ tmp → y2a.regs r = y2.regs r) := by
    wram_exec [stepPow, hy2Pres, summed.hSc, summed.hQ, summed.hPow, summed.hU,
      hy2Exp, hy2Mem', hScFit, fSQ, fSQE, fPow]
    refine ⟨hy2Mem', ?_, ?_, fun r h1 h2 h3 => ?_⟩
    · wram_simp [hy2Pres, summed.hSc, summed.hQ, summed.hPow, hy2Exp, hy2Mem', pw, sVal]
    · wram_simp [hy2Pres, summed.hSc, summed.hU]
    · wram_simp [h1, h2, h3]
  obtain ⟨y2a, hy2a, hy2aMem, hy2aVal, hy2aSc, hy2aPres⟩ := hPowExec
  have hMulExec : ∃ y3, ExecWithin w stepMul y2a y3 5 ∧ y3.mem = x.mem ∧
      OuterState y3 cfg (ca + cfg.J) (sc + 1) rem
        (stepCode x.mem cfg.q cfg.powPtr cfg.mulPtr a sVal exp) := by
    wram_exec [stepMul, hy2aPres, hy2Pres, summed.hAcc, summed.hQ, summed.hMul, summed.hRem,
      summed.hU, hy2aVal, hy2aMem, fAQ, fAQP, fMul, hsubR, hRemFit]
    refine ⟨hy2aMem, ?_⟩
    constructor <;> wram_simp [hy2aPres, hy2Pres, summed.hCA, summed.hJ, summed.hPow,
      summed.hMul, summed.hPhi, summed.hQ, summed.hQ1, summed.hZ, summed.hU, summed.hAcc,
      summed.hRem, hy2aSc, hy2aVal, hy2aMem, hsubR, stepCode, pw, sVal]
  obtain ⟨y3, hy3, hy3Mem, hy3St⟩ := hMulExec
  exact ⟨y3, (hSumExec.seq (hy2.seq (hy2a.seq hy3))).mono (by omega), hy3Mem, hy3St⟩

-- Advancing the claim pointer by one row reindexes every remaining scalar.
private theorem next_row (ca J i : ℕ) : ca + (i + 1) * J = ca + J + i * J := by
  rw [Nat.succ_mul, Nat.add_comm (i * J), Nat.add_assoc]

private theorem exec_outerLoop {w : ℕ} (cfg : TallyCfg) (x : Data 16) (m ca sc a : ℕ)
    (st : OuterState x cfg ca sc m a)
    (hq : 2 ≤ cfg.q) (ha : a < cfg.q)
    (hScLt : ∀ i < m, x.mem (sc + i) < cfg.q)
    (hPowT : ∀ s < cfg.q, ∀ e < cfg.q, x.mem (s * cfg.q + e + cfg.powPtr) < cfg.q)
    (hMulT : ∀ b < cfg.q, ∀ c < cfg.q, x.mem (b * cfg.q + c + cfg.mulPtr) < cfg.q)
    (hPowFit : Fits w (cfg.q * cfg.q + cfg.powPtr))
    (hMulFit : Fits w (cfg.q * cfg.q + cfg.mulPtr))
    (hCAFit : Fits w (ca + m * cfg.J))
    (hScFit : Fits w (sc + m))
    (hSumFit : ∀ i < m, Fits w (∑ j : Fin cfg.J, x.mem (ca + i * cfg.J + j.val))) :
    ∃ y, ExecWithin w (.loop (.lt zeroReg remK) outerBody) x y (m * (6 * cfg.J + 22) + 2) ∧
      y.mem = x.mem ∧
      y.regs result = rowAccum x.mem cfg.q cfg.powPtr cfg.mulPtr cfg.J m ca sc a ∧
      y.regs phiReg = cfg.phiPtr ∧ y.regs zeroReg = 0 ∧ y.regs unitReg = 1 := by
  induction m generalizing x ca sc a with
  | zero =>
    have hstop : ¬ (Cond.lt zeroReg remK).Holds x := by
      change ¬ x.regs zeroReg < x.regs remK; rw [st.hZ, st.hRem]; exact Nat.lt_irrefl 0
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by simp), rfl, st.hAcc, st.hPhi, st.hZ, st.hU⟩
  | succ m ih =>
    have hgo : (Cond.lt zeroReg remK).Holds x := by
      change x.regs zeroReg < x.regs remK; rw [st.hZ, st.hRem]; exact Nat.succ_pos m
    have hs0 : x.mem sc < cfg.q := by simpa using hScLt 0 (Nat.succ_pos m)
    rw [next_row] at hCAFit
    have hScNext : Fits w (sc + 1 + m) := by rw [Nat.add_right_comm]; exact hScFit
    have hCA0 := hCAFit.of_le (Nat.le_add_right ..)
    have hSc0 := hScNext.of_le (Nat.le_add_right ..)
    have hRem0 := hScNext.of_le (Nat.le_add_left ..)
    have hSum0 : Fits w (∑ j : Fin cfg.J, x.mem (ca + j.val)) := by
      simpa only [Nat.zero_mul, Nat.add_zero] using hSumFit 0 (Nat.succ_pos m)
    obtain ⟨y1, hy1, hy1Mem, hy1St⟩ :=
      exec_outerBody cfg x ca sc m a st hq ha hs0 hPowT hPowFit hMulFit hCA0 hSc0 hRem0 hSum0
    set a' := stepCode x.mem cfg.q cfg.powPtr cfg.mulPtr a (x.mem sc)
      (∑ j : Fin cfg.J, x.mem (ca + j.val))
    have ha' : a' < cfg.q := hMulT a ha _ (hPowT _ hs0 _ (redExp_lt hq _))
    obtain ⟨y2, hy2, hy2Mem, hy2Res, hy2Phi, hy2Z, hy2U⟩ :=
      ih y1 (ca + cfg.J) (sc + 1) a' hy1St ha'
        (fun i hi => by rw [hy1Mem, Nat.add_right_comm]; exact hScLt _ (Nat.succ_lt_succ hi))
        (hy1Mem ▸ hPowT) (hy1Mem ▸ hMulT) hCAFit hScNext
        (fun i hi => by rw [hy1Mem, ← next_row]; exact hSumFit _ (Nat.succ_lt_succ hi))
    refine ⟨y2, (ExecWithin.loop_iter hgo hy1 hy2).mono (by
      have hm : (m + 1) * (6 * cfg.J + 22) = m * (6 * cfg.J + 22) + (6 * cfg.J + 22) :=
        Nat.succ_mul _ _
      omega),
      hy2Mem.trans hy1Mem, ?_, hy2Phi, hy2Z, hy2U⟩
    rw [hy2Res, hy1Mem]
    rfl

private theorem rowAccum_eq {K : Type*} [Field K] [Fintype K]
    (enc : K ≃ Fin (Fintype.card K)) (mem : ℕ → ℕ) (pow mul J : ℕ)
    (hPowT : ∀ (a : K) (e : ℕ), e < Fintype.card K →
      mem ((enc a).val * Fintype.card K + e + pow) = (enc (a ^ e)).val)
    (hMulT : ∀ a b : K,
      mem ((enc a).val * Fintype.card K + (enc b).val + mul) = (enc (a * b)).val)
    (m ca sc : ℕ) (s : Fin m → K) (hs : ∀ i : Fin m, mem (sc + i.val) = (enc (s i)).val)
    (c : K) :
    rowAccum mem (Fintype.card K) pow mul J m ca sc (enc c).val =
      (enc (c * ∏ i : Fin m, s i ^ ∑ j : Fin J, mem (ca + i.val * J + j.val))).val := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  induction m generalizing ca sc c with
  | zero => simp [rowAccum]
  | succ m ih =>
    have hs0 : mem sc = (enc (s 0)).val := by simpa using hs 0
    have hprod : (∏ i : Fin (m + 1), s i ^ ∑ j : Fin J, mem (ca + i.val * J + j.val)) =
        (s 0 ^ ∑ j : Fin J, mem (ca + j.val)) *
          ∏ i : Fin m, s i.succ ^ ∑ j : Fin J, mem (ca + J + i.val * J + j.val) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_succ, next_row]
    simp only [rowAccum, stepCode]
    rw [hprod, ← mul_assoc, hs0, hPowT _ _ (redExp_lt hq _), hMulT, pow_redExp_eq]
    exact ih (ca + J) (sc + 1) (fun i => s i.succ)
      (fun i => by rw [Nat.add_right_comm]; exact hs i.succ)
      (c * s 0 ^ ∑ j : Fin J, mem (ca + j.val))

/-- **Fixed-before-`n` native field-claim tally execution.** Reads `cfg` from `cfgPtr` with zero
memory writes and computes `(φ (∏ i, s i ^ ∑ j, x.mem (cfg.cABase + i * J + j))).val` in `result`,
leaving `unitReg = 1`, `zeroReg = 0`, and `y.mem = x.mem`. -/
theorem exec_field {p : ℕ} {K : Type*} [Field K] [Fintype K] (enc : K ≃ Fin (Fintype.card K))
    (φ : K → ZMod p) {w : ℕ} (cfg : TallyCfg) (cfgPtr : ℕ) (x : Data 16)
    (s : Fin cfg.K → K)
    (hCfgReg : x.regs cfgReg = cfgPtr)
    (hStored : cfg.Stored x.mem cfgPtr)
    (hqEq : cfg.q = Fintype.card K)
    (honeEq : cfg.oneCode = (enc 1).val)
    (hScRead : ∀ i : Fin cfg.K, x.mem (cfg.scalarsPtr + i.val) = (enc (s i)).val)
    (tables : CompressorFieldTally.Tables enc φ x.mem cfg.powPtr cfg.mulPtr cfg.phiPtr)
    (hCfgFit : Fits w (cfgPtr + 8))
    (hPowFit : Fits w (Fintype.card K * Fintype.card K + cfg.powPtr))
    (hMulFit : Fits w (Fintype.card K * Fintype.card K + cfg.mulPtr))
    (hPhiFit : Fits w (Fintype.card K + cfg.phiPtr))
    (hCAFit : Fits w (cfg.cABase + cfg.K * cfg.J))
    (hScFit : Fits w (cfg.scalarsPtr + cfg.K))
    (hSumFit : ∀ i : Fin cfg.K,
      Fits w (∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))) :
    ∃ y, ExecWithin w code x y (ticks cfg.K cfg.J) ∧
      y.mem = x.mem ∧
      y.regs result =
        (φ (∏ i : Fin cfg.K,
          s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val ∧
      y.regs unitReg = 1 ∧ y.regs zeroReg = 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1Fit : Fits w 1 := hPhiFit.of_le (by omega)
  have h0Fit : Fits w 0 := h1Fit.of_le (Nat.zero_le _)
  have hqFit : Fits w (Fintype.card K) := hPhiFit.of_le (Nat.le_add_right ..)
  have hq1Fit : Fits w (Fintype.card K - 1) := hqFit.of_le (Nat.sub_le _ _)
  rcases hStored with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  have fits {k : ℕ} (hk : k ≤ 8) : Fits w (cfgPtr + k) :=
    hCfgFit.of_le (Nat.add_le_add_left hk _)
  have hA : ∃ y1, ExecWithin w initA x y1 10 ∧ y1.mem = x.mem ∧
      y1.regs cfgReg = cfgPtr ∧ y1.regs zeroReg = 0 ∧ y1.regs unitReg = 1 ∧
      y1.regs tmp = cfgPtr + 4 ∧ y1.regs jCount = cfg.J ∧ y1.regs remK = cfg.K ∧
      y1.regs scalPtr = cfg.scalarsPtr ∧ y1.regs powReg = cfg.powPtr := by
    wram_exec (disch := first | apply fits; decide | omega)
      [initA, hCfgReg, h0Fit, h1Fit, hc1, hc2, hc3, hc4]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wram_simp [hCfgReg, hc1, hc2, hc3, hc4]
  obtain ⟨y1, hy1, hy1Mem, hy1Cfg, hy1Z, hy1U, hy1Tmp, hy1J, hy1Rem, hy1Sc, hy1Pow⟩ := hA
  have hB : ∃ y2, ExecWithin w initB y1 y2 11 ∧ y2.mem = x.mem ∧
      OuterState y2 cfg cfg.cABase cfg.scalarsPtr cfg.K cfg.oneCode := by
    have hq1' : Fits w (cfg.q - 1) := hqEq ▸ hq1Fit
    wram_exec (disch := first | apply fits; decide | omega)
      [initB, hy1Cfg, hy1U, hy1Tmp, hy1Mem, hCfgFit, hc0, hc5, hc6, hc7, hc8, hq1']
    refine ⟨hy1Mem, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals wram_simp [hy1Cfg, hy1Z, hy1U, hy1J, hy1Rem, hy1Sc, hy1Pow, hy1Mem,
      hc0, hc5, hc6, hc7, hc8]
  obtain ⟨y2, hy2, hy2Mem, hy2St⟩ := hB
  have hPowT' : ∀ b < cfg.q, ∀ e < cfg.q, x.mem (b * cfg.q + e + cfg.powPtr) < cfg.q := by
    rw [hqEq]
    intro b hb e he
    have := tables.powT (enc.symm ⟨b, hb⟩) e he
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact (enc _).isLt
  have hMulT' : ∀ b < cfg.q, ∀ c < cfg.q, x.mem (b * cfg.q + c + cfg.mulPtr) < cfg.q := by
    rw [hqEq]
    intro b hb c hc
    have := tables.mulT (enc.symm ⟨b, hb⟩) (enc.symm ⟨c, hc⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact (enc _).isLt
  have hScLt : ∀ i < cfg.K, y2.mem (cfg.scalarsPtr + i) < cfg.q := by
    intro i hi
    rw [hy2Mem, hScRead ⟨i, hi⟩, hqEq]
    exact (enc _).isLt
  obtain ⟨y3, hy3, hy3Mem, hy3Res, hy3Phi, hy3Z, hy3U⟩ :=
    exec_outerLoop cfg y2 cfg.K cfg.cABase cfg.scalarsPtr cfg.oneCode hy2St
      (hqEq ▸ hq) (by rw [honeEq, hqEq]; exact (enc 1).isLt)
      hScLt (hy2Mem ▸ hPowT') (hy2Mem ▸ hMulT') (hqEq ▸ hPowFit) (hqEq ▸ hMulFit)
      hCAFit hScFit (fun i hi => hy2Mem ▸ hSumFit ⟨i, hi⟩)
  have hy3Mem' : y3.mem = x.mem := hy3Mem.trans hy2Mem
  have hAccEq : y3.regs result =
      (enc (∏ i : Fin cfg.K,
        s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val := by
    rw [hy3Res, hy2Mem, hqEq, honeEq,
      rowAccum_eq enc x.mem cfg.powPtr cfg.mulPtr cfg.J tables.powT tables.mulT cfg.K cfg.cABase
        cfg.scalarsPtr s hScRead 1, one_mul]
  have hPhiAddr : Fits w (cfg.phiPtr + y3.regs result) := by
    rw [hAccEq]
    have := Fin.isLt (enc (∏ i : Fin cfg.K,
      s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val)))
    exact hPhiFit.of_le (by omega)
  let y4 := (y3.set tmp (cfg.phiPtr + y3.regs result)).set result
    (x.mem (cfg.phiPtr + y3.regs result))
  have hFin : ExecWithin w finishCode y3 y4 2 := by
    wram_exec [finishCode, y4, hy3Phi, hy3Mem', hPhiAddr]
  refine ⟨y4, ((hy1.seq hy2).seq (hy3.seq hFin)).mono (by unfold ticks; omega), hy3Mem', ?_, ?_,
    ?_⟩
  · have hr : y4.regs result = x.mem (cfg.phiPtr + y3.regs result) := by wram_simp [y4]
    rw [hr, hAccEq, tables.phiT]
  · wram_simp [y4, hy3U]
  · wram_simp [y4, hy3Z]

/-- Tally the scalar claims, then branch with the computed multiplicity. -/
def branchCode {regs : ℕ} (bank : Fin 16 ↪ Fin regs) (draw : Fin regs) (pc entry : ℕ) :
    List (Jobs.Instruction .exact regs) :=
  (((code.rename bank).assemble pc).map Jobs.Instruction.native) ++
    multiplicityGate (bank result) draw (bank unitReg) (bank zeroReg)
      (pc + (code.rename bank).size) entry

/-- The multiplicity loop has constant code size, independent of the field. -/
theorem branchCode_length {regs : ℕ} (bank : Fin 16 ↪ Fin regs) (draw : Fin regs) (pc entry : ℕ) :
    (branchCode bank draw pc entry).length = (code.rename bank).size + 7 := by
  simp only [branchCode, multiplicityGate, List.length_append, List.length_map,
    Code.length_assemble, List.length_cons, List.length_nil]

/-- The field tally multiplies the weight of any continuation on a disjoint
register bank by the computed field coordinate. -/
theorem branchCode_weight {p : ℕ}
    {K : Type*} [Field K] [Fintype K]
    {w regs rE pc entryPc fuel budget : ℕ}
    (program : List (Jobs.Instruction .exact regs)) (x : Data regs)
    (f : Option (JobPath regs) → ℤ) (value : ℤ)
    (tallyBank : Fin 16 ↪ Fin regs) (draw : Fin regs)
    (cfg : TallyCfg) (cfgPtr : ℕ)
    (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p) (s : Fin cfg.K → K)
    (entryBank : Fin rE ↪ Fin regs)
    (hPlaced : Cslib.Program.Contains program pc
      (branchCode tallyBank draw pc entryPc))
    (hCfgReg : x.regs (tallyBank cfgReg) = cfgPtr)
    (hStored : cfg.Stored x.mem cfgPtr)
    (hqEq : cfg.q = Fintype.card K)
    (honeEq : cfg.oneCode = (enc 1).val)
    (hScRead : ∀ i : Fin cfg.K, x.mem (cfg.scalarsPtr + i.val) = (enc (s i)).val)
    (tables : CompressorFieldTally.Tables enc φ x.mem cfg.powPtr cfg.mulPtr cfg.phiPtr)
    (hCfgFit : Fits w (cfgPtr + 8))
    (hPowFit : Fits w (Fintype.card K * Fintype.card K + cfg.powPtr))
    (hMulFit : Fits w (Fintype.card K * Fintype.card K + cfg.mulPtr))
    (hPhiFit : Fits w (Fintype.card K + cfg.phiPtr))
    (hCAFit : Fits w (cfg.cABase + cfg.K * cfg.J))
    (hScFit : Fits w (cfg.scalarsPtr + cfg.K))
    (hSumFit : ∀ i : Fin cfg.K,
      Fits w (∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val)))
    (hφ : ∀ x, (φ x).val < cfg.K)
    (hDraw : ∀ i, tallyBank i ≠ draw)
    (hEntryDraw : ∀ i, entryBank i ≠ draw)
    (hBanks : ∀ i j, tallyBank i ≠ entryBank j)
    (hClock : ticks cfg.K cfg.J + 5 * cfg.K + 3 + budget ≤ fuel)
    (hreject : f (some ⟨.halt 0, []⟩) = 0)
    (hnext : ∀ (z : Data regs) (t : ℕ), budget ≤ t → z.comap entryBank = x.comap entryBank →
      jobMass w program f t entryPc z = value) :
    jobMass w program f fuel pc x =
      (φ (∏ i : Fin cfg.K,
        s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val * value := by
  let branchPc := pc + (code.rename tallyBank).size
  have hGate : Cslib.Program.Contains program branchPc
      (multiplicityGate (tallyBank result) draw (tallyBank unitReg) (tallyBank zeroReg)
        branchPc entryPc) := by
    simpa only [List.length_map, Code.length_assemble, branchPc] using hPlaced.append_right
  obtain ⟨a, ⟨extra, hExtra, ha⟩, haMem, haVal, hu, hz⟩ :=
    exec_field enc φ cfg cfgPtr (x.comap tallyBank) s hCfgReg hStored hqEq honeEq hScRead tables
      hCfgFit hPowFit hMulFit hPhiFit hCAFit hScFit hSumFit
  let y := a.extend tallyBank x
  have hScan : Emission w program ⟨pc, x⟩ ⟨branchPc, y⟩ extra [] :=
    Emission.assemble (ha.rename tallyBank.injective) hPlaced.append_left
  have hyUnit : y.regs (tallyBank unitReg) = 1 :=
    (Data.extend_regs_of_eq tallyBank.injective a x _ _ rfl).trans hu
  have hyZero : y.regs (tallyBank zeroReg) = 0 :=
    (Data.extend_regs_of_eq tallyBank.injective a x _ _ rfl).trans hz
  have hyResult : y.regs (tallyBank result) =
      (φ (∏ i : Fin cfg.K,
        s i ^ ∑ j : Fin cfg.J, x.mem (cfg.cABase + i.val * cfg.J + j.val))).val :=
    (Data.extend_regs_of_eq tallyBank.injective a x _ _ rfl).trans haVal
  have hval : y.regs (tallyBank result) < cfg.K := by rw [hyResult]; exact hφ _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show extra ≤ fuel by omega)
  unfold jobMass
  rw [hScan.nativeJobs_eq_of_nil, ← hyResult]
  refine multiplicityGate_weight y cfg.K t budget f value hGate hyUnit hyZero
    (hDraw result) (hDraw unitReg) (tallyBank.injective.ne (by decide))
    (hDraw zeroReg) (tallyBank.injective.ne (by decide))
    (hScFit.of_le (by omega)) (hval.le.trans (Nat.lt_two_pow_self (n := cfg.K)).le)
    (by omega) hreject ?_
  intro z time ht hm hr
  have hzRegs : z.comap entryBank = x.comap entryBank := by
    refine Data.ext (funext fun j => ?_) (hm.trans haMem)
    exact (hr _ (hBanks result j).symm (hEntryDraw j)).trans
      (Data.extend_regs_of_forall_ne a x _ (fun i => hBanks i j))
  exact hnext z time ht hzRegs

end FixedClaimFieldTally

/-! ### Part 2: Fixed-before-`n` native Cartier entry (`FixedCartierEntry`) -/

namespace FixedCartierEntry

/-- 7-word static header read by the fixed-before-`n` Cartier entry block. -/
structure CartierCfg where
  /-- Destination base of the shared Cartier input bit frame. -/
  bitBase : ℕ
  /-- Two-word descriptor table for `BitFrame.Loop.code`. -/
  bitTbl : ℕ
  /-- Length `TorusEntryInput.span c I M (Nat.clog 2 a)` of the shared bit frame. -/
  bitLen : ℕ
  /-- Destination base `bitBase + bitLen` of `GuessFrame.Loop.code`. -/
  guessBase : ℕ
  /-- Two-word descriptor table for `GuessFrame.Loop.code`. -/
  guessTbl : ℕ
  /-- Length `pinsGuess.length` of the guess frame. -/
  guessLen : ℕ
  /-- Pointer to the 6-word `FixedEntryPipeline` configuration block. -/
  pipeCfg : ℕ

/-- The 7 header words stored contiguously at `cfgPtr`. -/
@[expose] def CartierCfg.words (cfg : CartierCfg) : List ℕ :=
  [cfg.bitBase, cfg.bitTbl, cfg.bitLen, cfg.guessBase, cfg.guessTbl, cfg.guessLen, cfg.pipeCfg]

/-- Memory holds `cfg` at `[cfgPtr, cfgPtr + 7)`. -/
@[expose] def CartierCfg.Stored (mem : ℕ → ℕ) (cfgPtr : ℕ) (cfg : CartierCfg) : Prop :=
  mem cfgPtr = cfg.bitBase ∧
  mem (cfgPtr + 1) = cfg.bitTbl ∧
  mem (cfgPtr + 2) = cfg.bitLen ∧
  mem (cfgPtr + 3) = cfg.guessBase ∧
  mem (cfgPtr + 4) = cfg.guessTbl ∧
  mem (cfgPtr + 5) = cfg.guessLen ∧
  mem (cfgPtr + 6) = cfg.pipeCfg

theorem CartierCfg.Stored.of_read {mem : ℕ → ℕ} {cfgPtr : ℕ} {cfg : CartierCfg}
    (h : ∀ k < 7, mem (cfgPtr + k) = cfg.words.getD k 0) :
    cfg.Stored mem cfgPtr := by
  refine ⟨h 0 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by decide)

theorem CartierCfg.Stored.of_agree {mem mem' : ℕ → ℕ} {cfgPtr : ℕ} {cfg : CartierCfg}
    (h : cfg.Stored mem cfgPtr) (hAg : ∀ j, cfgPtr ≤ j → j < cfgPtr + 7 → mem' j = mem j) :
    cfg.Stored mem' cfgPtr := by
  simpa (disch := omega) only [CartierCfg.Stored, hAg] using h

/-- Memory holds the 6-word `FixedEntryPipeline` configuration block at `[pipeCfg, pipeCfg + 6)`. -/
@[expose] def PipeCfgStored (mem : ℕ → ℕ) (pipeCfg start n sdN uN seU : ℕ) : Prop :=
  mem pipeCfg = start ∧
  mem (pipeCfg + 1) = entryDecodeBase start n ∧
  mem (pipeCfg + 2) = sdN ∧
  mem (pipeCfg + 3) = entryRawBase start n sdN ∧
  mem (pipeCfg + 4) = entryEvalBase start n sdN uN ∧
  mem (pipeCfg + 5) = seU

private def loadOffset {r : ℕ} (cfgReg tmp dst : Fin r) (offset : ℕ) : Code .exact r :=
  .seq (.op (.const tmp offset))
    (.seq (.op (.exactBin .add tmp cfgReg tmp)) (.op (.load dst tmp)))

private theorem exec_loadOffset {r w : ℕ} (x : Data r) (cfgReg tmp dst : Fin r) (offset : ℕ)
    (hne : cfgReg ≠ tmp) (hof : Fits w offset) (hsum : Fits w (x.regs cfgReg + offset)) :
    let y := ((x.set tmp offset).set tmp (x.regs cfgReg + offset)).set dst
      (x.mem (x.regs cfgReg + offset))
    ExecWithin w (loadOffset cfgReg tmp dst offset) x y 3 ∧
      y.regs dst = x.mem (x.regs cfgReg + offset) ∧
      (∀ i, i ≠ tmp → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem = x.mem := by
  refine ⟨?_, by simp, ?_, rfl⟩
  · wram_exec [loadOffset, hne, hof, hsum]
  · intro i hit hid
    simp [Function.update_of_ne hid, Function.update_of_ne hit]

private def load3 {r : ℕ} (cfgReg tmp r0 r1 r2 : Fin r) (off0 off1 off2 : ℕ) : Code .exact r :=
  ((loadOffset cfgReg tmp r0 off0).seq (loadOffset cfgReg tmp r1 off1)).seq
    (loadOffset cfgReg tmp r2 off2)

private theorem exec_load3 {r w : ℕ} (x : Data r) (cfgReg tmp r0 r1 r2 : Fin r)
    (off0 off1 off2 : ℕ)
    (hct : cfgReg ≠ tmp) (hc0 : cfgReg ≠ r0) (hc1 : cfgReg ≠ r1) (hc2 : cfgReg ≠ r2)
    (ht0 : tmp ≠ r0) (ht1 : tmp ≠ r1)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (ho0 : Fits w off0) (ho1 : Fits w off1) (ho2 : Fits w off2)
    (hs0 : Fits w (x.regs cfgReg + off0)) (hs1 : Fits w (x.regs cfgReg + off1))
    (hs2 : Fits w (x.regs cfgReg + off2)) :
    ∃ y, ExecWithin w (load3 cfgReg tmp r0 r1 r2 off0 off1 off2) x y 9 ∧
      y.regs cfgReg = x.regs cfgReg ∧
      y.regs r0 = x.mem (x.regs cfgReg + off0) ∧
      y.regs r1 = x.mem (x.regs cfgReg + off1) ∧
      y.regs r2 = x.mem (x.regs cfgReg + off2) ∧
      y.mem = x.mem := by
  wram_exec [load3, loadOffset, hct, hc0, hc1, ho0, ho1, ho2, hs0, hs1, hs2]
  wram_simp [hct, hc0, hc1, hc2, ht0.symm, ht1.symm, h01, h02, h12]

private abbrev cartierR (rPipe : ℕ) : ℕ := 2 + (10 + (11 + rPipe))
private abbrev cartierCfgReg (rPipe : ℕ) : Fin (cartierR rPipe) :=
  Fin.castAdd (10 + (11 + rPipe)) 0
private abbrev cartierTmpReg (rPipe : ℕ) : Fin (cartierR rPipe) :=
  Fin.castAdd (10 + (11 + rPipe)) 1
private abbrev cartierBankBit (rPipe : ℕ) (q : Fin 10) : Fin (cartierR rPipe) :=
  Fin.natAdd 2 (Fin.castAdd (11 + rPipe) q)
private abbrev cartierBankGuess (rPipe : ℕ) (q : Fin 11) : Fin (cartierR rPipe) :=
  Fin.natAdd 2 (Fin.natAdd 10 (Fin.castAdd rPipe q))
private abbrev cartierBankPipe (rPipe : ℕ) (q : Fin rPipe) : Fin (cartierR rPipe) :=
  Fin.natAdd 2 (Fin.natAdd 10 (Fin.natAdd 11 q))

private theorem cartierCfg_ne_tmp {rPipe : ℕ} :
    cartierCfgReg rPipe ≠ cartierTmpReg rPipe :=
  (Fin.castAdd_injective 2 _).ne (by decide)

private def cartierStage1 (rPipe : ℕ) : Code .exact (cartierR rPipe) :=
  (load3 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
    (cartierBankBit rPipe BitFrame.Loop.base)
    (cartierBankBit rPipe BitFrame.Loop.ptr)
    (cartierBankBit rPipe BitFrame.Loop.remaining) 0 1 2).seq
    (BitFrame.Loop.code.rename (cartierBankBit rPipe))

private def cartierStage2 (rPipe : ℕ) : Code .exact (cartierR rPipe) :=
  (load3 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
    (cartierBankGuess rPipe GuessFrame.Loop.base)
    (cartierBankGuess rPipe GuessFrame.Loop.ptr)
    (cartierBankGuess rPipe GuessFrame.Loop.remaining) 3 4 5).seq
    (GuessFrame.Loop.code.rename (cartierBankGuess rPipe))

private def cartierStage3 {rPipe : ℕ} (pipeCode : Code .exact rPipe)
    (pipeCfgReg : Fin rPipe) : Code .exact (cartierR rPipe) :=
  (loadOffset (cartierCfgReg rPipe) (cartierTmpReg rPipe)
    (cartierBankPipe rPipe pipeCfgReg) 6).seq
    (pipeCode.rename (cartierBankPipe rPipe))

private theorem exec_cartierStage1 {ι : Type*} {h c rPipe w : ℕ}
    (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout)
    (I M A cfgPtr : ℕ) (cfg : CartierCfg) (x : Data (cartierR rPipe))
    (hCfgReg : x.regs (cartierCfgReg rPipe) = cfgPtr)
    (hStored : cfg.Stored x.mem cfgPtr)
    (hBitLen : cfg.bitLen = TorusEntryInput.span c I M A)
    (hBitTbl : BitFrame.Loop.Table x.mem cfg.bitTbl
      (TorusEntryInput.pins I M A (TorusEntryInput.addresses param axes src)))
    (hCfgSep : cfgPtr + 6 < cfg.bitBase)
    (hBitTblSep : cfg.bitTbl + 2 * cfg.bitLen ≤ cfg.bitBase)
    (hSrcS : src.source + (h + 2) ≤ cfg.bitBase)
    (hSrcT : src.target + (h + 2) ≤ cfg.bitBase)
    (hSrcE : src.exponent + h ≤ cfg.bitBase)
    (hFit6 : Fits w 6)
    (hFitBase : Fits w (cfg.bitBase + cfg.bitLen))
    (hMem : ∀ t, Fits w (x.mem t)) :
    let pinsBit := TorusEntryInput.pins I M A (TorusEntryInput.addresses param axes src)
    ∃ y1, ExecWithin w (cartierStage1 rPipe) x y1 (17 * cfg.bitLen + 14) ∧
      y1.regs (cartierCfgReg rPipe) = cfgPtr ∧
      y1.mem = ScratchInput.installPrefix x.mem
        ((pinsBit.map (Bool.toNat ∘ BitFrame.Source.value x.mem)).getD · 0)
        cfg.bitBase cfg.bitLen := by
  intro pinsBit
  have hbankBit : Function.Injective (cartierBankBit rPipe) :=
    (Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective 10 _)
  have hcfgNotBit (q : Fin 10) : cartierCfgReg rPipe ≠ cartierBankBit rPipe q :=
    Fin.castAdd_ne_natAdd _ _
  have htmpNotBit (q : Fin 10) : cartierTmpReg rPipe ≠ cartierBankBit rPipe q :=
    Fin.castAdd_ne_natAdd _ _
  have hFitCfg (k : ℕ) (hk : k ≤ 6) : Fits w (x.regs (cartierCfgReg rPipe) + k) :=
    hFitBase.of_le (by rw [hCfgReg]; omega)
  rcases hStored with ⟨hc0, hc1, hc2, _, _, _, _⟩
  obtain ⟨x1, hx1, hx1Cfg, hx1Base, hx1Tbl, hx1Len, hx1Mem⟩ :=
    exec_load3 x (cartierCfgReg rPipe) (cartierTmpReg rPipe)
      (cartierBankBit rPipe BitFrame.Loop.base)
      (cartierBankBit rPipe BitFrame.Loop.ptr)
      (cartierBankBit rPipe BitFrame.Loop.remaining) 0 1 2
      cartierCfg_ne_tmp (hcfgNotBit _) (hcfgNotBit _) (hcfgNotBit _)
      (htmpNotBit _) (htmpNotBit _)
      (hbankBit.ne (by decide)) (hbankBit.ne (by decide)) (hbankBit.ne (by decide))
      (hFit6.of_le (by decide)) (hFit6.of_le (by decide)) (hFit6.of_le (by decide))
      (hFitCfg _ (by decide)) (hFitCfg _ (by decide)) (hFitCfg _ (by decide))
  rw [hCfgReg, Nat.add_zero, hc0] at hx1Base
  rw [hCfgReg, hc1] at hx1Tbl
  rw [hCfgReg, hc2] at hx1Len
  rw [hCfgReg] at hx1Cfg
  have hPosC : 1 ≤ c := Nat.zero_lt_of_lt (axes none).isLt
  have hWidthLe : max A (max I M) ≤ cfg.bitLen := by
    have hc := Nat.le_mul_of_pos_left (2 * I + M) hPosC
    rw [max_le_iff, max_le_iff, hBitLen]
    change A ≤ 2 * A + c * (2 * I + M) ∧
      I ≤ 2 * A + c * (2 * I + M) ∧ M ≤ 2 * A + c * (2 * I + M)
    omega
  have hPinsLen : pinsBit.length = cfg.bitLen := (TorusEntryInput.pins_length _).trans hBitLen.symm
  have hBitExec : ∃ y, ExecWithin w BitFrame.Loop.code (x1.comap (cartierBankBit rPipe)) y
        (17 * cfg.bitLen + 5) ∧
      y.mem = ScratchInput.installPrefix x.mem
        ((pinsBit.map (Bool.toNat ∘ BitFrame.Source.value x.mem)).getD · 0)
        cfg.bitBase cfg.bitLen := by
    have hrem : (x1.comap (cartierBankBit rPipe)).regs BitFrame.Loop.remaining =
        pinsBit.length := by
      change x1.regs (cartierBankBit rPipe BitFrame.Loop.remaining) = pinsBit.length
      rw [hx1Len, hPinsLen]
    have hbase : (x1.comap (cartierBankBit rPipe)).regs BitFrame.Loop.base = cfg.bitBase := hx1Base
    have hptr : (x1.comap (cartierBankBit rPipe)).regs BitFrame.Loop.ptr = cfg.bitTbl := hx1Tbl
    have hmem : (x1.comap (cartierBankBit rPipe)).mem = x.mem := hx1Mem
    have hBelow := TorusEntryInput.addresses_below param axes src cfg.bitBase hSrcS hSrcT hSrcE
    obtain ⟨y, hy, hyMem, -, -⟩ := BitFrame.Loop.exec pinsBit (x1.comap (cartierBankBit rPipe))
      hrem (hFit6.of_le (by decide))
      (by rw [hbase, hPinsLen]; exact hFitBase)
      (by rw [hptr, hbase, hPinsLen]; exact hBitTblSep)
      (by rw [hptr, hmem]; exact hBitTbl)
      (fun addrBit idx hmemPin => by
        rw [hbase, hmem]
        exact ⟨(TorusEntryInput.bit_mem_pins hBelow hmemPin).1, hMem addrBit⟩)
      (fun addrBit idx hmemPin => by
        have hi := (TorusEntryInput.bit_mem_pins hBelow hmemPin).2
        exact hFitBase.of_le (by omega))
    rw [hPinsLen] at hy hyMem
    exact ⟨y, hy, by simpa only [hbase, hmem] using hyMem⟩
  obtain ⟨y1, hy1, hy1Mem, hy1Pres⟩ := ExecWithin.rename_post hbankBit hBitExec
  exact ⟨y1, (hx1.seq hy1).mono (by omega),
    (hy1Pres (cartierCfgReg rPipe) (fun q => (hcfgNotBit q).symm)).trans hx1Cfg, hy1Mem⟩

private theorem exec_cartierStage2 {rPipe w R : ℕ} (pinsGuess : List GuessFrame.Pin)
    (cfgPtr : ℕ) (cfg : CartierCfg) (y1 : Data (cartierR rPipe))
    (hCfgReg : y1.regs (cartierCfgReg rPipe) = cfgPtr)
    (hStored : cfg.Stored y1.mem cfgPtr)
    (hGuessLen : cfg.guessLen = pinsGuess.length)
    (hChoiceLen : GuessFrame.choiceCount pinsGuess = R)
    (hGuessTbl : GuessFrame.Loop.Table y1.mem cfg.guessTbl pinsGuess)
    (hRead : ∀ s, GuessFrame.Pin.read s ∈ pinsGuess → s < cfg.guessBase ∧ y1.mem s ≤ 1)
    (hCfgSep : cfgPtr + 6 < cfg.guessBase)
    (hTblSep : cfg.guessTbl + 2 * pinsGuess.length ≤ cfg.guessBase)
    (hFit6 : Fits w 6)
    (hFitEnd : Fits w (cfg.guessBase + 1 + pinsGuess.length)) :
    let Bits := Fin (GuessFrame.choiceCount pinsGuess) → Fin 2
    let frame (bits : Bits) := ScratchInput.installPrefix y1.mem
      ((Data.init (GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem) : Data 11).mem)
      cfg.guessBase (pinsGuess.length + 1)
    let ν := PMF.uniformOfFintype Bits
    ExecRandLaw w (cartierStage2 rPipe) y1
      (fun y2 => y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr)
      (14 * pinsGuess.length + 17) R (·.mem) (ν.map frame) ∧
    AtDepth R (codeComp w (cartierStage2 rPipe) y1) := by
  intro Bits frame ν
  have hbankGuess : Function.Injective (cartierBankGuess rPipe) :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (11 + rPipe) 10).comp (Fin.castAdd_injective 11 rPipe))
  have hcfgNotGuess (q : Fin 11) : cartierCfgReg rPipe ≠ cartierBankGuess rPipe q :=
    Fin.castAdd_ne_natAdd _ _
  have htmpNotGuess (q : Fin 11) : cartierTmpReg rPipe ≠ cartierBankGuess rPipe q :=
    Fin.castAdd_ne_natAdd _ _
  have hFitCfg (k : ℕ) (hk : k ≤ 6) : Fits w (y1.regs (cartierCfgReg rPipe) + k) :=
    hFitEnd.of_le (by rw [hCfgReg]; omega)
  rcases hStored with ⟨_, _, _, hc3, hc4, hc5, _⟩
  obtain ⟨y1a, hy1a, hy1aCfg, hy1aBase, hy1aTbl, hy1aLen, hy1aMem⟩ :=
    exec_load3 y1 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
      (cartierBankGuess rPipe GuessFrame.Loop.base)
      (cartierBankGuess rPipe GuessFrame.Loop.ptr)
      (cartierBankGuess rPipe GuessFrame.Loop.remaining) 3 4 5
      cartierCfg_ne_tmp (hcfgNotGuess _) (hcfgNotGuess _) (hcfgNotGuess _)
      (htmpNotGuess _) (htmpNotGuess _)
      (hbankGuess.ne (by decide)) (hbankGuess.ne (by decide)) (hbankGuess.ne (by decide))
      (hFit6.of_le (by decide)) (hFit6.of_le (by decide)) (hFit6.of_le (by decide))
      (hFitCfg _ (by decide)) (hFitCfg _ (by decide)) (hFitCfg _ (by decide))
  rw [hCfgReg, hc3] at hy1aBase
  rw [hCfgReg, hc4] at hy1aTbl
  rw [hCfgReg, hc5, hGuessLen] at hy1aLen
  rw [hCfgReg] at hy1aCfg
  let z := y1a.comap (cartierBankGuess rPipe)
  have hBase : z.regs GuessFrame.Loop.base = cfg.guessBase := hy1aBase
  have hTbl : z.regs GuessFrame.Loop.ptr = cfg.guessTbl := hy1aTbl
  have hMem : z.mem = y1.mem := hy1aMem
  obtain ⟨hGuessLaw0, hGuessDepth0⟩ := GuessFrame.Loop.law_and_depth pinsGuess z hy1aLen
    (hFit6.of_le (by decide))
    (by rw [hTbl]; exact hFitEnd.of_le (by omega))
    (by rw [hBase]; exact hFitEnd)
    (by rw [hTbl, hBase]; exact hTblSep)
    (by rw [hTbl, hMem]; exact hGuessTbl)
    (by
      intro s hs
      obtain ⟨hlt, hle⟩ := hRead s hs
      rw [hBase, hMem]
      exact ⟨hlt.ne, hFitEnd.of_le (by omega), hFit6.of_le (hle.trans (by decide))⟩)
  have hMemLawEq : GuessFrame.memoryLaw pinsGuess
      (Function.update z.mem (z.regs GuessFrame.Loop.base) pinsGuess.length)
      (z.regs GuessFrame.Loop.base + 1) = ν.map frame := by
    rw [hBase, hMem, GuessFrame.memoryLaw_installPrefix 11 _ _ _ (fun s hs => .inl (hRead s hs).1),
      GuessFrame.choiceLaw_eq_uniform, PMF.map_comp]
    rfl
  have hGuessRen0 := (hGuessLaw0.congr_law hMemLawEq).withSupport.rename hbankGuess
  have hGuessRen : ExecRandLaw w (GuessFrame.Loop.code.rename (cartierBankGuess rPipe)) y1a
      (fun y2 => y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr)
      (14 * pinsGuess.length + 8) R (·.mem) (ν.map frame) := by
    refine hGuessRen0.mono ?_ le_rfl (by omega)
    rintro y2 ⟨u, ⟨_, hsup⟩, rfl⟩
    refine ⟨hsup, ?_⟩
    rw [Data.extend_regs_of_forall_ne u y1a (cartierCfgReg rPipe) (fun q => (hcfgNotGuess q).symm),
      hy1aCfg]
  have hGuessRenDepth :
      AtDepth R (codeComp w (GuessFrame.Loop.code.rename (cartierBankGuess rPipe)) y1a) := by
    rw [← hChoiceLen]
    exact hGuessLaw0.atDepth_rename hbankGuess hGuessDepth0
  have hStage2 : ExecRandLaw w (cartierStage2 rPipe) y1
      (fun y2 => y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr)
      (14 * pinsGuess.length + 17) R (·.mem) (ν.map frame) :=
    (ExecRandLaw.seq_det hy1a hGuessRen).mono (fun _ h => h) (by omega) le_rfl
  have hy1aLaw : ExecRandLaw w
      (load3 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
        (cartierBankGuess rPipe GuessFrame.Loop.base)
        (cartierBankGuess rPipe GuessFrame.Loop.ptr)
        (cartierBankGuess rPipe GuessFrame.Loop.remaining) 3 4 5)
      y1 (· = y1a) 9 0 (fun _ => ()) (PMF.pure ()) := ExecRandLaw.of_execWithin hy1a rfl
  have hStage2Depth : AtDepth R (codeComp w (cartierStage2 rPipe) y1) := by
    unfold cartierStage2
    simpa only [Nat.zero_add] using hy1aLaw.atDepth_seq (ν := fun _ => ν.map frame)
      hy1aLaw.atDepth_zero (fun u hu => by subst hu; exact ⟨hGuessRen, hGuessRenDepth⟩)
  exact ⟨hStage2, hStage2Depth⟩

private theorem exec_cartierStage23 {rPipe w R : ℕ}
    (pipeCode : Code .exact rPipe) (pipeCfgReg pipeOut : Fin rPipe)
    (TPipe sd se U : ℕ → ℕ)
    (hPipe : ∀ (a : PublicTorusEntry) w start cfg (x : Data rPipe),
      let n := (encPublicTorusEntry a).length
      let S := entryReservation n (sd n) (U n) (se (U n))
      let input := (encPublicTorusEntry a).map Bool.toNat
      Fits w (start + S) → Fits w (cfg + 5) → Fits w 5 →
      (cfg + 5 < start ∨ start + S ≤ cfg) →
      x.regs pipeCfgReg = cfg →
      x.mem cfg = start →
      x.mem (cfg + 1) = entryDecodeBase start n →
      x.mem (cfg + 2) = sd n →
      x.mem (cfg + 3) = entryRawBase start n (sd n) →
      x.mem (cfg + 4) = entryEvalBase start n (sd n) (U n) →
      x.mem (cfg + 5) = se (U n) →
      (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data rPipe).mem j) →
      ∃ y, ExecWithin w pipeCode x y (TPipe n) ∧ y.regs pipeOut = a.raw.accepts.toNat ∧
        (encRawTorusEntry a.raw).length ≤ U n ∧
        ∀ j, j < start ∨ start + S ≤ j → y.mem j = x.mem j)
    (pinsGuess : List GuessFrame.Pin) (entry : (Fin R → Fin 2) → PublicTorusEntry)
    (cfgPtr : ℕ) (cfg : CartierCfg) (x0 y1 : Data (cartierR rPipe))
    (hCfgReg : y1.regs (cartierCfgReg rPipe) = cfgPtr)
    (hStored : cfg.Stored y1.mem cfgPtr)
    (hGuessLen : cfg.guessLen = pinsGuess.length)
    (hChoiceLen : GuessFrame.choiceCount pinsGuess = R)
    (hGuessTbl : GuessFrame.Loop.Table y1.mem cfg.guessTbl pinsGuess)
    (hPipeCfg : PipeCfgStored y1.mem cfg.pipeCfg cfg.guessBase pinsGuess.length
      (sd pinsGuess.length) (U pinsGuess.length) (se (U pinsGuess.length)))
    (hRead : ∀ s, GuessFrame.Pin.read s ∈ pinsGuess → s < cfg.guessBase ∧ y1.mem s ≤ 1)
    (hWords : ∀ bits : Fin (GuessFrame.choiceCount pinsGuess) → Fin 2,
      GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem =
        (encPublicTorusEntry (entry ((Equiv.arrowCongr (finCongr hChoiceLen)
          (Equiv.refl (Fin 2))) bits))).map Bool.toNat)
    (hY1Out : ∀ z, z < cfg.bitBase ∨ cfg.guessBase ≤ z → y1.mem z = x0.mem z)
    (hBitLe : cfg.bitBase ≤ cfg.guessBase)
    (hCfgSep : cfgPtr + 6 < cfg.bitBase)
    (hTblSep : cfg.guessTbl + 2 * pinsGuess.length ≤ cfg.bitBase)
    (hPipeSep : cfg.pipeCfg + 5 < cfg.bitBase)
    (hFit6 : Fits w 6)
    (hFitEnd : Fits w (cfg.guessBase +
      entryReservation pinsGuess.length (sd pinsGuess.length) (U pinsGuess.length)
        (se (U pinsGuess.length)))) :
    let n := pinsGuess.length
    let res := entryReservation n (sd n) (U n) (se (U n))
    ExecRandLaw w ((cartierStage2 rPipe).seq (cartierStage3 pipeCode pipeCfgReg)) y1
      (fun y3 => ∀ z, z < cfg.bitBase ∨ cfg.guessBase + res ≤ z → y3.mem z = x0.mem z)
      (14 * n + 17 + (3 + TPipe n)) R
      (fun y3 => decide (y3.regs (cartierBankPipe rPipe pipeOut) = 1))
      ((PMF.uniformOfFintype (Fin R → Fin 2)).map (fun bits => (entry bits).raw.accepts)) ∧
    AtDepth R (codeComp w ((cartierStage2 rPipe).seq (cartierStage3 pipeCode pipeCfgReg)) y1) := by
  classical
  intro n res
  change Fits w (cfg.guessBase + res) at hFitEnd
  have hbankPipe : Function.Injective (cartierBankPipe rPipe) :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (11 + rPipe) 10).comp (Fin.natAdd_injective rPipe 11))
  have hResDef : res = n + 1 + sd n + U n + 1 + se (U n) := rfl
  have hFitCfg : Fits w (cfgPtr + 6) := hFitEnd.of_le (by omega)
  obtain ⟨hStage2, hStage2Depth⟩ :=
    exec_cartierStage2 pinsGuess cfgPtr cfg y1 hCfgReg hStored hGuessLen hChoiceLen
      hGuessTbl hRead (by omega) (by omega) hFit6 (hFitEnd.of_le (by omega))
  let Bits := Fin (GuessFrame.choiceCount pinsGuess) → Fin 2
  let frame (bits : Bits) := ScratchInput.installPrefix y1.mem
    ((Data.init (GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem) : Data 11).mem)
    cfg.guessBase (n + 1)
  let ν := PMF.uniformOfFintype Bits
  let eqvBits := Equiv.arrowCongr (finCongr hChoiceLen) (Equiv.refl (Fin 2))
  obtain ⟨hnEntry, hFrameRead, hEntry⟩ := GuessFrame.installed_spec encPublicTorusEntry rPipe
    pinsGuess y1.mem cfg.guessBase (entry ∘ eqvBits) hWords
  change ∀ bits, (encPublicTorusEntry (entry (eqvBits bits))).length = n at hnEntry
  change Function.FactorsThrough (entry ∘ eqvBits) frame at hEntry
  obtain ⟨acceptMem, hAccept⟩ := (Function.factorsThrough_iff _).mp
    (hEntry.comp_left fun a => a.raw.accepts)
  have hAcceptMem (b : Bits) : acceptMem (frame b) = (entry (eqvBits b)).raw.accepts :=
    congrFun hAccept.symm b
  have hc6 : y1.mem (cfgPtr + 6) = cfg.pipeCfg := hStored.2.2.2.2.2.2
  have hStage3 (y2 : Data (cartierR rPipe))
      (hy2 : y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr) :
      ExecRandLaw w (cartierStage3 pipeCode pipeCfgReg) y2
        (fun y3 => ∀ z, z < cfg.bitBase ∨ cfg.guessBase + res ≤ z → y3.mem z = x0.mem z)
        (3 + TPipe n) 0 (fun y3 => decide (y3.regs (cartierBankPipe rPipe pipeOut) = 1))
        (PMF.pure (acceptMem y2.mem)) := by
    obtain ⟨bits, _, hmemEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy2.1
    have hy2Below (z : ℕ) (hz : z < cfg.guessBase) : y2.mem z = y1.mem z := by
      rw [← hmemEq]; dsimp only [frame]
      exact ScratchInput.installPrefix_outside (by omega)
    have hLoad := exec_loadOffset y2 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
      (cartierBankPipe rPipe pipeCfgReg) 6 cartierCfg_ne_tmp hFit6 (hy2.2 ▸ hFitCfg)
    extract_lets y2a at hLoad
    obtain ⟨eLoad, hLoadDst, _, hLoadMem⟩ := hLoad
    have hy2aPipe : y2a.regs (cartierBankPipe rPipe pipeCfgReg) = cfg.pipeCfg := by
      rw [hLoadDst, hy2.2, hy2Below _ (by omega), hc6]
    have hPipeRun : ∃ v, ExecWithin w pipeCode (y2a.comap (cartierBankPipe rPipe)) v (TPipe n) ∧
        v.regs pipeOut = (entry (eqvBits bits)).raw.accepts.toNat ∧
        ∀ z, z < cfg.guessBase ∨ cfg.guessBase + res ≤ z → v.mem z = y2.mem z := by
      have hn' := hnEntry bits
      have pipe : PipeCfgStored (y2a.comap (cartierBankPipe rPipe)).mem cfg.pipeCfg
          cfg.guessBase n (sd n) (U n) (se (U n)) := by
        simpa (disch := omega) only [PipeCfgStored, Data.comap_mem, hLoadMem, hy2Below]
          using hPipeCfg
      rw [← hn'] at pipe
      obtain ⟨v, hv, hout, _, hframe⟩ := hPipe (entry (eqvBits bits)) w cfg.guessBase cfg.pipeCfg
        (y2a.comap (cartierBankPipe rPipe))
        (by rw [hn']; exact hFitEnd)
        (hFitEnd.of_le (by omega))
        (hFit6.of_le (by decide))
        (Or.inl (by omega))
        hy2aPipe pipe.1 pipe.2.1 pipe.2.2.1 pipe.2.2.2.1 pipe.2.2.2.2.1 pipe.2.2.2.2.2
        (fun q hq => by
          rw [hn'] at hq
          change y2a.mem (cfg.guessBase + q) = _
          rw [hLoadMem, ← hmemEq]
          exact hFrameRead bits q hq)
      exact ⟨v, by simpa only [hn'] using hv, hout,
        by simpa only [hn', Data.comap_mem, hLoadMem] using hframe⟩
    obtain ⟨y3, hy3, ⟨hy3Out, hy3Frame⟩, _⟩ := ExecWithin.rename_post hbankPipe hPipeRun
    change y3.regs (cartierBankPipe rPipe pipeOut) =
      (entry (eqvBits bits)).raw.accepts.toNat at hy3Out
    change ∀ z, z < cfg.guessBase ∨ cfg.guessBase + res ≤ z → y3.mem z = y2.mem z at hy3Frame
    have hExec3 : ExecWithin w (cartierStage3 pipeCode pipeCfgReg) y2 y3 (3 + TPipe n) :=
      eLoad.seq hy3
    refine (ExecRandLaw.of_execWithin hExec3 ?_).congr_law (congrArg PMF.pure ?_)
    · intro z hz
      have h1 : y3.mem z = y2.mem z := hy3Frame z (by omega)
      rw [h1, ← hmemEq]
      dsimp only [frame]
      rw [ScratchInput.installPrefix_outside (by omega)]
      exact hY1Out z (by omega)
    · rw [hy3Out, ← hmemEq, hAcceptMem]
      cases (entry (eqvBits bits)).raw.accepts <;> rfl
  have hPush : (ν.map frame).bind (fun mem => PMF.pure (acceptMem mem)) =
      (PMF.uniformOfFintype (Fin R → Fin 2)).map (fun bits => (entry bits).raw.accepts) := by
    rw [PMF.bind_map]
    change ν.map (acceptMem ∘ frame) = _
    rw [← hAccept, ← PMF.uniformOfFintype_map_equiv eqvBits, PMF.map_comp]
    rfl
  have hLaw23 := ((hStage2.seq hStage3).mono (R' := R) (fun _ h => h) le_rfl (by omega)).congr_law
    hPush
  have hDepth23 : AtDepth R (codeComp w ((cartierStage2 rPipe).seq
      (cartierStage3 pipeCode pipeCfgReg)) y1) := by
    simpa only [Nat.add_zero] using hStage2.atDepth_seq
      (ν := fun y2 => PMF.pure (acceptMem y2.mem)) hStage2Depth
      (fun y2 hy2 => ⟨hStage3 y2 hy2, (hStage3 y2 hy2).atDepth_zero⟩)
  exact ⟨hLaw23, hDepth23⟩

/-- **Single fixed-before-`n` native Cartier entry block.** One constant-size exact-basis program
`code : Code .exact r` (independent of `n` and of all instance parameters) reads a 7-word
`CartierCfg` header from `cfgReg`, packs the shared input bits via `BitFrame.Loop.code`, draws
the ordered geometric guesses via `GuessFrame.Loop.code`, and runs the fixed entry pipeline. -/
theorem exists_fixed_cartier_entry :
    ∃ (r : ℕ) (code : Code .exact r) (cfgReg out : Fin r) (T sd se U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded se ∧
      PolynomiallyBounded U ∧
      ∀ {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]
        {p a b h c H : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
        (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout)
        (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
        (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
        (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (m : ι → ℕ)
        (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
        (w cfgPtr : ℕ) (cfg : CartierCfg) (x : Data r),
        let μ := fun l : Option ι => l.elim 0 m
        let bitLen := TorusEntryInput.span c I M (Nat.clog 2 a)
        let addr := TorusEntryAddresses.packed c I M (Nat.clog 2 a) cfg.bitBase
        let axis := torusEntryAxis (k := k) (p := p) axes u S H I M i j μ
        let fixed := publicTorusEntryOfGuesses axes B u S H W I M V i j μ
          (fun _ _ _ => false) circuit (fun _ => false)
        let pinsBit := TorusEntryInput.pins I M (Nat.clog 2 a)
          (TorusEntryInput.addresses param axes src)
        let pinsGuess := (addr.layout axis b (Nat.clog 2 p)).nativePins fixed torusReadOrDraw
        let n := pinsGuess.length
        let R := c * (b * Nat.clog 2 p) + Nat.clog 2 p
        let res := entryReservation n (sd n) (U n) (se (U n))
        x.regs cfgReg = cfgPtr →
        cfg.Stored x.mem cfgPtr →
        cfg.bitLen = bitLen →
        cfg.guessBase = cfg.bitBase + bitLen →
        cfg.guessLen = n →
        BitFrame.Loop.Table x.mem cfg.bitTbl pinsBit →
        GuessFrame.Loop.Table x.mem cfg.guessTbl pinsGuess →
        PipeCfgStored x.mem cfg.pipeCfg cfg.guessBase n (sd n) (U n) (se (U n)) →
        TorusEntryInput.Boxed src param i j m x.mem →
        2 * H < 2 ^ I →
        (∀ l, μ l < 2 ^ M) →
        (∀ z guess, (rawTorusEntryOfIndices axes B u S H W V i j μ z circuit guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) →
        cfgPtr + 6 < cfg.bitBase →
        cfg.bitTbl + 2 * bitLen ≤ cfg.bitBase →
        cfg.guessTbl + 2 * n ≤ cfg.bitBase →
        cfg.pipeCfg + 5 < cfg.bitBase →
        src.source + (h + 2) ≤ cfg.bitBase →
        src.target + (h + 2) ≤ cfg.bitBase →
        src.exponent + h ≤ cfg.bitBase →
        Fits w 6 →
        Fits w (cfg.guessBase + res) →
        (∀ t, Fits w (x.mem t)) →
        ∃ law : PMF Bool,
          ExecRandLaw w code x
            (fun y => ∀ z, z < cfg.bitBase ∨ cfg.guessBase + res ≤ z → y.mem z = x.mem z)
            (17 * bitLen + 14 + (14 * n + 17 + (3 + T n))) R
            (fun y => decide (y.regs out = 1)) law ∧
          AtDepth R (codeComp w code x) ∧
          law true = (Nat.card (BinaryPolynomialEntryChoices B u S H V g
            (fun l => (μ l : ℤ)) i j) : ENNReal) / 2 ^ R := by
  classical
  obtain ⟨rPipe, pipeCode, pipeCfgReg, pipeOut, TPipe, sd, se, U,
    hTPipe, hsd, hse, hU, hPipe⟩ := exists_fixed_publicTorusEntry_pipeline
  let code : Code .exact (cartierR rPipe) :=
    (cartierStage1 rPipe).seq ((cartierStage2 rPipe).seq (cartierStage3 pipeCode pipeCfgReg))
  refine ⟨cartierR rPipe, code, cartierCfgReg rPipe, cartierBankPipe rPipe pipeOut,
    TPipe, sd, se, U, hTPipe, hsd, hse, hU, ?_⟩
  intro ι k _ _ _ _ p a b h c H _ _ _ param axes src B u S W I M V g i j m circuit
    w cfgPtr cfg x μ bitLen addr axis fixed pinsBit pinsGuess n R res
    hCfgReg hStored hBitLen hGuessBase hGuessLen hBitTbl hGuessTbl hPipeCfg hBox hI hM hCode
    hCfgSep hBitTblSep hGuessTblSep hPipeSep hSrcS hSrcT hSrcE hFit6 hFitEnd hMem
  -- Stage 1
  obtain ⟨y1, hStage1, hy1Cfg, hy1Mem⟩ :=
    exec_cartierStage1 param axes src I M (Nat.clog 2 a) cfgPtr cfg x hCfgReg hStored hBitLen
      hBitTbl hCfgSep (hBitLen ▸ hBitTblSep) hSrcS hSrcT hSrcE hFit6
      (hFitEnd.of_le (by omega)) hMem
  rw [hBitLen] at hStage1 hy1Mem
  have hy1Out (z : ℕ) (hz : z < cfg.bitBase ∨ cfg.guessBase ≤ z) : y1.mem z = x.mem z := by
    rw [hy1Mem]; exact ScratchInput.installPrefix_outside (by omega)
  obtain ⟨read, hReads, ready⟩ :=
    TorusEntryInput.boxed_ready param axes src B u S W I M cfg.bitBase V i j m circuit x hBox
  have hy1Read (z : ℕ) (hz : GuessFrame.Pin.read z ∈ pinsGuess) :
      z < cfg.guessBase ∧ y1.mem z = (read z).toNat := by
    obtain ⟨_, hu⟩ := TorusEntryAddresses.packed_read_bounds cfg.bitBase z axis fixed hz
    refine ⟨?_, ?_⟩
    · simpa only [hGuessBase, bitLen, TorusEntryInput.span, Nat.add_assoc] using hu
    rw [hy1Mem, TorusEntryInput.install_pins]
    exact ready z hz
  have hChoiceLen : GuessFrame.choiceCount pinsGuess = R :=
    addr.choiceCount_layout axis fixed b (Nat.clog 2 p)
  have hy1Stored : cfg.Stored y1.mem cfgPtr :=
    hStored.of_agree fun q _ hq => hy1Out q (Or.inl (by omega))
  have hy1GuessTbl : GuessFrame.Loop.Table y1.mem cfg.guessTbl pinsGuess := fun q hq => by
    rw [hy1Out _ (Or.inl (by omega)), hy1Out _ (Or.inl (by omega))]; exact hGuessTbl q hq
  have hy1PipeCfg : PipeCfgStored y1.mem cfg.pipeCfg cfg.guessBase n (sd n) (U n) (se (U n)) := by
    simpa (disch := omega) only [PipeCfgStored, hy1Out] using hPipeCfg
  let entry := addr.entry axis fixed b (Nat.clog 2 p) read
  have hWordsOfPins (bits : Fin (GuessFrame.choiceCount pinsGuess) → Fin 2) :
      GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem =
        (encPublicTorusEntry (entry ((Equiv.arrowCongr (finCongr hChoiceLen)
          (Equiv.refl (Fin 2))) bits))).map Bool.toNat := by
    let eqvBits := Equiv.arrowCongr (finCongr hChoiceLen) (Equiv.refl (Fin 2))
    let layout := addr.layout axis b (Nat.clog 2 p)
    let v : ℕ ⊕ TorusDrawBit c b (Nat.clog 2 p) → Bool := Sum.elim read
      (fun s => decide (((eqvBits bits) ((torusDrawOrder c b (Nat.clog 2 p)).symm s)).val = 1))
    have hList : List.ofFn (eqvBits bits) = List.ofFn bits :=
      (List.ofFn_congr hChoiceLen bits).symm
    have hChoice := addr.choices_layout axis fixed b (Nat.clog 2 p) v (eqvBits bits) (by
      intro q; simp only [v, Sum.elim_inr, Equiv.symm_apply_apply])
    rw [← hList, ← hChoice]
    apply layout.wordsOfPins_eq_of_mem
    intro label hl
    cases label with
    | inr bit => trivial
    | inl addrP =>
      have hp : GuessFrame.Pin.read addrP ∈ pinsGuess :=
        List.mem_map.mpr ⟨.inl (.inl addrP), hl, rfl⟩
      exact (hy1Read addrP hp).2
  obtain ⟨hLaw23, hDepth23⟩ :=
    exec_cartierStage23 pipeCode pipeCfgReg pipeOut TPipe sd se U hPipe pinsGuess entry cfgPtr cfg
      x y1 hy1Cfg hy1Stored hGuessLen hChoiceLen hy1GuessTbl hy1PipeCfg
      (fun s hs => ⟨(hy1Read s hs).1, (hy1Read s hs).2 ▸ Bool.toNat_le _⟩)
      hWordsOfPins hy1Out (by omega) hCfgSep hGuessTblSep hPipeSep hFit6 hFitEnd
  have hStage1Law : ExecRandLaw w (cartierStage1 rPipe) x (· = y1) (17 * bitLen + 14) 0
      (fun _ => ()) (PMF.pure ()) := ExecRandLaw.of_execWithin hStage1 rfl
  have hDepthTotal : AtDepth R (codeComp w code x) := by
    simpa only [Nat.zero_add] using hStage1Law.atDepth_seq
      (ν := fun _ => (PMF.uniformOfFintype (Fin R → Fin 2)).map
        (fun bits => (entry bits).raw.accepts))
      hStage1Law.atDepth_zero (fun u hu => by subst hu; exact ⟨hLaw23, hDepth23⟩)
  have hMass := addr.accept_mass axes B u S H W V g i j μ circuit read hI hM hCode hReads
  exact ⟨_, ExecRandLaw.seq_det hStage1 hLaw23, hDepthTotal, hMass⟩

end FixedCartierEntry

end Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

end

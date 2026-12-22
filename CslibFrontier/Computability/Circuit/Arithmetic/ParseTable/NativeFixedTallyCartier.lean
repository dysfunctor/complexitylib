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
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.List.GetD

/-!
# Fixed-before-`n` native field-claim tally and Cartier entry block (`D5a`)

This module replaces the `n`-dependent unrolled `CompressorBinaryTallyImage`,
`CompressorFieldTally.code`, torus entry input and `FixedTorusEntryLaw` blocks with two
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

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability
open Cslib.FieldTheory.Finite (redExp redExp_le redExp_le_self pow_redExp_eq)
open Cslib.Circuits.Arithmetic.ParseTable CartierRow
open Cslib.Circuits.Arithmetic.ParseTable.CompressorFieldTally
open Turing.MultiTapeTM

/-! ### Part 1: Fixed-before-`n` field-claim tally (`Code .exact 16`) -/

namespace FixedClaimFieldTally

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

private theorem exec_sumLoop_aux {w : ℕ} (n ca : ℕ) (x : Data 16)
    (hCA : x.regs cAPtr = ca) (hRem : x.regs remJ = n) (hExp : x.regs expReg = 0)
    (hZ : x.regs zeroReg = 0) (hU : x.regs unitReg = 1)
    (hCAFit : Fits w (ca + n)) (hSumFit : Fits w (∑ j : Fin n, x.mem (ca + j.val))) :
    ∃ y, ExecWithin w (.loop (.lt zeroReg remJ) sumBody) x y (6 * n + 2) ∧
      y.mem = x.mem ∧ y.regs cAPtr = ca + n ∧
      y.regs expReg = ∑ j : Fin n, x.mem (ca + j.val) := by
  let I (z : Data 16) : Prop :=
    let t := n - z.regs remJ
    z.regs remJ ≤ n ∧ z.mem = x.mem ∧ z.regs cAPtr = ca + t ∧
      z.regs expReg = ∑ j ∈ Finset.range t, x.mem (ca + j)
  wram_loop_invariant I measure (fun z => z.regs remJ) cost 4
    [hCA, hRem, hExp, hZ, hU, Nat.sub_self, Finset.range_zero, Finset.sum_empty]
  · rintro v m ⟨hle, hm, hca, hexp⟩ hlt
    have hsum : (∑ j ∈ Finset.range (n - v remJ), x.mem (ca + j)) + x.mem (ca + (n - v remJ)) ≤
        ∑ j : Fin n, x.mem (ca + j.val) := by
      rw [← Finset.sum_range_succ, Fin.sum_univ_eq_sum_range (fun j => x.mem (ca + j))]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    wram_exec [sumBody, hca, hexp, hm, hU, hSumFit.of_le hsum]
    wram_simp
    exact ⟨⟨by omega, hm, by omega, by
      rw [show n - (v remJ - 1) = n - v remJ + 1 by omega, Finset.sum_range_succ]⟩, by omega⟩
  · rintro v m ⟨hle, hm, hca, hexp⟩ hstop
    have hz : v remJ = 0 := by omega
    exact ⟨by omega, hm, by simpa [hz] using hca, by
      simpa [hz, Fin.sum_univ_eq_sum_range (fun j => x.mem (ca + j))] using hexp⟩

private theorem exec_reduce {w q t : ℕ} (x : Data 16) (hq : 2 ≤ q) (he : x.regs expReg = t)
    (hz : x.regs zeroReg = 0) (hu : x.regs unitReg = 1) (hq1 : x.regs qSub1 = q - 1)
    (hFit : Fits w t) :
    ∃ y, ExecWithin w reduceCode x y 5 ∧ y.mem = x.mem ∧ y.regs expReg = redExp q t := by
  have hq1Pos : q - 1 ≠ 0 := by omega
  wram_exec [reduceCode, he, hz, hu, hq1, hq1Pos, hFit.of_le (Nat.sub_le _ _),
    hFit.of_le ((Nat.mod_le _ _).trans (Nat.sub_le _ _)), hFit.of_le (redExp_le_self q t)]
  · wram_simp [redExp, *]
  · wram_simp [redExp, *]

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
  have hq1' : Fits w (cfg.q - 1) :=
    hqEq ▸ (hPhiFit.of_le (Nat.le_add_right ..)).of_le (Nat.sub_le _ _)
  rcases hStored with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  have fits {k : ℕ} (hk : k ≤ 8) : Fits w (cfgPtr + k) := hCfgFit.of_le (Nat.add_le_add_left hk _)
  have tblFit {base u u' : ℕ} (room : Fits w (Fintype.card K * Fintype.card K + base))
      (hu : u < Fintype.card K) (hv : u' < Fintype.card K) :
      Fits w (u * Fintype.card K + u' + base) :=
    room.of_le (Nat.mul_comm u _ ▸ Nat.add_le_add_right (Nat.mul_add_lt_mul_of_lt_of_lt hu hv).le _)
  let rowExp r := ∑ j : Fin cfg.J, x.mem (cfg.cABase + r * cfg.J + j.val)
  let term r : K := if hr : r < cfg.K then s ⟨r, hr⟩ ^ rowExp r else 1
  wram_exec (disch := first | apply fits; decide | omega) [code, initA, initB, hCfgReg,
    h1Fit.of_le (Nat.zero_le _), h1Fit, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hCfgFit, hq1']
  let I (z : Data 16) : Prop :=
    let k := cfg.K - z.regs remK
    z.regs remK ≤ cfg.K ∧ z.mem = x.mem ∧ z.regs cAPtr = cfg.cABase + k * cfg.J ∧
      z.regs scalPtr = cfg.scalarsPtr + k ∧
      z.regs result = (enc (∏ r ∈ Finset.range k, term r)).val
  wram_loop_invariant I measure (fun z => z.regs remK) cost (6 * cfg.J + 20)
    [Nat.sub_self, Finset.range_zero, Finset.prod_empty, honeEq]
  · rintro v m ⟨hle, hm, hca, hsc, hres⟩ hlt
    let k := cfg.K - v remK
    have hk : k < cfg.K := by omega
    let i : Fin cfg.K := ⟨k, hk⟩
    have hCAStep : Fits w (cfg.cABase + k * cfg.J + cfg.J) := hCAFit.of_le (by
      simpa [Nat.succ_mul, Nat.add_assoc] using
        Nat.add_le_add_left (Nat.mul_le_mul_right cfg.J hk) cfg.cABase)
    wram_exec [outerBody, sumLoop]
    wram_call (exec_sumLoop_aux cfg.J (cfg.cABase + k * cfg.J) ..) framed
      [hca, hm, hCAStep, hSumFit i, k, i] with v1 m1 ⟨hm1, hca1, hexp1⟩
    have hexp1' : v1 expReg = rowExp k := hexp1
    wram_call (exec_reduce (q := Fintype.card K) (t := rowExp k) (hFit := hSumFit i) ..) framed
      [hq, hexp1', hqEq] with v2 m2 ⟨hm2, hexp2⟩
    have hRedLt : redExp (Fintype.card K) (rowExp k) < Fintype.card K :=
      Nat.lt_of_le_of_lt (redExp_le (by omega)) (by omega)
    have hsc' : x.mem (cfg.scalarsPtr + (cfg.K - v remK)) = (enc (s i)).val := hScRead i
    have fPow := tblFit hPowFit (enc (s i)).isLt hRedLt
    have fMul := tblFit hMulFit (enc (∏ r ∈ Finset.range k, term r)).isLt
      (enc (s i ^ redExp (Fintype.card K) (rowExp k))).isLt
    wram_exec [stepField, stepPow, stepMul, hsc, hres, hexp2, hm2, hm1, hm, hqEq, hsc',
      tables.powT (s i) _ hRedLt, tables.mulT, fPow, fPow.of_le (Nat.le_add_right ..),
      (fPow.of_le (Nat.le_add_right ..)).of_le (Nat.le_add_right ..), fMul,
      fMul.of_le (Nat.le_add_right ..),
      (fMul.of_le (Nat.le_add_right ..)).of_le (Nat.le_add_right ..)]
    wram_simp [hm2, hm1, hm, hca1, show cfg.K - (v remK - 1) = k + 1 by omega, Nat.succ_mul,
      Nat.add_assoc, Finset.prod_range_succ, term, dite_eq_left hk, pow_redExp_eq, k, i]
    omega
  · rintro v m ⟨hle, hm, _, _, hres⟩ hstop
    have hz : v remK = 0 := by omega
    have hAccEq : v result = (enc (∏ i : Fin cfg.K, s i ^ rowExp i.val)).val := by
      rw [hz, Nat.sub_zero, ← Fin.prod_univ_eq_prod_range (fun r => term r)] at hres
      simpa only [term, Fin.isLt, dite_true] using hres
    have hPhiAddr : Fits w (cfg.phiPtr + v result) := hPhiFit.of_le
      (Nat.add_comm .. ▸ Nat.add_le_add_right (hAccEq ▸ (enc _).isLt.le) cfg.phiPtr)
    wram_exec [finishCode, hm, hAccEq, hPhiAddr]
    wram_simp [ticks, tables.phiT, hm, rowExp, Nat.add_assoc, Nat.reduceAdd]
    omega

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
  have hy (r) := Data.extend_regs_of_eq tallyBank.injective a x r (tallyBank r) rfl
  simp only [Data.comap_mem] at haVal
  have hval : y.regs (tallyBank result) < cfg.K := (hy result).trans haVal ▸ hφ _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show extra ≤ fuel by omega)
  unfold jobMass
  rw [hScan.nativeJobs_eq_of_nil, ← (hy result).trans haVal]
  refine multiplicityGate_weight y cfg.K t budget f value hGate ((hy unitReg).trans hu)
    ((hy zeroReg).trans hz) (hDraw result) (hDraw unitReg) (hDraw zeroReg)
    (hScFit.of_le (by omega)) (hval.le.trans (Nat.lt_two_pow_self (n := cfg.K)).le)
    (by omega) hreject fun z time ht hm hr => hnext z time ht (Data.ext (funext fun j =>
      (hr _ (hBanks result j).symm (hEntryDraw j)).trans
        (Data.extend_regs_of_forall_ne a x _ (fun i => hBanks i j))) (hm.trans haMem))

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

private def load3 {r : ℕ} (cfgReg tmp r0 r1 r2 : Fin r) (off0 off1 off2 : ℕ) : Code .exact r :=
  ((loadOffset cfgReg tmp r0 off0).seq (loadOffset cfgReg tmp r1 off1)).seq
    (loadOffset cfgReg tmp r2 off2)

private theorem atDepth_seq_det {r w t₁ R : ℕ} {c₁ c₂ : Code .exact r} {x y : Data r}
    (h₁ : ExecWithin w c₁ x y t₁) {P : Data r → Prop} {t₂ : ℕ}
    (h₂ : ExecRandWithin w c₂ y P t₂ R) (hd : AtDepth R (codeComp w c₂ y)) :
    AtDepth R (codeComp w (c₁.seq c₂) x) := by
  have hL := (ExecRandLaw.of_execWithin (f := fun _ => ()) h₁ rfl).execRandWithin
  simpa only [Nat.zero_add] using hL.atDepth_seq hL.atDepth_zero
    (fun _ hu => hu ▸ h₂) (fun _ hu => hu ▸ hd)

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

private theorem cartierBankGuess_inj {rPipe : ℕ} : Function.Injective (cartierBankGuess rPipe) :=
  (Fin.natAdd_injective _ 2).comp
    ((Fin.natAdd_injective (11 + rPipe) 10).comp (Fin.castAdd_injective 11 rPipe))

private theorem exec_load3_cartier {rPipe w m : ℕ} (x : Data (cartierR rPipe))
    (cfgPtr : ℕ) (hCfgReg : x.regs (cartierCfgReg rPipe) = cfgPtr)
    (bank : Fin m → Fin (10 + (11 + rPipe))) (hInj : Function.Injective bank)
    (r0 r1 r2 : Fin m) (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (off0 off1 off2 : ℕ) (ho0 : off0 ≤ 6) (ho1 : off1 ≤ 6) (ho2 : off2 ≤ 6)
    (hFit6 : Fits w 6) (hFitCfg : Fits w (cfgPtr + 6)) :
    let lift (q : Fin m) : Fin (cartierR rPipe) := Fin.natAdd 2 (bank q)
    ∃ y, ExecWithin w (load3 (cartierCfgReg rPipe) (cartierTmpReg rPipe)
        (lift r0) (lift r1) (lift r2) off0 off1 off2) x y 9 ∧
      y.regs (cartierCfgReg rPipe) = cfgPtr ∧
      y.regs (lift r0) = x.mem (cfgPtr + off0) ∧
      y.regs (lift r1) = x.mem (cfgPtr + off1) ∧
      y.regs (lift r2) = x.mem (cfgPtr + off2) ∧
      y.mem = x.mem := by
  have hLift : Function.Injective (fun q => Fin.natAdd 2 (bank q)) :=
    (Fin.natAdd_injective _ 2).comp hInj
  have hcn (q) : cartierCfgReg rPipe ≠ Fin.natAdd 2 (bank q) := Fin.castAdd_ne_natAdd _ _
  have htn (q) : Fin.natAdd 2 (bank q) ≠ cartierTmpReg rPipe := (Fin.castAdd_ne_natAdd _ _).symm
  wram_exec [load3, loadOffset, hCfgReg, cartierCfg_ne_tmp, hcn, hFit6.of_le ho0,
    hFit6.of_le ho1, hFit6.of_le ho2, hFitCfg.of_le (by omega : cfgPtr + off0 ≤ cfgPtr + 6),
    hFitCfg.of_le (by omega : cfgPtr + off1 ≤ cfgPtr + 6),
    hFitCfg.of_le (by omega : cfgPtr + off2 ≤ cfgPtr + 6)]
  wram_simp [hCfgReg, cartierCfg_ne_tmp, cartierCfg_ne_tmp.symm, hcn r0, hcn r1, hcn r2,
    (hcn r0).symm, (hcn r1).symm, (hcn r2).symm, htn r0, htn r1, htn r2,
    (htn r0).symm, (htn r1).symm, (htn r2).symm,
    hLift.ne h01, hLift.ne h02, hLift.ne h12,
    (hLift.ne h01).symm, (hLift.ne h02).symm, (hLift.ne h12).symm]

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
  rcases hStored with ⟨hc0, hc1, hc2, _, _, _, _⟩
  have hWidthLe : max A (max I M) ≤ cfg.bitLen := by
    have := Nat.le_mul_of_pos_left (2 * I + M) (Nat.zero_lt_of_lt (axes none).isLt)
    dsimp only [TorusEntryInput.span] at hBitLen
    omega
  have hPinsLen : pinsBit.length = cfg.bitLen := (TorusEntryInput.pins_length _).trans hBitLen.symm
  have hBelow := TorusEntryInput.addresses_below param axes src cfg.bitBase hSrcS hSrcT hSrcE
  apply WP.exists_execWithin
  unfold cartierStage1
  wram_call (exec_load3_cartier x cfgPtr hCfgReg (Fin.castAdd (11 + rPipe))
      (Fin.castAdd_injective 10 _) BitFrame.Loop.base BitFrame.Loop.ptr BitFrame.Loop.remaining
      (by decide) (by decide) (by decide) 0 1 2 (by decide) (by decide) (by decide) hFit6
      (hFitBase.of_le (by omega)))
    with x1 ⟨hx1Cfg, hx1Base, hx1Tbl, hx1Len, hx1Mem⟩
  rw [Nat.add_zero, hc0] at hx1Base
  rw [hc1] at hx1Tbl
  rw [hc2] at hx1Len
  wram_call (BitFrame.Loop.exec pinsBit) renamed
    ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective 10 _))
    [hx1Base, hx1Tbl, hx1Len, hx1Mem, hPinsLen, hFit6.of_le (by decide : 1 ≤ 6), hFitBase,
      hBitTblSep, hBitTbl]
    with y1 ⟨⟨hy1Mem, -, -⟩, hy1Frame⟩
  · refine ⟨by rw [hPinsLen],
      (hy1Frame _ fun q => (Fin.castAdd_ne_natAdd _ _).symm).trans hx1Cfg, ?_⟩
    rw [hPinsLen] at hy1Mem
    simpa only [Data.comap_mem, Data.comap_regs, hx1Base, hx1Mem] using hy1Mem
  · exact fun addrBit _ hmemPin => by
      simpa only [Data.comap_regs, Data.comap_mem, hx1Base, hx1Mem] using
        And.intro (TorusEntryInput.bit_mem_pins hBelow hmemPin).1 (hMem addrBit)
  · exact fun _ _ hmemPin =>
      hFitBase.of_le (by have := (TorusEntryInput.bit_mem_pins hBelow hmemPin).2; omega)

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
  rcases hStored with ⟨_, _, _, hc3, hc4, hc5, _⟩
  obtain ⟨y1a, hy1a, hy1aCfg, hy1aBase, hy1aTbl, hy1aLen, hy1aMem⟩ :=
    exec_load3_cartier y1 cfgPtr hCfgReg (fun q => Fin.natAdd 10 (Fin.castAdd rPipe q))
      ((Fin.natAdd_injective _ 10).comp (Fin.castAdd_injective 11 rPipe))
      GuessFrame.Loop.base GuessFrame.Loop.ptr GuessFrame.Loop.remaining (by decide) (by decide)
      (by decide) 3 4 5 (by decide) (by decide) (by decide) hFit6 (hFitEnd.of_le (by omega))
  rw [hc3] at hy1aBase
  rw [hc4] at hy1aTbl
  rw [hc5, hGuessLen] at hy1aLen
  obtain ⟨hGuessLaw0, hGuessDepth0⟩ := GuessFrame.Loop.law_and_depth pinsGuess
    (y1a.comap (cartierBankGuess rPipe)) hy1aLen (hFit6.of_le (by decide)) (hy1aBase ▸ hFitEnd)
    (by simpa only [Data.comap_regs, hy1aTbl, hy1aBase] using hTblSep)
    (by simpa only [Data.comap_regs, Data.comap_mem, hy1aTbl, hy1aMem] using hGuessTbl)
  have hMemLawEq : GuessFrame.memoryLaw pinsGuess
      (Function.update y1a.mem (y1a.regs (cartierBankGuess rPipe GuessFrame.Loop.base))
        pinsGuess.length)
      (y1a.regs (cartierBankGuess rPipe GuessFrame.Loop.base) + 1) = ν.map frame := by
    rw [hy1aBase, hy1aMem,
      GuessFrame.memoryLaw_eq_map_installPrefix 11 _ _ _ (fun s hs => .inl (hRead s hs).1)]
  have hGuessRen : ExecRandLaw w (GuessFrame.Loop.code.rename (cartierBankGuess rPipe)) y1a
      (fun y2 => y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr)
      (14 * pinsGuess.length + 8) R (·.mem) (ν.map frame) := by
    refine ((hGuessLaw0.congr_law hMemLawEq).withSupport.rename cartierBankGuess_inj).mono
      ?_ le_rfl (by omega)
    rintro y2 ⟨u, ⟨_, hsup⟩, rfl⟩
    exact ⟨hsup, (Data.extend_regs_of_forall_ne u y1a (cartierCfgReg rPipe)
      fun _ => (Fin.castAdd_ne_natAdd _ _).symm).trans hy1aCfg⟩
  exact ⟨(ExecRandLaw.seq_det hy1a hGuessRen).mono (fun _ h => h) (by omega) le_rfl,
    atDepth_seq_det hy1a hGuessRen.execRandWithin
      (hChoiceLen ▸ hGuessLaw0.execRandWithin.atDepth_rename cartierBankGuess_inj hGuessDepth0)⟩

private theorem exec_cartierStage23 {rPipe w R : ℕ}
    (pipeCode : Code .exact rPipe) (pipeCfgReg pipeOut : Fin rPipe)
    (TPipe sd se U : ℕ → ℕ)
    (hPipe : ∀ (a : PublicTorusEntry) w start cfg (x : Data rPipe),
      let n := (encPublicTorusEntry a).length
      let S := entryReservation n (sd n) (U n) (se (U n))
      let input := (encPublicTorusEntry a).map Bool.toNat
      Fits w (start + S) → Fits w (cfg + 5) →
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
  have hFitCfg : Fits w (cfgPtr + 6) := hFitEnd.of_le (by dsimp only [res, entryReservation]; omega)
  obtain ⟨hStage2, hStage2Depth⟩ :=
    exec_cartierStage2 pinsGuess cfgPtr cfg y1 hCfgReg hStored hGuessLen hChoiceLen
      hGuessTbl hRead (by omega) (by omega) hFit6
      (hFitEnd.of_le (by dsimp only [res, entryReservation]; omega))
  let Bits := Fin (GuessFrame.choiceCount pinsGuess) → Fin 2
  let frame (bits : Bits) := ScratchInput.installPrefix y1.mem
    ((Data.init (GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem) : Data 11).mem)
    cfg.guessBase (n + 1)
  let ν := PMF.uniformOfFintype Bits
  let eqvBits := Equiv.arrowCongr (finCongr hChoiceLen) (Equiv.refl (Fin 2))
  obtain ⟨acceptMem, hAccept⟩ := (Function.factorsThrough_iff _).mp
    ((GuessFrame.install_injective 11 pinsGuess y1.mem cfg.guessBase).factorsThrough
      fun bits => (entry (eqvBits bits)).raw.accepts)
  have hStage3 (y2 : Data (cartierR rPipe))
      (hy2 : y2.mem ∈ (ν.map frame).support ∧ y2.regs (cartierCfgReg rPipe) = cfgPtr) :
      ExecRandLaw w (cartierStage3 pipeCode pipeCfgReg) y2
        (fun y3 => ∀ z, z < cfg.bitBase ∨ cfg.guessBase + res ≤ z → y3.mem z = x0.mem z)
        (3 + TPipe n) 0 (fun y3 => decide (y3.regs (cartierBankPipe rPipe pipeOut) = 1))
        (PMF.pure (acceptMem y2.mem)) := by
    obtain ⟨bits, _, hmemEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy2.1
    have hy2Below (z : ℕ) (hz : z < cfg.guessBase) : y2.mem z = y1.mem z :=
      hmemEq ▸ ScratchInput.installPrefix_outside (by omega)
    have hn' : (encPublicTorusEntry (entry (eqvBits bits))).length = n := by
      simpa only [GuessFrame.length_wordsOfPins, List.length_map] using
        (congrArg List.length (hWords bits)).symm
    have hExec3 : ∃ y3, ExecWithin w (cartierStage3 pipeCode pipeCfgReg) y2 y3 (3 + TPipe n) ∧
        y3.regs (cartierBankPipe rPipe pipeOut) = (entry (eqvBits bits)).raw.accepts.toNat ∧
        ∀ z, z < cfg.guessBase ∨ cfg.guessBase + res ≤ z → y3.mem z = y2.mem z := by
      have pipe : PipeCfgStored y2.mem cfg.pipeCfg cfg.guessBase n (sd n) (U n) (se (U n)) := by
        simpa (disch := omega) only [PipeCfgStored, hy2Below] using hPipeCfg
      rw [← hn'] at pipe
      wram_exec [cartierStage3, loadOffset, cartierCfg_ne_tmp, hFit6, hy2.2 ▸ hFitCfg]
      wram_call (fun z => hPipe (entry (eqvBits bits)) w cfg.guessBase cfg.pipeCfg z
        (hn' ▸ hFitEnd) (hFitEnd.of_le (by dsimp only [res, entryReservation]; omega))) renamed
        ((Fin.natAdd_injective _ 2).comp
          ((Fin.natAdd_injective (11 + rPipe) 10).comp (Fin.natAdd_injective rPipe 11)))
        [hy2.2, hy2Below (cfgPtr + 6) (by omega), hStored.2.2.2.2.2.2,
          pipe.1, pipe.2.1, pipe.2.2.1, pipe.2.2.2.1, pipe.2.2.2.2.1, pipe.2.2.2.2.2]
        with y3 ⟨⟨hy3Out, _, hy3Frame⟩, _⟩
      · exact ⟨by rw [hn']; omega, hy3Out, by simpa only [hn', Data.set_mem] using hy3Frame⟩
      · exact fun q hq => by
          rw [hn'] at hq
          simpa only [Data.comap_mem, Data.set_mem, ← hmemEq, frame, eqvBits, hWords,
            Nat.succ_eq_add_one, Data.init] using
            ScratchInput.installPrefix_read (Nat.lt_succ_of_le hq)
    obtain ⟨y3, hRun3, hy3Out, hy3Frame⟩ := hExec3
    refine (ExecRandLaw.of_execWithin hRun3 fun z hz => ?_).congr_law (congrArg PMF.pure ?_)
    · have hRes : n + 1 ≤ res := by
        dsimp only [res, entryReservation]
        omega
      rw [hy3Frame z (by omega), ← hmemEq]
      dsimp only [frame]
      rw [ScratchInput.installPrefix_outside (by omega)]
      exact hY1Out z (by omega)
    · have hAcc : acceptMem (frame bits) = (entry (eqvBits bits)).raw.accepts :=
        congrFun hAccept.symm bits
      rw [hy3Out, ← hmemEq, hAcc]
      cases (entry (eqvBits bits)).raw.accepts <;> rfl
  have hPush : (ν.map frame).bind (fun mem => PMF.pure (acceptMem mem)) =
      (PMF.uniformOfFintype (Fin R → Fin 2)).map (fun bits => (entry bits).raw.accepts) := by
    rw [PMF.bind_map, ← PMF.uniformOfFintype_map_equiv eqvBits, PMF.map_comp]
    exact congrArg ν.map hAccept.symm
  exact ⟨((hStage2.seq hStage3).mono (R' := R) (fun _ h => h) le_rfl (by omega)).congr_law hPush,
    by
      simpa only [Nat.add_zero] using hStage2.execRandWithin.atDepth_seq hStage2Depth
        (fun y2 hy2 => (hStage3 y2 hy2).execRandWithin)
        (fun y2 hy2 => (hStage3 y2 hy2).execRandWithin.atDepth_zero)⟩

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
    exact ⟨by simpa only [hGuessBase, bitLen, TorusEntryInput.span, Nat.add_assoc] using hu, by
      rw [hy1Mem, TorusEntryInput.install_pins]
      exact ready z hz⟩
  have hChoiceLen : GuessFrame.choiceCount pinsGuess = R :=
    addr.choiceCount_layout axis fixed b (Nat.clog 2 p)
  let entry := addr.entry axis fixed b (Nat.clog 2 p) read
  have hWordsOfPins (bits : Fin (GuessFrame.choiceCount pinsGuess) → Fin 2) :
      GuessFrame.wordsOfPins pinsGuess (List.ofFn bits) y1.mem =
        (encPublicTorusEntry (entry ((Equiv.arrowCongr (finCongr hChoiceLen)
          (Equiv.refl (Fin 2))) bits))).map Bool.toNat := by
    let eqvBits := Equiv.arrowCongr (finCongr hChoiceLen) (Equiv.refl (Fin 2))
    let v : ℕ ⊕ TorusDrawBit c b (Nat.clog 2 p) → Bool := Sum.elim read
      (fun s => decide (((eqvBits bits) ((torusDrawOrder c b (Nat.clog 2 p)).symm s)).val = 1))
    rw [List.ofFn_congr hChoiceLen bits]
    change GuessFrame.wordsOfPins pinsGuess (List.ofFn (eqvBits bits)) y1.mem = _
    rw [← addr.choices_layout axis fixed b (Nat.clog 2 p) v
      (eqvBits bits) (fun q => by simp only [v, Sum.elim_inr, Equiv.symm_apply_apply])]
    apply (addr.layout axis b (Nat.clog 2 p)).wordsOfPins_eq_of_mem
    rintro (addrP | _) hl
    · exact (hy1Read addrP (List.mem_map.mpr ⟨.inl (.inl addrP), hl, rfl⟩)).2
    · trivial
  obtain ⟨hLaw23, hDepth23⟩ :=
    exec_cartierStage23 pipeCode pipeCfgReg pipeOut TPipe sd se U hPipe pinsGuess entry cfgPtr cfg
      x y1 hy1Cfg (hStored.of_agree fun q _ hq => hy1Out q (Or.inl (by omega)))
      hGuessLen hChoiceLen
      (fun q hq => by
        rw [hy1Out _ (Or.inl (by omega)), hy1Out _ (Or.inl (by omega))]
        exact hGuessTbl q hq)
      (by simpa (disch := omega) only [PipeCfgStored, hy1Out] using hPipeCfg)
      (fun s hs => ⟨(hy1Read s hs).1, (hy1Read s hs).2 ▸ Bool.toNat_le _⟩)
      hWordsOfPins hy1Out (by omega) hCfgSep hGuessTblSep hPipeSep hFit6 hFitEnd
  exact ⟨_, ExecRandLaw.seq_det hStage1 hLaw23,
    atDepth_seq_det hStage1 hLaw23.execRandWithin hDepth23,
    addr.accept_mass axes B u S H W V g i j μ circuit read hI hM hCode hReads⟩

end FixedCartierEntry

end Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

end

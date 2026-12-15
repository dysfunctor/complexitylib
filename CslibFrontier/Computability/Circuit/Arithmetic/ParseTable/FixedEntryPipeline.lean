/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed-before-`n` native torus entry pipeline

`EntryPipeline.exists_publicTorusEntry_pipeline` already uses fixed-before-`n` `decode` and
`evaluate` blocks, only injecting six layout numbers `(start, d, sd, raw, e, se)` as `.const`
immediates. This module loads those six parameters from six consecutive memory words
`[cfg, cfg + 5]` pointed to by a single register `cfgReg`, yielding one single exact-basis block
`code : Code .exact r` fixed before `n`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Turing.MultiTapeTM

/-- Load the word at `mem (cfgReg + offset)` into `dst`, using scratch register `tmp`. -/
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
  let x1 := x.set tmp offset
  let x2 := x1.set tmp (x.regs cfgReg + offset)
  let x3 := x2.set dst (x.mem (x.regs cfgReg + offset))
  have e1 : ExecWithin (B := .exact) w (.op (.const tmp offset)) x x1 1 := ExecWithin.const hof
  have e2 : ExecWithin (B := .exact) w (.op (.exactBin .add tmp cfgReg tmp)) x1 x2 1 :=
    ExecWithin.op (by
      rw [Op.eval_exactBin,
        show x1.regs cfgReg = x.regs cfgReg by simp [x1, Function.update_of_ne hne],
        show x1.regs tmp = offset by simp [x1]]
      simp only [BinOp.evalExact, Option.bind_some]
      exact Data.put_of_fits hsum)
  have e3 : ExecWithin (B := .exact) w (.op (.load dst tmp)) x2 x3 1 := by
    have htmp : x2.regs tmp = x.regs cfgReg + offset := by simp [x2]
    have hmem : x2.mem = x.mem := rfl
    have h := ExecWithin.load (B := .exact) (w := w) (x := x2) (d := dst) (a := tmp)
    simpa only [x3, htmp, hmem] using h
  refine ⟨e1.seq (e2.seq e3), by simp, ?_, rfl⟩
  intro i hit hid
  simp [Function.update_of_ne hid, Function.update_of_ne hit]

/-- Load two words from `[cfg + off0, cfg + off1]` into registers `r0, r1`. -/
private def load2 {r : ℕ} (cfgReg tmp r0 r1 : Fin r) (off0 off1 : ℕ) : Code .exact r :=
  (loadOffset cfgReg tmp r0 off0).seq (loadOffset cfgReg tmp r1 off1)

/-- Load three words from `[cfg + off0, cfg + off1, cfg + off2]` into registers `r0, r1, r2`. -/
private def load3 {r : ℕ} (cfgReg tmp r0 r1 r2 : Fin r) (off0 off1 off2 : ℕ) : Code .exact r :=
  (load2 cfgReg tmp r0 r1 off0 off1).seq (loadOffset cfgReg tmp r2 off2)

private theorem exec_load2 {r w : ℕ} (x : Data r) (cfgReg tmp r0 r1 : Fin r) (off0 off1 : ℕ)
    (hct : cfgReg ≠ tmp) (hc0 : cfgReg ≠ r0) (hc1 : cfgReg ≠ r1)
    (ht0 : tmp ≠ r0) (h01 : r0 ≠ r1)
    (ho0 : Fits w off0) (ho1 : Fits w off1)
    (hs0 : Fits w (x.regs cfgReg + off0)) (hs1 : Fits w (x.regs cfgReg + off1)) :
    ∃ y, ExecWithin w (load2 cfgReg tmp r0 r1 off0 off1) x y 6 ∧
      y.regs cfgReg = x.regs cfgReg ∧
      y.regs r0 = x.mem (x.regs cfgReg + off0) ∧
      y.regs r1 = x.mem (x.regs cfgReg + off1) ∧
      y.mem = x.mem := by
  obtain ⟨e1, hr0, hpres1, hm1⟩ := exec_loadOffset x cfgReg tmp r0 off0 hct ho0 hs0
  set y1 := ((x.set tmp off0).set tmp (x.regs cfgReg + off0)).set r0 (x.mem (x.regs cfgReg + off0))
  have hcEq : y1.regs cfgReg = x.regs cfgReg := hpres1 cfgReg hct hc0
  obtain ⟨e2, hr1, hpres2, hm2⟩ :=
    exec_loadOffset y1 cfgReg tmp r1 off1 hct ho1 (hcEq ▸ hs1)
  refine ⟨_, e1.seq e2, ?_, ?_, ?_, hm2.trans hm1⟩
  · exact (hpres2 cfgReg hct hc1).trans hcEq
  · exact (hpres2 r0 ht0.symm h01).trans hr0
  · rw [hr1, hcEq, hm1]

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
  obtain ⟨y1, e1, hcEq, hr0, hr1, hm1⟩ :=
    exec_load2 x cfgReg tmp r0 r1 off0 off1 hct hc0 hc1 ht0 h01 ho0 ho1 hs0 hs1
  obtain ⟨e2, hr2, hpres2, hm2⟩ :=
    exec_loadOffset y1 cfgReg tmp r2 off2 hct ho2 (hcEq ▸ hs2)
  refine ⟨_, e1.seq e2, ?_, ?_, ?_, ?_, hm2.trans hm1⟩
  · exact (hpres2 cfgReg hct hc2).trans hcEq
  · exact (hpres2 r0 ht0.symm h02).trans hr0
  · exact (hpres2 r1 ht1.symm h12).trans hr1
  · rw [hr2, hcEq, hm1]

/-- **Single fixed-before-`n` native torus entry pipeline.** One exact-basis program
`code : Code .exact r` (independent of `start` and `n`) loads the six reservation parameters
`[start, d, sd n, raw, e, se (U n)]` from memory `[cfg, cfg + 5]` pointed to by `cfgReg` and
evaluates any `PublicTorusEntry`, preserving all caller memory outside `[start, start + S)`. -/
theorem exists_fixed_publicTorusEntry_pipeline :
    ∃ (r : ℕ) (code : Code .exact r) (cfgReg out : Fin r) (T sd se U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded se ∧
      PolynomiallyBounded U ∧
      ∀ (a : PublicTorusEntry) w start cfg (x : Data r),
        let n := (encPublicTorusEntry a).length
        let S := entryReservation n (sd n) (U n) (se (U n))
        let input := (encPublicTorusEntry a).map Bool.toNat
        Fits w (start + S) → Fits w (cfg + 5) → Fits w 5 →
        (cfg + 5 < start ∨ start + S ≤ cfg) →
        x.regs cfgReg = cfg →
        x.mem cfg = start →
        x.mem (cfg + 1) = entryDecodeBase start n →
        x.mem (cfg + 2) = sd n →
        x.mem (cfg + 3) = entryRawBase start n (sd n) →
        x.mem (cfg + 4) = entryEvalBase start n (sd n) (U n) →
        x.mem (cfg + 5) = se (U n) →
        (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w code x y (T n) ∧ y.regs out = a.raw.accepts.toNat ∧
          (encRawTorusEntry a.raw).length ≤ U n ∧
          ∀ j, j < start ∨ start + S ≤ j → y.mem j = x.mem j := by
  obtain ⟨rd, re, decode, evaluate, out, td, sd, te, se, U, htd, hsd, hte, hse, hU, run⟩ :=
    exists_publicTorusEntry_stages
  let D := rd + 2 + 9
  let E := re + 2 + 8
  let r := 2 + (8 + (D + E))
  let cfgReg : Fin r := Fin.castAdd (8 + (D + E)) 0
  let tmpReg : Fin r := Fin.castAdd (8 + (D + E)) 1
  let bankI : Fin 8 → Fin r := fun j => Fin.natAdd 2 (Fin.castAdd (D + E) j)
  let bankD : Fin D → Fin r := fun j => Fin.natAdd 2 (Fin.natAdd 8 (Fin.castAdd E j))
  let bankE : Fin E → Fin r := fun j => Fin.natAdd 2 (Fin.natAdd 8 (Fin.natAdd D j))
  let dBase := OutputFrame.tapeBank rd ExactMemoryWindow.base
  let dDest := OutputFrame.exportBank rd OutputFrame.dst
  let eSource := torusInstallerBank re ScratchInput.source
  let eDest := torusInstallerBank re ScratchInput.dest
  let eSize := torusInstallerBank re ScratchInput.size
  let T (n : ℕ) := (9 + (9 * sd n + 5)) + ((6 + td n) + (9 + (9 * se (U n) + 6 + te (U n))))
  let code : Code .exact r :=
    ((load3 cfgReg tmpReg (bankI ScratchInput.source) (bankI ScratchInput.dest)
        (bankI ScratchInput.size) 0 1 2).seq (ScratchInput.program.rename bankI)).seq
      ((((load2 cfgReg tmpReg (bankD dBase) (bankD dDest) 1 3).seq (decode.rename bankD)).seq
        ((load3 cfgReg tmpReg (bankE eSource) (bankE eDest) (bankE eSize) 3 4 5).seq
          (evaluate.rename bankE))))
  refine ⟨r, code, cfgReg, bankE out, T, sd, se, U, by unfold T; fun_prop, hsd, hse, hU, ?_⟩
  intro a w start cfg x n S input hfit hcfgFit h5 hcfgSep hcfgReg
    hc0 hc1 hc2 hc3 hc4 hc5 hin
  obtain ⟨_, _, hlen, installed, decoded, installedFrame, decodedFrame, install, fill, calcEntry⟩ :=
    run a w start x.mem hfit hin
  have outside (k : ℕ) (hk : k ≤ 5) : cfg + k < start ∨ start + S ≤ cfg + k := by omega
  have hbankI : Function.Injective bankI :=
    (Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective 8 _)
  have hbankD : Function.Injective bankD :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (D + E) 8).comp (Fin.castAdd_injective D E))
  have hbankE : Function.Injective bankE :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (D + E) 8).comp (Fin.natAdd_injective E D))
  have hct : cfgReg ≠ tmpReg := (Fin.castAdd_injective 2 _).ne (by decide)
  -- Every worker bank follows the two configuration registers.
  have separate (i : Fin 2) (j : Fin (8 + (D + E))) :
      Fin.castAdd _ i ≠ Fin.natAdd 2 j :=
    ne_of_lt (show i.val < 2 + j.val from i.isLt.trans_le (Nat.le_add_right ..))
  -- Stage 1: load (start, d, sd n) and run ScratchInput.program
  obtain ⟨x1, hx1, hx1Cfg, hx1S, hx1D, hx1N, hx1Mem⟩ :=
    exec_load3 x cfgReg tmpReg (bankI ScratchInput.source) (bankI ScratchInput.dest)
      (bankI ScratchInput.size) 0 1 2 hct (separate 0 _) (separate 0 _) (separate 0 _)
      (separate 1 _) (separate 1 _)
      (hbankI.ne (by decide)) (hbankI.ne (by decide)) (hbankI.ne (by decide))
      (h5.of_le (by decide)) (h5.of_le (by decide)) (h5.of_le (by decide))
      (hcfgReg ▸ hcfgFit.of_le (by omega)) (hcfgReg ▸ hcfgFit.of_le (by omega))
      (hcfgReg ▸ hcfgFit.of_le (by omega))
  rw [hcfgReg, Nat.add_zero, hc0] at hx1S
  rw [hcfgReg, hc1] at hx1D
  rw [hcfgReg, hc2] at hx1N
  rw [hcfgReg] at hx1Cfg
  obtain ⟨y, hy, hym, hyPres⟩ := ExecWithin.rename_post hbankI
    (install (x1.comap bankI) hx1Mem hx1S hx1D hx1N)
  have hyCfg : y.regs cfgReg = cfg := by
    rw [hyPres cfgReg (fun j => (separate 0 _).symm), hx1Cfg]
  have hyCfgMem (k : ℕ) (hk : k ≤ 5) : y.mem (cfg + k) = x.mem (cfg + k) :=
    installedFrame _ hym _ (outside k hk)
  -- Stage 2: load (d, raw) and run decode
  have hdNe : dBase ≠ dDest := fun h => by
    have hh : rd = rd + 2 + 1 := congrArg Fin.val h; omega
  obtain ⟨y1, hy1, hy1Cfg, hy1Base, hy1Dest, hy1Mem⟩ :=
    exec_load2 y cfgReg tmpReg (bankD dBase) (bankD dDest) 1 3
      hct (separate 0 _) (separate 0 _) (separate 1 _) (hbankD.ne hdNe)
      (h5.of_le (by decide)) (h5.of_le (by decide))
      (hyCfg ▸ hcfgFit.of_le (by omega)) (hyCfg ▸ hcfgFit.of_le (by omega))
  rw [hyCfg, hyCfgMem 1 (by decide), hc1] at hy1Base
  rw [hyCfg, hyCfgMem 3 (by decide), hc3] at hy1Dest
  rw [hyCfg] at hy1Cfg
  have ready : installed (y1.comap bankD).mem := hy1Mem.symm ▸ (show installed y.mem from hym)
  obtain ⟨v, hv, hvm, hvPres⟩ := ExecWithin.rename_post hbankD
    (fill (y1.comap bankD) ready hy1Base hy1Dest)
  have hvCfg : v.regs cfgReg = cfg := by
    rw [hvPres cfgReg (fun j => (separate 0 _).symm), hy1Cfg]
  have hvCfgMem (k : ℕ) (hk : k ≤ 5) : v.mem (cfg + k) = x.mem (cfg + k) :=
    decodedFrame _ hvm _ (outside k hk)
  -- Stage 3: load (raw, e, se (U n)) and run evaluate
  have hEbank : Function.Injective (bankE ∘ torusInstallerBank re) :=
    hbankE.comp (Fin.natAdd_injective 8 _)
  obtain ⟨v1, hv1, _, hv1S, hv1D, hv1N, hv1Mem⟩ :=
    exec_load3 v cfgReg tmpReg (bankE eSource) (bankE eDest) (bankE eSize) 3 4 5
      hct (separate 0 _) (separate 0 _) (separate 0 _) (separate 1 _) (separate 1 _)
      (hEbank.ne (by decide)) (hEbank.ne (by decide)) (hEbank.ne (by decide))
      (h5.of_le (by decide)) (h5.of_le (by decide)) h5
      (hvCfg ▸ hcfgFit.of_le (by omega)) (hvCfg ▸ hcfgFit.of_le (by omega))
      (hvCfg ▸ hcfgFit)
  rw [hvCfg, hvCfgMem 3 (by decide), hc3] at hv1S
  rw [hvCfg, hvCfgMem 4 (by decide), hc4] at hv1D
  rw [hvCfg, hvCfgMem 5 (by decide), hc5] at hv1N
  have ready' : decoded (v1.comap bankE).mem := hv1Mem.symm ▸ (show decoded v.mem from hvm)
  obtain ⟨q, hq, ⟨hout, frame⟩, _⟩ := ExecWithin.rename_post hbankE
    (calcEntry (v1.comap bankE) ready' hv1S hv1D hv1N)
  exact ⟨q, (hx1.seq hy).seq ((hy1.seq hv).seq (hv1.seq hq)), hout, hlen, frame⟩

end Cslib.Circuits.Arithmetic.ParseTable

end

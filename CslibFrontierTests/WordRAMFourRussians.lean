/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.FourRussians.AlgoReduce
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildPrefix
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic

/-!
# Four-Russians Compilation, Backend, and Whole-Algorithm Reduction Tests

Covers `extendBitOps` per-op caps, `prefixIndex`, `StorageBackend.wordAligned` equations +
`Tabulatable.ofStep` initialization triples, `LookupEmitter.wordAligned`, non-vacuous execution
checks for `compileCode`, `compileCodeReloc`, `buildPrefixTableCode`, and
`buildBankCode`, `AlgoReduce` regression witnesses for `clipData`, `projMixed`, `capMixedCode`,
`elimMixed_execBounded_of_lowering`, `elimMixed_execCodeDist_of_lowering`, and
`elimMixed_execBounded`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMFourRussians

open Cslib
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.FourRussians Cslib.Probability
open Cslib.DataStructure Cslib.DataStructure.Memory

/-! ## Concrete `extendBitOps` and `prefixIndex` -/

private def oneOps : Fin 1 → BitOp := ![popcountBitOp]
private def oneCaps? : Fin 1 → Option ℕ := fun _ => some 1

example : prefixIndex 0 0 = 1 := rfl
example : prefixIndex 2 3 = 7 := rfl
example : prefixIndex 2 3 ≠ prefixIndex 3 3 := by decide
example : ¬(extendBitOps .standard oneOps oneCaps?).ReadsWidth (.inr (0 : Fin 1)) := by
  simp [extendBitOps]

/-! ## `StorageBackend.wordAligned` equations and `Tabulatable.ofStep` -/

private abbrev concreteLayout : TableLayout := ⟨0, 2, 2, 16⟩
private abbrev concreteMem : Memory.State := ⟨fun _ => 0, 10⟩

private theorem concreteMem_wf : Memory.WellFormed 16 concreteMem :=
  ⟨by decide, fun _ => by simp⟩

example : StorageBackend.wordAligned.words 4 2 16 = 4 := by simp
example : StorageBackend.wordAligned.lookupCost = 1 ∧ StorageBackend.wordAligned.writeCost = 1 := by
  simp
example : StorageBackend.wordAligned.read concreteLayout
    (StorageBackend.wordAligned.write concreteLayout concreteMem.mem 1 3) 1 = 3 := by
  simp [concreteLayout]

private def trivialConstTable (S : StorageBackend)
    (hone : ∀ x s, 1 ≤ memoryCost (S.writeProg x) s) :
    Tabulatable S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
      (fun _ => 2 * (0 + S.writeCost)) (fun _ _ => 1)
      (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2) :=
  Tabulatable.ofStep S (WordEncoding.encode (α := Unit)) (fun _ => 2) (fun _ => 2)
    (fun _ => 0) (fun _ _ => 1)
    (fun _ L fr => L.Ok S.toStorageOps fr ∧ L.numEntries = 2 ∧ L.entryBits = 2)
    (fun h => h) (fun _ _ => by decide) (fun _ => pure 1) hone
    (by
      realize
      obtain ⟨hw, hv, _, _⟩ := h
      rw [← hw]
      exact (by decide : 1 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos (by
        have h1 := hv.1.2.1
        have h2 := hv.2.2
        omega)))
    (fun hwf _ _ hprev => Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hprev⟩)

example : Memory.FramedTriple 16 concreteMem
    (do
      (trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
      StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
    3 (StorageBackend.wordAligned.region concreteLayout)
    fun r t => r = 1 ∧ t.frontier = 10 := by
  have hok : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps concreteMem.frontier := by
    simp [concreteLayout]
  have htriple : Memory.FramedTriple 16 concreteMem
      (do
        (trivialConstTable StorageBackend.wordAligned
          StorageBackend.wordAligned_one_le_writeMem).initProg ((), concreteLayout)
        StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
      (2 * (0 + StorageBackend.wordAligned.writeCost) + StorageBackend.wordAligned.lookupCost)
      (StorageBackend.wordAligned.region concreteLayout)
      fun r t => r = 1 ∧ t.frontier = 10 := by
    refine Memory.FramedTriple.bind_same
      (((trivialConstTable StorageBackend.wordAligned
        StorageBackend.wordAligned_one_le_writeMem).triple_init concreteMem_wf
          ⟨hok, rfl, rfl⟩).mono le_rfl ?_)
    intro _ t ⟨hfr, _, hrep⟩
    have hok' : concreteLayout.Ok StorageBackend.wordAligned.toStorageOps t.frontier := hfr ▸ hok
    have hlk : Memory.FramedTriple 16 t (StorageBackend.wordAligned.lookupProg (concreteLayout, 1))
        StorageBackend.wordAligned.lookupCost ∅ fun r u => r = 1 ∧ u = t :=
      (StorageBackend.wordAligned.triple_lookup hok' (by decide)).mono le_rfl
        fun _ _ ⟨hr, ht⟩ => ⟨hr.trans (hrep 1 (by decide)), ht⟩
    exact (hlk.frame_mono (Set.empty_subset _)).mono le_rfl
      fun r _ ⟨hr, hu⟩ => ⟨hr, hu ▸ hfr⟩
  simpa using htriple

/-! ## Non-vacuous `LookupEmitter.wordAligned`, `compileCode`, and relocated checks -/

private abbrev oneLayout : TableLayout := ⟨0, 4, 1, 8⟩

private abbrev oneBank : TableBank StorageBackend.wordAligned 1 :=
  ⟨![oneLayout], ![1], oneOps, 4⟩

private def oneTabMem : ℕ → ℕ
  | 3 => 1
  | _ => 0

private theorem oneBank_ok : oneBank.Ok 8 := by
  refine ⟨by decide, fun i => ?_⟩
  fin_cases i
  exact ⟨rfl, ⟨by decide, by decide, by simp⟩, by decide, by decide⟩

private theorem oneTabMem_bounded (a : ℕ) : Fits 8 (oneTabMem a) := by
  unfold oneTabMem
  split <;> decide

private theorem oneBank_rep (mem : ℕ → ℕ) (h : ∀ a < 4, mem a = oneTabMem a) :
    oneBank.Rep mem := by
  intro i k x hk
  fin_cases i
  have hk01 : k = 0 ∨ k = 1 := by
    have : k ≤ 1 := hk
    omega
  rcases hk01 with rfl | rfl <;> fin_cases x <;>
    · rw [StorageBackend.wordAligned_read]
      dsimp only [oneLayout, prefixIndex]
      norm_num only
      rw [h _ (by decide)]
      decide

private theorem oneBank_region_lt (a : ℕ) (ha : a ∈ oneBank.region) : 0 ≤ a ∧ a < 4 := by
  simp only [TableBank.region, Set.mem_iUnion, StorageOps.region, Set.mem_Ico,
    StorageBackend.wordAligned_words] at ha
  obtain ⟨w, ha0, ha4⟩ := ha
  fin_cases w
  exact ⟨ha0, ha4⟩

private theorem oneBank_hcaps (i : Fin 1) :
    ∃ cap, oneCaps? i = some cap ∧ cap ≤ oneBank.caps i := by
  fin_cases i
  exact ⟨1, rfl, le_rfl⟩

example :
    let c : Code (extendBitOps .standard oneOps oneCaps?) 3 :=
      .op (.alu (.inr (0 : Fin 1)) 0 ![1, 2])
    let x : Data 3 := ⟨![0, 1, 1], oneTabMem⟩
    let y := x.set 0 1
    let x' := embedData (Fin.append oneBank.env (fun _ => 0)) x
    let y' := embedData (Fin.append oneBank.env (fun _ => 0)) y
    LookupEmitter.wordAligned.nScr = 1 ∧ LookupEmitter.wordAligned.cost = 5 ∧
      ¬(compileCode LookupEmitter.wordAligned 1 c).ReadsWidth ∧
      ExecWithin 8 (compileCode LookupEmitter.wordAligned 1 c) x' y'
        (max 1 (LookupEmitter.wordAligned.cost + LookupEmitter.wordAligned.nScr) * 1) ∧
      y'.regs (Fin.castAdd _ 0) = 1 ∧ y'.regs (Fin.castAdd _ 0) ≠ x.regs 0 := by
  intro c x y x' y'
  have hp : popcountBitOp 1 1 = 1 := by decide
  have hf : Fits 8 1 := by decide
  have hev : Op.eval 8 (.alu (.inr (0 : Fin 1)) 0 ![1, 2] :
      Op (extendBitOps .standard oneOps oneCaps?) 3) x = some y := by
    simp only [Op.eval, extendBitOps, oneOps, oneCaps?, Data.put, x]
    norm_num [Option.bind]
    exact ⟨by simpa [hp] using hf, by simp [hp, y, x]⟩
  have ht : TraceExec 8 c x y 1 [] := by
    simpa [c, Op.probes] using TraceExec.op hev
  have hrep : oneBank.Rep x.mem := oneBank_rep _ fun _ _ => rfl
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, oneTabMem_bounded⟩
  have he := compileCode_traceExec LookupEmitter.wordAligned oneBank rfl oneBank_hcaps
    oneBank_ok hrep hx ht (fun _ h => absurd h (by simp [Probe.writes]))
  refine ⟨LookupEmitter.wordAligned_nScr, LookupEmitter.wordAligned_cost,
    compileCode_not_readsWidth _ _ _ id, he, ?_, ?_⟩ <;>
    simp [y', y, Data.set, x]

example :
    let E := LookupEmitter.wordAligned
    let c : Code (extendBitOps .standard oneOps oneCaps?) 2 := .op (.load 0 1)
    let x : Data 2 := ⟨![0, 0], fun a => if a = 0 then 42 else 0⟩
    let y := x.set 0 42
    ExecBounded 8 10 (compileCodeReloc E 1 c) (relocEmb E oneBank 0 4 oneTabMem x)
      (relocEmb E oneBank 0 4 oneTabMem y) (max 5 (E.cost + max 1 E.nScr) * 1) ∧
      (relocEmb E oneBank 0 4 oneTabMem y).regs (Fin.castAdd _ 0) = 42 ∧
      (relocEmb E oneBank 0 4 oneTabMem y).mem 4 = 42 := by
  intro E c x y
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide,
    fun a => by
      dsimp only [x]
      split_ifs <;> decide⟩
  have he : ExecBounded 8 1 c x y 1 := by
    simpa [y, x] using ExecBounded.load (B := extendBitOps .standard oneOps oneCaps?)
      (w := 8) (L := 1) (d := 0) (a := 1) (x := x) (by decide)
  have hr := compileCodeReloc_execBounded (L' := 10) (base := 0) (len := 4) E oneBank rfl
    oneBank_hcaps oneBank_ok oneTabMem (oneBank_rep _ fun _ _ => rfl)
    (fun a _ _ => oneTabMem_bounded a) (by decide)
    oneBank_region_lt (by decide) (by decide) (by decide) hx he
  refine ⟨hr, ?_, ?_⟩
  · simp [y, Data.set]
  · simp [memInsert, y, Data.set, x]

example {S : StorageBackend} (E : LookupEmitter S) {q r : ℕ} (bank : TableBank S q)
    (base len : ℕ) (tabMem : ℕ → ℕ) (x : Data r) (v : Fin (4 * q + 1))
    (j : Fin (max 1 E.nScr)) :
    let d : Data (r + (4 * q + 3 + max 1 E.nScr)) :=
      ⟨Fin.append x.regs
          (Fin.append (Fin.append (m := 4 * q + 1) (n := 2) bank.env ![base, len]) (fun _ => 0)),
        memInsert base len tabMem x.mem⟩
    d = relocEmb E bank base len tabMem x ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.castAdd 2 v))) = bank.env v ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (0 : Fin 2)))) =
        base ∧
      (relocEmb E bank base len tabMem x).regs
        (Fin.natAdd r (Fin.castAdd (max 1 E.nScr) (Fin.natAdd (4 * q + 1) (1 : Fin 2)))) =
        len ∧
      (relocEmb E bank base len tabMem x).regs (Fin.natAdd r (Fin.natAdd (4 * q + 3) j)) = 0 := by
  intro d
  refine ⟨Data.ext (funext (Fin.addCases (fun i => by simp [d]) (fun u => by simp [d])))
      (by simp [d]),
    by simp, by simp, by simp, by simp⟩

/-! ## `buildPrefixTableCode` -/

private def doubleMemProg : Program .standard 2 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.bin .add 1 1 1), .halt 1]

private theorem doubleMemProg_eval (k : ℕ) (x : Fin (2 ^ k)) (hk : k ≤ 1) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) doubleMemProg (.init [k, x.val]) (2 * x.val) t := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> fin_cases x <;>
    exact ⟨4, by decide, Executes.of_run (fuel := 4) (by
      simp [run, WordRAM.step, WordRAM.State.init, Data.init, doubleMemProg, Op.eval, Op.bin,
        StandardOp.eval, BinOp.eval, Data.put, Data.set, Fits])⟩

example :
    let x : Data 18 :=
      { regs := fun i =>
          if i.val = 5 then 32
          else if i.val = 6 then 7
          else if i.val = 7 then 60
          else if i.val = 8 then 1
          else 0
        mem := fun a => if 32 ≤ a ∧ a < 48 then 0 else if a = 60 then 99 else a + 1 }
    (∃ y, ExecBounded 6 64 (buildPrefixTableCode doubleMemProg 2) x y 3948 ∧
        y.mem 60 = 0 ∧ y.mem 61 = 0 ∧ y.mem 62 = 0 ∧ y.mem 63 = 2 ∧
        y.mem 32 = 0 ∧ y.mem 33 = 0 ∧ y.mem 34 = 0 ∧ y.mem 35 = 0 ∧
        y.mem 10 = 11 ∧ y.mem 59 = 60 ∧ y.mem 64 = 65 ∧
        y.mem ≠ x.mem ∧ y.regs 5 = 32 ∧ y.regs 6 = 0 ∧ y.regs 7 = 60 ∧ y.regs 8 = 1) ∧
      ¬(buildPrefixTableCode doubleMemProg 2).ReadsWidth := by
  intro x
  have hnw : ¬doubleMemProg.ReadsWidth := by decide
  obtain ⟨y, hy, htab, hy60, hscr, hout, hr5, hr6, hr7, hr8⟩ :=
    buildPrefixTableCode_execBounded (r_p := 2) (w := 6) (L := 64)
      (tabBase := 60) (scrBase := 32) (kMax := 1) (cMax := 2)
      (f := fun _ x₀ => 2 * x₀.val) hnw (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inr (by decide))
      doubleMemProg_eval (x := x) rfl rfl rfl fun a ha1 ha2 => by
        simp [x, ha1, show a < 48 by omega]
  have hy61 : y.mem 61 = 0 := htab 0 ⟨0, by decide⟩ (by decide)
  have hy62 : y.mem 62 = 0 := htab 1 ⟨0, by decide⟩ (by decide)
  have hy63 : y.mem 63 = 2 := htab 1 ⟨1, by decide⟩ (by decide)
  refine ⟨⟨y, hy, hy60, hy61, hy62, hy63, hscr 32 le_rfl (by decide),
      hscr 33 (by decide) (by decide), hscr 34 (by decide) (by decide),
      hscr 35 (by decide) (by decide), hout 10 (by decide) (by decide),
      hout 59 (by decide) (by decide), hout 64 (by decide) (by decide), ?_,
      hr5, hr6, hr7, hr8⟩,
    buildPrefixTableCode_not_readsWidth 2 hnw⟩
  intro hmem
  have h60 := congrFun hmem 60
  rw [hy60] at h60
  exact absurd h60 (by decide)

/-! ## `buildBankCode` -/

private def incProg : Program .standard 3 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.const 2 1), .op (.bin .add 1 1 2), .halt 1]

private def storeDoubleProg : Program .standard 3 :=
  [.op (.const 0 2), .op (.load 1 0), .op (.const 2 3), .op (.store 2 1),
    .op (.bin .add 1 1 1), .halt 1]

private theorem incProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      Executes (3 * (k + 1)) incProg (.init [k, x.val]) (x.val + 1) t := by
  have h8 : 8 ≤ 2 ^ (3 * (k + 1)) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : Fits (3 * (k + 1)) 1 := by simp [Fits]
  have h2 : Fits (3 * (k + 1)) 2 := by
    simp [Fits]
    omega
  have hx1 : Fits (3 * (k + 1)) (x.val + 1) := by
    simp only [Fits]
    have hlt : 2 ^ k < 2 ^ (3 * (k + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  refine ⟨5, by omega, Executes.of_run (fuel := 5) ?_⟩
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, incProg, Op.eval, Op.bin,
    StandardOp.eval, BinOp.eval, Data.put, Data.set, Option.bind, Option.getD, Function.update,
    h1, h2, hx1]

private theorem storeDoubleProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (3 * (k + 1)),
      Executes (3 * (k + 1)) storeDoubleProg (.init [k, x.val]) (2 * x.val) t := by
  have h8 : 8 ≤ 2 ^ (3 * (k + 1)) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Fits (3 * (k + 1)) 2 := by
    simp [Fits]
    omega
  have h3 : Fits (3 * (k + 1)) 3 := by
    simp [Fits]
    omega
  have h2x : Fits (3 * (k + 1)) (x.val + x.val) := by
    simp only [Fits]
    calc x.val + x.val = 2 * x.val := (Nat.two_mul x.val).symm
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 ^ (3 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨6, by omega, Executes.of_run (fuel := 6) ?_⟩
  rw [Nat.two_mul]
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, storeDoubleProg, Op.eval, Op.bin,
    StandardOp.eval, BinOp.eval, Data.put, Data.set, Data.write, Option.bind, Option.getD,
    Function.update, h2, h3, h2x]

private def zeroProg : Program .standard 2 :=
  [.op (.const 0 0), .halt 0]

private theorem zeroProg_eval (k : ℕ) (x : Fin (2 ^ k)) :
    ∃ t ≤ 2 ^ (2 * (k + 1)),
      Executes (2 * (k + 1)) zeroProg (.init [k, x.val]) 0 t := by
  have h4 : 4 ≤ 2 ^ (2 * (k + 1)) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨2, by omega, Executes.of_run (fuel := 2) ?_⟩
  simp [run, WordRAM.step, WordRAM.State.init, Data.init, zeroProg, Op.eval, Data.put,
    Data.set, Fits]

private def tightBankSpec : BankSpec 1 where
  cMax := 2
  hc2 := by decide
  rSplit := 1
  w₀ := 2
  hr1 := by decide
  hrw := by decide
  isCompat := ![true]
  slack := ![0]
  hsl := fun t => by
    fin_cases t
    decide
  subOps := fun _ _ _ => 0
  nRegs := fun _ => 2
  prog := fun _ => zeroProg
  hnw := fun _ => by decide
  hrun := fun _ k x => zeroProg_eval k x

example : (tightBankSpec.bank 0 4 1 0).Ok 4 :=
  tightBankSpec.bank_ok 0 4 1 0 (by decide) fun t => by
    fin_cases t
    decide

private def testBankSpec : BankSpec 2 where
  cMax := 3
  hc2 := by decide
  rSplit := 2
  w₀ := 3
  hr1 := by decide
  hrw := by decide
  isCompat := ![true, false]
  slack := ![0, 1]
  hsl := fun t => by fin_cases t <;> decide
  subOps := fun t _ x => if t.val = 0 then x.val + 1 else 2 * x.val
  nRegs := fun _ => 3
  prog := fun t => if t.val = 0 then incProg else storeDoubleProg
  hnw := fun t => by fin_cases t <;> decide
  hrun := fun t k x => by
    fin_cases t
    · simpa using incProg_eval k x
    · simpa using storeDoubleProg_eval k x

example :
    let env : Fin (4 * 2 + 1) → Fin 33 := fun u => ⟨u.val, by omega⟩
    let scr : Fin testBankSpec.buildScr → Fin 33 := fun j => ⟨13 + j.val, by
      have hj := j.isLt
      have hs : testBankSpec.buildScr = 19 := by decide
      omega⟩
    let x : Data 33 :=
      { regs := fun i =>
          if i.val = 9 then 10
          else if i.val = 10 then 0
          else if i.val = 11 then 2
          else if i.val = 12 then 10
          else if i.val = 32 then 55
          else 0
        mem := fun a => if 20 ≤ a ∧ a < 532 then 0 else 77 }
    (testBankSpec.bank 10 10 0 2).Ok 10 ∧
    (∃ y, ExecBounded 10 (10 + testBankSpec.extraWords 0 2)
        (buildBankCode testBankSpec env 9 10 11 12 scr) x y
        (testBankSpec.buildTime 0 2) ∧
      y.regs ∘ env = (testBankSpec.bank 10 10 0 2).env ∧
      (testBankSpec.bank 10 10 0 2).Rep y.mem ∧
      y.mem 11 = 1 ∧ y.mem 13 = 0 ∧ y.mem 15 = 2 ∧ y.mem 19 = 6 ∧
      y.mem 20 = 0 ∧ y.mem 21 = 0 ∧ y.mem 22 = 0 ∧ y.mem 23 = 0 ∧ y.mem 531 = 0 ∧
      y.mem 9 = 77 ∧ y.mem 532 = 77 ∧ y.mem ≠ x.mem ∧
      y.regs 9 = 10 ∧ y.regs 10 = 0 ∧ y.regs 11 = 2 ∧ y.regs 12 = 10 ∧ y.regs 32 = 55) ∧
    ¬(buildBankCode testBankSpec env 9 10 11 12 scr).ReadsWidth := by
  intro env scr x
  have hok : (testBankSpec.bank 10 10 0 2).Ok 10 :=
    testBankSpec.bank_ok 10 10 0 2 (by decide) (fun t => by fin_cases t <;> decide)
  have hlt9 : ∀ u, (env u).val < 9 := fun u => u.isLt
  have hge13 : ∀ j, 13 ≤ (scr j).val := fun j => Nat.le_add_right 13 j.val
  have hlt32 : ∀ j, (scr j).val < 32 := fun j => by
    have := j.isLt
    have : testBankSpec.buildScr = 19 := by decide
    dsimp [scr]
    omega
  have hdis_u : ∀ u (r : Fin 33), 9 ≤ r.val → env u ≠ r := fun u r hr =>
    Fin.ne_of_val_ne (Nat.ne_of_lt ((hlt9 u).trans_le hr))
  have hdis_j : ∀ j (r : Fin 33), r.val < 13 → scr j ≠ r := fun j r hr =>
    Fin.ne_of_val_ne (Nat.ne_of_gt (lt_of_lt_of_le hr (hge13 j)))
  obtain ⟨y, hy, henv, hrep, hzero, hout, h9, h10, h11, h12, hpres⟩ :=
    buildBankCode_execBounded testBankSpec env 9 10 11 12 scr (w := 10) (tabBase := 10)
      (Lc := 0) (Lf := 2) (by decide) (by decide)
      (fun t => by fin_cases t <;> decide)
      (fun a b h => Fin.ext (by simpa [env] using Fin.val_eq_of_eq h))
      (fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      (fun u j => hdis_u u (scr j) (Nat.le_trans (by decide) (hge13 j)))
      (fun u => ⟨hdis_u u 9 (by decide), hdis_u u 10 (by decide),
        hdis_u u 11 (by decide), hdis_u u 12 (by decide)⟩)
      (fun j => ⟨hdis_j j 9 (by decide), hdis_j j 10 (by decide),
        hdis_j j 11 (by decide), hdis_j j 12 (by decide)⟩)
      (x := x) rfl rfl rfl rfl (fun a ha1 ha2 => by
        have htw : testBankSpec.tableWords 0 2 = 10 := by decide
        have hew : testBankSpec.extraWords 0 2 = 522 := by decide
        dsimp only [x]
        simp [show 20 ≤ a by omega, show a < 532 by omega])
  have readAt : ∀ t k (x₀ : Fin (2 ^ k)), k ≤ testBankSpec.cap 0 2 t →
      y.mem (10 + testBankSpec.tableOffset 0 2 t + prefixIndex k x₀.val) =
        testBankSpec.subOps t k x₀ := fun t k x₀ hk => by
    simpa [BankSpec.bank, StorageBackend.wordAligned_read] using hrep t k x₀ hk
  have hy11 : y.mem 11 = 1 := by
    simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
      readAt 0 0 ⟨0, by decide⟩ (by decide)
  exact ⟨hok, ⟨y, hy, henv, hrep, hy11,
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 0 ⟨0, by decide⟩ (by decide),
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 1 ⟨1, by decide⟩ (by decide),
      by simpa [testBankSpec, BankSpec.tableOffset, BankSpec.cap, prefixIndex] using
        readAt 1 2 ⟨3, by decide⟩ (by decide),
      hzero 20 (by decide) (by decide), hzero 21 (by decide) (by decide),
      hzero 22 (by decide) (by decide), hzero 23 (by decide) (by decide),
      hzero 531 (by decide) (by decide), hout 9 (Or.inl (by decide)),
      hout 532 (Or.inr (by decide)),
      fun hmem => absurd (hy11.symm.trans (congrFun hmem 11)) (by decide),
      h9, h10, h11, h12,
      hpres 32 (fun u => hdis_u u 32 (by decide))
        (fun j => Fin.ne_of_val_ne (Nat.ne_of_lt (hlt32 j)))⟩,
    buildBankCode_not_readsWidth testBankSpec env 9 10 11 12 scr⟩

/-! ## `AlgoReduce` Regression Witnesses -/

/-- Verifies `clipData` and `projMixed` enforce word-boundedness and memory clipping above `M`. -/
theorem test_algoReduce_clip_proj :
    let x : Data 2 := ⟨![5, 11], fun _ => 42⟩
    let d : Data (2 + (4 + 3)) :=
      { regs := fun i => if i.val = 0 then 5 else if i.val = 1 then 11 else 99
        mem := fun a => if a < 2 then 42 else 17 }
    ((clipData 2 x).Bounded 8 ∧ ∀ a, 2 ≤ a → (clipData 2 x).mem a = 0) ∧
      (clipData 2 x).mem 1 = 42 ∧ (clipData 2 x).mem 2 = 0 ∧
      clipData 2 x ≠ x ∧ projMixed 2 d = clipData 2 x := by
  intro x d
  refine ⟨⟨⟨fun i => by fin_cases i <;> decide, fun a => by
      dsimp only [clipData, x]
      split_ifs <;> decide⟩, fun a ha => by
      dsimp only [clipData]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)⟩, rfl, rfl,
    fun h => absurd (congrFun (congrArg Data.mem h) 2) (by decide),
    Data.ext (funext fun i => by fin_cases i <;> rfl) (funext fun a => by
      dsimp only [projMixed, clipData, d, x]
      split_ifs <;> rfl)⟩

private abbrev arZeroFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 0]
  friendly := Fin.elim0
  compat_ok i := by
    fin_cases i
    exact ⟨2, le_rfl, 2, zeroProg, by decide, zeroProg_eval⟩
  friendly_ok j := j.elim0

private abbrev arZeroLowering :
    MixedLowering arZeroFamily StorageBackend.wordAligned ((1 : ℝ) / 2) where
  aMax := 1
  qTab := 1
  cMax := 2
  nScr := 0
  K := 1
  w₀ := 2
  rSplit := 1
  subOps := ![fun _ _ => 0]
  isCompat := ![true]
  slack := ![0]
  subCap := fun Lc _ _ => Lc
  emitOp := fun _ _ _ _ dst _ => .op (.const dst 0)
  one_le_aMax := le_rfl
  two_le_cMax := le_rfl
  one_le_K := le_rfl
  one_le_rSplit := le_rfl
  rSplit_lt_w₀ := by decide
  slack_lt_w₀ := Fin.forall_fin_one.mpr (by decide)
  subCap_eq := fun _ _ => Fin.forall_fin_one.mpr rfl
  cMax_subCap_lt := fun _ _ _ _ _ h => h
  subOps_compatible := Fin.forall_fin_one.mpr ⟨le_rfl, 2, zeroProg, by decide, zeroProg_eval⟩
  size_bound := ⟨8, fun Lc Lf => by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, one_mul]
    have hnat : 2 ^ (Lc + 1) * 2 ^ (2 * (Lc + 1)) = 8 * 2 ^ ((2 + 1) * Lc) := by
      rw [show 8 = 2 ^ 3 by decide, ← pow_add, ← pow_add]
      congr 1
      omega
    have hcast : ((2 ^ (Lc + 1) * 2 ^ (2 * (Lc + 1)) : ℕ) : ℝ) =
        (8 : ℝ) * (2 : ℝ) ^ ((2 + 1) * Lc) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Lf) := by positivity
    linarith⟩
  not_readsWidth := fun _ _ _ _ _ _ h => h
  execBounded := fun _ _ i _ _ dst _ d _ _ _ _ _ _ _ _ _ _ hev =>
    ⟨d.set dst 0, ExecBounded.const (Nat.two_pow_pos _), rfl, by
      fin_cases i
      have h01 : (0 : ℕ) < 1 := Nat.zero_lt_one
      simp only [arZeroFamily, MixedOpFamily.toBasis, extendBitOps, Fin.addCases, h01,
        ↓reduceDIte] at hev
      split_ifs at hev
      cases hev
      rw [Data.set_regs, Function.update_self]
      rfl,
      fun reg hne _ => by simp only [Data.set_regs, Function.update_of_ne hne]⟩

private def arZeroData (rAux w : ℕ) : Data (2 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 5 else if i.val = 1 then 0 else if i.val = 2 then 1
    else if i.val = 3 then 1 else if i.val = 4 then 2 else if i.val = 5 then w else 0
  mem a := if a = 0 then 7 else if a = 1 then 9 else 0

private def arZeroX : Data 2 :=
  ⟨![5, 0], fun a => if a = 0 then 7 else if a = 1 then 9 else 0⟩

private def arZeroCode : Code (arZeroFamily.toBasis .standard none none) 2 :=
  .op (.alu (.inr (0 : Fin (1 + 0))) 0 ![1, 1])

private theorem arZero_setup {rAux w : ℕ} (hw : 16 ≤ w) :
    (arZeroData rAux w).Bounded w ∧
      ExecBounded w 2 (capMixedCode 1 1 arZeroCode) arZeroX (arZeroX.set 0 0) 1 ∧
      ∀ a, 2 ≤ a → (arZeroData rAux w).mem a = 0 := by
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos ((by decide : 4 ≤ 16).trans hw))
  have hargs : arZeroX.regs ∘ ![1, 1] = ![0, 0] := funext fun i => by fin_cases i <;> rfl
  refine ⟨⟨fun i => by
    dsimp only [arZeroData]
    split_ifs <;> first | exact Nat.lt_two_pow_self | exact hlt16 _ (by decide), fun a => by
    dsimp only [arZeroData]
    split_ifs <;> exact hlt16 _ (by decide)⟩,
    .alu (B := arZeroFamily.toBasis .standard (some 1) (some 1)) (by
      simp only [arZeroFamily, MixedOpFamily.toBasis, extendBitOps, hargs]
      decide) (Nat.two_pow_pos w), fun a ha => by
    dsimp only [arZeroData]
    exact (ite_eq_right_iff.mpr fun h0 => absurd h0 (by omega)).trans
      (ite_eq_right_iff.mpr fun h1 => absurd h1 (by omega))⟩

/-- Exercises `elimMixed_execBounded_of_lowering` with `zeroProg`, checking `¬compiled.ReadsWidth`,
register write `5 ↦ 0`, memory preservation at addresses `0` and `1`, and `y' ≠ d`. -/
theorem test_algoReduce_execBounded_of_lowering :
    ∃ (rAux wMin K' : ℕ) (extra build : ℕ → ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧
      let w := max (max 16 wMin) (2 + extra 1 1 + 1)
      let d := arZeroData rAux w
      ∃ y', ExecBounded w (2 + extra 1 1) compiled d y' (K' * 1 + build 1 1) ∧
        y'.regs (Fin.castAdd (4 + rAux) 0) = 0 ∧ y'.mem 0 = 7 ∧ y'.mem 1 = 9 ∧ y' ≠ d := by
  obtain ⟨rAux, wMin, K', _, extra, build, compiled, hnw, _, _, hrun⟩ :=
    elimMixed_execBounded_of_lowering arZeroFamily arZeroCode arZeroLowering
  let w := max (max 16 wMin) (2 + extra 1 1 + 1)
  have hw16 : 16 ≤ w := (le_max_left 16 wMin).trans (le_max_left _ _)
  obtain ⟨hdb, hex, hge⟩ := arZero_setup (rAux := rAux) hw16
  obtain ⟨y', hy', hyr, hym⟩ := hrun (x := arZeroX) (d := arZeroData rAux w)
    (max_le ((by decide : 1 * 1 ≤ 16).trans hw16) ((le_max_right 16 wMin).trans (le_max_left _ _)))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge hex
  have hy0 : y'.regs (Fin.castAdd (4 + rAux) 0) = 0 := hyr 0
  refine ⟨rAux, wMin, K', extra, build, compiled, hnw id, y', hy', hy0,
    hym 0 (by decide), hym 1 (by decide), fun heq => absurd
      (hy0.symm.trans (congrArg (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 0)) heq))
      (show (0 : ℕ) ≠ 5 by decide)⟩

/-- Non-vacuous `r = 2` witness for `elimMixed_execCodeDist_of_lowering` using an explicit `opOk`
filter and memory-preserving invariant `Inv`. -/
theorem test_algoReduce_execCodeDist :
    ∃ (rAux wMin K' : ℕ) (extra build : ℕ → ℕ → ℕ) (compiled : Code .standard (2 + (4 + rAux))),
      let w := max (max 16 wMin) (2 + extra 1 1 + 1)
      ∃ μ', ExecCodeDist w compiled (arZeroData rAux w) μ' (K' * (1 : ENNReal) + build 1 1) ∧
        μ'.map (projMixed 2) = PMF.pure (arZeroX.set 0 0) ∧ arZeroX.set 0 0 ≠ arZeroX := by
  obtain ⟨rAux, wMin, K', _, extra, build, compiled, _, _, _, hrun⟩ :=
    elimMixed_execCodeDist_of_lowering arZeroFamily arZeroCode arZeroLowering
  have hw16 : 16 ≤ max (max 16 wMin) (2 + extra 1 1 + 1) :=
    (le_max_left 16 wMin).trans (le_max_left _ _)
  obtain ⟨hdb, hex, hge⟩ := arZero_setup (rAux := rAux) hw16
  obtain ⟨μ', hμ', hproj, _⟩ := hrun (fun z => z.mem 0 = 7 ∧ ∀ a, 2 ≤ a → z.mem a = 0)
    (max_le ((by decide : 1 * 1 ≤ 16).trans hw16) ((le_max_right 16 wMin).trans (le_max_left _ _)))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) hge hge ⟨rfl, hge⟩
    (fun _ _ _ _ hz _ => hz) (· = .alu (.inr (0 : Fin (1 + 0))) 0 ![1, 1]) rfl (by
      rintro _ rfl z y hz hev
      have ⟨_, _, hv⟩ : ∃ v, (arZeroFamily.toBasis .standard (some 1) (some 1)).interp _ (.inr 0)
          (z.regs ∘ ![1, 1]) = some v ∧ Data.put _ z 0 v = some y := Option.bind_eq_some_iff.mp hev
      dsimp only [Data.put] at hv
      split_ifs at hv
      cases hv
      exact ⟨trivial, hz⟩)
    (ExecCodeDist.of_execWithin hex.toExecWithin)
  exact ⟨rAux, wMin, K', extra, build, compiled, μ', by simpa only [Nat.cast_one] using hμ', hproj,
    fun h => absurd (congrFun (congrArg Data.regs h) 0) (by decide)⟩

private abbrev arMixedFamily : MixedOpFamily where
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

private def arMixedCode : Code (arMixedFamily.toBasis .standard none none) 3 :=
  .seq (.op (.alu (.inr (1 : Fin (1 + 1))) 2 ![0, 1]))
    (.seq (.op (.alu (.inr (0 : Fin (1 + 1))) 0 ![0, 1]))
      (.op (.alu (.inl (.bin .add)) 2 ![2, 0])))

private def arMixedData (rAux w : ℕ) : Data (3 + (4 + rAux)) where
  regs i :=
    if i.val = 0 then 4 else if i.val = 1 then 13 else if i.val = 2 then 0
    else if i.val = 3 then 4 else if i.val = 4 then 4 else if i.val = 5 then 1
    else if i.val = 6 then w else 0
  mem a := if a = 0 then 7 else 0

/-- Exercises `elimMixed_execBounded` on `countZerosBitOp` + `popcountBitOp`, checking
`¬compiled.ReadsWidth`, `popcount(4, 13) + countZeros(4, 13) = 4`, sentinel `y'.mem 0 = 7`, and
`y' ≠ d`. -/
theorem test_algoReduce_execBounded_mixed :
    ∃ (rAux aMax cMax wMin K : ℕ) (extra build : ℕ → ℕ → ℕ)
      (compiled : Code .standard (3 + (4 + rAux))),
      ¬compiled.ReadsWidth ∧ cMax + 1 ≤ wMin ∧
      let w := max (max 16 (max (aMax * 4) wMin)) (1 + extra 4 4 + 1)
      let d := arMixedData rAux w
      ∃ y', ExecBounded w (1 + extra 4 4) compiled d y' (K * 3 + build 4 4) ∧
        y'.regs (Fin.castAdd (4 + rAux) 2) = 4 ∧ y'.mem 0 = 7 ∧ y' ≠ d := by
  let B := arMixedFamily.toBasis .standard (some 4) (some 4)
  obtain ⟨rAux, aMax, cMax, wMin, K, _, extra, build, compiled, hnw, hwMin, _, hrun⟩ :=
    elimMixed_execBounded arMixedFamily arMixedCode (by norm_num : (0 : ℝ) < 1 / 2)
  let w := max (max 16 (max (aMax * 4) wMin)) (1 + extra 4 4 + 1)
  let x : Data 3 := ⟨![4, 13, 0], fun a => if a = 0 then 7 else 0⟩
  let d1 : Data 3 := x.set 2 3
  let d2 : Data 3 := d1.set 0 1
  have hw4 : 4 ≤ w :=
    (by decide : 4 ≤ 16).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlt16 : ∀ n < 16, Fits w n := fun n hn =>
    lt_of_lt_of_le hn (Nat.pow_le_pow_right two_pos hw4)
  have hdb : (arMixedData rAux w).Bounded w := ⟨fun i => by
    dsimp only [arMixedData]
    split_ifs <;> first | exact Nat.lt_two_pow_self | exact hlt16 _ (by decide), fun a => by
    dsimp only [arMixedData]
    split_ifs <;> exact hlt16 _ (by decide)⟩
  have ha1 : x.regs ∘ ![0, 1] = ![4, 13] := funext fun i => by fin_cases i <;> rfl
  have ha0 : d1.regs ∘ ![0, 1] = ![4, 13] := funext fun i => by fin_cases i <;> rfl
  have ha2 : d2.regs ∘ ![2, 0] = ![3, 1] := funext fun i => by fin_cases i <;> rfl
  have h1 : ExecBounded (B := B) w 1 (.op (.alu (.inr (1 : Fin 2)) 2 ![0, 1])) x d1 1 :=
    .alu (v := 3) (by
      simp only [B, arMixedFamily, MixedOpFamily.toBasis, extendBitOps, ha1]
      decide) (hlt16 3 (by decide))
  have h0 : ExecBounded (B := B) w 1 (.op (.alu (.inr (0 : Fin 2)) 0 ![0, 1])) d1 d2 1 :=
    .alu (v := 1) (by
      simp only [B, arMixedFamily, MixedOpFamily.toBasis, extendBitOps, ha0]
      decide) (hlt16 1 (by decide))
  have h2 : ExecBounded (B := B) w 1 (.op (.alu (.inl (.bin .add)) 2 ![2, 0])) d2 (d2.set 2 4) 1 :=
    .alu (v := 4) (congrArg (StandardOp.eval w (.bin .add)) ha2) (hlt16 4 (by decide))
  obtain ⟨y', hy', hyr, hym⟩ := hrun (x := x) (d := arMixedData rAux w)
    ((le_max_right _ _).trans (le_max_left _ _))
    ((Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans Nat.lt_two_pow_self.le)) hdb
    (fun i => by fin_cases i <;> rfl) rfl rfl rfl rfl (fun _ _ => rfl) (fun a ha => by
      dsimp only [arMixedData]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)) (h1.seq (h0.seq h2))
  have hy2 : y'.regs (Fin.castAdd (4 + rAux) 2) = 4 := hyr 2
  refine ⟨rAux, aMax, cMax, wMin, K, extra, build, compiled,
    hnw (fun h => by rcases h with h | h | h <;> first | exact h | cases h), hwMin, y', hy', hy2,
    hym 0 (by decide), fun heq => absurd
      (hy2.symm.trans (congrArg (fun z : Data _ => z.regs (Fin.castAdd (4 + rAux) 2)) heq))
      (show (4 : ℕ) ≠ 0 by decide)⟩

end CslibFrontierTests.WordRAMFourRussians

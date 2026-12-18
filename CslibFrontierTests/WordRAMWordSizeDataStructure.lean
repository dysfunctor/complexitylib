/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.WordRAM.WordSizeRand

set_option linter.privateModule false

/-!
# Witness Tests for Word-RAM Data-Structure Word-Size Adjustment

Plain-`module` instantiation checks (without `import all`) covering growing (`w₁ = 2`, `w₂ = 4`,
`C = 1`) and shrinking non-integer ratio (`w₁ = 5`, `w₂ = 3`, `C = 2`) regimes across both
`Basis.standard` (`isExact = false`) and `Basis.exact` (`isExact = true`):

* Fixed-memory `DynamicCertificate`, `initBidirData_rep`, `adjustDynamicCertificate_bound`,
  `adjustDynamicCertificate_amortized` (with nonzero potential and nonempty `inRegs`), and
  growing/shrinking chaining via `adjustAndReduceDynamicCertificate`.
* Fixed-memory deterministic `StateTransitionImpl` with genuine uniformity witnesses (a single
  compiled `SubroutineCode` quantified over `(w₁, w₂, base)` across both growing and shrinking
  regimes, width-rule elimination via `StateTransitionImpl.bindLastInitParam` (both before and
  after `.toStandard`) and 5-register `adjustAndReduceStateTransitionWithWidthRule`, 6-register
  `adjustAndReduceStateTransition`, nonempty `initParams` and `inRegs`, and `.toStandard`).
* Fixed-memory randomized `StateTransitionImpl` (including genuine `(w₁, w₂, base)` uniformity,
  width-rule `Randomized.StateTransitionImpl.bindLastInitParam`, non-dyadic `ProbComp.unifFin 2`
  draws with nonempty `initParams` and `inRegs`), `ObliviousSequenceImpl` (uniform in
  `(w₁, w₂, base)` with a nontrivial uniform-coin transcript `Contract`, width-rule
  `Randomized.ObliviousSequenceImpl.bindLastInitParam`, and an unguarded total decoder exercised
  via `saturatingDecode`), and growing/shrinking chaining via `adjustAndReduceRandStateTransition`,
  `adjustAndReduceRandStateTransitionWithWidthRule`, `adjustAndReduceObliviousSequence`, and
  `adjustAndReduceObliviousSequenceWithWidthRule`, plus shrinking-regime `Code.loopUntil`
  (`ExecCodeDistBounded.loopUntil_iter`) and unbounded Las Vegas
  `ExecCodeDistBounded.loop_geometric` retry-loop lifting through
  `wrapRandBidirBody_execCodeDistBounded`, `adjustRandStateTransition`, and
  `adjustObliviousSequence`.
-/

namespace CslibFrontierTests.WordRAMWordSizeDataStructure

open Cslib Cslib.WordRAM Cslib.WordRAM.WordSize Cslib.WordRAM.RegisterReduce
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.WordRAM.WordSize
open Cslib.DataStructure.WordRAM.RegisterReduce
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState StepOutcome SeqOutcome)
open scoped ENNReal

private theorem fits_of_lt_four {w v : ℕ} (hw : 2 ≤ w) (hv : v < 4) : Fits w v :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega : 0 < 2) hw)

/-! ## 1. Fixed-Memory `DynamicCertificate` and Register-Reduce Chaining -/

private abbrev bitSpec : StateTransitionSpec.{0, 0, 0} where
  State := ℕ
  Op := PUnit
  Result _ := ℕ
  valid s _ := s < 2
  step s _ s' a := s' = s ∧ a = s

private def threeRegDyn : DynamicProgram bitSpec 3 .standard where
  code := .seq (.op (.const 0 1)) (.seq (.op (.store 0 1)) (.op (.load 2 0)))
  output := 2
  input _ := false
  encode _ _ := 0
  resultBank _ := 2
  resultType _ := .nat
  resultType_eq _ := rfl

private theorem threeRegDyn_exec {w₁ s : ℕ} (hw₁ : 2 ≤ w₁) (_hs : s < 2) {x : Data 3}
    (h1 : x.regs 1 = s) :
    let y := ((x.set 0 1).write 1 s).set 2 s
    ExecBoundedExact w₁ 2 threeRegDyn.code (threeRegDyn.prepare .unit x) y 3 := by
  have hprep : threeRegDyn.prepare .unit x = x := by
    ext q
    · simp [DynamicProgram.prepare, threeRegDyn]
    · rfl
  rw [hprep]
  have e1 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.const 0 1)) x (x.set 0 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.store 0 1)) (x.set 0 1)
      ((x.set 0 1).write 1 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, Data.set, h1])
  have e3 : ExecBoundedExact (B := .standard) w₁ 2 (.op (.load 2 0))
      ((x.set 0 1).write 1 s) (((x.set 0 1).write 1 s).set 2 s) 1 :=
    .op (by simp [Op.BoundedAccess, Data.write, Data.set]) (by simp [Op.eval])
  exact e1.seq (e2.seq e3)

private def threeRegDynCert (w₁ : ℕ) (hw₁ : 2 ≤ w₁) : DynamicCertificate threeRegDyn w₁ where
  rep s x := s < 2 ∧ x.Bounded w₁ ∧ x.regs 1 = s
  bounded hr := hr.2.1
  arguments_fit _ _ _ hq := by simp [threeRegDyn] at hq
  execute o hr _ := by
    cases o
    have he := threeRegDyn_exec hw₁ hr.1 hr.2.2
    refine ⟨_, _, _, _, he.toExec, ⟨rfl, rfl⟩, ?_, hr.1, he.toExec.bounded
      (threeRegDyn.prepare_bounded hr.2.1 fun _ h => by simp [threeRegDyn] at h),
      by simp [Data.set, hr.2.2]⟩
    simp only [DynamicProgram.decode, threeRegDyn, Data.set, ResultType.decode]
    rfl

private theorem threeRegDyn_bound (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    DataStructure.Bound (threeRegDynCert w₁ hw₁).impl
      DynamicProgram.OperationTrace.instructions (fun _ _ => 4) :=
  (threeRegDynCert w₁ hw₁).instruction_bound_const 4 fun o hr _ => by
    cases o
    exact ⟨_, 3, (threeRegDyn_exec hw₁ hr.1 hr.2.2).toExec, le_rfl⟩

private theorem threeRegDyn_out_cov (o : bitSpec.Op) (t : ℕ)
    (ht : t < (threeRegDyn.resultType o).words) :
    threeRegDyn.resultBank t ∈ ([2] : List (Fin 3)) := by
  cases o
  simp only [threeRegDyn, ResultType.words, Nat.lt_one_iff] at ht
  subst ht
  simp [threeRegDyn]

private theorem threeRegDyn_out_fit {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    {s : bitSpec.State} {x : Data 3} (o : bitSpec.Op) {y : Data 3} {n : ℕ}
    (hr : (threeRegDynCert w₁ hw₁).rep s x) (_ : bitSpec.valid s o)
    (hex : Exec w₁ threeRegDyn.code (threeRegDyn.prepare o x) y n)
    (i : Fin 3) (hi : i ∈ ([2] : List (Fin 3))) : Fits w₂ (y.regs i) := by
  cases o
  simp only [List.mem_singleton] at hi
  subst hi
  have hs : s < 2 := hr.1
  obtain ⟨rfl, _⟩ := hex.unique (threeRegDyn_exec hw₁ hs hr.2.2).toExec
  exact fits_of_lt_four hw₂ (by simp [Data.set]; omega)

private theorem threeRegDyn_access {w₁ : ℕ} (hw₁ : 2 ≤ w₁)
    {s : bitSpec.State} {x : Data 3} (o : bitSpec.Op) {y : Data 3} {n : ℕ}
    (hr : (threeRegDynCert w₁ hw₁).rep s x) (_ : bitSpec.valid s o)
    (hex : Exec w₁ threeRegDyn.code (threeRegDyn.prepare o x) y n) :
    ExecBoundedExact w₁ 2 threeRegDyn.code (threeRegDyn.prepare o x) y n := by
  cases o
  have hdet := threeRegDyn_exec hw₁ hr.1 hr.2.2
  obtain ⟨rfl, rfl⟩ := hex.unique hdet.toExec
  exact hdet

private abbrev mkAdjDyn (w₁ w₂ C : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : 1 + packedWords 2 w₁ w₂ ≤ 2 ^ w₂) :=
  adjustDynamicCertificate (C := C) (base := 1) (S := 2) (w₂ := w₂)
    (threeRegDynCert w₁ hw₁) [] [2] hw₂ hC hfit
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (fun _ => threeRegDyn_out_fit hw₁ hw₂) (threeRegDyn_access hw₁)

/-- Growing width (`w₁ = 2 → w₂ = 4`, `packedWords 2 2 4 = 1`) preserves `DynamicCertificate`,
initial state representation, and worst-case instruction `Bound`. -/
example :
    let cert' := mkAdjDyn 2 4 1 (by decide) (by decide) (by decide) (by decide)
    let x₀ : Data 3 := ⟨fun i => if i = 1 then 1 else 0, fun _ => 0⟩
    packedWords 2 2 4 = 1 ∧
      cert'.rep 1 (initBidirData 3 3 1 2 2 4 x₀ (fun _ => 0)) ∧
      DataStructure.Bound cert'.impl DynamicProgram.OperationTrace.instructions
        (fun _ _ => detStepFactor 1 2 4 (maxConstBits threeRegDyn.code) * 4 +
          (detBodyOverhead 3 1 2 4 + ioOverhead 3 0 1)) := by
  refine ⟨by decide, ?_, adjustDynamicCertificate_bound (P := threeRegDyn) (C := 1) (base := 1)
    (S := 2) (w₁ := 2) (w₂ := 4) (hin_fit_w₂ := fun _ {_} _ _ _ h => (Bool.false_ne_true h).elim)
    (hout_fit_w₂ := fun _ => threeRegDyn_out_fit (w₁ := 2) (w₂ := 4) (by decide) (by decide))
    (haccess := threeRegDyn_access (w₁ := 2) (by decide)) (threeRegDyn_bound 2 (by decide))⟩
  have hx₀ : Data.Bounded 2 (⟨fun i : Fin 3 => if i = 1 then 1 else 0, fun _ => 0⟩ : Data 3) :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 2⟩
  exact initBidirData_rep (by decide) (by decide) (by decide) (by decide) hx₀
    ⟨by decide, hx₀, rfl⟩ (fun _ => by decide)

/-- Shrinking non-integer width ratio (`w₁ = 5 → w₂ = 3`, `C = 2`, `packedWords 2 5 3 = 4`). -/
example :
    let cert' := mkAdjDyn 5 3 2 (by decide) (by decide) (by decide) (by decide)
    let x₀ : Data 3 := ⟨fun i => if i = 1 then 1 else 0, fun _ => 0⟩
    packedWords 2 5 3 = 4 ∧
      cert'.rep 1 (initBidirData 3 6 1 2 5 3 x₀ (fun _ => 0)) ∧
      DataStructure.Bound cert'.impl DynamicProgram.OperationTrace.instructions
        (fun _ _ => detStepFactor 2 5 3 (maxConstBits threeRegDyn.code) * 4 +
          (detBodyOverhead 3 2 5 3 + ioOverhead 6 0 1)) := by
  refine ⟨by decide, ?_, adjustDynamicCertificate_bound (P := threeRegDyn) (C := 2) (base := 1)
    (S := 2) (w₁ := 5) (w₂ := 3) (hin_fit_w₂ := fun _ {_} _ _ _ h => (Bool.false_ne_true h).elim)
    (hout_fit_w₂ := fun _ => threeRegDyn_out_fit (w₁ := 5) (w₂ := 3) (by decide) (by decide))
    (haccess := threeRegDyn_access (w₁ := 5) (by decide)) (threeRegDyn_bound 5 (by decide))⟩
  have hx₀ : Data.Bounded 5 (⟨fun i : Fin 3 => if i = 1 then 1 else 0, fun _ => 0⟩ : Data 3) :=
    ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 5⟩
  exact initBidirData_rep (by decide) (by decide) (by decide) (by decide) hx₀
    ⟨by decide, hx₀, rfl⟩ (fun _ => by decide)

/-- Combined growing (`w₁ = 8`, `w₂ = 10`, `C = 1`) and shrinking (`w₁ = 12`, `w₂ = 8`, `C = 2`)
word-size adjustment and register reduction on `threeRegDyn`, yielding `physRegs 0 1 = 3` physical
registers. -/
example :
    Nonempty (DynamicCertificate
      (reduceDynamicProgram exactAdditiveSimStandard false
        (dynamicProgramToStandard (adjustDynamicProgram false 1 threeRegDyn [] [2]))
        [] [lane 3 3 2]) 10) ∧
    Nonempty (DynamicCertificate
      (reduceDynamicProgram exactAdditiveSimStandard false
        (dynamicProgramToStandard (adjustDynamicProgram false 2 threeRegDyn [] [2]))
        [] [lane 3 6 2]) 8) ∧
    physRegs 0 1 = 3 :=
  ⟨⟨adjustAndReduceDynamicCertificate (C := 1) (base := 1) (S := 2) (w₂ := 10)
    (threeRegDynCert 8 (by decide)) [] [2] (by decide) (by decide) (by decide)
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (fun _ => threeRegDyn_out_fit (by decide) (by decide))
    (threeRegDyn_access (by decide)) false
    (FitsLayout.of_bound (by decide) (by decide) (by decide))⟩,
   ⟨adjustAndReduceDynamicCertificate (C := 2) (base := 1) (S := 2) (w₂ := 8)
    (threeRegDynCert 12 (by decide)) [] [2] (by decide) (by decide) (by decide)
    (fun _ h => by simp [threeRegDyn] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [threeRegDyn] at h)
    threeRegDyn_out_cov (fun _ => threeRegDyn_out_fit (by decide) (by decide))
    (threeRegDyn_access (by decide)) false
    (FitsLayout.of_bound (by decide) (by decide) (by decide))⟩, rfl⟩

private def copyInDyn : DynamicProgram bitSpec 3 .standard where
  code := .op (.copy 2 0)
  output := 2
  input i := i == 0
  encode _ _ := 1
  resultBank _ := 2
  resultType _ := .nat
  resultType_eq _ := rfl

private theorem copyInDyn_exec {w₁ : ℕ} (x : Data 3) :
    ExecBoundedExact (B := .standard) w₁ 1 copyInDyn.code (copyInDyn.prepare .unit x)
      ((copyInDyn.prepare .unit x).set 2 1) 1 :=
  .op trivial (by simp [Op.eval, DynamicProgram.prepare, copyInDyn])

private def copyInDynCert : DynamicCertificate copyInDyn 5 where
  rep s x := s = 1 ∧ x.Bounded 5
  bounded hr := hr.2
  arguments_fit _ _ _ _ := show Fits 5 1 by decide
  execute {_ x} o hr _ := by
    cases o
    have he := copyInDyn_exec (w₁ := 5) x
    refine ⟨_, 1, 1, 1, he.toExec, ⟨hr.1.symm, hr.1.symm⟩, ?_, rfl,
      he.toExec.bounded (copyInDyn.prepare_bounded hr.2 fun _ _ => show Fits 5 1 by decide)⟩
    simp only [DynamicProgram.decode, copyInDyn, Data.set, ResultType.decode]
    rfl

/-- Direct `adjustDynamicCertificate_amortized` instantiation with nonempty `inRegs = [0]` and
nonzero potential `fun s _ => s + 1`. -/
example :
    let cert' := adjustDynamicCertificate (C := 2) (base := 1) (S := 1) (w₂ := 3)
      copyInDynCert [0] [2] (by decide) (by decide) (by decide)
      (fun i h => by fin_cases i <;> simp [copyInDyn] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ {_} _ _ _ _ => show Fits 3 1 by decide)
      (fun o t ht => by
        cases o; simp only [copyInDyn, ResultType.words, Nat.lt_one_iff] at ht
        subst ht; exact List.mem_singleton.mpr rfl)
      (fun _ {_ x} o {_ _} _ _ hex i hi => by
        cases o; simp only [List.mem_singleton] at hi; subst hi
        obtain ⟨rfl, _⟩ := hex.unique (copyInDyn_exec (w₁ := 5) x).toExec
        exact fits_of_lt_four (by decide)
          (by simp only [Data.set_regs, Function.update_self]; decide))
      (fun {_ x} o {_ _} _ _ hex => by
        cases o; have hd := copyInDyn_exec (w₁ := 5) x
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec; exact hd)
    DataStructure.Amortized cert'.impl DynamicProgram.OperationTrace.instructions
      (fun s _ => detStepFactor 2 5 3 (maxConstBits copyInDyn.code) * (s + 1))
      (fun _ _ => detStepFactor 2 5 3 (maxConstBits copyInDyn.code) * 2 +
        (detBodyOverhead 3 2 5 3 + ioOverhead 6 1 1)) :=
  adjustDynamicCertificate_amortized (potential := fun s _ => s + 1) (charge := fun _ _ => 2)
    (fun _ _ _ _ _ => rfl) ⟨fun {s x o a y tr} hr _ he => by
      cases o
      have hdet := copyInDyn_exec (w₁ := 5) x
      obtain ⟨rfl, hinst⟩ := he.eq_of_exec hdet.toExec
      obtain ⟨_, _, _, hdec, _⟩ := he
      exact ⟨1, ⟨hr.1.symm, by
        simp only [DynamicProgram.decode, copyInDyn, Data.set, ResultType.decode] at hdec
        exact (Option.some.inj hdec).symm.trans hr.1.symm⟩,
        ⟨rfl, hdet.toExec.bounded
          (copyInDyn.prepare_bounded hr.2 fun _ _ => show Fits 5 1 by decide)⟩,
        by simp [hinst, hr.1]⟩⟩

/-! ## 2. Fixed-Memory Deterministic `StateTransitionImpl` and Chaining -/

private abbrev oneSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a = 1

private def addSim : (isExact : Bool) → exactAdditive.Simulates (wordBasis isExact)
  | false => exactAdditiveSimStandard
  | true => exactAdditiveSimExact

private def twoWordSpan (isExact : Bool) : Code (wordBasis isExact) 6 :=
  .seq (.op (.const 0 0)) <|
  .seq (.op (.const 1 1)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.copy 3 4)) <|
  .op (.const 4 2)

private theorem twoWordSpan_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hfr : x.regs 4 = 0) :
    let y := (((x.set 0 0).set 1 1).set 2 0).set 3 0 |>.set 4 2
    ExecWithin w₁ (twoWordSpan isExact) x y 5 ∧
      y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = 0 ∧ y.regs 3 = 0 ∧ y.regs 4 = 2 ∧
      y.mem = x.mem := by
  let x1 := x.set 0 0
  let x2 := x1.set 1 1
  let x3 := x2.set 2 0
  let x4 := x3.set 3 0
  let y := x4.set 4 2
  have e1 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 0 0)) x x1 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_zero w₁), x1])
  have e2 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 1 1)) x1 x2 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4)), x2])
  have e3 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 2 0)) x2 x3 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_zero w₁), x3])
  have e4 : ExecWithin (B := wordBasis isExact) w₁ (.op (.copy 3 4)) x3 x4 1 :=
    .op (by simp [Op.eval, x4, x3, x2, x1, Data.set, hfr])
  have e5 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 4 2)) x4 y 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 2 < 4)), y])
  exact ⟨e1.seq (e2.seq (e3.seq (e4.seq e5))), rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sixRegDetSub (isExact : Bool) : SubroutineCode (wordBasis isExact) 6 0 where
  allocSpan := twoWordSpan isExact
  initSetup := .seq (.op (.const 5 1)) (.op (.store 5 5))
  code := .seq (.op (.const 5 1)) (.op (.load 5 5))
  frontierReg := 4
  baseReg := 3
  initParams := Fin.elim0
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp (addSim isExact) 2 2 1
  input _ := false
  output := 5

private theorem sixReg_setup_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) (x : Data 6) :
    ExecBoundedExact w₁ 2 (sixRegDetSub isExact).initSetup x ((x.set 5 1).write 1 1) 2 := by
  have e1 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.const 5 1)) x (x.set 5 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.store 5 5)) (x.set 5 1)
      ((x.set 5 1).write 1 1) 1 :=
    .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, Data.set])
  exact e1.seq e2

private theorem sixReg_detCode_exec (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hm : x.mem 1 = 1) :
    ExecBoundedExact w₁ 2 (sixRegDetSub isExact).code x (x.set 5 1) 2 := by
  have e1 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.const 5 1)) x (x.set 5 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
  have e2 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.load 5 5)) (x.set 5 1)
      (x.set 5 1) 1 := by
    have hset : (x.set 5 1).set 5 1 = x.set 5 1 := by
      ext q
      · simp [Data.set]
      · rfl
    exact .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, hm, hset])
  exact e1.seq e2

private abbrev sixRegDetCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    StateTransitionImpl (sixRegDetSub isExact) oneSpec w₁ 0 Fin.elim0 .unit where
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ _ := 2
  rep _ x := x.Bounded w₁ ∧ x.mem 1 = 1
  potential _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ h := by simp [sixRegDetSub] at h
  encode_matches _ _ := trivial
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := by
    dsimp only [sixRegDetSub] at h1 hsum ⊢
    rw [← h1] at hsum
    have h := eval_addOp (addSim isExact) 2 2 1 _ hsum
    rwa [h1] at h
  span_exec _ hfr _ := by
    obtain ⟨he, _, _, _, h3, h4, hm⟩ := twoWordSpan_exec isExact hw₁ hfr
    exact ⟨_, he, hm, h3, h4, fun j => j.elim0⟩
  setup_exec {x₁} hx _ hfr _ _ := by
    have e1 : ExecWithin (B := wordBasis isExact) w₁ (.op (.const 5 1)) x₁ (x₁.set 5 1) 1 :=
      .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₁ (by decide : 1 < 4))])
    have e2 : ExecWithin (B := wordBasis isExact) w₁ (.op (.store 5 5)) (x₁.set 5 1)
        ((x₁.set 5 1).write 1 1) 1 :=
      .op (by simp [Op.eval, Data.set])
    exact ⟨_, e1.seq e2, hfr,
      ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩
  step_exec _ hr _ _ := by
    have he := sixReg_detCode_exec isExact hw₁ hr.2
    exact ⟨_, .unit, 1, 2, he.toExec, rfl, rfl, ⟨he.bounded hr.1, hr.2⟩, fun _ _ => rfl, le_rfl⟩

private def constTwoSpacePhys {n : ℕ} (h5 : 5 ≤ n) : Code .exact n :=
  .seq (.op (.copy ⟨3, by omega⟩ ⟨4, by omega⟩)) (.op (.const ⟨4, by omega⟩ 2))

private theorem constTwoSpacePhys_exec {n w₂ base : ℕ} (h5 : 5 ≤ n) (hw₂ : 2 ≤ w₂)
    {x : Data n} (hfr : x.regs ⟨4, by omega⟩ = base) :
    let x₁ := (x.set ⟨3, by omega⟩ base).set ⟨4, by omega⟩ 2
    ExecWithin w₂ (constTwoSpacePhys h5) x x₁ 2 ∧ x₁.mem = x.mem ∧
      x₁.regs ⟨3, by omega⟩ = base ∧ x₁.regs ⟨4, by omega⟩ = 2 ∧
      ∀ q : Fin n, q.val ≠ 3 → q.val ≠ 4 → x₁.regs q = x.regs q := by
  let x₀ := x.set ⟨3, by omega⟩ base
  let x₁ := x₀.set ⟨4, by omega⟩ 2
  have e1 : ExecWithin (B := .exact) w₂ (.op (.copy ⟨3, by omega⟩ ⟨4, by omega⟩)) x x₀ 1 :=
    .op (by simp [Op.eval, x₀, hfr])
  have e2 : ExecWithin (B := .exact) w₂ (.op (.const ⟨4, by omega⟩ 2)) x₀ x₁ 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (fits_of_lt_four hw₂ (by decide : 2 < 4)), x₁])
  refine ⟨e1.seq e2, rfl, by simp [Data.set], by simp [Data.set], fun q h3 h4 => ?_⟩
  have hq3 : q ≠ ⟨3, by omega⟩ := fun h => h3 (congrArg Fin.val h)
  have hq4 : q ≠ ⟨4, by omega⟩ := fun h => h4 (congrArg Fin.val h)
  simp [Data.set, hq3, hq4]

private def mkInitData1 {B : Basis} {r : ℕ} (P : SubroutineCode B r 1) (base w₁ : ℕ) : Data r :=
  ⟨fun q => if q = P.frontierReg then base else if q = P.initParams (Fin.last 0) then w₁ else 0,
    fun _ => 0⟩

private theorem mkInitData1_pre {B : Basis} {r w₂ base w₁ : ℕ} (P : SubroutineCode B r 1)
    (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁)
    (hne : P.initParams (Fin.last 0) ≠ P.frontierReg) :
    (mkInitData1 P base w₁).Bounded w₂ ∧ (mkInitData1 P base w₁).regs P.frontierReg = base ∧
      ∀ j, (mkInitData1 P base w₁).regs (P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) Fin.elim0 w₁ j :=
  ⟨⟨fun q => by dsimp only [mkInitData1]; split_ifs; exacts [hbase, hw₁_fit, fits_zero w₂],
    fun _ => fits_zero w₂⟩, by simp [mkInitData1],
   Fin.lastCases (by simp only [mkInitData1, hne, ↓reduceIte, Fin.snoc_last]) fun j => j.elim0⟩

private abbrev mkAdjDet (isExact : Bool) (w₁ w₂ C base : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (hfit : Fits w₂ (base + packedWords 2 w₁ w₂)) :=
  adjustStateTransition (C := C) (base := base) (w₂ := w₂)
    (sixRegDetCert isExact w₁ hw₁) [] [5] hw₂ hC hfit
    (fun _ j => j.elim0) (fun j => j.elim0)
    (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)])
    (fun _ {_ _} _ {_ _} hr _ _ hex i hi => by
      simp only [List.mem_singleton] at hi
      subst hi
      obtain ⟨rfl, _⟩ := hex.unique (sixReg_detCode_exec isExact hw₁ hr.2).toExec
      exact fits_of_lt_four hw₂ (show (Data.set _ 5 1).regs 5 < 4 by simp [Data.set]))
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (fun {x₁ _ _} _ _ _ _ _ hex => by
      have hd := sixReg_setup_exec isExact hw₁ x₁
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)
    (fun {_ _} _ {_ _} hr _ _ hex => by
      have hd := sixReg_detCode_exec isExact hw₁ hr.2
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)

/-- Genuine non-vacuous uniformity witness: a single compiled `adjustSubroutineCode` (defined
outside the quantifiers over `(w₁, w₂, base)`) implements `oneSpec` and executes `initFresh` from
a bounded initial state across arbitrary `(w₁, w₂, base)` with `Fits w₂ w₁`, matching concrete
`2 → 4` (`space = 1`) and `5 → 3` (`space = 4`) instantiations plus `.toStandard`. -/
example (isExact : Bool) (C : ℕ) :
    let P' := adjustSubroutineCode isExact C (sixRegDetSub isExact) [] [5]
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + packedWords 2 w₁ w₂) →
      ∃ cert : StateTransitionImpl P' oneSpec w₂ base (Fin.snoc Fin.elim0 w₁) .unit,
        ∃ y, ExecWithin w₂ P'.initFresh (mkInitData1 P' base w₁) y cert.initTime ∧
          cert.rep .unit y) ∧
    (mkAdjDet isExact 2 4 1 1 (by decide) (by decide) (by decide) (by decide)).space = 1 ∧
    (mkAdjDet isExact 5 3 2 1 (by decide) (by decide) (by decide)
      (by decide)).toStandard.space = 4 := by
  refine ⟨fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_,
    by cases isExact <;> decide, by cases isExact <;> decide⟩
  let cert := mkAdjDet isExact w₁ w₂ C base hw₁ hw₂ hC hfit
  obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre (adjustSubroutineCode isExact C
    (sixRegDetSub isExact) [] [5]) (hfit.of_le (Nat.le_add_right _ _)) hw₁f
    (by
      dsimp only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
      simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * C)).2.1)
  obtain ⟨y, hy, _, hrep, _, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
  exact ⟨cert, y, hy, hrep⟩

/-- Width-rule uniformity witness (including basis-parametric binding after `.toStandard`):
`StateTransitionImpl.bindLastInitParam` strips the trailing `w₁` parameter back to `k_init = 0`
(`Fin.elim0`) for a single compiled `SubroutineCode` across all `(w₂, base)` with `w₁ = 2 * w₂`
(`3 ≤ w₂`). -/
example (isExact : Bool) :
    let P_wr := (adjustSubroutineCode isExact 2 (sixRegDetSub isExact) [] [5]).bindLastInitParam
      doubleWidthInit
    let P_std :=
      (adjustSubroutineCode isExact 2 (sixRegDetSub isExact) [] [5]).toStandard.bindLastInitParam
        (doubleWidthInit.mapSimulates .exactStandard)
    (∀ (w₂ base : ℕ), 3 ≤ w₂ → Fits w₂ (base + packedWords 2 (2 * w₂) w₂) →
      ∃ cert : StateTransitionImpl P_wr oneSpec w₂ base Fin.elim0 .unit,
        ∃ y, ExecWithin w₂ P_wr.initFresh
          ⟨fun q => if q = P_wr.frontierReg then base else 0, fun _ => 0⟩ y cert.initTime ∧
          cert.rep .unit y) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ → Fits w₂ (base + packedWords 2 (2 * w₂) w₂) →
      Nonempty (StateTransitionImpl P_std oneSpec w₂ base Fin.elim0 .unit)) := by
  refine ⟨fun w₂ base hw₂ hfit => ?_, fun w₂ base hw₂ hfit => ?_⟩
  · let cert := (mkAdjDet isExact (2 * w₂) w₂ 2 base (by omega) (by omega) le_rfl
      hfit).bindLastInitParam doubleWidthInit (fun x _ => doubleWidthInit_exec hw₂ x)
      (by
        dsimp only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 6).1)
      (by
        dsimp only [adjustSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 6).2.1)
      (fun j => j.elim0)
    have hx₀ : Data.Bounded w₂ ⟨fun q => if q = (adjustSubroutineCode isExact 2
        (sixRegDetSub isExact) [] [5]).frontierReg then base else 0, fun _ => 0⟩ :=
      ⟨fun q => by dsimp only; split_ifs; exacts [hfit.of_le (Nat.le_add_right _ _), fits_zero w₂],
        fun _ => fits_zero w₂⟩
    obtain ⟨y, hy, _, hrep, _, _⟩ := cert.initFresh_exec hx₀
      (by simp [SubroutineCode.bindLastInitParam]) (fun j => j.elim0) (fun _ _ => rfl)
    exact ⟨cert, y, hy, hrep⟩
  · exact ⟨(mkAdjDet isExact (2 * w₂) w₂ 2 base (by omega) (by omega) le_rfl
      hfit).toStandard.bindLastInitParam (doubleWidthInit.mapSimulates .exactStandard)
      (fun x _ => let ⟨y, hy, hm, h0⟩ := doubleWidthInit_exec hw₂ x
        ⟨y, hy.mapSimulates .exactStandard, hm, h0⟩)
      (by
        dsimp only [SubroutineCode.toStandard, SubroutineCode.mapSimulates, adjustSubroutineCode,
          adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 6).1)
      (by
        dsimp only [SubroutineCode.toStandard, SubroutineCode.mapSimulates, adjustSubroutineCode,
          adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 6).2.1)
      (fun j => j.elim0)⟩

private def layout6to5 : SubroutineLayout 6 0 5 where
  p0 := 0
  p1 := 1
  pBase := 3
  pFrontier := 4
  pCur := 2
  initPhys := Fin.elim0
  inPairs := []
  outPairs := [(5, 0)]
  output := 0
  clear_nodup := by decide
  params_not_clear j := j.elim0
  params_not_frontier j := j.elim0
  in_src_nodup := by decide
  in_dst_nodup := by decide
  in_ne_base _ h := nomatch h
  out_nodup := by decide
  out_ne_base _ h := by
    simp only [List.mem_singleton] at h
    subst h
    decide

private def layout6to6 : SubroutineLayout 6 0 6 where
  p0 := 0
  p1 := 1
  pBase := 3
  pFrontier := 4
  pCur := 2
  initPhys := Fin.elim0
  inPairs := []
  outPairs := [(5, 0)]
  output := 0
  clear_nodup := by decide
  params_not_clear j := j.elim0
  params_not_frontier j := j.elim0
  in_src_nodup := by decide
  in_dst_nodup := by decide
  in_ne_base _ h := nomatch h
  out_nodup := by decide
  out_ne_base _ h := by
    simp only [List.mem_singleton] at h
    subst h
    decide

private abbrev mkAdjRedDet (isExact : Bool) (w₁ w₂ C base : ℕ) (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂)
    (hfit_tot : Fits w₂ (base + (packedWords 2 w₁ w₂ + (bidirRegs 6 C + 1)))) :=
  adjustAndReduceStateTransition (C := C) (base := base) (w₂ := w₂)
    (sixRegDetCert isExact w₁ hw₁) layout6to6 (5 : Fin 6) (by decide) (by decide)
    (constTwoSpacePhys (n := 6) (by omega)) hw₂ hC hfit_tot
    (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
    (fun {x} _ hfr hpar => by
      obtain ⟨he, hm, hb, hf, hout⟩ := constTwoSpacePhys_exec (n := 6) (by omega) hw₂ hfr
      have h5 : x.regs 5 = w₁ := by simpa only [Fin.snoc_last] using hpar (Fin.last 0)
      exact ⟨_, he, hm, hb, hf, Fin.lastCases (by
          simpa only [Fin.snoc_last] using (hout 5 (by decide) (by decide)).trans h5)
        fun j => j.elim0⟩)
    (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to6])])
    (fun _ {_ _} _ {_ _} hr _ _ hex p hp => by
      simp only [layout6to6, List.mem_singleton] at hp
      subst hp
      obtain ⟨rfl, _⟩ := hex.unique (sixReg_detCode_exec isExact hw₁ hr.2).toExec
      exact fits_of_lt_four hw₂ (by simp [Data.set]))
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (fun {x₁ _ _} _ _ _ _ _ hex => by
      have hd := sixReg_setup_exec isExact hw₁ x₁
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)
    (fun {_ _} _ {_ _} hr _ _ hex => by
      have hd := sixReg_detCode_exec isExact hw₁ hr.2
      obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
      exact hd)

/-- Uniform register-reduced deterministic witnesses (with `initFresh_exec` non-vacuity and tight
physical `spanTime`): a single 6-register `SubroutineCode` quantified over `(w₁, w₂, base)` with
`Fits w₂ w₁` (`spanTime = 24`) AND a single 5-register width-rule `SubroutineCode` on `layout6to5`
quantified over `(w₂, base)` (`w₁ = 2 * w₂`, zero extra initParams, `spanTime = 25`). -/
example (isExact : Bool) (C : ℕ) :
    let L6 := liftSubroutineLayoutUniform (3 * C) layout6to6 (5 : Fin 6) (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact
      (adjustSubroutineCode isExact C (sixRegDetSub isExact) [] [5]) L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    let L5 := liftSubroutineLayout 6 layout6to5
    let P5 := reduceSubroutineCode exactAdditiveSimExact
      ((adjustSubroutineCode isExact 2 (sixRegDetSub isExact) [] [5]).bindLastInitParam
        doubleWidthInit) L5
      (uniformAllocSpanPhysWithWidthRule L5 doubleWidthInit
        (constTwoSpacePhys (n := 5) (by omega)))
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + (packedWords 2 w₁ w₂ + (bidirRegs 6 C + 1))) →
      ∃ cert : StateTransitionImpl P6 oneSpec w₂ base (Fin.snoc Fin.elim0 w₁) .unit,
        cert.spanTime = 24 ∧
        ∃ y, ExecWithin w₂ P6.initFresh (mkInitData1 P6 base w₁) y cert.initTime ∧
          cert.rep .unit y) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ →
      Fits w₂ (base + (packedWords 2 (2 * w₂) w₂ + (bidirRegs 6 2 + 1))) →
      ∃ cert : StateTransitionImpl P5 oneSpec w₂ base Fin.elim0 .unit,
        cert.spanTime = 25 ∧
        ∃ y, ExecWithin w₂ P5.initFresh
          ⟨fun q => if q = P5.frontierReg then base else 0, fun _ => 0⟩ y cert.initTime ∧
          cert.rep .unit y) ∧
    (mkAdjRedDet isExact 8 10 1 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 8 10 + (bidirRegs 6 1 + 1) ∧
    (mkAdjRedDet isExact 12 8 2 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 12 8 + (bidirRegs 6 2 + 1) := by
  refine ⟨fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_, fun w₂ base hw₂ hfit => ?_, rfl, rfl⟩
  · let cert := mkAdjRedDet isExact w₁ w₂ C base hw₁ hw₂ hC hfit
    let L6 := liftSubroutineLayoutUniform (3 * C) layout6to6 (5 : Fin 6) (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact
      (adjustSubroutineCode isExact C (sixRegDetSub isExact) [] [5]) L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre P6 (hfit.of_le (Nat.le_add_right _ _)) hw₁f
      (L6.params_not_frontier (Fin.last 0))
    obtain ⟨y, hy, _, hrep, _, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
    exact ⟨cert, rfl, y, hy, hrep⟩
  · have hw₁' : 2 ≤ 2 * w₂ := by omega
    have hw₂' : 2 ≤ w₂ := by omega
    let cert := adjustAndReduceStateTransitionWithWidthRule (C := 2) (base := base) (w₂ := w₂)
      (sixRegDetCert isExact (2 * w₂) hw₁') layout6to5 doubleWidthInit
      (constTwoSpacePhys (n := 5) (by omega)) doubleWidthInit_isRegOnlyCode hw₂' le_rfl
      (fun x _ => let ⟨y, hy, _, hy0⟩ := doubleWidthInit_exec hw₂ x; ⟨y, hy, hy0⟩) hfit
      (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
      (fun _ hfr _ => by
        obtain ⟨he, hm, hb, hf, _⟩ := constTwoSpacePhys_exec (n := 5) (by omega) hw₂' hfr
        exact ⟨_, he, hm, hb, hf, fun j => j.elim0⟩)
      (fun _ h => by simp [sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ {_} _ _ _ h => by simp [sixRegDetSub] at h)
      (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
      (fun _ {_ _} _ {_ _} hr _ _ hex p hp => by
        simp only [layout6to5, List.mem_singleton] at hp
        subst hp
        obtain ⟨rfl, _⟩ := hex.unique (sixReg_detCode_exec isExact hw₁' hr.2).toExec
        exact fits_of_lt_four hw₂' (by simp [Data.set]))
      (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial,
        trivial⟩ hex)
      (fun {x₁ _ _} _ _ _ _ _ hex => by
        have hd := sixReg_setup_exec isExact hw₁' x₁
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)
      (fun {_ _} _ {_ _} hr _ _ hex => by
        have hd := sixReg_detCode_exec isExact hw₁' hr.2
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)
    have hx₀ : Data.Bounded w₂ ⟨fun q : Fin 5 => if q = 4 then base else 0, fun _ => 0⟩ :=
      ⟨fun q => by dsimp only; split_ifs; exacts [hfit.of_le (Nat.le_add_right _ _), fits_zero w₂],
        fun _ => fits_zero w₂⟩
    obtain ⟨y, hy, _, hrep, _, _⟩ := cert.initFresh_exec hx₀ (by simp [reduceSubroutineCode,
      liftSubroutineLayout, layout6to5]) (fun j => j.elim0) (fun _ _ => rfl)
    exact ⟨cert, rfl, y, hy, hrep⟩

private def sevenRegSpan : Code .exact 7 :=
  .seq (.op (.const 0 0)) <| .seq (.op (.const 1 1)) <| .seq (.op (.const 2 0)) <|
  .seq (.op (.copy 3 4)) <| .seq (.op (.const 4 1)) (.op (.const 6 1))

private theorem sevenRegSpan_exec {x : Data 7} (hfr : x.regs 4 = 0) :
    let x1 := x.set 0 0
    let x2 := x1.set 1 1
    let x3 := x2.set 2 0
    let x4 := x3.set 3 0
    let x5 := x4.set 4 1
    let y := x5.set 6 1
    ExecWithin (B := .exact) 5 sevenRegSpan x y 6 ∧ y.mem = x.mem ∧
      y.regs 3 = 0 ∧ y.regs 4 = 1 ∧ y.regs 6 = 1 := by
  let x1 := x.set 0 0
  let x2 := x1.set 1 1
  let x3 := x2.set 2 0
  let x4 := x3.set 3 0
  let x5 := x4.set 4 1
  let y := x5.set 6 1
  have e1 : ExecWithin (B := .exact) 5 (.op (.const 0 0)) x x1 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 0 by decide), x1])
  have e2 : ExecWithin (B := .exact) 5 (.op (.const 1 1)) x1 x2 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 1 by decide), x2])
  have e3 : ExecWithin (B := .exact) 5 (.op (.const 2 0)) x2 x3 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 0 by decide), x3])
  have e4 : ExecWithin (B := .exact) 5 (.op (.copy 3 4)) x3 x4 1 :=
    .op (by simp [Op.eval, x4, x3, x2, x1, Data.set, hfr])
  have e5 : ExecWithin (B := .exact) 5 (.op (.const 4 1)) x4 x5 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 1 by decide), x5])
  have e6 : ExecWithin (B := .exact) 5 (.op (.const 6 1)) x5 y 1 :=
    .op (by simp [Op.eval, Data.put_of_fits (show Fits 5 1 by decide), y])
  exact ⟨e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), rfl, rfl, rfl, rfl⟩

private def sevenRegDetSub : SubroutineCode (wordBasis true) 7 1 where
  allocSpan := sevenRegSpan
  initSetup := .op (.store 3 6)
  code := .op (.load 5 5)
  frontierReg := 4
  baseReg := 3
  initParams _ := 6
  curReg := 2
  zeroReg := 0
  oneReg := 1
  incCur := addOp exactAdditiveSimExact 2 2 1
  input i := i == 5
  output := 5

private theorem sevenReg_setup_eb {x₁ : Data 7} (hb : x₁.regs sevenRegDetSub.baseReg = 0)
    (hpar : ∀ j : Fin 1, x₁.regs (sevenRegDetSub.initParams j) = 1) :
    ExecBoundedExact (B := wordBasis true) 5 1 sevenRegDetSub.initSetup x₁ (x₁.write 0 1) 1 := by
  dsimp only [sevenRegDetSub] at hb hpar ⊢
  exact .op (by simp [Op.BoundedAccess, hb]) (by simp [Op.eval, hb, hpar 0])

private abbrev sevenRegDetCert : StateTransitionImpl sevenRegDetSub oneSpec 5 0 (fun _ => 1) .unit
    where
  space := 1
  spanTime := 6
  setupTime := 1
  initPotential := 0
  charge _ _ := 1
  rep _ x := x.Bounded 5 ∧ x.mem 0 = 1
  potential _ := 0
  encode _ _ := 0
  argMatch _ regs := regs 5 = 0
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := show Fits 5 0 by decide
  encode_matches _ _ := rfl
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 0 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sevenRegDetSub]; decide
  params_not_clear _ := by dsimp [sevenRegDetSub]; decide
  incCur_eval h1 hsum := by
    dsimp only [sevenRegDetSub] at h1 hsum ⊢
    rw [← h1] at hsum
    have h := eval_addOp exactAdditiveSimExact 2 2 1 _ hsum
    rwa [h1] at h
  span_exec _ hfr _ :=
    let ⟨he, hm, h3, h4, h6⟩ := sevenRegSpan_exec hfr; ⟨_, he, hm, h3, h4, fun _ => h6⟩
  setup_exec {x₁} hx hb hfr hpar _ :=
    ⟨x₁.write 0 1, (sevenReg_setup_eb hb hpar).toExec.within, hfr,
      ⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl, fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩
  step_exec {_ x₁} _ hr _ harg :=
    ⟨x₁.set 5 1, .unit, 1, 1,
      .op (by simp [Op.eval, harg, hr.2]), rfl, rfl,
      ⟨hr.1.set (show Fits 5 1 by decide), hr.2⟩, fun _ _ => rfl, le_rfl⟩

/-- `adjustStateTransition` with nonzero `base = 1`, nonempty `initParams` (`k_init = 1`), and
nonempty `inRegs = [5]`. -/
example :
    (adjustStateTransition (C := 2) (base := 1) (w₂ := 3) sevenRegDetCert [5] [5]
      (by decide) (by decide) (show Fits 3 (1 + packedWords 1 5 3) by decide)
      (fun h => absurd h (by decide))
      (fun _ h => by dsimp [sevenRegDetSub] at h; omega)
      (fun i h => by fin_cases i <;> simp [sevenRegDetSub] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ {_} _ _ _ _ => show Fits 3 0 by decide)
      (fun _ _ _ h => by simp [h 5 (by simp)])
      (fun _ {_ x₁} _ {_ _} hr _ harg hex i hi => by
        simp only [List.mem_singleton] at hi
        subst hi
        have hd : Exec (B := wordBasis true) 5 sevenRegDetSub.code x₁ (x₁.set 5 1) 1 :=
          .op (by simp [Op.eval, show x₁.regs 5 = 0 from harg,
            show x₁.mem 0 = 1 from hr.2])
        obtain ⟨rfl, _⟩ := hex.unique hd
        exact fits_of_lt_four (by decide)
          (by simp only [Data.set_regs, Function.update_self]; decide))
      (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial,
        trivial, trivial⟩ hex)
      (fun {x₁ _ _} _ hb _ hpar _ hex => by
        have hd := sevenReg_setup_eb hb hpar
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)
      (fun {_ x₁} _ {_ _} hr _ harg hex => by
        have h5 : x₁.regs 5 = 0 := harg
        have hm : x₁.mem 0 = 1 := hr.2
        have hd : ExecBoundedExact (B := wordBasis true) 5 1 sevenRegDetSub.code x₁
            (x₁.set 5 1) 1 :=
          .op (by simp [Op.BoundedAccess, h5]) (by simp [Op.eval, h5, hm])
        obtain ⟨rfl, rfl⟩ := hex.unique hd.toExec
        exact hd)).space = packedWords 1 5 3 :=
  rfl

/-! ## 3. Fixed-Memory Randomized Wrappers and Chaining -/

private abbrev coinSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 1

private def sixRegRandSub (isExact : Bool) : SubroutineCode (wordBasis isExact) 6 0 :=
  { sixRegDetSub isExact with code := .seq (sixRegDetSub isExact).code (.rand 5 5) }

private theorem execDistBounded_rand {B : Basis} {r w S b : ℕ} {dst src : Fin r} {x : Data r}
    (hb : x.regs src = b) (hfit : Fits w b) :
    ExecCodeDistBounded (B := B) w S (.rand dst src) x
      ((ProbComp.unifFin b).eval.map fun k : Fin (b + 1) => x.set dst k.val) 1 := by
  have hr : ExecRandBounded (B := B) w S (.rand dst src) x
      (ProbComp.unifFin b >>= fun k : Fin (b + 1) => pure (x.set dst k.val, 1)) := by
    subst hb
    exact .rand hfit
  exact (ExecCodeDistBounded.of_execRandBounded hr).congr_dist
    (by simp [ProbComp.eval_map]) (by simp [ProbComp.expect_map])

private theorem sixReg_setup_bdd (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) (x : Data 6) :
    ExecCodeDistBounded w₁ 2 (sixRegRandSub isExact).initSetup x
      (PMF.pure ((x.set 5 1).write 1 1)) (2 : ℝ≥0∞) :=
  ExecCodeDistBounded.of_execBoundedExact (sixReg_setup_exec isExact hw₁ x)

private theorem sixReg_randCode_bdd (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hm : x.mem 1 = 1) :
    ExecCodeDistBounded w₁ 2 (sixRegRandSub isExact).code x
      ((ProbComp.unifFin 1).eval.map fun k => (x.set 5 1).set 5 k.val) (3 : ℝ≥0∞) :=
  ((ExecCodeDistBounded.of_execBoundedExact (sixReg_detCode_exec isExact hw₁ hm)).seq_pure
    (execDistBounded_rand (b := 1) (by simp [Data.set])
      (fits_of_lt_four hw₁ (by decide : 1 < 4)))).mono (by norm_num)

private theorem unit_unif_seed_le {α β : Type*} (ν : PMF α) (g : α → Fin 2 → β) (θ : PUnit) :
    (PMF.map CoupledState.seed (ν.bind fun t =>
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, .unit, g t k⟩ : CoupledState PUnit PUnit β))) θ ≤ 1 * (PMF.pure .unit) θ := by
  cases θ
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.pure_apply, ↓reduceIte, mul_one,
    PMF.bind_apply, PMF.map_apply]
  simp_rw [PMF.tsum_coe, mul_one, PMF.tsum_coe]
  exact le_rfl

private noncomputable abbrev sixRegRandCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Randomized.StateTransitionImpl (sixRegRandSub isExact) coinSpec w₁ 0 Fin.elim0 .unit where
  Seed := PUnit
  seedLaw := PMF.pure .unit
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ _ := 3
  rep _ _ x := x.Bounded w₁ ∧ x.mem 1 = 1
  potential _ _ := 0
  encode _ _ := 0
  argMatch _ _ := True
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ h := by simp [sixRegRandSub, sixRegDetSub] at h
  encode_matches _ _ := trivial
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 1 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sixRegRandSub, sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := (sixRegDetCert isExact w₁ hw₁).incCur_eval h1 hsum
  span_exec hx hfr hpar := (sixRegDetCert isExact w₁ hw₁).span_exec hx hfr hpar
  setup_exec {x₁} hx _ hfr _ _ := by
    refine ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1),
      by simpa using (sixReg_setup_bdd isExact hw₁ x₁).toExecCodeDist,
      fun _ => by simp, fun p hp => ?_⟩
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact ⟨hfr, ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState PUnit PUnit (Data 6)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, .unit, (t.data.set 5 1).set 5 k.val⟩ : CoupledState PUnit PUnit (Data 6))
    refine ⟨μ, fun _ => 3, fun t ht => ?_,
      unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    obtain ⟨_, hr, _⟩ := hsupp t ht
    refine ⟨by simpa [μ, PMF.map_comp, Function.comp_def] using
        (sixReg_randCode_bdd isExact hw₁ hr.2).toExecCodeDist, fun q hq => ?_⟩
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
      ⟨(hr.1.set (fits_of_lt_four hw₁ (by decide))).set (fits_of_lt_four hw₁ (by omega)), hr.2⟩,
      fun _ _ => rfl⟩

private theorem sixReg_rand_hsetup_bdd (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) :
    RandStateSetupHyp (sixRegRandCert isExact w₁ hw₁) :=
  fun {x₁} hx _ hfr _ _ => ⟨PMF.pure (.unit, (x₁.set 5 1).write 1 1),
    by simpa using sixReg_setup_bdd isExact hw₁ x₁, fun _ => by simp,
    fun p hp => by
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨hfr, ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩, le_rfl⟩⟩

private theorem sixReg_rand_hstep_bdd (isExact : Bool) {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) :
    RandStateStepHyp (sixRegRandCert isExact w₁ hw₁) w₂ [5] := fun _ ν _ _ hsupp => by
  let μ (t : CoupledState PUnit PUnit (Data 6)) :=
    (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
      (⟨.unit, .unit, (t.data.set 5 1).set 5 k.val⟩ : CoupledState PUnit PUnit (Data 6))
  refine ⟨μ, fun _ => 3, fun t ht => ⟨by
      simpa [μ, PMF.map_comp, Function.comp_def] using
        sixReg_randCode_bdd isExact hw₁ (hsupp t ht).2.1.2,
    fun q hq => by
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
        ⟨((hsupp t ht).2.1.1.set (fits_of_lt_four hw₁ (by decide))).set
          (fits_of_lt_four hw₁ (by omega)), (hsupp t ht).2.1.2⟩,
        fun _ i hi => by
          simp only [List.mem_singleton] at hi
          subst hi
          simpa [Data.set] using fits_of_lt_four hw₂ (by omega)⟩⟩,
    unit_unif_seed_le ν fun t k => (t.data.set 5 1).set 5 k.val,
    fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩

private noncomputable abbrev mkAdjRand (isExact : Bool) (w₁ w₂ C a base : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : Fits w₂ (base + packedWords 2 w₁ w₂)) :=
  adjustRandStateTransition (C := C) (a := a) (base := base) (w₂ := w₂)
    (sixRegRandCert isExact w₁ hw₁) [] [5] hw₂ hC hfit
    (fun _ j => j.elim0) (fun j => j.elim0)
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)])
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (sixReg_rand_hsetup_bdd isExact hw₁) (sixReg_rand_hstep_bdd isExact hw₁ hw₂)

/-- Non-vacuous uniform randomized `StateTransitionImpl` witness: a single
`adjustRandSubroutineCode` executes `initFresh` across arbitrary `(w₁, w₂, base)` with `Fits w₂ w₁`,
width-rule `Randomized.StateTransitionImpl.bindLastInitParam` eliminates the trailing `w₁`
parameter (`w₁ = 2 * w₂`), plus concrete `2 → 4` and `5 → 3` (`.toStandard`) checks. -/
example (isExact : Bool) (C a : ℕ) :
    let P' := adjustRandSubroutineCode isExact C a (sixRegRandSub isExact) [] [5]
    let P_wr := (adjustRandSubroutineCode isExact 2 a (sixRegRandSub isExact) []
      [5]).bindLastInitParam doubleWidthInit
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + packedWords 2 w₁ w₂) →
      ∃ cert : Randomized.StateTransitionImpl P' coinSpec w₂ base (Fin.snoc Fin.elim0 w₁) .unit,
        ∃ ν₀ : PMF (cert.Seed × Data _),
          ExecCodeDist w₂ P'.initFresh (mkInitData1 P' base w₁) (ν₀.map Prod.snd) cert.initTime) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ → Fits w₂ (base + packedWords 2 (2 * w₂) w₂) →
      Nonempty (Randomized.StateTransitionImpl P_wr coinSpec w₂ base Fin.elim0 .unit)) ∧
    (mkAdjRand isExact 2 4 1 1 1 (by decide) (by decide) (by decide) (by decide)).space = 1 ∧
    (mkAdjRand isExact 5 3 2 1 1 (by decide) (by decide) (by decide)
      (by decide)).toStandard.space = 4 := by
  refine ⟨fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_, fun w₂ base hw₂ hfit => ?_,
    by cases isExact <;> decide, by cases isExact <;> decide⟩
  · let cert := mkAdjRand isExact w₁ w₂ C a base hw₁ hw₂ hC hfit
    obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre (adjustRandSubroutineCode isExact C a
      (sixRegRandSub isExact) [] [5]) (hfit.of_le (Nat.le_add_right _ _)) hw₁f
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap C a)).2.1)
    obtain ⟨ν₀, hcd, _, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
    exact ⟨cert, ν₀, hcd⟩
  · exact ⟨(mkAdjRand isExact (2 * w₂) w₂ 2 a base (by omega) (by omega) le_rfl
      hfit).bindLastInitParam doubleWidthInit (fun x _ => doubleWidthInit_exec hw₂ x)
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap 2 a)).1)
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap 2 a)).2.1)
      (fun j => j.elim0)⟩

private noncomputable abbrev mkAdjRedRand (isExact : Bool) (w₁ w₂ C a base : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_tot : Fits w₂ (base + (packedWords 2 w₁ w₂ + (randBidirRegs 6 C a + 1)))) :=
  adjustAndReduceRandStateTransition (C := C) (a := a) (base := base) (w₂ := w₂)
    (sixRegRandCert isExact w₁ hw₁) layout6to6 (5 : Fin 6) (by decide) (by decide)
    (constTwoSpacePhys (n := 6) (by omega)) hw₂ hC hfit_tot
    (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
    (fun {x} _ hfr hpar => by
      obtain ⟨he, hm, hb, hf, hout⟩ := constTwoSpacePhys_exec (n := 6) (by omega) hw₂ hfr
      have h5 : x.regs 5 = w₁ := by simpa only [Fin.snoc_last] using hpar (Fin.last 0)
      exact ⟨_, he, hm, hb, hf, Fin.lastCases (by
          simpa only [Fin.snoc_last] using (hout 5 (by decide) (by decide)).trans h5)
        fun j => j.elim0⟩)
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to6])])
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (sixReg_rand_hsetup_bdd isExact hw₁) (sixReg_rand_hstep_bdd isExact hw₁ hw₂)

/-- Non-vacuous uniform randomized register-reduced witnesses (`layout6to6` with `pWidth = 5` at
tight `spanTime = 24`, AND 5-register `layout6to5` with `doubleWidthInit` at tight
`spanTime = 25`), covering growing (`8 → 10`) and shrinking (`14 → 9`). -/
example (isExact : Bool) (C a : ℕ) :
    let L6 := liftSubroutineLayoutUniform (3 * oversampleCap C a) layout6to6 (5 : Fin 6)
      (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact
      (adjustRandSubroutineCode isExact C a (sixRegRandSub isExact) [] [5]) L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    let L5 := liftSubroutineLayout (3 * oversampleCap 2 a) layout6to5
    let P5 := reduceSubroutineCode exactAdditiveSimExact
      ((adjustRandSubroutineCode isExact 2 a (sixRegRandSub isExact) [] [5]).bindLastInitParam
        doubleWidthInit) L5
      (uniformAllocSpanPhysWithWidthRule L5 doubleWidthInit
        (constTwoSpacePhys (n := 5) (by omega)))
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + (packedWords 2 w₁ w₂ + (randBidirRegs 6 C a + 1))) →
      ∃ cert : Randomized.StateTransitionImpl P6 coinSpec w₂ base (Fin.snoc Fin.elim0 w₁) .unit,
        cert.spanTime = 24 ∧
        ∃ ν₀ : PMF (cert.Seed × Data _),
          ExecCodeDist w₂ P6.initFresh (mkInitData1 P6 base w₁) (ν₀.map Prod.snd) cert.initTime) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ →
      Fits w₂ (base + (packedWords 2 (2 * w₂) w₂ + (randBidirRegs 6 2 a + 1))) →
      ∃ cert : Randomized.StateTransitionImpl P5 coinSpec w₂ base Fin.elim0 .unit,
        cert.spanTime = 25 ∧
        ∃ ν₀ : PMF (cert.Seed × Data _), ExecCodeDist w₂ P5.initFresh
          ⟨fun q => if q = P5.frontierReg then base else 0, fun _ => 0⟩ (ν₀.map Prod.snd)
          cert.initTime) ∧
    (mkAdjRedRand isExact 8 10 1 0 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 8 10 + (randBidirRegs 6 1 0 + 1) ∧
    (mkAdjRedRand isExact 14 9 2 0 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) := by
  refine ⟨fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_, fun w₂ base hw₂ hfit => ?_, rfl, rfl⟩
  · let cert := mkAdjRedRand isExact w₁ w₂ C a base hw₁ hw₂ hC hfit
    let L6 := liftSubroutineLayoutUniform (3 * oversampleCap C a) layout6to6 (5 : Fin 6)
      (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact
      (adjustRandSubroutineCode isExact C a (sixRegRandSub isExact) [] [5]) L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre P6 (hfit.of_le (Nat.le_add_right _ _)) hw₁f
      (L6.params_not_frontier (Fin.last 0))
    obtain ⟨ν₀, hcd, _, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
    exact ⟨cert, rfl, ν₀, hcd⟩
  · have hw₁' : 2 ≤ 2 * w₂ := by omega
    have hw₂' : 2 ≤ w₂ := by omega
    let cert := adjustAndReduceRandStateTransitionWithWidthRule (C := 2) (a := a) (base := base)
      (w₂ := w₂) (sixRegRandCert isExact (2 * w₂) hw₁') layout6to5 doubleWidthInit
      (constTwoSpacePhys (n := 5) (by omega)) doubleWidthInit_isRegOnlyCode hw₂' le_rfl
      (fun x _ => let ⟨y, hy, _, hy0⟩ := doubleWidthInit_exec hw₂ x; ⟨y, hy, hy0⟩) hfit
      (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
      (fun _ hfr _ => by
        obtain ⟨he, hm, hb, hf, _⟩ := constTwoSpacePhys_exec (n := 5) (by omega) hw₂' hfr
        exact ⟨_, he, hm, hb, hf, fun j => j.elim0⟩)
      (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ {_} _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
      (fun _ _ _ h => by simp [h (5, 0) (by simp [layout6to5])])
      (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial,
        trivial⟩ hex)
      (sixReg_rand_hsetup_bdd isExact hw₁') (sixReg_rand_hstep_bdd isExact hw₁' hw₂')
    have hx₀ : Data.Bounded w₂ ⟨fun q : Fin 5 => if q = 4 then base else 0, fun _ => 0⟩ :=
      ⟨fun q => by dsimp only; split_ifs; exacts [hfit.of_le (Nat.le_add_right _ _), fits_zero w₂],
        fun _ => fits_zero w₂⟩
    obtain ⟨ν₀, hcd, _, _⟩ := cert.initFresh_exec hx₀ (by simp [reduceSubroutineCode,
      liftSubroutineLayout, layout6to5]) (fun j => j.elim0) (fun _ _ => rfl)
    exact ⟨cert, rfl, ν₀, hcd⟩

private abbrev tritSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a ≤ 2

private def sevenRegRandSub : SubroutineCode (wordBasis true) 7 1 :=
  { sevenRegDetSub with code := .rand 5 5 }

private theorem sevenRegRand_setup_bdd {x₁ : Data 7} (hb : x₁.regs sevenRegRandSub.baseReg = 0)
    (hpar : ∀ j : Fin 1, x₁.regs (sevenRegRandSub.initParams j) = 1) :
    ExecCodeDistBounded 5 1 sevenRegRandSub.initSetup x₁ (PMF.pure (x₁.write 0 1)) (1 : ℝ≥0∞) := by
  simpa [sevenRegRandSub] using ExecCodeDistBounded.of_execBoundedExact (sevenReg_setup_eb hb hpar)

private theorem sevenRegRand_code_bdd {x : Data 7} (h5 : x.regs 5 = 2) :
    ExecCodeDistBounded 5 1 sevenRegRandSub.code x
      ((ProbComp.unifFin 2).eval.map fun k : Fin 3 => x.set 5 k.val) (1 : ℝ≥0∞) :=
  execDistBounded_rand h5 (by decide)

private noncomputable abbrev sevenRegRandCert :
    Randomized.StateTransitionImpl sevenRegRandSub tritSpec 5 0 (fun _ => 1) .unit where
  Seed := PUnit
  seedLaw := PMF.pure .unit
  space := 1
  spanTime := 6
  setupTime := 1
  initPotential := 0
  charge _ _ := 1
  rep _ _ x := x.Bounded 5 ∧ x.mem 0 = 1
  potential _ _ := 0
  encode _ _ := 2
  argMatch _ regs := regs 5 = 2
  decode _ regs := some (regs 5)
  bounded hr := hr.1
  arguments_fit _ _ _ _ := show Fits 5 2 by decide
  encode_matches _ _ := rfl
  rep_supported _ hmem hb' hr :=
    ⟨hb', (hmem 0 (by simp [Block.mem_footprint, Block.Owns])).trans hr.2⟩
  potential_supported _ _ _ := rfl
  clear_nodup := by dsimp [sevenRegRandSub, sevenRegDetSub]; decide
  params_not_clear _ := by dsimp [sevenRegRandSub, sevenRegDetSub]; decide
  incCur_eval h1 hsum := sevenRegDetCert.incCur_eval h1 hsum
  span_exec _ hfr _ :=
    let ⟨he, hm, h3, h4, h6⟩ := sevenRegSpan_exec hfr; ⟨_, he, hm, h3, h4, fun _ => h6⟩
  setup_exec {x₁} hx hb hfr hpar _ := by
    refine ⟨PMF.pure (.unit, x₁.write 0 1), ?_, fun _ => by simp, fun p hp => by
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨hfr, ⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl, fun a ha => by
        simp only [Block.mem_footprint, Block.Owns] at ha
        exact Function.update_of_ne (by omega) ..⟩⟩
    simpa using (sevenRegRand_setup_bdd hb hpar).toExecCodeDist
  step_exec _ ν _ _ hsupp := by
    let μ (t : CoupledState PUnit PUnit (Data 7)) :=
      (ProbComp.unifFin 2).eval.map fun k : Fin 3 =>
        (⟨.unit, .unit, t.data.set 5 k.val⟩ : CoupledState PUnit PUnit (Data 7))
    refine ⟨μ, fun _ => 1, fun t ht => ?_, fun θ => by
      cases θ
      simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def],
      fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩
    exact ⟨by simpa [μ, PMF.map_comp, Function.comp_def] using
        (sevenRegRand_code_bdd (hsupp t ht).2.2).toExecCodeDist, fun q hq => by
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
        ⟨(hsupp t ht).2.1.1.set (fits_of_lt_four (by decide) (by omega)), (hsupp t ht).2.1.2⟩,
        fun _ _ => rfl⟩⟩

/-- `adjustRandStateTransition` with non-dyadic `ProbComp.unifFin 2` (`Fin 3`) randomness, nonzero
`base = 1`, nonempty `initParams` (`k_init = 1`), and nonempty `inRegs = [5]`. -/
example :
    (adjustRandStateTransition (C := 2) (a := 1) (base := 1) (w₂ := 3) sevenRegRandCert [5] [5]
      (by decide) (by decide) (show Fits 3 (1 + packedWords 1 5 3) by decide)
      (fun h => absurd h (by decide))
      (fun _ h => by dsimp [sevenRegRandSub, sevenRegDetSub] at h; omega)
      (fun i h => by fin_cases i <;> simp [sevenRegRandSub, sevenRegDetSub] at h ⊢)
      (fun i h => by simp only [List.mem_singleton] at h; subst h; rfl)
      (fun _ {_} _ _ _ _ => show Fits 3 2 by decide)
      (fun _ _ _ h => by simp [h 5 (by simp)])
      (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial,
        trivial, trivial⟩ hex)
      (fun {x₁} hx hb hfr hpar _ => ⟨PMF.pure (.unit, x₁.write 0 1),
        by simpa using sevenRegRand_setup_bdd hb hpar,
        fun _ => by simp, fun p hp => by
          rw [PMF.mem_support_pure_iff] at hp
          subst hp
          exact ⟨hfr, ⟨hx.write (hpar 0 ▸ hx.1 6), by simp [Data.write]⟩, le_rfl⟩⟩)
      (fun _ ν _ _ hsupp => by
        let μ (t : CoupledState PUnit PUnit (Data 7)) :=
          (ProbComp.unifFin 2).eval.map fun k : Fin 3 =>
            (⟨.unit, .unit, t.data.set 5 k.val⟩ : CoupledState PUnit PUnit (Data 7))
        refine ⟨μ, fun _ => 1, fun t ht => ⟨by
            simpa [μ, PMF.map_comp, Function.comp_def] using
              sevenRegRand_code_bdd (hsupp t ht).2.2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl,
              ⟨(hsupp t ht).2.1.1.set (fits_of_lt_four (by decide) (by omega)),
                (hsupp t ht).2.1.2⟩,
              fun _ i hi => by
                simp only [List.mem_singleton] at hi
                subst hi
                simpa [Data.set] using fits_of_lt_four (by decide) (by omega)⟩⟩,
          fun θ => by
            cases θ
            simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def],
          fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩)).space = packedWords 1 5 3 :=
  rfl

private noncomputable def uniformBits :
    (ops : List PUnit) → PMF (List (Sigma fun _ : PUnit => ℕ))
  | [] => PMF.pure []
  | _ :: os => (ProbComp.unifFin 1).eval.bind fun k : Fin 2 =>
      (uniformBits os).map fun rest => ⟨.unit, k.val⟩ :: rest

private abbrev coinOblivSpec : DataStructure.ObliviousSequenceSpec.{0, 0} where
  Op := PUnit
  Result _ := ℕ
  ValidOpSeq _ := True
  Contract ops tr := tr = uniformBits ops

private theorem uniformBits_append {α : Type*}
    (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result α))
    (next : SeqOutcome PUnit coinOblivSpec.Result α → Fin 2 → α) (os : List PUnit) :
    ((ν.bind fun t => ((ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
      (⟨.unit, next t k, k.val⟩ : StepOutcome PUnit ℕ α)).map (t.appendStep .unit)).map
      SeqOutcome.transcript).bind (fun pref => (uniformBits os).map (pref ++ ·)) =
      (ν.map SeqOutcome.transcript).bind fun pref =>
        (uniformBits (.unit :: os)).map (pref ++ ·) := by
  simp [uniformBits, SeqOutcome.appendStep, PMF.map_bind, PMF.bind_bind, PMF.map_comp,
    Function.comp_def, List.append_assoc]

private theorem sixReg_obliv_steps (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁)
    (decode : PUnit → (Fin 6 → ℕ) → Option ℕ)
    (hdec_ok : ∀ (x : Data 6) (k : Fin 2), decode .unit ((x.set 5 1).set 5 k.val).regs = some k.val)
    (ops : List PUnit) (ν : PMF (SeqOutcome PUnit coinOblivSpec.Result (Data 6)))
    (hinv : ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.mem 1 = 1) :
    ∃ νf, ExecStepsBounded (sixRegRandSub isExact) coinOblivSpec PUnit w₁ 2 0 2
      (fun _ _ => 0) decode ops ν νf ((ops.map fun _ => 3).sum : ℝ≥0∞) ∧
      νf.map SeqOutcome.transcript =
        (ν.map SeqOutcome.transcript).bind fun pref => (uniformBits ops).map (pref ++ ·) := by
  induction ops generalizing ν with
  | nil => exact ⟨ν, .nil ν, by simp [uniformBits]⟩
  | cons o os ih =>
    cases o
    let next (t : SeqOutcome PUnit coinOblivSpec.Result (Data 6)) (k : Fin 2) :=
      (t.data.set 5 1).set 5 k.val
    let μ (t : SeqOutcome PUnit coinOblivSpec.Result (Data 6)) :=
      (ProbComp.unifFin 1).eval.map fun k : Fin 2 =>
        (⟨.unit, next t k, k.val⟩ : StepOutcome PUnit ℕ (Data 6))
    obtain ⟨νf, hrest, htr⟩ := ih (ν.bind fun t => (μ t).map (t.appendStep .unit)) fun q hq => by
      obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
      obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hqt
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
      exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
        (fits_of_lt_four hw₁ (by omega)), (hinv t ht).2⟩
    refine ⟨νf, ?_, htr.trans (uniformBits_append ν next os)⟩
    have hcons := Randomized.ExecStepsBy.cons (P := sixRegRandSub isExact) (S := coinOblivSpec)
      (Latent := PUnit) (w := w₁) (base := 0) (space := 2) (encode := fun _ _ => 0)
      (decode := decode) (T_step := fun _ => (3 : ℝ≥0∞)) (fun t ht => by
        have hp : (sixRegRandSub isExact).prepare (fun _ _ => 0) PUnit.unit t.data = t.data := by
          ext q
          · simp [SubroutineCode.prepare, sixRegRandSub, sixRegDetSub]
          · rfl
        refine ⟨(hinv t ht).1, fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h,
          by rw [hp]; exact (hinv t ht).1, by
            rw [hp]
            simpa [μ, next, PMF.map_comp, Function.comp_def] using
              sixReg_randCode_bdd isExact hw₁ (hinv t ht).2,
          fun q hq => by
            obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hq
            exact ⟨((hinv t ht).1.set (fits_of_lt_four hw₁ (by decide))).set
              (fits_of_lt_four hw₁ (by omega)), hdec_ok t.data k, fun _ _ => rfl⟩⟩) hrest
    simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hcons

/-- Uses an unguarded total decoder `fun _ regs => some (regs 5)` to witness that
`adjustObliviousSequence` needs no universal register-width hypothesis via `saturatingDecode`. -/
private noncomputable abbrev sixRegOblivCert (isExact : Bool) (w₁ : ℕ) (hw₁ : 2 ≤ w₁) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (sixRegRandSub isExact) coinOblivSpec w₁ 0
      Fin.elim0 where
  Latent := PUnit
  space := 2
  spanTime := 5
  setupTime := 2
  initPotential := 0
  charge _ := 3
  initInv ν := ∀ t ∈ ν.support, t.data.Bounded w₁ ∧ t.data.mem 1 = 1
  encode _ _ := 0
  decode _ regs := some (regs 5)
  bounded hinv t ht := (hinv t ht).1
  clear_nodup := by dsimp [sixRegRandSub, sixRegDetSub]; decide
  params_not_clear j := j.elim0
  incCur_eval h1 hsum := (sixRegDetCert isExact w₁ hw₁).incCur_eval h1 hsum
  span_exec hx hfr hpar := (sixRegDetCert isExact w₁ hw₁).span_exec hx hfr hpar
  setup_exec {x₁} hx _ hfr _ _ := by
    refine ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
      by simpa using (sixReg_setup_bdd isExact hw₁ x₁).toExecCodeDist,
      fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩,
      fun t ht => by
        rw [PMF.mem_support_pure_iff] at ht
        subst ht
        exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, hfr, fun a ha => by
          simp only [Block.mem_footprint, Block.Owns] at ha
          exact Function.update_of_ne (by omega) ..⟩⟩
  steps_exec ops ν₀ _ hinv := by
    obtain ⟨νf, hs, htr⟩ := sixReg_obliv_steps isExact hw₁ (fun _ regs => some (regs 5))
      (fun _ _ => by simp [Data.set]) ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
        exact hinv u hu
    exact ⟨νf, _, hs.mono_step (fun h => h.toExecCodeDist),
      htr.trans (by
      simp only [PMF.bind_map, Function.comp_def, SeqOutcome.ofLatentState, List.nil_append,
        PMF.bind_const]
      exact PMF.map_id _), by simp⟩

private theorem sixReg_obliv_hsetup_bdd (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) :
    OblivSetupHyp (sixRegOblivCert isExact w₁ hw₁) :=
  fun {x₁} hx _ hfr _ _ => ⟨PMF.pure ⟨.unit, (x₁.set 5 1).write 1 1⟩,
    by simpa using sixReg_setup_bdd isExact hw₁ x₁,
    fun t ht => by
      rw [PMF.mem_support_pure_iff] at ht
      subst ht
      exact hfr,
    fun t ht => by
      rw [PMF.mem_support_pure_iff] at ht
      subst ht
      exact ⟨(sixReg_setup_exec isExact hw₁ x₁).bounded hx, by simp [Data.write]⟩⟩

private theorem sixReg_obliv_hsteps_bdd (isExact : Bool) {w₁ w₂ : ℕ} (hw₁ : 2 ≤ w₁) (hw₂ : 2 ≤ w₂) :
    OblivStepsHyp (sixRegOblivCert isExact w₁ hw₁) w₂ [5] := fun ops ν₀ _ hinv => by
  obtain ⟨νf, hs, htr⟩ := sixReg_obliv_steps isExact hw₁
    (saturatingDecode w₂ [5] (sixRegOblivCert isExact w₁ hw₁).decode)
    (fun _ k => by
      have hk := fits_of_lt_four hw₂ (show k.val < 4 by omega)
      simp [saturatingDecode, Data.set, Nat.min_eq_left (Nat.le_sub_one_of_lt hk)])
    ops (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact hinv u hu
  exact ⟨νf, _, hs,
    htr.trans (by
      simp only [PMF.bind_map, Function.comp_def, SeqOutcome.ofLatentState, List.nil_append,
        PMF.bind_const]
      exact PMF.map_id _), by simp⟩

private noncomputable abbrev mkAdjObliv (isExact : Bool) (w₁ w₂ C a base : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : Fits w₂ (base + packedWords 2 w₁ w₂)) :=
  adjustObliviousSequence (C := C) (a := a) (base := base) (w₂ := w₂)
    (sixRegOblivCert isExact w₁ hw₁) [] [5] hw₂ hC hfit
    (fun _ j => j.elim0) (fun j => j.elim0)
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (sixReg_obliv_hsetup_bdd isExact hw₁) (sixReg_obliv_hsteps_bdd isExact hw₁ hw₂)

private noncomputable abbrev mkAdjRedObliv (isExact : Bool) (w₁ w₂ C a base : ℕ) (hw₁ : 2 ≤ w₁)
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_tot : Fits w₂ (base + (packedWords 2 w₁ w₂ + (randBidirRegs 6 C a + 1)))) :=
  adjustAndReduceObliviousSequence (C := C) (a := a) (base := base) (w₂ := w₂)
    (sixRegOblivCert isExact w₁ hw₁) layout6to6 (5 : Fin 6) (by decide) (by decide)
    (constTwoSpacePhys (n := 6) (by omega)) hw₂ hC hfit_tot
    (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
    (fun {x} _ hfr hpar => by
      obtain ⟨he, hm, hb, hf, hout⟩ := constTwoSpacePhys_exec (n := 6) (by omega) hw₂ hfr
      have h5 : x.regs 5 = w₁ := by simpa only [Fin.snoc_last] using hpar (Fin.last 0)
      exact ⟨_, he, hm, hb, hf, Fin.lastCases (by
          simpa only [Fin.snoc_last] using (hout 5 (by decide) (by decide)).trans h5)
        fun j => j.elim0⟩)
    (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
    (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩
      hex)
    (sixReg_obliv_hsetup_bdd isExact hw₁) (sixReg_obliv_hsteps_bdd isExact hw₁ hw₂)

/-- Non-vacuous uniform `ObliviousSequenceImpl` witnesses: single compiled `SubroutineCode` across
arbitrary `(w₁, w₂, base)` with `Fits w₂ w₁`, width-rule
`Randomized.ObliviousSequenceImpl.bindLastInitParam` (`w₁ = 2 * w₂`, zero extra initParams),
`.toStandard` transport, uniform 6-register `layout6to6` (`spanTime = 24`), and 5-register
width-rule `layout6to5` (`spanTime = 25`). -/
example (isExact : Bool) (C a : ℕ) :
    let P' := adjustRandSubroutineCode isExact C a (sixRegRandSub isExact) [] [5]
    let P_wr := (adjustRandSubroutineCode isExact 2 a (sixRegRandSub isExact) []
      [5]).bindLastInitParam doubleWidthInit
    let L6 := liftSubroutineLayoutUniform (3 * oversampleCap C a) layout6to6 (5 : Fin 6)
      (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact P' L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    let L5 := liftSubroutineLayout (3 * oversampleCap 2 a) layout6to5
    let P5 := reduceSubroutineCode exactAdditiveSimExact P_wr L5
      (uniformAllocSpanPhysWithWidthRule L5 doubleWidthInit
        (constTwoSpacePhys (n := 5) (by omega)))
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + packedWords 2 w₁ w₂) →
      ∃ cert : Randomized.ObliviousSequenceImpl.{0, 0, 0} P' coinOblivSpec w₂ base
          (Fin.snoc Fin.elim0 w₁),
        ∃ ν₀, ExecCodeDist w₂ P'.initFresh (mkInitData1 P' base w₁) (ν₀.map LatentState.data)
          cert.initTime ∧ cert.initInv ν₀) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ → Fits w₂ (base + packedWords 2 (2 * w₂) w₂) →
      Nonempty (Randomized.ObliviousSequenceImpl.{0, 0, 0} P_wr coinOblivSpec w₂ base
        Fin.elim0)) ∧
    (∀ (w₁ w₂ base : ℕ), 2 ≤ w₁ → 2 ≤ w₂ → w₁ ≤ C * w₂ → Fits w₂ w₁ →
      Fits w₂ (base + (packedWords 2 w₁ w₂ + (randBidirRegs 6 C a + 1))) →
      ∃ cert : Randomized.ObliviousSequenceImpl.{0, 0, 0} P6 coinOblivSpec w₂ base
          (Fin.snoc Fin.elim0 w₁),
        cert.spanTime = 24 ∧
        ∃ ν₀, ExecCodeDist w₂ P6.initFresh (mkInitData1 P6 base w₁) (ν₀.map LatentState.data)
          cert.initTime ∧ cert.initInv ν₀) ∧
    (∀ (w₂ base : ℕ), 3 ≤ w₂ →
      Fits w₂ (base + (packedWords 2 (2 * w₂) w₂ + (randBidirRegs 6 2 a + 1))) →
      ∃ cert : Randomized.ObliviousSequenceImpl.{0, 0, 0} P5 coinOblivSpec w₂ base Fin.elim0,
        cert.spanTime = 25 ∧
        ∃ ν₀, ExecCodeDist w₂ P5.initFresh
          ⟨fun q => if q = P5.frontierReg then base else 0, fun _ => 0⟩ (ν₀.map LatentState.data)
          cert.initTime ∧ cert.initInv ν₀) ∧
    (mkAdjObliv isExact 2 4 1 1 1 (by decide) (by decide) (by decide) (by decide)).space = 1 ∧
    (mkAdjObliv isExact 5 3 2 1 1 (by decide) (by decide) (by decide) (by decide)).space = 4 ∧
    Nonempty (Randomized.ObliviousSequenceImpl.{0, 0, 0}
      (adjustRandSubroutineCode isExact 2 1 (sixRegRandSub isExact) [] [5]).toStandard
      coinOblivSpec 3 1 (Fin.snoc Fin.elim0 5)) ∧
    (mkAdjRedObliv isExact 8 10 1 0 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 8 10 + (randBidirRegs 6 1 0 + 1) ∧
    (mkAdjRedObliv isExact 14 9 2 0 1 (by decide) (by decide) (by decide) (by decide)).space =
      packedWords 2 14 9 + (randBidirRegs 6 2 0 + 1) := by
  refine ⟨fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_, fun w₂ base hw₂ hfit => ?_,
    fun w₁ w₂ base hw₁ hw₂ hC hw₁f hfit => ?_, fun w₂ base hw₂ hfit => ?_,
    by cases isExact <;> rfl, by cases isExact <;> rfl,
    ⟨(mkAdjObliv isExact 5 3 2 1 1 (by decide) (by decide) (by decide) (by decide)).toStandard⟩,
    rfl, rfl⟩
  · let cert := mkAdjObliv isExact w₁ w₂ C a base hw₁ hw₂ hC hfit
    obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre (adjustRandSubroutineCode isExact C a
      (sixRegRandSub isExact) [] [5]) (hfit.of_le (Nat.le_add_right _ _)) hw₁f
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap C a)).2.1)
    obtain ⟨ν₀, hcd, hinv, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
    exact ⟨cert, ν₀, hcd, hinv⟩
  · exact ⟨(mkAdjObliv isExact (2 * w₂) w₂ 2 a base (by omega) (by omega) le_rfl
      hfit).bindLastInitParam doubleWidthInit (fun x _ => doubleWidthInit_exec hw₂ x)
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap 2 a)).1)
      (by
        dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
        simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap 2 a)).2.1)
      (fun j => j.elim0)⟩
  · let cert := mkAdjRedObliv isExact w₁ w₂ C a base hw₁ hw₂ hC hfit
    let L6 := liftSubroutineLayoutUniform (3 * oversampleCap C a) layout6to6 (5 : Fin 6)
      (by decide) (by decide)
    let P6 := reduceSubroutineCode exactAdditiveSimExact
      (adjustRandSubroutineCode isExact C a (sixRegRandSub isExact) [] [5]) L6
      (uniformAllocSpanPhys L6 (constTwoSpacePhys (n := 6) (by omega)))
    obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre P6 (hfit.of_le (Nat.le_add_right _ _)) hw₁f
      (L6.params_not_frontier (Fin.last 0))
    obtain ⟨ν₀, hcd, hinv, _⟩ := cert.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
    exact ⟨cert, rfl, ν₀, hcd, hinv⟩
  · have hw₁' : 2 ≤ 2 * w₂ := by omega
    have hw₂' : 2 ≤ w₂ := by omega
    let cert := adjustAndReduceObliviousSequenceWithWidthRule (C := 2) (a := a) (base := base)
      (w₂ := w₂) (sixRegOblivCert isExact (2 * w₂) hw₁') layout6to5 doubleWidthInit
      (constTwoSpacePhys (n := 5) (by omega)) doubleWidthInit_isRegOnlyCode hw₂' le_rfl
      (fun x _ => let ⟨y, hy, _, hy0⟩ := doubleWidthInit_exec hw₂ x; ⟨y, hy, hy0⟩) hfit
      (fun _ j => j.elim0) (fun j₁ => j₁.elim0) (fun j => j.elim0)
      (fun _ hfr _ => by
        obtain ⟨he, hm, hb, hf, _⟩ := constTwoSpacePhys_exec (n := 5) (by omega) hw₂' hfr
        exact ⟨_, he, hm, hb, hf, fun j => j.elim0⟩)
      (fun _ h => by simp [sixRegRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
      (fun _ {_} _ _ _ _ h => by simp [sixRegRandSub, sixRegDetSub] at h)
      (fun _ _ _ hex => ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial,
        trivial⟩ hex)
      (sixReg_obliv_hsetup_bdd isExact hw₁') (sixReg_obliv_hsteps_bdd isExact hw₁' hw₂')
    have hx₀ : Data.Bounded w₂ ⟨fun q : Fin 5 => if q = 4 then base else 0, fun _ => 0⟩ :=
      ⟨fun q => by dsimp only; split_ifs; exacts [hfit.of_le (Nat.le_add_right _ _), fits_zero w₂],
        fun _ => fits_zero w₂⟩
    obtain ⟨ν₀, hcd, hinv, _⟩ := cert.initFresh_exec hx₀ (by simp [reduceSubroutineCode,
      liftSubroutineLayout, layout6to5]) (fun j => j.elim0) (fun _ _ => rfl)
    exact ⟨cert, rfl, ν₀, hcd, hinv⟩

/-- `wrapRandBidirBody_execCodeDistBounded` lifts a shrinking-regime (`w₁ = 5 → w₂ = 3`)
`ExecCodeDistBounded.loopUntil_iter` derivation directly with no loop-form hypothesis. -/
example :
    let c : Code (wordBasis false) 2 := .loopUntil (.eq 0 1) (.op (.const 0 1))
    let src : Data 2 := (⟨fun _ => 0, fun _ => 0⟩ : Data 2).set 1 1
    let tgt := initBidirData 2 (3 * oversampleCap 2 0) 0 1 5 3 src
    ∃ μ,
      ExecCodeDistBounded 3 (0 + packedWords 1 5 3) (wrapRandBidirBody false 2 0 [] [] c) tgt μ
        ((randStepFactor 2 0 5 3 (maxConstBits c) : ℝ≥0∞) * 4 +
          ((randBodyOverhead 2 2 0 5 3 + ioOverhead (3 * oversampleCap 2 0) 0 0 : ℕ) : ℝ≥0∞)) ∧
      μ.map (fixedDecode 2 (3 * oversampleCap 2 0) 0 1 5 3) = PMF.pure (src.set 0 1) := by
  intro c src tgt
  have h1 : Fits 5 1 := by decide
  have hinit := initBidirData_multiRel (r := 2) (d := 3 * oversampleCap 2 0) (base := 0) (S := 1)
    (w₁ := 5) (w₂ := 3) (x₀ := src) (bgMem := fun _ => 0)
    (by decide) (by decide) (by decide) (by decide)
    ⟨fun i => by fin_cases i <;> simp [src, h1, fits_zero], fun _ => fits_zero 5⟩
    (fun _ => fits_zero 3)
  have h0 : ExecBoundedExact (B := wordBasis false) 5 1 (.op (.const 0 1)) src (src.set 0 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits h1])
  have hstep : ExecCodeDistBounded (B := wordBasis false) 5 1 (.op (.const 0 1)) src
      (PMF.pure (src.set 0 1)) 1 := by
    simpa using ExecCodeDistBounded.of_execBoundedExact h0
  have hloop : ExecCodeDistBounded (B := wordBasis false) 5 1 c src (PMF.pure (src.set 0 1)) 4 :=
    (ExecCodeDistBounded.loopUntil_iter (μl := fun _ => PMF.pure (src.set 0 1)) (Tl := fun _ => 1)
      (by simp [Cond.Holds, src]) hstep fun y hy => by
        obtain rfl : y = src.set 0 1 := by simpa using hy
        exact .loopUntil_exit (by simp [Cond.Holds, src])).congr_dist (by simp) (by
          simp
          norm_num)
  obtain ⟨μ, hcd, -, hmap⟩ := wrapRandBidirBody_execCodeDistBounded (isExact := false) (C := 2)
    (a := 0) (base := 0) (S := 1) (w₁ := 5) (w₂ := 3) (by decide) (by decide) (by decide) [] []
    hinit.1 (fun _ _ => rfl) hinit.2.1 (fun _ h => nomatch h) hloop
  exact ⟨μ, hcd, hmap⟩

private abbrev retryZeroSpec : StateTransitionSpec.{0, 0, 0} where
  State := PUnit
  Op := PUnit
  Result _ := ℕ
  valid _ _ := True
  step _ _ _ a := a = 0

private abbrev zeroOblivSpec : DataStructure.ObliviousSequenceSpec.{0, 0} where
  Op := PUnit
  Result _ := ℕ
  ValidOpSeq _ := True
  Contract ops tr := tr = PMF.pure (ops.map fun _ => ⟨.unit, 0⟩)

private def retryRandSub (isExact : Bool) : SubroutineCode (wordBasis isExact) 6 0 :=
  { sixRegDetSub isExact with
    code := .seq (.seq (.op (.const 5 1)) (.op (.load 0 5))) (.loop (.eq 5 0) (.rand 5 0)) }

private theorem retryRand_code_bdd (isExact : Bool) {w₁ : ℕ} (hw₁ : 2 ≤ w₁) {x : Data 6}
    (hm : x.mem 1 = 1) :
    ExecCodeDistBounded w₁ 2 (retryRandSub isExact).code x
      (PMF.pure ((x.set 0 1).set 5 0)) (10 : ℝ≥0∞) := by
  have h1f := fits_of_lt_four hw₁ (by decide : 1 < 4)
  let s_exit : Data 6 := (x.set 0 1).set 5 0
  let s_loop : Data 6 := (x.set 0 1).set 5 1
  have hpre_eq : (x.set 5 1).set 0 1 = s_loop := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  have hset0 : s_loop.set 5 0 = s_exit := Data.set_set ..
  have hset1 : s_loop.set 5 1 = s_loop := Data.set_set ..
  have hpre1 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.const 5 1)) x (x.set 5 1) 1 :=
    .op trivial (by simp [Op.eval, Data.put_of_fits h1f])
  have hpre2 : ExecBoundedExact (B := wordBasis isExact) w₁ 2 (.op (.load 0 5)) (x.set 5 1)
      s_loop 1 :=
    .op (by simp [Op.BoundedAccess, Data.set]) (by simp [Op.eval, hm, hpre_eq])
  have hpre : ExecCodeDistBounded (B := wordBasis isExact) w₁ 2
      ((Code.op (.const 5 1)).seq (.op (.load 0 5))) x (PMF.pure s_loop) 2 := by
    simpa using ExecCodeDistBounded.of_execBoundedExact (hpre1.seq hpre2)
  let μ_body : Data 6 → PMF (Data 6) :=
    fun z => (ProbComp.unifFin 1).eval.map fun k => z.set 5 k.val
  have hrand : ExecCodeDistBounded (B := wordBasis isExact) w₁ 2 (.rand 5 0) s_loop
      (μ_body s_loop) 1 :=
    execDistBounded_rand (by simp [s_loop, Data.set]) h1f
  have hinv : ∀ z, z = s_loop → Cond.Holds (.eq 5 0) z → ∀ y ∈ (μ_body z).support,
      Probability.PMF.LoopStateInv (Cond.Holds (.eq 5 0)) (· = s_loop) (· = s_exit) y := by
    rintro _ rfl _ y hy
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    fin_cases k
    · exact Or.inr ⟨by simp [Cond.Holds, s_loop, Data.set], hset0⟩
    · exact Or.inl ⟨by simp [Cond.Holds, s_loop, Data.set], hset1⟩
  have hp_exit : ∀ z, z = s_loop → Cond.Holds (.eq 5 0) z →
      (1 / 2 : ℝ≥0∞) ≤ (μ_body z).toOuterMeasure {y | ¬Cond.Holds (.eq 5 0) y} := by
    classical
    rintro _ rfl _
    calc (1 / 2 : ℝ≥0∞) = (ProbComp.unifFin 1).eval (0 : Fin 2) := by simp [one_div]
      _ ≤ μ_body s_loop s_exit := by
          rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
          simp [hset0]
      _ = (μ_body s_loop).toOuterMeasure {s_exit} := (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := MeasureTheory.OuterMeasure.mono _ <| Set.singleton_subset_iff.mpr <| by
          simp [Cond.Holds, s_exit, Data.set]
  have hx0 : Probability.PMF.LoopStateInv (Cond.Holds (.eq 5 0)) (· = s_loop) (· = s_exit) s_loop :=
    Or.inl ⟨by simp [Cond.Holds, s_loop, Data.set], rfl⟩
  have hloop_raw := ExecCodeDistBounded.loop_geometric (w := w₁) (L := 2) (cond := .eq 5 0)
    (body := (.rand 5 0 : Code (wordBasis isExact) 6)) (· = s_loop) (· = s_exit) (μ_body := μ_body)
    (T_body := fun _ => 1) (B_body := 1) (p_exit := 1 / 2) (by norm_num) (by simp)
    (by rintro _ rfl _; exact hrand) (by intros; exact le_rfl) hinv hp_exit hx0
  have hdist : Probability.PMF.loopExit (Cond.Holds (.eq 5 0)) μ_body s_loop = PMF.pure s_exit := by
    rw [← PMF.bind_pure (Probability.PMF.loopExit ..),
      Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure s_exit) fun z hz =>
        congrArg PMF.pure
          (Probability.PMF.mem_support_loopExit (by norm_num) hinv hp_exit hx0 hz).1.2,
      PMF.bind_const]
  have hloop : ExecCodeDistBounded (B := wordBasis isExact) w₁ 2 (.loop (.eq 5 0) (.rand 5 0))
      s_loop (PMF.pure s_exit) 8 :=
    hloop_raw.congr_dist hdist (le_of_eq <| by
      rw [ENNReal.div_eq_inv_mul, one_div, inv_inv]
      norm_num)
  exact (hpre.seq_pure hloop).mono (by norm_num : (2 : ℝ≥0∞) + 8 ≤ 10)

private theorem retryRand_step_bdd (isExact : Bool)
    (ν : PMF (CoupledState PUnit PUnit (Data 6)))
    (hsupp : ∀ t ∈ ν.support, True ∧ (t.data.Bounded 5 ∧ t.data.mem 1 = 1) ∧ True) :
    let f (t : CoupledState PUnit PUnit (Data 6)) : CoupledState PUnit PUnit (Data 6) :=
      ⟨.unit, .unit, (t.data.set 0 1).set 5 0⟩
    ∃ (μ : CoupledState PUnit PUnit (Data 6) → PMF (CoupledState PUnit PUnit (Data 6)))
      (T : CoupledState PUnit PUnit (Data 6) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDistBounded 5 2 (retryRandSub isExact).code t.data ((μ t).map CoupledState.data)
          (T t) ∧
        ∀ q ∈ (μ t).support, q = f t ∧ (q.data.Bounded 5 ∧ q.data.mem 1 = 1)) ∧
      (∀ θ', ((ν.bind μ).map CoupledState.seed) θ' ≤ 1 * (PMF.pure .unit) θ') ∧
      (∀ _ : True, ∃ s', ∀ q ∈ (ν.bind μ).support, q.state = s') ∧
      (∑' t, ν t * (T t + ∑' q, μ t q * ((0 : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν t * (((10 : ℕ) : ℝ≥0∞) + ((0 : ℕ) : ℝ≥0∞)) := by
  let f (t : CoupledState PUnit PUnit (Data 6)) : CoupledState PUnit PUnit (Data 6) :=
    ⟨.unit, .unit, (t.data.set 0 1).set 5 0⟩
  exact ⟨fun t => PMF.pure (f t), fun _ => 10, fun t ht =>
    ⟨by simpa [f] using retryRand_code_bdd isExact (by decide) (hsupp t ht).2.1.2, fun q hq => by
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hq
      exact ⟨rfl, ((hsupp t ht).2.1.1.set (by decide)).set (fits_zero 5), (hsupp t ht).2.1.2⟩⟩,
    fun θ => by cases θ; simp [f, PMF.map_bind], fun _ => ⟨.unit, fun _ _ => rfl⟩, by simp⟩

private noncomputable abbrev retryRandCert (isExact : Bool) :
    Randomized.StateTransitionImpl (retryRandSub isExact) retryZeroSpec 5 0 Fin.elim0 .unit :=
  { sixRegRandCert isExact 5 (by decide) with
    charge := fun _ _ => 10
    step_exec := fun _ ν _ _ hsupp =>
      let ⟨μ, T, hst, hs, h1, ha⟩ := retryRand_step_bdd isExact ν hsupp
      ⟨μ, T, fun t ht => ⟨(hst t ht).1.toExecCodeDist, fun q hq => by
        obtain ⟨rfl, hr⟩ := (hst t ht).2 q hq
        exact ⟨0, rfl, rfl, hr, fun _ _ => rfl⟩⟩, hs, fun _ => h1 trivial, ha⟩ }

private theorem retryObliv_steps (isExact : Bool) (decode : PUnit → (Fin 6 → ℕ) → Option ℕ)
    (hdec : ∀ x : Data 6, decode .unit ((x.set 0 1).set 5 0).regs = some 0) (ops : List PUnit)
    (ν : PMF (SeqOutcome PUnit.{1} zeroOblivSpec.Result (Data 6)))
    (hinv : ∀ t ∈ ν.support, t.data.Bounded 5 ∧ t.data.mem 1 = 1) :
    ∃ νf, ExecStepsBounded (retryRandSub isExact) zeroOblivSpec PUnit.{1} 5 2 0 2 (fun _ _ => 0)
      decode ops ν νf ((ops.map fun _ => 10).sum : ℝ≥0∞) ∧
      νf.map SeqOutcome.transcript =
        (ν.map SeqOutcome.transcript).map (· ++ ops.map fun _ => ⟨.unit, 0⟩) := by
  induction ops generalizing ν with
  | nil => exact ⟨ν, .nil ν, by simp [PMF.map, Function.comp_def]⟩
  | cons o os ih =>
    cases o
    let μ (t : SeqOutcome PUnit.{1} zeroOblivSpec.Result (Data 6)) :=
      PMF.pure (⟨.unit, (t.data.set 0 1).set 5 0, 0⟩ : StepOutcome PUnit.{1} ℕ (Data 6))
    obtain ⟨νf, hrest, htr⟩ := ih (ν.bind fun t => (μ t).map (t.appendStep .unit)) fun q hq => by
      obtain ⟨t, ht, hqt⟩ := (PMF.mem_support_bind_iff ..).mp hq
      obtain rfl : q = t.appendStep .unit ⟨.unit, (t.data.set 0 1).set 5 0, 0⟩ := by
        simpa [μ] using hqt
      exact ⟨((hinv t ht).1.set (by decide)).set (fits_zero 5), (hinv t ht).2⟩
    refine ⟨νf, ?_, htr.trans <| by
      simp [μ, SeqOutcome.appendStep, List.append_assoc, PMF.map]⟩
    have hcons := ExecStepsBounded.cons (P := retryRandSub isExact) (S := zeroOblivSpec)
      (Latent := PUnit.{1}) (w := 5) (L_addr := 2) (base := 0) (space := 2) (encode := fun _ _ => 0)
      (decode := decode) (o := PUnit.unit) (T_step := fun _ => (10 : ℝ≥0∞)) (fun t ht => by
        have hp : (retryRandSub isExact).prepare (fun _ _ => 0) PUnit.unit t.data = t.data := by
          ext q <;> simp [SubroutineCode.prepare, retryRandSub, sixRegDetSub]
        refine ⟨(hinv t ht).1, fun _ h => by simp [retryRandSub, sixRegDetSub] at h,
          hp ▸ (hinv t ht).1,
          (by rw [hp]; simpa [μ] using retryRand_code_bdd isExact (by decide) (hinv t ht).2),
          fun q hq => by
            obtain rfl := (PMF.mem_support_pure_iff ..).mp hq
            exact ⟨((hinv t ht).1.set (by decide)).set (fits_zero 5), hdec t.data,
              fun _ _ => rfl⟩⟩) hrest
    simpa [ENNReal.tsum_mul_right, PMF.tsum_coe, Nat.cast_add] using hcons

private theorem retryObliv_hasSteps (isExact : Bool) (decode : PUnit → (Fin 6 → ℕ) → Option ℕ)
    (hdec : ∀ x : Data 6, decode .unit ((x.set 0 1).set 5 0).regs = some 0) (ops : List PUnit)
    (ν₀ : PMF (LatentState PUnit.{1} (Data 6)))
    (hinv : ∀ t ∈ ν₀.support, t.data.Bounded 5 ∧ t.data.mem 1 = 1) :
    ∃ (νf : PMF (SeqOutcome PUnit.{1} zeroOblivSpec.Result (Data 6))) (T : ℝ≥0∞),
      ExecStepsBounded (retryRandSub isExact) zeroOblivSpec PUnit.{1} 5 2 0 2 (fun _ _ => 0)
        decode ops (ν₀.map SeqOutcome.ofLatentState) νf T ∧
      zeroOblivSpec.Contract ops (νf.map SeqOutcome.transcript) ∧
      T ≤ ((0 : ℕ) : ℝ≥0∞) + (((ops.map fun _ => (10 : ℕ)).sum : ℕ) : ℝ≥0∞) := by
  obtain ⟨νf, hs, htr⟩ := retryObliv_steps isExact decode hdec ops
    (ν₀.map SeqOutcome.ofLatentState) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact hinv u hu
  exact ⟨νf, _, hs, by
    rw [htr, PMF.map_comp, PMF.map_comp]
    simp [Function.comp_def, SeqOutcome.ofLatentState, PMF.map, PMF.bind_const], by simp⟩

private noncomputable abbrev retryOblivCert (isExact : Bool) :
    Randomized.ObliviousSequenceImpl.{0, 0, 0} (retryRandSub isExact) zeroOblivSpec 5 0 Fin.elim0 :=
  { sixRegOblivCert isExact 5 (by decide) with
    charge := fun _ => 10
    steps_exec := fun ops ν₀ _ hinv =>
      let ⟨νf, T, hs, hc, ht⟩ :=
        retryObliv_hasSteps isExact (fun _ r => some (r 5)) (fun _ => rfl) ops ν₀ hinv
      ⟨νf, T, hs.mono_step (fun h => h.toExecCodeDist), hc, ht⟩ }

/-- Shrinking-regime (`w₁ = 5 → w₂ = 3`, `C = 2`, `a = 0`, `base = 1`) lifting of an unbounded Las
Vegas `ExecCodeDistBounded.loop_geometric` retry-loop data structure (no finite worst-case step
bound) through both `adjustRandStateTransition` (exercising `initFresh_exec` and `step_exec`) and
`adjustObliviousSequence` (exercising `initFresh_exec` and `steps_exec [.unit]`). -/
example (isExact : Bool) :
    let P' := adjustRandSubroutineCode isExact 2 0 (retryRandSub isExact) [] [5]
    (∃ cert : Randomized.StateTransitionImpl P' retryZeroSpec 3 1 (Fin.snoc Fin.elim0 5) .unit,
      ∃ ν₀ : PMF (cert.Seed × Data _),
        ExecCodeDist 3 P'.initFresh (mkInitData1 P' 1 5) (ν₀.map Prod.snd) cert.initTime ∧
        ∃ (μ' : CoupledState cert.Seed PUnit.{1} (Data _) →
            PMF (CoupledState cert.Seed PUnit.{1} (Data _)))
          (T' : CoupledState cert.Seed PUnit.{1} (Data _) → ℝ≥0∞),
          ∀ t ∈ (ν₀.map fun p => (⟨p.1, PUnit.unit, p.2⟩ : CoupledState ..)).support,
            ExecCodeDist 3 P'.code t.data ((μ' t).map CoupledState.data) (T' t)) ∧
    (∃ cert : Randomized.ObliviousSequenceImpl.{0, 0, 0} P' zeroOblivSpec 3 1
        (Fin.snoc Fin.elim0 5),
      ∃ ν₀ νf T, cert.initInv ν₀ ∧
        Randomized.ExecSteps P' zeroOblivSpec cert.Latent 3 1 cert.space cert.encode cert.decode
          [.unit] (ν₀.map SeqOutcome.ofLatentState) νf T ∧
        νf.map SeqOutcome.transcript = PMF.pure [⟨.unit, 0⟩]) := by
  have hfit : Fits 3 (1 + packedWords 2 5 3) := by decide
  have hspan : SpanAccessHyp (retryRandSub isExact) 5 Fin.elim0 := fun _ _ _ hex =>
    ExecBoundedExact.of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩ hex
  let cST := adjustRandStateTransition (C := 2) (a := 0) (base := 1) (w₂ := 3)
    (retryRandCert isExact) [] [5] (by decide) (by decide) hfit (fun h => absurd h (by decide))
    (fun j => j.elim0) (fun _ h => by simp [retryRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ h => by simp [retryRandSub, sixRegDetSub] at h)
    (fun _ _ _ h => by simp [h 5 (by simp)]) hspan (sixReg_rand_hsetup_bdd isExact (by decide))
    (fun _ ν _ _ hsupp =>
      let ⟨μ, T, hst, hs, h1, ha⟩ := retryRand_step_bdd isExact ν hsupp
      ⟨μ, T, fun t ht => ⟨(hst t ht).1, fun q hq => by
        obtain ⟨rfl, hr⟩ := (hst t ht).2 q hq
        exact ⟨0, rfl, rfl, hr, fun _ i hi => by
          obtain rfl : i = 5 := by simpa using hi
          exact fits_zero 3⟩⟩, hs, fun _ => h1 trivial, ha⟩)
  let cOb := adjustObliviousSequence (C := 2) (a := 0) (base := 1) (w₂ := 3)
    (retryOblivCert isExact) [] [5] (by decide) (by decide) hfit (fun h => absurd h (by decide))
    (fun j => j.elim0) (fun _ h => by simp [retryRandSub, sixRegDetSub] at h) (fun _ h => nomatch h)
    (fun _ {_} _ _ _ _ h => by simp [retryRandSub, sixRegDetSub] at h) hspan
    (sixReg_obliv_hsetup_bdd isExact (by decide)) (fun ops ν₀ _ hinv =>
      retryObliv_hasSteps isExact (saturatingDecode 3 [5] (retryOblivCert isExact).decode)
        (fun _ => by simp [saturatingDecode, Data.set]) ops ν₀ hinv)
  obtain ⟨hx₀, hfr₀, hpar₀⟩ := mkInitData1_pre
    (adjustRandSubroutineCode isExact 2 0 (retryRandSub isExact) [] [5])
    (show Fits 3 1 by decide) (show Fits 3 5 by decide)
    (by
      dsimp only [adjustRandSubroutineCode, adjustSubroutineCodeWith, uniformInitParams]
      simpa only [Fin.snoc_last] using (subWidthReg_disjoint 6 (3 * oversampleCap 2 0)).2.1)
  obtain ⟨ν₀, hcd, hseed, hsupp⟩ := cST.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
  obtain ⟨μ', T', hstep, -, -, -⟩ := cST.step_exec .unit
    (ν₀.map fun p => ⟨p.1, .unit, p.2⟩) (fun _ => ⟨.unit, fun _ _ => rfl⟩)
    (by simpa [PMF.map_comp, Function.comp_def] using hseed) fun t ht => by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact ⟨trivial, (hsupp p hp).2.1,
        ⟨fun _ _ => trivial, fun i h => by simp [retryRandSub, sixRegDetSub] at h⟩⟩
  obtain ⟨ν₀', -, hinv', -⟩ := cOb.initFresh_exec hx₀ hfr₀ hpar₀ (fun _ _ => rfl)
  obtain ⟨νf, T, hsteps, htr, -⟩ := cOb.steps_exec [.unit] ν₀' trivial hinv'
  exact ⟨⟨cST, ν₀, hcd, μ', T', fun t ht => (hstep t ht).1⟩,
    ⟨cOb, ν₀', νf, T, hinv', hsteps, htr⟩⟩

end CslibFrontierTests.WordRAMWordSizeDataStructure

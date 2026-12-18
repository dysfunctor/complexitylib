/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.FourRussians.BankLowering
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Shared Four-Russians Data-Structure Lowering Infrastructure

Standard-basis wrappers (`Op.IsStandard`, `toBaseOp`, `toBaseCode`, `opWritesOutside`,
`instDecidableOpWritesOutside`), mid-operation memory-confinement relations
(`evalGenericOpDetAvoid`, `avoidInstructionSet`, `evalGenericOpAvoid`, `ExecRandAvoid`,
`ExecCodeDistAvoid`), `O(qTab)` bank-span calculation (`bankSpanCode`, `bankSpanTime`),
fixed-capacity auxiliary layout and compilation (`subAuxCount`, `subAuxRegs`, `subLcReg`,
`subLfReg`, `subBaseReg`, `subWReg`, `subFrontierReg`, `subEnvReg`, `subScrReg`, `MixedSubLower`,
`compileMixedSubCode`), and reusable parameter-setup, allocation-span, and prefix-initialization
bodies (`initFullWordParamsCode`, `wrapAllocSpanBody`, `wrapInitPrefixBody`) over `capMixedOp` /
`capMixedCode` (in `CslibFrontier.Computability.WordRAM.FourRussians.Lowering`).

## Main definitions

- `Op.IsStandard`, `toBaseOp`, `toBaseCode`, `opWritesOutside`, `instDecidableOpWritesOutside`:
  standard-operation predicate, projection to the underlying basis, and decidable `[lo, hi)`
  write-avoidance predicate.
- `evalGenericOpDetAvoid`, `avoidInstructionSet`, `evalGenericOpAvoid`, `ExecRandAvoid`,
  `ExecCodeDistAvoid`: deterministic and randomized execution relations forbidding `.store` into
  the table-bank region `[lo, hi)`.
- `bankSpanCode`, `bankSpanTime`: `O(qTab)` register-only code computing table and scratch memory
  spans and its instruction bound.
- `subAuxCount`, `subAuxRegs`, `subLcReg`, `subLfReg`, `subBaseReg`, `subWReg`, `subFrontierReg`,
  `subEnvReg`, `subScrReg`: auxiliary register frame layout for lowered subroutines.
- `MixedSubLower`, `compileMixedSubCode`: fixed-capacity lowering interface and compiler into
  `Basis.standard` code.
- `initFullWordParamsCode`, `wrapAllocSpanBody`, `wrapInitPrefixBody`: full-word parameter setup,
  allocation-span body, and bank-building initialization prefix.

## Main results

- `opEval_preserves_inside`, `toBaseCode_not_readsWidth`, `ExecRandAvoid.toExecRand`,
  `ExecCodeDistAvoid.toExecCodeDist`, `ExecCodeDistAvoid.of_traceExec`, `ExecCodeDistAvoid.op`,
  `ExecCodeDistAvoid.const`, `ExecCodeDistAvoid.rand`: memory preservation, width independence of
  `toBaseCode`, forgetful projections, deterministic trace lifting, and single-instruction
  introduction rules for write-avoiding execution.
- `bankSpanCode_execWithin`, `bankSpanCode_not_readsWidth`, `bankSpanCode_isRegOnly`:
  `bankSpanCode` computes `B.tableWords` and `B.scrWords` in `bankSpanTime qTab` steps using only
  register instructions (no memory writes or width reads).
- `subAuxRegs_bounded`: word-boundedness for the canonical auxiliary register vector.
- `compileMixedSubCode_traceExec`, `compileMixedSubCode_execCodeDistAvoid`,
  `compileMixedSubCode_not_readsWidth`: deterministic and distributional lowering (plus width
  independence) for memory-confined capped code.
- `initFullWordParamsCode_execWithin`, `wrapAllocSpanBody_execWithin`,
  `buildBankCode_sub_execBounded`, `wrapInitPrefix_execWithin`, `exists_mixed_lower`,
  `exists_fw_lower`: parameter-setup, allocation-span, frame-instantiated bank-building,
  prefix-initialization, and shared mixed `(Lc, Lf)` and `L = w` lowering-context lemmas.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.Probability
open scoped ENNReal

/-! ## §1. Basis Capping, `Op.IsStandard`, and `opWritesOutside` -/

section

variable {F : MixedOpFamily} {B : Basis} {r : ℕ}

/-- Whether an uncapped `MixedOpFamily` operation uses only the base basis `B`. -/
@[expose] def Op.IsStandard : Op (F.toBasis B none none) r → Prop
  | .alu (.inr _) _ _ => False
  | _ => True

/-- Convert an `Op.IsStandard` mixed-basis op to its underlying basis `B`. -/
@[expose] def toBaseOp : Op (F.toBasis B none none) r → Op B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu (.inl f) d args => .alu f d args
  | .alu (.inr _) d _ => .const d 0
  | .load d a => .load d a
  | .store a s => .store a s

/-- Convert an `Op.IsStandard` mixed-basis `Code` program to `Code B r`. -/
@[expose] def toBaseCode : Code (F.toBasis B none none) r → Code B r :=
  _root_.Cslib.Program.Code.map (Sum.map toBaseOp id) id

private theorem exec_toBaseCode {w Lc Lf n : ℕ} {c : Code (F.toBasis B none none) r}
    {c' : Code (F.toBasis B (some Lc) (some Lf)) r} {x y : Data r}
    (hstd : Code.AllOps Op.IsStandard c) (hc : capMixedCode Lc Lf c = c')
    (h : Exec w c' x y n) : Exec w (toBaseCode c) x y n := by
  induction h generalizing c with
  | skip =>
    cases c <;> cases hc
    exact .skip
  | op hop =>
    cases c <;> try cases hc
    rename_i g
    rcases g with o | _ <;> cases hc
    cases o with
    | const | copy | load | store => exact .op hop
    | alu f _ _ => cases f with | inl _ => exact .op hop | inr _ => cases hstd
  | seq _ _ ih₁ ih₂ =>
    cases c <;> cases hc
    exact .seq (ih₁ hstd.1 rfl) (ih₂ hstd.2 rfl)
  | branch_pos hcond _ ih =>
    cases c <;> cases hc
    exact .branch_pos hcond (ih hstd.1 rfl)
  | branch_neg hcond _ ih =>
    cases c <;> cases hc
    exact .branch_neg hcond (ih hstd.2 rfl)
  | loop_exit hcond =>
    cases c <;> cases hc
    exact .loop_exit hcond
  | loop_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    exact .loop_iter hcond (ihb hstd rfl) (ihl hstd rfl)
  | loopUntil_exit hcond =>
    cases c <;> cases hc
    exact .loopUntil_exit hcond
  | loopUntil_iter hcond _ _ ihb ihl =>
    cases c <;> cases hc
    exact .loopUntil_iter hcond (ihb hstd rfl) (ihl hstd rfl)

/-- Lower `ExecWithin` over capped `Op.IsStandard` code to `toBaseCode`. -/
private theorem execWithin_toBaseCode {w Lc Lf T : ℕ}
    {c : Code (F.toBasis B none none) r} {x y : Data r}
    (hstd : Code.AllOps Op.IsStandard c) (he : ExecWithin w (capMixedCode Lc Lf c) x y T) :
    ExecWithin w (toBaseCode c) x y T :=
  let ⟨n, hn, h⟩ := he
  ⟨n, hn, exec_toBaseCode hstd rfl h⟩

/-- Predicate asserting that an instruction does not write inside `[lo, hi)`. -/
@[expose] def opWritesOutside (lo hi : ℕ) : Op B r → Data r → Prop
  | .store a _, x => x.regs a < lo ∨ hi ≤ x.regs a
  | _, _ => True

/-- Decidability of `opWritesOutside` by comparing the store address register to `[lo, hi)`. -/
instance instDecidableOpWritesOutside {lo hi : ℕ} (o : Op B r) (x : Data r) :
    Decidable (opWritesOutside lo hi o x) :=
  match o with
  | .store _ _ => inferInstanceAs (Decidable (_ < lo ∨ hi ≤ _))
  | .const _ _ | .copy _ _ | .alu _ _ _ | .load _ _ => isTrue trivial

/-- Every successful op satisfying `opWritesOutside lo hi` preserves `[lo, hi)` memory. -/
theorem opEval_preserves_inside {lo hi w : ℕ} {o : Op B r} {x y : Data r}
    (hw : opWritesOutside lo hi o x) (he : o.eval w x = some y) :
    ∀ a, lo ≤ a → a < hi → y.mem a = x.mem a := fun a ha1 ha2 =>
  Op.eval_modifies he a fun hmem => by
    cases o with
    | store _ _ =>
      simp only [Op.probes, Probe.writes, Finset.union_empty, Finset.mem_singleton] at hmem
      subst hmem
      dsimp only [opWritesOutside] at hw
      omega
    | const | copy | load | alu => simp only [Op.probes, Probe.writes, Finset.notMem_empty] at hmem

end

/-- Standard-basis `toBaseCode` preserves width-independence of `Code`. -/
theorem toBaseCode_not_readsWidth {F : MixedOpFamily} {r : ℕ}
    {c : Code (F.toBasis .standard none none) r} (h : ¬c.ReadsWidth) :
    ¬(toBaseCode c).ReadsWidth := by
  induction c with
  | skip | rand _ _ => exact id
  | op o =>
    cases o with
    | const | copy | load | store => exact id
    | alu f _ _ =>
      cases f with
      | inl val => exact fun h' => h h'
      | inr _ => exact fun h' => by cases h'
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    rintro (h' | h')
    · exact ih₁ (fun hs => h (Or.inl hs)) h'
    · exact ih₂ (fun hs => h (Or.inr hs)) h'
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-! ## §2. Mid-Operation Memory-Confinement Inductives -/

section Confinement

variable {B : Basis} {r : ℕ}

/-- Deterministic evaluator forbidding `.store` into `[lo, hi)`. -/
@[expose] def evalGenericOpDetAvoid (lo hi w : ℕ) :
    GenericOp B r → Data r → Option (Data r)
  | .inl op, x => if opWritesOutside lo hi op x then op.eval w x else none
  | .inr _, _ => none

/-- Deterministic instruction set forbidding `.store` into `[lo, hi)`. -/
@[expose] def avoidInstructionSet (lo hi w : ℕ) (B : Basis) (r : ℕ) :
    _root_.Cslib.Program.InstructionSet :=
  { instructionSet w B r with eval := evalGenericOpDetAvoid lo hi w }

/-- Probabilistic operation evaluator forbidding `.store` into `[lo, hi)`. -/
@[expose] def evalGenericOpAvoid (lo hi w : ℕ) :
    GenericOp B r → Data r → Option (ProbComp (Data r))
  | .inl op, x => if opWritesOutside lo hi op x then Option.map pure (op.eval w x) else none
  | .inr draw, x => evalGenericOp (B := B) w (.inr draw) x

/-- Exact finite-tree randomized execution whose every `.store` writes outside `[lo, hi)`. -/
abbrev ExecRandAvoid (lo hi w : ℕ) (c : Code B r) :=
  _root_.Cslib.Program.ExecRand (I := avoidInstructionSet lo hi w B r)
    (evalGenericOpAvoid lo hi w) c

/-- Forgetful conversion from `ExecRandAvoid` to unrestricted `ExecRand`. -/
theorem ExecRandAvoid.toExecRand {lo hi w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandAvoid lo hi w c x m) : ExecRand w c x m := by
  refine _root_.Cslib.Program.ExecRand.rec (I := avoidInstructionSet lo hi w B r)
    (evalRand := evalGenericOpAvoid lo hi w) (motive := fun c x m _ => ExecRand w c x m)
    .skip (fun {o x₀ m₀} ho => ?_) (fun _ _ ih₁ ih₂ => .seq ih₁ ih₂)
    (fun hc _ ih => .branch_pos hc ih) (fun hc _ ih => .branch_neg hc ih)
    (fun hc => .loop_exit hc) (fun hc _ _ ih₁ ih₂ => .loop_iter hc ih₁ ih₂)
    (fun hc => .loopUntil_exit hc) (fun hc _ _ ih₁ ih₂ => .loopUntil_iter hc ih₁ ih₂) h
  refine _root_.Cslib.Program.ExecRand.op (I := instructionSet w B r) ?_
  cases o with
  | inl _ =>
    dsimp only [evalGenericOpAvoid] at ho
    split_ifs at ho
    exact ho
  | inr _ => exact ho

/-- Compositional distributional execution forbidding `.store` into `[lo, hi)`. -/
abbrev ExecCodeDistAvoid (lo hi w : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
  ExecCodeDistBy (ExecRandAvoid lo hi w)

/-- Forgetful conversion from `ExecCodeDistAvoid` to unrestricted `ExecCodeDist`. -/
theorem ExecCodeDistAvoid.toExecCodeDist {lo hi w : ℕ} {c : Code B r} {x : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞} (h : ExecCodeDistAvoid lo hi w c x μ T) :
    ExecCodeDist w c x μ T :=
  h.mono_leaf ExecRandAvoid.toExecRand

private theorem traceExec_to_execAvoid {lo hi w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts)
    (hout : ∀ a ∈ Probe.writes ts, a < lo ∨ hi ≤ a) :
    _root_.Cslib.Program.Exec (I := avoidInstructionSet lo hi w B r) c x y n := by
  have hL {s₁ s₂ : List Probe} (h0 : ∀ a ∈ Probe.writes (s₁ ++ s₂), a < lo ∨ hi ≤ a) :
      (∀ a ∈ Probe.writes s₁, a < lo ∨ hi ≤ a) ∧ ∀ a ∈ Probe.writes s₂, a < lo ∨ hi ≤ a :=
    ⟨fun a ha => h0 a (Probe.writes_append s₁ s₂ ▸ Finset.mem_union_left _ ha),
     fun a ha => h0 a (Probe.writes_append s₁ s₂ ▸ Finset.mem_union_right _ ha)⟩
  induction h with
  | skip => exact .skip
  | @op o x₀ _ he =>
    have hw : opWritesOutside lo hi o x₀ := by
      cases o with
      | store a _ => exact hout (x₀.regs a) (by simp only [Op.probes, Probe.writes,
          Finset.union_empty, Finset.mem_singleton])
      | _ => trivial
    refine _root_.Cslib.Program.Exec.op (I := avoidInstructionSet lo hi w B r)
      (o := (Sum.inl o : GenericOp B r)) ?_
    dsimp only [avoidInstructionSet, evalGenericOpDetAvoid]
    rwa [ite_eq_left hw]
  | @seq _ _ _ _ _ _ _ ts₁ us₁ _ _ ih₁ ih₂ => exact .seq (ih₁ (hL hout).1) (ih₂ (hL hout).2)
  | branch_pos hc _ ih => exact .branch_pos hc (ih hout)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hout)
  | loop_exit hc => exact .loop_exit hc
  | @loop_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    exact .loop_iter hc (ihb (hL hout).1) (ihl (hL hout).2)
  | loopUntil_exit hc => exact .loopUntil_exit hc
  | @loopUntil_iter _ _ _ _ _ _ _ ts₁ us₁ hc _ _ ihb ihl =>
    exact .loopUntil_iter hc (ihb (hL hout).1) (ihl (hL hout).2)

/-- Lift a `TraceExec` whose writes avoid `[lo, hi)` into `ExecCodeDistAvoid lo hi`. -/
theorem ExecCodeDistAvoid.of_traceExec {lo hi w n : ℕ} {c : Code B r} {x y : Data r}
    {ts : List Probe} (h : TraceExec w c x y n ts)
    (hout : ∀ a ∈ Probe.writes ts, a < lo ∨ hi ≤ a) :
    ExecCodeDistAvoid lo hi w c x (PMF.pure y) n := by
  have hr : ExecRandAvoid lo hi w c x (pure (y, n)) :=
    _root_.Cslib.Program.Exec.execRand (traceExec_to_execAvoid h hout) fun o _ _ he => by
      cases o with
      | inl op =>
        dsimp only [avoidInstructionSet, evalGenericOpDetAvoid] at he
        split_ifs at he with hw
        dsimp only [evalGenericOpAvoid]
        rw [ite_eq_left hw, he]
        rfl
      | inr _ => cases he
  have h1 : (Prod.fst <$> (pure (y, n) : ProbComp (Data r × ℕ))).eval = PMF.pure y := by
    simp only [map_pure, ProbComp.eval_pure]
  have h2 : (pure (y, n) : ProbComp (Data r × ℕ)).expect (fun z => (z.2 : ℝ≥0∞)) = n := by
    simp only [ProbComp.expect_pure]
  exact h1 ▸ h2 ▸ ExecCodeDistBy.of_execRand hr

/-- Single deterministic operation instruction avoiding `[lo, hi)`. -/
theorem ExecCodeDistAvoid.op {lo hi w : ℕ} {o : Op B r} {x y : Data r}
    (hw : opWritesOutside lo hi o x) (he : o.eval w x = some y) :
    ExecCodeDistAvoid lo hi w (.op o) x (PMF.pure y) 1 := by
  have ht : TraceExec w (.op o) x y 1 (o.probes x) := TraceExec.op he
  have hout : ∀ a ∈ Probe.writes (o.probes x), a < lo ∨ hi ≤ a := by
    intro a ha
    cases o with
    | store _ _ =>
      simp only [Op.probes, Probe.writes, Finset.union_empty, Finset.mem_singleton] at ha
      exact ha ▸ hw
    | const | copy | load | alu => simp only [Op.probes, Probe.writes, Finset.notMem_empty] at ha
  simpa only [Nat.cast_one] using ExecCodeDistAvoid.of_traceExec ht hout

/-- Single `const dst v` instruction avoiding `[lo, hi)`. -/
theorem ExecCodeDistAvoid.const {lo hi w : ℕ} (dst : Fin r) (v : ℕ) {x : Data r}
    (hf : Fits w v) :
    ExecCodeDistAvoid (B := B) lo hi w (.op (.const dst v)) x (PMF.pure (x.set dst v)) 1 :=
  ExecCodeDistAvoid.op trivial (by simp only [Op.eval, Data.put_of_fits hf])

/-- Single `rand dst src` instruction avoiding `[lo, hi)`. -/
theorem ExecCodeDistAvoid.rand {lo hi w : ℕ} {dst src : Fin r} {x : Data r}
    (hf : Fits w (x.regs src)) :
    ExecCodeDistAvoid (B := B) lo hi w (.rand dst src) x
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) 1 := by
  classical
  let m0 : ProbComp (Data r) :=
    (fun k : Fin (x.regs src + 1) => x.set dst k.val) <$> ProbComp.unifFin (x.regs src)
  let m : ProbComp (Data r × ℕ) := (fun y : Data r => (y, 1)) <$> m0
  have hr : ExecRandAvoid (B := B) lo hi w (.rand dst src) x m := by
    refine _root_.Cslib.Program.ExecRand.op (I := avoidInstructionSet lo hi w B r)
      (evalRand := evalGenericOpAvoid lo hi w) (o := .inr ⟨dst, src⟩) ?_
    simp only [m0, evalGenericOpAvoid, evalGenericOp, hf, ↓reduceIte]
    rfl
  have h1 : (Prod.fst <$> m).eval =
      ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val) := by
    simp only [Functor.map_map, ProbComp.eval_map, ProbComp.eval_unifFin, m, m0]
  have h2 : m.expect (fun z => (z.2 : ℝ≥0∞)) = 1 := by
    simp only [Functor.map_map, ProbComp.expect_map, Nat.cast_one, ProbComp.expect_const, m, m0]
  exact h1 ▸ h2 ▸ ExecCodeDistBy.of_execRand hr

end Confinement

/-! ## §3. `O(qTab)` Bank-Span Computation (`bankSpanCode`) -/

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

private theorem execWithin_bin_set {r w : ℕ} (f : BinOp) (d i j : Fin r) (x : Data r)
    (v : ℕ) (hv : f.eval (x.regs i) (x.regs j) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin f d i j)) x (x.set d v) 1 := hv ▸ ExecWithin.bin (hv ▸ hf)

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

/-! ## §4. Fixed-Capacity Register Layout & Lowering Bridges -/

/-- Auxiliary register count added for lowered fixed-capacity subroutines: `5` scalars
(`Lc, Lf, base, w, frontier`), `4 * qTab + 1` table-bank metadata slots, and `mScr` scratch
registers. -/
@[expose] def subAuxCount (qTab mScr : ℕ) : ℕ := 5 + ((4 * qTab + 1) + mScr)

/-- Canonical `subAuxCount` register vector `(Lc, Lf, base, w, base + space', env, 0)`. -/
@[expose] def subAuxRegs {qTab : ℕ} (B : BankSpec qTab) (mScr tabBase space' w Lc Lf : ℕ)
    (j : Fin (subAuxCount qTab mScr)) : ℕ :=
  if j.val = 0 then Lc
  else if j.val = 1 then Lf
  else if j.val = 2 then tabBase
  else if j.val = 3 then w
  else if j.val = 4 then tabBase + space'
  else if h : j.val - 5 < 4 * qTab + 1 then (B.bank tabBase w Lc Lf).env ⟨j.val - 5, h⟩
  else 0

/-- Word-boundedness of `embedData (subAuxRegs ...)` from bank admissibility and fit bounds. -/
theorem subAuxRegs_bounded {r_ds qTab mScr w tabBase space' Lc Lf : ℕ} {B : BankSpec qTab}
    (hok : (B.bank tabBase w Lc Lf).Ok w) (hLc : Fits w Lc) (hLf : Fits w Lf)
    (hS : Fits w (tabBase + space'))
    {x : Data r_ds} (hx : x.Bounded w) :
    (embedData (subAuxRegs B mScr tabBase space' w Lc Lf) x).Bounded w := by
  refine embedData_bounded (fun j => ?_) hx
  dsimp only [subAuxRegs]
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hLc
  · exact hLf
  · exact by fits
  · exact Nat.lt_two_pow_self
  · exact hS
  · exact (B.bank tabBase w Lc Lf).env_bounded hok _
  · exact fits_zero w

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
@[local simp] private theorem subFr_val (r q m : ℕ) : (subFrontierReg r q m).val = r + 4 := rfl
@[local simp] private theorem subEnv_val (r q m : ℕ) (u : Fin (4 * q + 1)) :
    (subEnvReg r q m u).val = r + 5 + u.val := rfl
@[local simp] private theorem subScr_val (r q m n : ℕ) (h : n ≤ m) (j : Fin n) :
    (subScrReg r q m h j).val = r + 5 + (4 * q + 1) + j.val := rfl

/-- Reading `subEnvReg u` from `embedData (subAuxRegs ...)` yields `(B.bank ...).env u`. -/
private theorem embedData_auxRegs_env {r_ds qTab mScr tabBase space' w Lc Lf : ℕ}
    (B : BankSpec qTab) (x : Data r_ds) (u : Fin (4 * qTab + 1)) :
    (embedData (subAuxRegs B mScr tabBase space' w Lc Lf) x).regs (subEnvReg r_ds qTab mScr u) =
      (B.bank tabBase w Lc Lf).env u := by
  have hnat : subEnvReg r_ds qTab mScr u = Fin.natAdd r_ds ⟨5 + u.val, by
      dsimp only [subAuxCount]
      omega⟩ := Fin.ext (Nat.add_assoc r_ds 5 u.val)
  rw [hnat, embedData_regs_natAdd]
  dsimp only [subAuxRegs]
  split_ifs with _ _ _ _ _ h5 <;> first
    | omega
    | exact congrArg (B.bank tabBase w Lc Lf).env (Fin.ext (Nat.add_sub_cancel_left 5 u.val))

/-- Trailing scratch slots of `subAuxRegs` (`5 + (4 * qTab + 1) ≤ j.val`) evaluate to `0`. -/
private theorem subAuxRegs_of_ge {qTab mScr tabBase space' w Lc Lf : ℕ} (B : BankSpec qTab)
    {j : Fin (subAuxCount qTab mScr)} (hj : 5 + (4 * qTab + 1) ≤ j.val) :
    subAuxRegs B mScr tabBase space' w Lc Lf j = 0 := by
  dsimp only [subAuxRegs]
  split_ifs <;> omega

/-- Characterize agreement of `regs ∘ Fin.natAdd r_ds` with `subAuxRegs` from the five scalar
slots, the `4 * qTab + 1` bank-environment slots, and zeroed trailing scratch slots. -/
private theorem subAuxRegs_eq_of {r_ds qTab mScr tabBase space' w Lc Lf : ℕ} (B : BankSpec qTab)
    {regs : Fin (r_ds + subAuxCount qTab mScr) → ℕ}
    (hlc : regs (subLcReg r_ds qTab mScr) = Lc) (hlf : regs (subLfReg r_ds qTab mScr) = Lf)
    (hbase : regs (subBaseReg r_ds qTab mScr) = tabBase) (hw : regs (subWReg r_ds qTab mScr) = w)
    (hfr : regs (subFrontierReg r_ds qTab mScr) = tabBase + space')
    (henv : regs ∘ subEnvReg r_ds qTab mScr = (B.bank tabBase w Lc Lf).env)
    (hz : ∀ j : Fin (subAuxCount qTab mScr), 5 + (4 * qTab + 1) ≤ j.val →
      regs (Fin.natAdd r_ds j) = 0) :
    ∀ j : Fin (subAuxCount qTab mScr),
      regs (Fin.natAdd r_ds j) = subAuxRegs B mScr tabBase space' w Lc Lf j := fun j => by
  by_cases hj : j.val < 5 + (4 * qTab + 1)
  · have hreg {tgt : Fin (r_ds + subAuxCount qTab mScr)} (ht : r_ds + j.val = tgt.val) :
        Fin.natAdd r_ds j = tgt := Fin.ext ((Fin.val_natAdd r_ds j).trans ht)
    dsimp only [subAuxRegs]
    split_ifs with h0 h1 h2 h3 h4 h5
    · exact (congrArg regs (hreg (h0 ▸ rfl))).trans hlc
    · exact (congrArg regs (hreg (h1 ▸ rfl))).trans hlf
    · exact (congrArg regs (hreg (h2 ▸ rfl))).trans hbase
    · exact (congrArg regs (hreg (h3 ▸ rfl))).trans hw
    · exact (congrArg regs (hreg (h4 ▸ rfl))).trans hfr
    · exact (congrArg regs (hreg (show r_ds + j.val = r_ds + 5 + (j.val - 5) by omega))).trans
        (congrFun henv ⟨j.val - 5, h5⟩)
    · omega
  · exact (hz j (Nat.le_of_not_lt hj)).trans (subAuxRegs_of_ge B (Nat.le_of_not_lt hj)).symm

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

/-- Compile a single `MixedOpFamily` operation against the auxiliary frame layout. -/
private def compileMixedSubOp {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ} {lc lf : Option ℕ}
    (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r') :
    Op (F.toBasis .standard lc lf) r_ds → Code .standard (r_ds + subAuxCount qTab mScr)
  | .const d v => .op (.const (Fin.castAdd _ d) v)
  | .copy d s => .op (.copy (Fin.castAdd _ d) (Fin.castAdd _ s))
  | .load d a => .op (.load (Fin.castAdd _ d) (Fin.castAdd _ a))
  | .store a s => .op (.store (Fin.castAdd _ a) (Fin.castAdd _ s))
  | .alu (.inl f) d args =>
    .op (.alu f (Fin.castAdd _ d) fun i => Fin.castAdd _ (args i))
  | .alu (.inr i) d args =>
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let a0 := args ⟨0, Nat.zero_lt_two⟩
    let a1 := args ⟨1, Nat.one_lt_two⟩
    .seq (emitOp (subEnvReg r_ds qTab mScr) i (lift a0) (lift a1) (lift d)
        (subScrReg r_ds qTab mScr hm))
      (clearRangeCode (r_ds + 5 + (4 * qTab + 1)) nScr (by
        dsimp only [subAuxCount]
        omega))

/-- Compile uncapped `MixedOpFamily` DS code into fixed standard `Code`. -/
def compileMixedSubCode {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ} (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r_ds) :
    Code .standard (r_ds + subAuxCount qTab mScr) :=
  expandCode (compileMixedSubOp hm emitOp) (Fin.castAdd _) c

/-- `compileMixedSubCode` never inspects the machine word width when `emitOp` and `c` do not. -/
theorem compileMixedSubCode_not_readsWidth {F : MixedOpFamily} {r_ds qTab nScr mScr : ℕ}
    (hm : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    {c : Code (F.toBasis .standard none none) r_ds} (hc : ¬c.ReadsWidth) :
    ¬(compileMixedSubCode hm emitOp c).ReadsWidth := by
  refine expandCode_not_readsWidth (fun o ho => ?_) hc
  cases o with
  | const | copy | load | store => exact id
  | alu f _ _ =>
    cases f with
    | inl _ => exact ho
    | inr i => exact not_or.mpr ⟨hnw _ i _ _ _ _, clearRangeCode_not_readsWidth _ _ _⟩

private theorem expand_compileMixedSubOp_cap {F : MixedOpFamily} {r_ds qTab nScr mScr Lc Lf : ℕ}
    (hm : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (c : Code (F.toBasis .standard none none) r_ds) :
    expandCode (compileMixedSubOp (lc := some Lc) (lf := some Lf) hm emitOp) (Fin.castAdd _)
        (capMixedCode Lc Lf c) =
      compileMixedSubCode hm emitOp c := by
  induction c with
  | skip | rand _ _ => rfl
  | op o => cases o with | const | copy | load | store => rfl | alu f _ _ => cases f <;> rfl
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact congrArg₂ (Code.branch _) ih₁ ih₂
  | loop _ _ ih => exact congrArg (Code.loop _) ih
  | loopUntil _ _ ih => exact congrArg (Code.loopUntil _) ih

private structure MixedBankCtx {F : MixedOpFamily} {qTab nScr K aMax w₀ : ℕ}
    (L : MixedSubLower F qTab nScr K aMax w₀) (w Lc Lf tabBase space' : ℕ) : Prop where
  haw : max (aMax * Lf) w₀ ≤ w
  hok : (L.B.bank tabBase w Lc Lf).Ok w
  hflc : Fits w Lc
  hflf : Fits w Lf
  hfsp : Fits w (tabBase + space')

/-- Frame-register equality after running an emitted custom ALU op and clearing scratch. -/
private theorem subStep_alu_inr_eq {r_ds qTab nScr mScr w tabBase space' Lc Lf : ℕ}
    {B : BankSpec qTab} (hm : nScr ≤ mScr) (x : Data r_ds) (d : Fin r_ds) (v : ℕ)
    {y₁ y₂ : Data (r_ds + subAuxCount qTab mScr)} (hy₁m : y₁.mem = x.mem)
    (hy₁d : y₁.regs (Fin.castAdd _ d) = v)
    (hy₁r : ∀ reg, reg ≠ Fin.castAdd (subAuxCount qTab mScr) d →
      (∀ j : Fin nScr, subScrReg r_ds qTab mScr hm j ≠ reg) →
      y₁.regs reg = (embedData (subAuxRegs B mScr tabBase space' w Lc Lf) x).regs reg)
    (hy₂m : y₂.mem = y₁.mem)
    (hy₂p : ∀ reg : Fin (r_ds + subAuxCount qTab mScr),
      reg.val < r_ds + 5 + (4 * qTab + 1) ∨ r_ds + 5 + (4 * qTab + 1) + nScr ≤ reg.val →
      y₂.regs reg = y₁.regs reg)
    (hy₂z : ∀ reg : Fin (r_ds + subAuxCount qTab mScr),
      r_ds + 5 + (4 * qTab + 1) ≤ reg.val → reg.val < r_ds + 5 + (4 * qTab + 1) + nScr →
      y₂.regs reg = 0) :
    y₂ = embedData (subAuxRegs B mScr tabBase space' w Lc Lf) (x.set d v) := by
  let aux := subAuxRegs B mScr tabBase space' w Lc Lf
  rw [embedData_set]
  refine Data.ext (funext fun reg => ?_) (hy₂m.trans hy₁m)
  by_cases hscr : r_ds + 5 + (4 * qTab + 1) ≤ reg.val ∧
      reg.val < r_ds + 5 + (4 * qTab + 1) + nScr
  · rw [Data.set_regs, Function.update_of_ne (Fin.ne_of_val_ne (by
        simp only [Fin.val_castAdd]
        omega)), hy₂z reg hscr.1 hscr.2]
    have hnat : reg = Fin.natAdd r_ds ⟨reg.val - r_ds, by
        have := reg.isLt
        dsimp only [subAuxCount] at this ⊢
        omega⟩ := Fin.ext (by
      simp only [Fin.val_natAdd]
      omega)
    rw [hnat, embedData_regs_natAdd]
    simp only [subAuxRegs]
    split_ifs <;> omega
  · rw [hy₂p reg (by omega)]
    by_cases hd : reg = Fin.castAdd (subAuxCount qTab mScr) d
    · simpa only [hd, Data.set_regs, Function.update_self] using hy₁d
    · rw [Data.set_regs, Function.update_of_ne hd]
      exact hy₁r reg hd fun j heq => hscr (by
        have hv := congrArg Fin.val heq
        simp only [subScr_val] at hv
        exact ⟨by omega, by omega⟩)

private theorem subStep_alu_inr {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w Lc Lf
    tabBase space' : ℕ} {L : MixedSubLower F qTab nScr K aMax w₀} {mScr : ℕ}
    (hm : nScr ≤ mScr) (C : MixedBankCtx L w Lc Lf tabBase space')
    (i : Fin (F.qCompat + F.qFriendly)) (d : Fin r_ds)
    (args : Fin ((F.toBasis .standard (some Lc) (some Lf)).Arity (.inr i)) → Fin r_ds)
    {x y : Data r_ds} (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (ho : ((Op.alu (B := F.toBasis .standard (some Lc) (some Lf)) (.inr i) d args).eval w x) =
      some y) :
    ExecWithin w (compileMixedSubOp (lc := some Lc) (lf := some Lf) hm L.emitOp
        (.alu (.inr i) d args))
      (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
      (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y) (max 1 (K + nScr)) := by
  let aux := subAuxRegs L.B mScr tabBase space' w Lc Lf
  change ((F.toBasis .standard (some Lc) (some Lf)).interp w (.inr i) (x.regs ∘ args) >>=
    Data.put w x d) = some y at ho
  rcases Option.bind_eq_some_iff.mp ho with ⟨v, hfv, hput⟩
  by_cases hf : Fits w v
  · simp only [Data.put, hf, ↓reduceIte, Option.some.injEq] at hput
    cases hput
    let a0 := args ⟨0, Nat.zero_lt_two⟩
    let a1 := args ⟨1, Nat.one_lt_two⟩
    have harg : ![((embedData aux x).regs (Fin.castAdd _ a0)),
        ((embedData aux x).regs (Fin.castAdd _ a1))] = x.regs ∘ args := by
      ext j
      fin_cases j <;> exact embedData_regs_castAdd aux x _
    obtain ⟨y₁, hy₁, hy₁m, hy₁d, hy₁r⟩ := L.hstep (L.B.bank tabBase w Lc Lf)
      (subEnvReg r_ds qTab mScr) i (Fin.castAdd _ a0) (Fin.castAdd _ a1) (Fin.castAdd _ d)
      (subScrReg r_ds qTab mScr hm) (embedData aux x) v rfl rfl C.hok hrep C.haw
      (subScrReg_inj hm) (fun j => ⟨subScr_ne_left hm j a0, subScr_ne_left hm j a1,
        subScr_ne_left hm j d, subScr_ne_env hm j⟩)
      (subAuxRegs_bounded C.hok C.hflc C.hflf C.hfsp hx)
      (funext fun u => embedData_auxRegs_env L.B x u) (harg ▸ hfv)
    obtain ⟨y₂, hy₂, hy₂m, hy₂p, hy₂z⟩ := clearRangeCode_execBounded (B := .standard) (w := w)
      (L := 0) (r_ds + 5 + (4 * qTab + 1)) nScr (by
        dsimp only [subAuxCount]
        omega) y₁
    exact (subStep_alu_inr_eq hm x d v hy₁m hy₁d hy₁r hy₂m hy₂p hy₂z) ▸
      (hy₁.toExecWithin.seq hy₂.toExecWithin).mono (Nat.le_max_right 1 _)
  · simp only [Data.put, hf, ↓reduceIte] at hput
    cases hput

private theorem subStep_execWithin {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w Lc Lf
    tabBase space' : ℕ} {L : MixedSubLower F qTab nScr K aMax w₀} {mScr : ℕ}
    (hm : nScr ≤ mScr) (C : MixedBankCtx L w Lc Lf tabBase space')
    {o : Op (F.toBasis .standard (some Lc) (some Lf)) r_ds} {x y : Data r_ds}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (hwout : opWritesOutside tabBase (tabBase + L.B.tableWords Lc Lf) o x)
    (ho : o.eval w x = some y) :
    ExecWithin w (compileMixedSubOp (lc := some Lc) (lf := some Lf) hm L.emitOp o)
        (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
        (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y) (max 1 (K + nScr)) ∧
      (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w := by
  let aux := subAuxRegs L.B mScr tabBase space' w Lc Lf
  refine ⟨?_, bank_rep_preserves_outside hrep (opEval_preserves_inside hwout ho),
    (Exec.op ho).bounded hx⟩
  cases o with
  | const d v =>
    obtain ⟨hf, rfl⟩ : Fits w v ∧ x.set d v = y := by
      simpa only [Op.eval, Data.put, Option.ite_none_right_eq_some, Option.some.injEq] using ho
    rw [embedData_set]
    exact (ExecWithin.const hf).mono (Nat.le_max_left 1 _)
  | copy d s =>
    obtain rfl := Option.some.inj ho
    rw [embedData_set, ← show (embedData aux x).regs (Fin.castAdd _ s) = x.regs s from
      embedData_regs_castAdd aux x s]
    exact ExecWithin.copy.mono (Nat.le_max_left 1 _)
  | load d a =>
    obtain rfl := Option.some.inj ho
    rw [embedData_set, ← show (embedData aux x).regs (Fin.castAdd _ a) = x.regs a from
      embedData_regs_castAdd aux x a]
    exact ExecWithin.load.mono (Nat.le_max_left 1 _)
  | store a s =>
    obtain rfl := Option.some.inj ho
    have hs := ExecWithin.store (B := .standard) (w := w) (x := embedData aux x)
      (a := Fin.castAdd _ a) (s := Fin.castAdd _ s)
    rw [show (embedData aux x).regs (Fin.castAdd _ a) = x.regs a from
        embedData_regs_castAdd _ _ _,
      show (embedData aux x).regs (Fin.castAdd _ s) = x.regs s from
        embedData_regs_castAdd _ _ _] at hs
    exact hs.mono (Nat.le_max_left 1 _)
  | alu f d args =>
    cases f with
    | inl f =>
      have ho' := lift_stdAlu_eval (B := .standard) (Fin.castAdd (subAuxCount qTab mScr))
        (embedData aux) (fun i v => (embedData_set aux x i v).symm)
        (show (Op.alu f d args : Op .standard r_ds).eval w x = some y from ho)
      exact ⟨1, Nat.le_max_left 1 _, Exec.op ho'⟩
    | inr i => exact subStep_alu_inr hm C i d args hrep hx ho

/-- Lower deterministic `TraceExec` of capped `MixedOpFamily` subroutine code whose writes avoid
`[tabBase, tabBase + L.B.tableWords Lc Lf)` into `ExecWithin` on compiled code. -/
theorem compileMixedSubCode_traceExec {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w Lc Lf
    tabBase space' n : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀) {mScr : ℕ}
    (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {c : Code (F.toBasis .standard none none) r_ds} {x y : Data r_ds} {ts : List Probe}
    (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (ht : TraceExec w (capMixedCode Lc Lf c) x y n ts)
    (hout : ∀ a ∈ Probe.writes ts, a < tabBase ∨ tabBase + L.B.tableWords Lc Lf ≤ a) :
    ExecWithin w (compileMixedSubCode hm L.emitOp c)
      (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
      (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) y) (max 1 (K + nScr) * n) := by
  let Inv : List Probe → Data r_ds → Prop := fun us d =>
    (L.B.bank tabBase w Lc Lf).Rep d.mem ∧ d.Bounded w ∧
      ∀ a ∈ Probe.writes us, a < tabBase ∨ tabBase + L.B.tableWords Lc Lf ≤ a
  rw [← expand_compileMixedSubOp_cap (Lc := Lc) (Lf := Lf) hm L.emitOp c]
  refine expandCode_traceExec (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf)) Inv
    (Nat.le_max_left 1 _) (fun _ _ => by simp only [Cond.holds_rename, comap_embedData])
    (fun o x₀ _ us ho ⟨hrep₀, hx₀, hnw⟩ => ?_) ht ⟨hrep, hx, hout⟩
  have hw_o : opWritesOutside tabBase (tabBase + L.B.tableWords Lc Lf) o x₀ := by
    cases o with
    | store a _ => exact hnw (x₀.regs a) (Probe.writes_append _ us ▸ Finset.mem_union_left _
        (by simp only [Op.probes, Probe.writes, Finset.union_empty, Finset.mem_singleton]))
    | _ => trivial
  obtain ⟨hex, hrep₁, hx₁⟩ := subStep_execWithin hm
    ⟨haw, hok, hflc, hflf, hfsp⟩ hrep₀ hx₀ hw_o ho
  refine ⟨hex, hrep₁, hx₁, fun a ha => ?_⟩
  exact hnw a (Probe.writes_append _ us ▸ Finset.mem_union_right _ ha)

/-- Lower `ExecCodeDistAvoid` of capped `MixedOpFamily` subroutine code whose writes avoid
`[tabBase, tabBase + L.B.tableWords Lc Lf)` into `ExecCodeDist` on compiled code. -/
theorem compileMixedSubCode_execCodeDistAvoid {F : MixedOpFamily} {qTab nScr K aMax w₀ r_ds w
    Lc Lf tabBase space' : ℕ} (L : MixedSubLower F qTab nScr K aMax w₀) {mScr : ℕ}
    (hm : nScr ≤ mScr) (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank tabBase w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfsp : Fits w (tabBase + space'))
    {c : Code (F.toBasis .standard none none) r_ds} {x : Data r_ds} {μ : PMF (Data r_ds)}
    {T : ℝ≥0∞} (hrep : (L.B.bank tabBase w Lc Lf).Rep x.mem) (hx : x.Bounded w)
    (hdist : ExecCodeDistAvoid tabBase (tabBase + L.B.tableWords Lc Lf) w
      (capMixedCode Lc Lf c) x μ T) :
    ExecCodeDist w (compileMixedSubCode hm L.emitOp c)
        (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf) x)
        (μ.map (embedData (subAuxRegs L.B mScr tabBase space' w Lc Lf)))
        ((max 1 (K + nScr) : ℕ) * T) ∧
      ∀ y ∈ μ.support, (L.B.bank tabBase w Lc Lf).Rep y.mem ∧ y.Bounded w := by
  let aux := subAuxRegs L.B mScr tabBase space' w Lc Lf
  rw [← expand_compileMixedSubOp_cap (Lc := Lc) (Lf := Lf) hm L.emitOp c]
  exact expandCode_execCodeDistBy_inv
    (evalGenericOpDetAvoid tabBase (tabBase + L.B.tableWords Lc Lf) w)
    (evalGenericOpAvoid tabBase (tabBase + L.B.tableWords Lc Lf) w)
    (embedData aux) (embedData_injective aux)
    (fun d => (L.B.bank tabBase w Lc Lf).Rep d.mem ∧ d.Bounded w) (fun _ => True)
    (Nat.le_max_left 1 (K + nScr)) (embedData_set aux)
    (fun d _ _ v ⟨hrepd, hbd⟩ hv => ⟨hrepd, hbd.set (Fits.of_le (hbd.1 _) hv)⟩)
    (fun o x₁ _ _ hx₁ hro => by
      dsimp only [evalGenericOpAvoid] at hro
      split_ifs at hro with hwout
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hro
      obtain ⟨hex, hrep', hybd⟩ := subStep_execWithin hm
        ⟨haw, hok, hflc, hflf, hfsp⟩ hx₁.1 hx₁.2 hwout hy₀
      exact ⟨y₀, rfl, hex, hrep', hybd⟩)
    (fun _ _ _ _ hro => hro) (Code.allOps_true _) ⟨hrep, hx⟩ hdist

/-! ## §5. Parameter Setup and Prefix/Allocation Wrapping -/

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

/-- Shared `allocSpan` body computing `base' = base + tabW` and
`outerFrontierReg = base + tabW + max C.space scrW`. -/
@[expose] def wrapAllocSpanBody {F : MixedOpFamily} {r_ds qTab : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hm7 : 7 ≤ mScr) (allocSpan : Code (F.toBasis .standard none none) r_ds)
    (frontierReg baseReg : Fin r_ds) : Code .standard (r_ds + subAuxCount qTab mScr) :=
  let lift := Fin.castAdd (subAuxCount qTab mScr)
  let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
  let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
  let scr5 := fun j : Fin 5 => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩
  .seq (.op (.copy (subBaseReg r_ds qTab mScr) (subFrontierReg r_ds qTab mScr)))
    (.seq (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) s0 s1 scr5)
      (.seq (.op (.bin .add (lift frontierReg) (subBaseReg r_ds qTab mScr) s0))
        (.seq ((toBaseCode allocSpan).rename lift)
          (.seq (.op (.bin .sub s0 (lift frontierReg) (lift baseReg)))
            (.seq (.branch (.lt s0 s1) (.op (.copy s0 s1)) .skip)
              (.op (.bin .add (subFrontierReg r_ds qTab mScr) (lift baseReg) s0)))))))

/-- Shared `initSetup` prefix building the bank, running `allocSpan`, and clearing scratch. -/
@[expose] def wrapInitPrefixBody {F : MixedOpFamily} {r_ds qTab : ℕ} (B : BankSpec qTab) (mScr : ℕ)
    (hmB : B.buildScr ≤ mScr)
    (allocSpan : Code (F.toBasis .standard none none) r_ds)
    (frontierReg : Fin r_ds) : Code .standard (r_ds + subAuxCount qTab mScr) :=
  let hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  let lift := Fin.castAdd (subAuxCount qTab mScr)
  let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
  let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
  let scr5 := fun j : Fin 5 => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩
  .seq (buildBankCode B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
      (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
      (subScrReg r_ds qTab mScr hmB))
    (.seq (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) s0 s1 scr5)
      (.seq (.op (.bin .add (lift frontierReg) (subBaseReg r_ds qTab mScr) s0))
        (.seq ((toBaseCode allocSpan).rename lift)
          (clearRangeCode (r_ds + 5 + (4 * qTab + 1)) mScr (by
            dsimp only [subAuxCount]
            omega)))))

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

private theorem wrapBankAllocMid_execWithin {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) < w)
    (hfit_base' : Fits w (base + B.tableWords Lc Lf)) (hx₁_bd : x₁.Bounded w)
    (hBase : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hLc : x₁.regs (subLcReg r_ds qTab mScr) = Lc) (hLf : x₁.regs (subLfReg r_ds qTab mScr) = Lf)
    (hPar : ∀ j, x₁.regs (Fin.castAdd _ (P.initParams j)) = params j)
    (hspan : ∀ {x₀ : Data r_ds},
      x₀.Bounded w → x₀.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x₀.regs (P.initParams j) = params j) →
      ∃ y₀, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x₀ y₀ spanTime ∧ y₀.mem = x₀.mem ∧
        y₀.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y₀.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y₀.regs (P.initParams j) = params j) :
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
    let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
    let scr5 := fun j : Fin 5 => subScrReg r_ds qTab mScr hm7 ⟨j.val + 2, by omega⟩
    ∃ (y₄ : Data r_ds) (x₂ : Data (r_ds + subAuxCount qTab mScr)),
      let x₃ := x₂.set (lift P.frontierReg) (base + B.tableWords Lc Lf)
      ExecWithin w (bankSpanCode B (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) s0 s1 scr5)
          x₁ x₂ (bankSpanTime qTab) ∧
        ExecWithin w (.op (.bin .add (lift P.frontierReg) (subBaseReg r_ds qTab mScr) s0))
          x₂ x₃ 1 ∧
        ExecWithin w ((toBaseCode P.allocSpan).rename lift) x₃ (y₄.extend lift x₃) spanTime ∧
      y₄.Bounded w ∧ y₄.mem = x₁.mem ∧ y₄.regs P.baseReg = base + B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧ x₂.regs s1 = B.scrWords Lc Lf ∧
      ∀ j : Fin (subAuxCount qTab mScr), j.val < 5 + (4 * qTab + 1) →
        x₂.regs (Fin.natAdd r_ds j) = x₁.regs (Fin.natAdd r_ds j) := by
  intro lift s0 s1 scr5
  obtain ⟨x₂, hx₂, hm₂, hT₂, hS₂, hpres₂⟩ := bankSpanCode_execWithin B (subLcReg r_ds qTab mScr)
    (subLfReg r_ds qTab mScr) s0 s1 scr5 (bankSpan_regs_inj hm7 _ (Or.inr rfl)) hLc hLf hw0 hcap
    (by fits)
  have hxb := (hpres₂ (subBaseReg r_ds qTab mScr)
    (sub_lt5_ne_scr hm7 (a := subBaseReg r_ds qTab mScr) (Nat.add_lt_add_left (by decide) _) _)
    (sub_lt5_ne_scr hm7 (a := subBaseReg r_ds qTab mScr) (Nat.add_lt_add_left (by decide) _) _)
    (fun _ => (sub_lt5_ne_scr hm7 (a := subBaseReg r_ds qTab mScr)
      (Nat.add_lt_add_left (by decide) _) _).symm)).trans hBase
  have hx₃ := execWithin_bin_set .add (lift P.frontierReg) (subBaseReg r_ds qTab mScr) s0 x₂
    (base + B.tableWords Lc Lf) (by rw [hxb, hT₂, BinOp.eval.eq_def]) hfit_base'
  let x₃ := x₂.set (lift P.frontierReg) (base + B.tableWords Lc Lf)
  have hx₃_bd : x₃.Bounded w := (hx₂.bounded hx₁_bd).set hfit_base'
  obtain ⟨y₄, hy₄, hy₄m, hy₄b, hy₄f, hy₄p⟩ := hspan (hx₃_bd.comap lift)
    (Function.update_self _ _ _) (fun j =>
      (Data.set_regs_of_ne (fun h => hpar_fr j (Fin.castAdd_injective _ _ h)) _).trans
        ((hpres₂ _ (subScr_ne_left hm7 ⟨0, by omega⟩ _).symm
          (subScr_ne_left hm7 ⟨1, by omega⟩ _).symm
          fun k => subScr_ne_left hm7 ⟨k.val + 2, by omega⟩ _).trans (hPar j)))
  refine ⟨y₄, x₂, hx₂, hx₃, (execWithin_toBaseCode hstd hy₄).rename (Fin.castAdd_injective _ _),
    hy₄.bounded (hx₃_bd.comap lift), hy₄m.trans hm₂, hy₄b, hy₄f, hy₄p, hS₂, fun j hj =>
      hpres₂ _ (Fin.ne_of_val_ne (by
          dsimp only [s0]
          simp only [subScr_val, Fin.val_natAdd]
          omega))
        (Fin.ne_of_val_ne (by
          dsimp only [s1]
          simp only [subScr_val, Fin.val_natAdd]
          omega))
        fun _ => Fin.ne_of_val_ne (by
          dsimp only [scr5]
          simp only [subScr_val, Fin.val_natAdd]
          omega)⟩

private theorem wrapAllocSpan_tail {r_ds qTab mScr w base tabW space0 scrW : ℕ}
    (hm7 : 7 ≤ mScr) (frReg baseReg : Fin r_ds)
    (y₄ : Data r_ds) (x₂ : Data (r_ds + subAuxCount qTab mScr))
    (hfit_sp : Fits w (base + (tabW + max space0 scrW)))
    (hy₄_b : y₄.regs baseReg = base + tabW) (hy₄_f : y₄.regs frReg = base + tabW + space0)
    (hx₂_s1 : x₂.regs (subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩) = scrW) :
    let lift := Fin.castAdd (subAuxCount qTab mScr)
    let s0 := subScrReg r_ds qTab mScr hm7 ⟨0, by omega⟩
    let s1 := subScrReg r_ds qTab mScr hm7 ⟨1, by omega⟩
    let x₄ := y₄.extend lift (x₂.set (lift frReg) (base + tabW))
    ∃ y, ExecWithin w
        (.seq (.op (.bin .sub s0 (lift frReg) (lift baseReg)))
          (.seq (.branch (.lt s0 s1) (.op (.copy s0 s1)) .skip)
            (.op (.bin .add (subFrontierReg r_ds qTab mScr) (lift baseReg) s0)))) x₄ y 4 ∧
      y.mem = y₄.mem ∧ y.regs (subFrontierReg r_ds qTab mScr) = base + (tabW + max space0 scrW) ∧
      ∀ reg, reg ≠ s0 → reg ≠ subFrontierReg r_ds qTab mScr → y.regs reg = x₄.regs reg := by
  intro lift s0 s1 x₄
  have h4f : x₄.regs (lift frReg) = base + tabW + space0 :=
    (Data.extend_regs_of_eq (Fin.castAdd_injective _ _) y₄ _ frReg (lift frReg) rfl).trans hy₄_f
  have h4b : x₄.regs (lift baseReg) = base + tabW :=
    (Data.extend_regs_of_eq (Fin.castAdd_injective _ _) y₄ _ baseReg (lift baseReg) rfl).trans hy₄_b
  have h41 : x₄.regs s1 = scrW := by
    rw [Data.extend_regs_of_forall_ne _ _ _ (fun a => (subScr_ne_left hm7 ⟨1, by omega⟩ a).symm),
      Data.set_regs_of_ne (subScr_ne_left hm7 ⟨1, by omega⟩ frReg)]
    exact hx₂_s1
  have _h01 : s0 ≠ s1 := (subScrReg_inj hm7).ne (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide))
  have _h0b : lift baseReg ≠ s0 := (subScr_ne_left hm7 ⟨0, by omega⟩ baseReg).symm
  have _hf_s0 : Fits w space0 := by fits
  have hsub : base + tabW + space0 - (base + tabW) = space0 := Nat.add_sub_cancel_left _ _
  wram_exec [h4f, h4b, h41, hsub]
  · exact ⟨rfl, by wram_simp [Nat.max_eq_right hc.le, Nat.add_assoc], fun _ _ _ => by wram_simp⟩
  · exact ⟨rfl, by wram_simp [Nat.max_eq_left (Nat.le_of_not_lt hc), Nat.add_assoc],
      fun _ _ _ => by wram_simp⟩

/-- Execute `wrapAllocSpanBody`, computing
`base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))` into `subFrontierReg`. -/
theorem wrapAllocSpanBody_execWithin {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ}
    {params : Fin k_init → ℕ} {x₀ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w)
    (hfit_sp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))))
    (hx₀ : x₀.Bounded w) (hFr : x₀.regs (subFrontierReg r_ds qTab mScr) = base)
    (hLc : x₀.regs (subLcReg r_ds qTab mScr) = Lc) (hLf : x₀.regs (subLfReg r_ds qTab mScr) = Lf)
    (hPar : ∀ j, x₀.regs (Fin.castAdd _ (P.initParams j)) = params j)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    ∃ y, ExecWithin w (wrapAllocSpanBody B mScr hm7 P.allocSpan P.frontierReg P.baseReg) x₀ y
        (bankSpanTime qTab + spanTime + 6) ∧
      y.mem = x₀.mem ∧ y.regs (subBaseReg r_ds qTab mScr) = base ∧
      y.regs (subFrontierReg r_ds qTab mScr) =
        base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)) ∧
      y.regs (subLcReg r_ds qTab mScr) = Lc ∧ y.regs (subLfReg r_ds qTab mScr) = Lf ∧
      y.regs (subWReg r_ds qTab mScr) = x₀.regs (subWReg r_ds qTab mScr) ∧
      ∀ j, y.regs (Fin.castAdd _ (P.initParams j)) = params j := by
  have e0 : ExecWithin (B := .standard) w
      (.op (.copy (subBaseReg r_ds qTab mScr) (subFrontierReg r_ds qTab mScr)))
      x₀ (x₀.set (subBaseReg r_ds qTab mScr) base) 1 := hFr ▸ ExecWithin.copy
  let x₁ := x₀.set (subBaseReg r_ds qTab mScr) base
  have h10 : subLcReg r_ds qTab mScr ≠ subBaseReg r_ds qTab mScr :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_add_of_pos_right two_pos))
  have h11 : subLfReg r_ds qTab mScr ≠ subBaseReg r_ds qTab mScr :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide) _))
  have h1w : subWReg r_ds qTab mScr ≠ subBaseReg r_ds qTab mScr :=
    Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.add_lt_add_left (by decide) _))
  have hfit_b : Fits w (base + B.tableWords Lc Lf) := by fits
  have hfit_base : Fits w base := by fits
  obtain ⟨y₄, x₂, hx₂, hx₃, hy₄, _, hy₄m, hy₄b, hy₄f, hy₄p, hS₂, hpres⟩ :=
    wrapBankAllocMid_execWithin (base := base) (x₁ := x₁) B hm7 P hstd hpar_fr hw0
      (B.cMax_mul_cap_add_one_lt_of_fits_scr (((le_max_right space0 _).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_left _ base))).trans_lt hfit_sp))
      hfit_b (hx₀.set hfit_base) (Function.update_self _ _ _)
      ((Data.set_regs_of_ne h10 _).trans hLc) ((Data.set_regs_of_ne h11 _).trans hLf)
      (fun j => (Data.set_regs_of_ne (Fin.castAdd_ne_natAdd (P.initParams j) ⟨2, by
        dsimp only [subAuxCount]
        omega⟩) _).trans (hPar j)) hspan
  obtain ⟨y, hy, hym, hyf, hyp⟩ := wrapAllocSpan_tail hm7 P.frontierReg P.baseReg y₄ x₂
    hfit_sp hy₄b hy₄f hS₂
  have haux (k : ℕ) (hk : k < 5) (_hk4 : k ≠ 4) {r' : Fin (r_ds + subAuxCount qTab mScr)}
      (hr' : r'.val = r_ds + k) : y.regs r' = x₁.regs r' := by
    have hn : Fin.natAdd r_ds ⟨k, by
        dsimp only [subAuxCount]
        omega⟩ = r' :=
      Fin.ext (by simp only [Fin.val_natAdd, hr'])
    rw [hyp _ (Fin.ne_of_val_ne (by
          simp only [hr', subScr_val]
          omega))
        (Fin.ne_of_val_ne (by
          simp only [hr', subFr_val]
          omega)),
      ← hn, Data.extend_regs_of_forall_ne _ _ _ (fun a => Fin.castAdd_ne_natAdd a _),
      Data.set_regs_of_ne (Fin.castAdd_ne_natAdd P.frontierReg _).symm _,
      hpres _ (Nat.lt_trans hk (by omega))]
  refine ⟨y, (e0.seq (hx₂.seq (hx₃.seq (hy₄.seq hy)))).mono (by omega), hym.trans hy₄m,
    (haux 2 (by omega) (by decide) rfl).trans (Function.update_self _ _ _), hyf,
    (haux 0 (by omega) (by decide) rfl).trans ((Data.set_regs_of_ne h10 _).trans hLc),
    (haux 1 (by omega) (by decide) rfl).trans ((Data.set_regs_of_ne h11 _).trans hLf),
    (haux 3 (by omega) (by decide) rfl).trans (Data.set_regs_of_ne h1w _), fun j => ?_⟩
  rw [hyp _ (subScr_ne_left hm7 ⟨0, by omega⟩ (P.initParams j)).symm
      (Fin.castAdd_ne_natAdd (P.initParams j) ⟨4, by
        dsimp only [subAuxCount]
        omega⟩),
    Data.extend_regs_of_eq (Fin.castAdd_injective _ _) y₄ _ (P.initParams j) _ rfl]
  exact hy₄p j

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

private theorem wrapInitPrefix_bank {qTab r_ds mScr w base space' Lc Lf : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w)
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + space')) (hex_le : B.extraWords Lc Lf ≤ space')
    (hBase : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hLc : x₁.regs (subLcReg r_ds qTab mScr) = Lc)
    (hLf : x₁.regs (subLfReg r_ds qTab mScr) = Lf) (hW : x₁.regs (subWReg r_ds qTab mScr) = w)
    (hzero : ∀ a, base ≤ a → a < base + space' → x₁.mem a = 0) :
    ∃ x₂, ExecWithin w (buildBankCode B (subEnvReg r_ds qTab mScr) (subBaseReg r_ds qTab mScr)
        (subLcReg r_ds qTab mScr) (subLfReg r_ds qTab mScr) (subWReg r_ds qTab mScr)
        (subScrReg r_ds qTab mScr hmB)) x₁ x₂ (B.buildTime Lc Lf) ∧
      x₂.regs ∘ subEnvReg r_ds qTab mScr = (B.bank base w Lc Lf).env ∧
      (B.bank base w Lc Lf).Rep x₂.mem ∧
      (∀ a, base + B.tableWords Lc Lf ≤ a → a < base + space' → x₂.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem x₂.mem ∧
      x₂.regs (subBaseReg r_ds qTab mScr) = base ∧ x₂.regs (subLcReg r_ds qTab mScr) = Lc ∧
      x₂.regs (subLfReg r_ds qTab mScr) = Lf ∧ x₂.regs (subWReg r_ds qTab mScr) = w ∧
      ∀ reg, (∀ u, subEnvReg r_ds qTab mScr u ≠ reg) →
        (∀ j, subScrReg r_ds qTab mScr hmB j ≠ reg) → x₂.regs reg = x₁.regs reg := by
  obtain ⟨x₂, hx₂, henv₂, hrep₂, hz₂, hout₂, hb₂, hlc₂, hlf₂, hw₂, hpres₂⟩ :=
    buildBankCode_sub_execBounded B hmB hw0 (by fits) hprog hBase hLc hLf hW
      (fun a ha1 ha2 => hzero a (by omega) (by omega))
  refine ⟨x₂, hx₂.toExecWithin, henv₂, hrep₂, fun a ha1 ha2 => ?_, fun a ha => ?_, hb₂, hlc₂,
    hlf₂, hw₂, hpres₂⟩
  · by_cases ha_ext : a < base + B.extraWords Lc Lf
    · exact hz₂ a ha1 ha_ext
    · exact (hout₂ a (Or.inr (not_lt.mp ha_ext))).trans (hzero a (by omega) ha2)
  · rcases not_and_or.mp (mt Block.mem_footprint.mpr ha) with h | h <;>
      exact hout₂ a (by
        dsimp only at h
        omega)

private theorem wrapInitPrefix_aux_eq {r_ds qTab mScr w base space' Lc Lf : ℕ}
    (B : BankSpec qTab) (frReg : Fin r_ds) (y₄ : Data r_ds)
    {x₂ x₃ x₅ : Data (r_ds + subAuxCount qTab mScr)}
    (henv : x₂.regs ∘ subEnvReg r_ds qTab mScr = (B.bank base w Lc Lf).env)
    (hlc : x₂.regs (subLcReg r_ds qTab mScr) = Lc)
    (hlf : x₂.regs (subLfReg r_ds qTab mScr) = Lf)
    (hbase : x₂.regs (subBaseReg r_ds qTab mScr) = base)
    (hw₂ : x₂.regs (subWReg r_ds qTab mScr) = w)
    (hffr : x₂.regs (subFrontierReg r_ds qTab mScr) = base + space')
    (hpres : ∀ j : Fin (subAuxCount qTab mScr), j.val < 5 + (4 * qTab + 1) →
      x₃.regs (Fin.natAdd r_ds j) = x₂.regs (Fin.natAdd r_ds j))
    (hm₅ : x₅.mem = y₄.mem)
    (hp₅ : ∀ i : Fin (r_ds + subAuxCount qTab mScr),
      i.val < r_ds + 5 + (4 * qTab + 1) ∨ r_ds + 5 + (4 * qTab + 1) + mScr ≤ i.val →
      x₅.regs i = (y₄.extend (Fin.castAdd _) (x₃.set (Fin.castAdd _ frReg)
        (base + B.tableWords Lc Lf))).regs i)
    (hz₅ : ∀ j : Fin (r_ds + subAuxCount qTab mScr),
      r_ds + 5 + (4 * qTab + 1) ≤ j.val → j.val < r_ds + 5 + (4 * qTab + 1) + mScr →
      x₅.regs j = 0) :
    x₅ = embedData (subAuxRegs B mScr base space' w Lc Lf) y₄ := by
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd (subAuxCount qTab mScr)
  have hcomap5 : x₅.comap lift = y₄ := Data.ext (funext fun i => by
    rw [show (x₅.comap lift).regs i = x₅.regs (lift i) from rfl, hp₅ (lift i) (Or.inl (by
      have := i.isLt
      simp only [lift, Fin.val_castAdd]
      omega))]
    exact Data.extend_regs_of_eq (Fin.castAdd_injective _ _) y₄ _ i _ rfl) hm₅
  have hj_lt {k : ℕ} (hk : k < 5 + (4 * qTab + 1)) : k < subAuxCount qTab mScr := by
    dsimp only [subAuxCount]
    omega
  have haux_lt {j : Fin (subAuxCount qTab mScr)} (hj : j.val < 5 + (4 * qTab + 1)) :
      x₅.regs (Fin.natAdd r_ds j) = x₂.regs (Fin.natAdd r_ds j) := by
    rw [hp₅ _ (Or.inl (by
        simp only [Fin.val_natAdd]
        omega)),
      Data.extend_regs_of_forall_ne _ _ _ (fun a => Fin.castAdd_ne_natAdd a j),
      Data.set_regs_of_ne (Fin.castAdd_ne_natAdd frReg j).symm _, hpres j hj]
  have haux_k (k : ℕ) (hk : k < 5) :
      x₅.regs (Fin.natAdd r_ds ⟨k, hj_lt (Nat.lt_add_right _ hk)⟩) =
        x₂.regs (Fin.natAdd r_ds ⟨k, hj_lt (Nat.lt_add_right _ hk)⟩) :=
    haux_lt (Nat.lt_add_right _ hk)
  have haux5 : ∀ j : Fin (subAuxCount qTab mScr),
      x₅.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr base space' w Lc Lf j :=
    subAuxRegs_eq_of B
      ((haux_k 0 (by decide)).trans hlc) ((haux_k 1 (by decide)).trans hlf)
      ((haux_k 2 (by decide)).trans hbase) ((haux_k 3 (by decide)).trans hw₂)
      ((haux_k 4 (by decide)).trans hffr)
      (funext fun u => by
        have hs : subEnvReg r_ds qTab mScr u =
            Fin.natAdd r_ds ⟨5 + u.val, hj_lt (by omega)⟩ := Fin.ext (Nat.add_assoc r_ds 5 u.val)
        dsimp only [Function.comp_apply]
        rw [hs, haux_lt (Nat.add_lt_add_left u.isLt 5), ← hs]
        exact congrFun henv u)
      fun j hj => hz₅ _ (by
        simp only [Fin.val_natAdd]
        omega) (by
        have := j.isLt
        dsimp only [subAuxCount] at this
        simp only [Fin.val_natAdd]
        omega)
  conv_lhs => rw [embedData_eq_of (subAuxRegs B mScr base space' w Lc Lf) haux5, hcomap5]

/-- Execute `wrapInitPrefixBody`, allocating and building the prefix-table bank at `base`. -/
theorem wrapInitPrefix_execWithin {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w)
    (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))))
    (hx₁ : x₁.Bounded w) (hBase : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hFr : x₁.regs (subFrontierReg r_ds qTab mScr) =
      base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)))
    (hLc : x₁.regs (subLcReg r_ds qTab mScr) = Lc) (hLf : x₁.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x₁.regs (subWReg r_ds qTab mScr) = w)
    (hPar : ∀ j, x₁.regs (Fin.castAdd _ (P.initParams j)) = params j)
    (hzero : ∀ a, base ≤ a → a < base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)) →
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)
    ∃ y₄, ExecWithin w (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg) x₁
        (embedData (subAuxRegs B mScr base space' w Lc Lf) y₄)
        (B.buildTime Lc Lf + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a, base + B.tableWords Lc Lf ≤ a → a < base + space' → y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem := by
  intro space'
  let lift : Fin r_ds → Fin (r_ds + subAuxCount qTab mScr) := Fin.castAdd (subAuxCount qTab mScr)
  have hm7 : 7 ≤ mScr := Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)
  have hex_le : B.extraWords Lc Lf ≤ space' := Nat.add_le_add_left (le_max_right _ _) _
  obtain ⟨x₂, hx₂, henv₂, hrep₂, hz₂, hmod₂, hb₂, hlc₂, hlf₂, hw₂, hpres₂⟩ :=
    wrapInitPrefix_bank B hmB hw0 hprog hfit_sp hex_le hBase hLc hLf hW hzero
  have hPar₂ (j) : x₂.regs (lift (P.initParams j)) = params j :=
    (hpres₂ (lift (P.initParams j))
      (fun u => Fin.ne_of_val_ne (by
        have := (P.initParams j).isLt
        simp only [subEnv_val, lift, Fin.val_castAdd]
        omega))
      (fun k => subScr_ne_left hmB k (P.initParams j))).trans (hPar j)
  obtain ⟨y₄, x₃, hx₃, hx₄, hy₄, hy₄_bd, hy₄m, hy₄b, hy₄f, hy₄p, _, hpres₃⟩ :=
    wrapBankAllocMid_execWithin B hm7 P hstd hpar_fr hw0
      (B.cMax_mul_cap_add_one_lt_of_fits_scr (((le_max_right space0 _).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_left _ base))).trans_lt hfit_sp))
      (by fits)
      (hx₂.bounded hx₁) hb₂ hlc₂ hlf₂ hPar₂ hspan
  obtain ⟨x₅, hx₅, hm₅, hp₅, hz₅⟩ := clearRangeCode_execBounded (B := .standard) (w := w) (L := 0)
    (r_ds + 5 + (4 * qTab + 1)) mScr (by
      dsimp only [subAuxCount]
      omega)
    (y₄.extend lift (x₃.set (lift P.frontierReg) (base + B.tableWords Lc Lf)))
  have hffr : x₂.regs (subFrontierReg r_ds qTab mScr) = base + space' :=
    (hpres₂ _ (fun _ => (sub_lt5_ne_env (Nat.add_lt_add_left (by decide) _) _).symm)
      (fun _ => (sub_lt5_ne_scr hmB (Nat.add_lt_add_left (by decide) _) _).symm)).trans hFr
  have heq := wrapInitPrefix_aux_eq B P.frontierReg y₄ henv₂ hlc₂ hlf₂ hb₂ hw₂ hffr
    hpres₃ hm₅ hp₅ hz₅
  refine ⟨y₄, ?_, hy₄m ▸ hrep₂, hy₄_bd, hy₄b, hy₄f, hy₄p, hy₄m ▸ hz₂, hy₄m ▸ hmod₂⟩
  exact heq ▸ (hx₂.seq (hx₃.seq (hx₄.seq (hy₄.seq hx₅.toExecWithin)))).mono (by omega)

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
    let prog : Code .standard 2 := .seq (.op (.const 1 42)) (.op (.store 0 1))
    let x0 : Data 2 := ⟨![10, 0], fun _ => 0⟩
    let y0 : Data 2 := (x0.set 1 42).write 10 42
    ExecCodeDistAvoid 2 6 8 prog x0 (PMF.pure y0) 2 ∧
      ExecCodeDist 8 prog x0 (PMF.pure y0) 2 ∧ y0.mem 10 = 42 ∧ y0.mem ≠ x0.mem := by
  intro prog x0 y0
  have htr : TraceExec 8 prog x0 y0 2 [Probe.write 10 42] :=
    TraceExec.seq (m := 1) (n := 1) (ts := []) (us := [Probe.write 10 42]) (y := x0.set 1 42)
      (TraceExec.op (w := 8) (B := .standard) (o := Op.const 1 42) (x := x0) (y := x0.set 1 42)
        (by simp only [Op.eval, Data.put, show Fits 8 42 by decide, ↓reduceIte]))
      (TraceExec.op (w := 8) (B := .standard) (o := Op.store 0 1) (x := x0.set 1 42) (y := y0) rfl)
  have hout : ∀ a ∈ Probe.writes [Probe.write 10 42], a < 2 ∨ 6 ≤ a := fun a ha => by
    simp only [Probe.writes, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at ha
    omega
  have havoid := ExecCodeDistAvoid.of_traceExec htr hout
  exact ⟨havoid, havoid.toExecCodeDist, rfl,
    fun hmem => absurd (congrFun hmem 10) (by decide)⟩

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

/-- Concrete 1-operation family (`const 0`) witnessing `MixedSubLower`; nontrivial families are
lowered downstream via `MixedLowering`. -/
private def dsTestConstFamily : MixedOpFamily where
  qCompat := 1
  qFriendly := 0
  compat := ![fun _ _ => 0]
  friendly := Fin.elim0
  compat_ok := Fin.forall_fin_one.mpr ⟨2, le_rfl, 1, [.halt 0], fun ⟨_, hw, hr⟩ => by
    rcases List.mem_singleton.mp hw with rfl
    exact hr, fun _ _ => ⟨1, Nat.one_le_two_pow, Executes.of_run (fuel := 1) rfl⟩⟩
  friendly_ok := fun j => j.elim0

private def dsTestSubLower : MixedSubLower dsTestConstFamily 1 0 1 0 2 where
  B := dsTestBankSpec
  emitOp _ _ _ _ dst _ := .op (.const dst 0)
  hnw _ _ _ _ _ _ := id
  hstoreFree _ _ _ _ _ _ := trivial
  hstep _ _ i _ _ dst _ d v _ _ _ _ _ _ _ _ _ hv := by
    fin_cases i
    dsimp only [dsTestConstFamily, MixedOpFamily.toBasis, extendBitOps] at hv
    split_ifs at hv
    have hv0 : 0 = v := Option.some.inj hv
    subst hv0
    exact ⟨d.set dst 0, .const (fits_zero _), rfl, by rw [Data.set_regs, Function.update_self],
      fun _ hne _ => Data.set_regs_of_ne hne 0⟩

private example :
    let aux := subAuxRegs dsTestBankSpec 0 0 8 8 0 0
    let c : Code (dsTestConstFamily.toBasis .standard none none) 3 :=
      .op (.alu (.inr (0 : Fin (1 + 0))) 0 ![1, 2])
    let x0 : Data 3 := ⟨![9, 0, 0], fun _ => 0⟩
    let y0 : Data 3 := x0.set 0 0
    ExecWithin 8 (compileMixedSubCode le_rfl dsTestSubLower.emitOp c)
      (embedData aux x0) (embedData aux y0) 1 ∧
      (embedData aux y0).regs (Fin.castAdd _ 0) = 0 ∧ embedData aux y0 ≠ embedData aux x0 := by
  intro aux c x0 y0
  have hok : (dsTestBankSpec.bank 0 8 0 0).Ok 8 :=
    dsTestBankSpec.bank_ok 0 8 0 0 (by decide) fun t => by
      fin_cases t
      decide
  have hrep : (dsTestBankSpec.bank 0 8 0 0).Rep x0.mem := fun _ _ _ _ => by
    simp only [BankSpec.bank, StorageBackend.wordAligned_read]
    rfl
  have hx0 : x0.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun _ => Nat.two_pow_pos 8⟩
  have htr : TraceExec 8 (capMixedCode 0 0 c) x0 y0 1 [] := by
    have h1 : (dsTestConstFamily.toBasis .standard (some 0) (some 0)).interp 8
        (.inr (0 : Fin (1 + 0))) (x0.regs ∘ ![1, 2]) = some 0 := by
      dsimp only [dsTestConstFamily, MixedOpFamily.toBasis, extendBitOps, x0]
      split_ifs with hc
      · rfl
      · exact absurd ⟨rfl, Nat.one_pos⟩ hc
    have h2 : Data.put 8 x0 0 0 = some y0 :=
      ite_eq_left_iff.mpr fun h => absurd (fits_zero 8) h
    exact TraceExec.op (Option.bind_eq_some_iff.mpr ⟨0, h1, h2⟩)
  have hy0r : (embedData aux y0).regs (Fin.castAdd (subAuxCount 1 0) 0) = 0 := by
    rw [embedData_regs_castAdd, Data.set_regs, Function.update_self]
  exact ⟨compileMixedSubCode_traceExec dsTestSubLower le_rfl (by decide) hok (by decide)
      (by decide) (by decide) hrep hx0 htr (fun _ ha => absurd ha (Finset.notMem_empty _)),
    hy0r, fun heq => absurd
      ((hy0r.symm.trans (congrArg (fun d => d.regs (Fin.castAdd (subAuxCount 1 0) 0)) heq)).trans
        (embedData_regs_castAdd aux x0 0))
      (show (0 : ℕ) ≠ 9 by decide)⟩

end Cslib.DataStructure.WordRAM.FourRussians

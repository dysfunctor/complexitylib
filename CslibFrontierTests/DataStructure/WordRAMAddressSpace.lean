/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.RegisterReduce
import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.WordSize
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

set_option linter.privateModule false

/-!
# Three-Address-Space Word RAM State-Transition Bridge Tests

Concrete private satisfying witnesses and anonymous `example` checks (exporting zero public
declarations) exercising `CslibFrontier.DataStructure.WordRAM.AddressSpace`:

1. A deterministic resizable (`.full`) append-only buffer over `Basis.exact` instantiating
   `StateTransitionImpl.ofFn`, `DSCode.not_readsWidth_mapSimulates`, `.toStandard`, `StepExec`,
   `toImpl`, `toAmortized`, `seq_amortized`, `seq_program_amortized`, `not_execProgramSteps_halt`,
   `.toRandomized`, `Randomized.StateTransitionImpl.toObliviousSequenceImpl`,
   `ObliviousSequenceImpl.seq_toExecProgramDist`, and `Randomized.not_execProgramSteps_halt`.
2. A randomized fixed-capacity (`.fixed`) register reusing `DSCode` with `CodeExecDist.rand` to
   sample and resample a uniform latent bit in `Fin 2`, instantiating
   `Randomized.StateTransitionImpl.ofFn`, `seq_toExecProgramDist`, and
   `Randomized.StateTransitionImpl.not_execProgramSteps_halt`.
3. Two-register reductions (`RegisterReduce`) covering a 3-register `.full` latch (`w = 4 <
   stateWidth = 6`, `outWidth = 2`, `initInput` width `5`, `initFrontier = 1`, nonzero potential),
   the `bufImpl`, `bufObliv`, and `coinImpl` witnesses, and an `r = 0, w = 0` boundary, exercising
   width-read preservation, `reduceStateTransition`, `reduceStateTransitionGrow`,
   `reduceRandStateTransition`, `reduceRandStateTransitionGrow`, `reduceObliviousSequence`, and
   `reduceObliviousSequenceGrow` through `seq_program_amortized` and `seq_toExecProgramDist`.
4. Randomized word-size adjustments (`WordSize`) exercising `adjustRandDSCode`, `adjustRandDSSim`,
   `adjustRandStateTransition`, and `adjustObliviousSequence` across the public `module` boundary
   (through plain `import`) on a `Code.rand` sampler parametric in `isExact : Bool`: `.full`
   shrinking (`5 -> 3`, `C = 2`, `a = 1`, bound `10 >= 2 ^ 3`) with `.toStandard` and
   `seq_expected_amortized`, `.full` growing (`2 -> 4`, `C = 0`, `a = 0`, bound `2`), `.fixed`
   shrinking (`5 -> 3`, `initFrontier = 1`, preserved packed frontier `2`), and
   `adjustObliviousSequence` `.full` shrinking (`5 -> 3`) with `.toStandard` and `seq_expected`
   on both `[]` and `[10, 2]`.
5. Direct composition of `RegisterReduce` (`reduceStateTransition`, `reduceStateTransitionGrow`,
   `reduceRandStateTransitionGrow`, `reduceObliviousSequenceGrow`) with `WordSize`
   (`adjustStateTransition`, `adjustRandStateTransition`, `adjustObliviousSequence`) down to `2`
   physical registers with no adapter module, including `.toStandard` transport and live shrinking
   executions (`8 -> 7` and `12 -> 10`).
-/

namespace CslibFrontierTests.DataStructure.WordRAMAddressSpace

open Cslib Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.WordRAM (AddressSpace AddressSpaceStore Basis Cond Fits fits_zero ResizeMode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (CoupledState LatentState SeqOutcome)
open scoped ENNReal

private theorem seqOp {resizeMode : ResizeMode} {B : Basis} {r w n₂ : ℕ}
    {o : Op (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {c₂ : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {x y : Data ThreeAddressSpacePort r}
    {post : Data ThreeAddressSpacePort r → (ThreeAddressSpacePort → ℕ) → Prop}
    (ho : o.eval w x = some y)
    (hc : CodeExecPeak w c₂ y
      (fun z pk => post z fun p =>
        max (max (x.addressSpaces p).frontier (y.addressSpaces p).frontier) (pk p)) n₂) :
    CodeExecPeak w (.seq (.op o) c₂) x post (n₂ + 1) :=
  (CodeExecPeak.seq (CodeExecPeak.op (post := fun z pk =>
      z = y ∧ pk = fun p => max (x.addressSpaces p).frontier (y.addressSpaces p).frontier)
      ho ⟨rfl, rfl⟩)
    fun _ _ ⟨hy, hp⟩ => hy ▸ hp ▸ hc).mono (fun _ _ h => h) (Nat.add_comm 1 n₂).le

private theorem bounded_tag_val (v : Fin 16) : (AddressSpace.ofList 8 [0, v.val]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact fits_zero 8
  · exact Nat.lt_trans v.isLt (by decide)

private theorem bounded_tag_one : (AddressSpace.ofList 8 [1]).Bounded := by
  refine AddressSpace.bounded_ofList_iff.mpr fun x hx => ?_
  simp only [List.mem_singleton] at hx
  exact hx ▸ by decide

/-! ### Witness 1: Deterministic resizable (`.full`) append-only buffer -/

private inductive BufOp where
  | push (v : Fin 16)
  | len

private abbrev BufResult : BufOp → Type
  | .push _ => PUnit
  | .len => ℕ

private def bufStep (n : ℕ) : (o : BufOp) → ℕ × BufResult o
  | .push _ => (n + 1, .unit)
  | .len => (n, n)

private abbrev bufSpec : StateTransitionSpec := StateTransitionSpec.ofFn bufStep

private def bufCode : DSCode .full .exact 2 where
  initCode := .skip
  opCode :=
    .seq (.op (.load 0 .input 0))
      (.branch (.eq 0 1)
        (.seq (.op (.grow 0 .state rfl))
          (.seq (.op (.const 1 1))
            (.seq (.op (.load 1 .input 1))
              (.op (.store .state rfl 0 1)))))
        (.seq (.op (.addressSpaceLen 1 .state))
          (.seq (.op (.const 0 0))
            (.op (.store .output rfl 0 1)))))

private def bufEncode : BufOp → AddressSpace
  | .push v => AddressSpace.ofList 8 [0, v.val]
  | .len => AddressSpace.ofList 8 [1]

private def bufOutLen : BufOp → ℕ
  | .push _ => 0
  | .len => 1

private def bufDecode : (o : BufOp) → AddressSpace → Option (BufResult o)
  | .push _, _ => some .unit
  | .len, out => out.read? 0

private theorem buf_init_exec (_ : Fits 8 0) :
    ∃ fin : AddressSpaceStore ThreeAddressSpacePort,
      HaltsPeak 8 bufCode.initProg
        (.init (callStore (zeroAddressSpace 8 0) (.empty 8) 8 0))
        (fun store peak => store = fin ∧ ∀ p, peak p ≤ threeAddressSpacePeak 0 0 0 p) (0 + 1) ∧
      ((fin .state).Bounded ∧ (fin .state).width = 8 ∧ (fin .state).frontier = 0) ∧
      0 ≤ 0 :=
  ⟨callStore (zeroAddressSpace 8 0) (.empty 8) 8 0,
    .halt rfl ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩, le_rfl⟩

private theorem buf_push_exec {n : ℕ} {st : AddressSpace} (v : Fin 16)
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 (n + 1)) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode (.push v)) 8 0))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak (n + 1) 2 0 p) 6 ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n + 1 := by
  have hv8 : Fits 8 v.val := Nat.lt_trans v.isLt (by decide)
  have h1fit : Fits 8 1 := by decide
  let s0 := callStore st (bufEncode (.push v)) 8 0
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 0
  let st' : AddressSpace := ⟨8, n + 1, Function.update st.mem n v.val⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨Function.update (Function.update (fun _ : Fin 2 => 0) 0 n) 1 v.val,
      Function.update s0 .state st'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, fits_zero]
  refine ⟨y, ?_, ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, st'], by simp [y, st']⟩
  · refine seqOp h1 (.branch_pos (by simp [Cond.Holds, x1, Data.init, Data.set]) ?_)
    let xg : Data ThreeAddressSpacePort 2 :=
      (x1.setAddressSpace .state ⟨st.width, st.frontier + 1,
        Function.update st.mem st.frontier 0⟩).set 0 n
    have hg : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.grow 0 .state rfl) x1 = some xg := by
      simp [Op.eval, xg, x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore,
        packDSStore, AddressSpace.push?, hf, hfit, fits_zero]
    have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.const 1 1) xg = some (xg.set 1 1) := by
      simp [Op.eval, Data.put, h1fit]
    have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.load 1 .input 1) (xg.set 1 1) = some ((xg.set 1 1).set 1 v.val) := by
      simp [Op.eval, xg, x1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
        threeAddressSpaceStore, packDSStore, bufEncode, AddressSpace.ofList, AddressSpace.read?,
        Data.put, hv8]
    have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
        8 (.store .state rfl 0 1) ((xg.set 1 1).set 1 v.val) = some y := by
      ext i
      · simp [Op.eval, xg, x1, y, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, AddressSpace.write?, hw, hf, hv8,
          Function.update_idem, st']
    refine seqOp hg (seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [y, st', xg, x1, s0, callStore, threeAddressSpaceStore, packDSStore,
        Data.init, Data.set, Data.setAddressSpace, bufEncode, AddressSpace.ofList, zeroAddressSpace,
        threeAddressSpacePeak, hf]⟩)))
  · by_cases hEq : a = n
    · simpa [y, st', hEq] using hv8
    · simp only [y, st', Function.update_self] at ha ⊢
      rw [Function.update_of_ne hEq]
      simpa only [hw] using hb.1 a (by omega)
  · simp only [y, st', Function.update_self] at ha ⊢
    simpa only [Function.update_of_ne (show a ≠ n by omega)] using hb.2 a (by omega)

private theorem buf_len_exec {n : ℕ} {st : AddressSpace}
    (hb : st.Bounded) (hw : st.width = 8) (hf : st.frontier = n) (hfit : Fits 8 n) :
    ∃ y : Data ThreeAddressSpacePort 2,
      CodeExecPeak 8 bufCode.opCode (.init (callStore st (bufEncode .len) 8 1))
        (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak n 1 1 p) 6 ∧
      bufDecode .len (y.addressSpaces .output) = some n ∧
      (y.addressSpaces .state).Bounded ∧ (y.addressSpaces .state).width = 8 ∧
      (y.addressSpaces .state).frontier = n := by
  let s0 := callStore st (bufEncode .len) 8 1
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 0 1
  let out' : AddressSpace := ⟨8, 1, Function.update (fun _ => 0) 0 n⟩
  let y : Data ThreeAddressSpacePort 2 :=
    ⟨((x1.set 1 n).set 0 0).regs, Function.update s0 .output out'⟩
  have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.load 0 .input 0) (Data.init (r := 2) s0) = some x1 := by
    simp [Op.eval, x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init, bufEncode,
      AddressSpace.ofList, AddressSpace.read?, Data.put, show Fits 8 1 by decide]
  have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.addressSpaceLen 1 .state) x1 = some (x1.set 1 n) := by
    simp [Op.eval, x1, Data.init, Data.set, s0, callStore, threeAddressSpaceStore, packDSStore,
      Data.put, hf, hfit]
  have h3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.const 0 0) (x1.set 1 n) = some ((x1.set 1 n).set 0 0) := by
    simp [Op.eval, Data.put, fits_zero]
  have h4 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      8 (.store .output rfl 0 1) ((x1.set 1 n).set 0 0) = some y := by
    simp [Op.eval, x1, y, out', Data.init, Data.set, Data.setAddressSpace, s0, callStore,
      threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hfit]
  have hst : y.addressSpaces .state = st := by
    simp [y, s0, callStore, threeAddressSpaceStore, packDSStore]
  refine ⟨y, ?_, by simp [y, bufDecode, out', AddressSpace.read?], hst ▸ hb, hst ▸ hw, hst ▸ hf⟩
  exact seqOp h1 (.branch_neg (by simp [Cond.Holds, x1, Data.init, Data.set])
    (seqOp h2 (seqOp h3 (.op h4 ⟨rfl, fun p => by
      cases p <;> simp [y, out', x1, s0, callStore, threeAddressSpaceStore, packDSStore, Data.init,
        Data.set, bufEncode, AddressSpace.ofList, zeroAddressSpace, threeAddressSpacePeak, hf]⟩))))

private abbrev bufImpl : StateTransitionImpl bufCode bufSpec 8 8 0 :=
  StateTransitionImpl.ofFn
    (spaceBound := id)
    (peakSpaceBound := fun n o => match o with | .push _ => n + 1 | .len => n)
    (initTime := 0)
    (charge := fun _ _ => 6)
    (rep := fun n st => st.Bounded ∧ st.width = 8 ∧ st.frontier = n)
    (initInput := AddressSpace.empty 8)
    (encodeOp := bufEncode)
    (outLen := bufOutLen)
    (decodeOp := bufDecode)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun o _ =>
      match o with | .push v => bounded_tag_val v | .len => bounded_tag_one)
    (bounded := fun ⟨hb, hw, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf⟩ => hf.le)
    (init_exec := buf_init_exec)
    (step_exec := fun o ⟨hb, hw, hf⟩ _ hfit =>
      match o with
      | .push v =>
        let ⟨y, he, hr⟩ := buf_push_exec v hb hw hf hfit
        ⟨y.addressSpaces, 6,
          he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
          rfl, hr, le_rfl⟩
      | .len =>
        let ⟨y, he, hd, hr⟩ := buf_len_exec hb hw hf hfit
        ⟨y.addressSpaces, 6,
          he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
          hd, hr, le_rfl⟩)

example : ¬bufCode.toStandard.ReadsWidth :=
  DSCode.not_readsWidth_mapSimulates .exactStandard fun h => by
    rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h

example :
    let ops : List BufOp := [.push ⟨5, by decide⟩, .len]
    ∃ fin₀ tr s_fin st_fin t_ops,
      HaltsPeak 8 bufCode.toStandard.initProg (.init bufImpl.toStandard.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufImpl.toStandard.initPeakBound p) 1 ∧
      bufImpl.toStandard.ExecSteps 0 (fin₀ .state) ops tr s_fin st_fin t_ops ∧
      t_ops ≤ 12 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_ops, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.toStandard.seq_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  exact ⟨fin₀, tr, s_fin, st_fin, t_ops, hinit, hsteps, by
    simpa [bufSpec, bufStep, StateTransitionImpl.mapSimulates] using hbound⟩

example :
    ∃ fin₀ tr s_fin st_fin t_prog,
      HaltsPeak 8 bufCode.initProg (.init bufImpl.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufImpl.initPeakBound p) 1 ∧
      bufImpl.ExecProgramSteps bufCode.opProg 0 (fin₀ .state)
        [.push ⟨5, by decide⟩, .len] tr s_fin st_fin t_prog ∧
      t_prog ≤ 14 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    bufImpl.seq_program_amortized [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, _, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [bufSpec, StateTransitionSpec.canonicalTranscript, StateTransitionSpec.stepFn,
    StateTransitionSpec.totalCostTranscript, bufStep] at hbound
  exact ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, by omega⟩

example :
    let client : bufImpl.withPeakFits.Client ℕ :=
      .liftBind (.push ⟨5, by decide⟩) fun _ => .liftBind .len .pure
    ∃ st_fin traces s_fin tr,
      DataStructure.Executes bufImpl.StepExec client (zeroAddressSpace 8 0) 1 st_fin traces ∧
      bufImpl.withPeakFits.ClientRun (0 : ℕ) client 1 s_fin tr ∧
      bufImpl.toImpl.rep s_fin st_fin ∧
      DataStructure.total id traces ≤ 12 := by
  intro client
  have hrep₀ : bufImpl.toImpl.rep (0 : ℕ) (zeroAddressSpace 8 0) :=
    ⟨bounded_zeroAddressSpace 8 0, rfl, rfl⟩
  have hvalid : bufImpl.withPeakFits.DemonicValid (0 : ℕ) client := by
    refine .liftBind _ _ ⟨trivial, by decide⟩ fun s₁ a hstep => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
    exact .liftBind _ _ ⟨trivial, by decide⟩ fun s₂ b _ => .pure s₂ b
  obtain ⟨ans, st_fin, traces, s_fin, tr, hex, hrun, hrep_f, _, hcost⟩ :=
    bufImpl.toAmortized.exists_demonic client hrep₀ hvalid
  dsimp only [client] at hex hrun ⊢
  match ans, s_fin, tr, hex, hrun, hrep_f, hcost with
  | _, _, _, hex, hrun@(.liftBind _ _ _ _ hstep₁ (.liftBind _ _ _ _ hstep₂ (.pure _ _))),
      hrep_f, hcost =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep₂
    exact ⟨st_fin, traces, (1 : ℕ), _, hex, hrun, hrep_f, hcost⟩

example {st st_fin : AddressSpace} {tr : bufSpec.Transcript} {s_fin t_prog : ℕ} :
    ¬bufImpl.ExecProgramSteps [.halt] 1 st [.len] tr s_fin st_fin t_prog :=
  bufImpl.not_execProgramSteps_halt fun _ a hstep ⟨hdec, _⟩ => by
    obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn 1 .len _ a).mp hstep)
    simp [bufDecode, bufOutLen, zeroAddressSpace, AddressSpace.read?, bufSpec, bufStep,
      StateTransitionSpec.stepFn] at hdec

private theorem buf_validTranscript_le : ∀ {s₀ s : ℕ} {tr : bufSpec.Transcript},
    bufSpec.ValidTranscript s₀ tr s → s ≤ s₀ + tr.ops.length
  | _, _, [], .nil _ => le_rfl
  | s₀, _, ⟨o, _, s₁⟩ :: tr, .cons _ _ hstep hrest => by
    have ih := buf_validTranscript_le hrest
    obtain ⟨hs', _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn s₀ o s₁ _).mp hstep)
    cases o <;>
      simp only [bufSpec, bufStep, StateTransitionSpec.stepFn,
        StateTransitionSpec.Transcript.ops, List.map_cons, List.length_cons] at hs' ih ⊢ <;>
      omega

private noncomputable def bufObliv :=
  bufImpl.toRandomized.toObliviousSequenceImpl
    (fun pref => pref.length) (fun pref _ => pref.length + 1) (fun _ => 6)
    (fun _ _ htr => by
      dsimp only [StateTransitionImpl.toRandomized, id]
      have h := buf_validTranscript_le htr
      omega)
    (fun _ _ o htr _ => by
      have h := buf_validTranscript_le htr
      cases o <;> dsimp only [StateTransitionImpl.toRandomized] <;> omega)
    (fun _ _ _ => le_rfl)

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    ∃ (ν₀ : PMF (LatentState bufObliv.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome bufObliv.Latent S.Result
        (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog : ℝ≥0∞),
      S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
      Randomized.ExecProgramSteps S bufObliv.Latent 8 8 8 bufObliv.spaceBound
        bufObliv.peakSpaceBound bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
        bufCode.opProg [] [.push ⟨5, by decide⟩, .len]
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      T_prog ≤ 14 := by
  have hf1 : Fits 8 1 := by decide
  have hf2 : Fits 8 2 := by decide
  obtain ⟨ν₀, ν_final, T_prog, _, hex, _, hcon, hcost⟩ :=
    bufObliv.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (fits_zero 8)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ ⟨hf1, hf2, trivial⟩
  refine ⟨ν₀, ν_final, T_prog, hcon, hex, ?_⟩
  simp only [bufObliv, StateTransitionImpl.toRandomized,
    Randomized.StateTransitionImpl.toObliviousSequenceImpl,
    Randomized.ObliviousSequenceImpl.totalCharge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, Nat.cast_zero, zero_add] at hcost
  norm_num at hcost
  exact hcost

example (store : AddressSpaceStore ThreeAddressSpacePort) (T_prog : ℝ≥0∞) :
    let S := bufSpec.toObliviousSequenceSpec 0
    let t₀ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, []⟩
    let t₁ : SeqOutcome bufObliv.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort) :=
      ⟨⟨(), 0, []⟩, store, [⟨.len, 1⟩]⟩
    ¬Randomized.ExecProgramSteps (resizeMode := .full) (B := .exact) (r := 2)
      S bufObliv.Latent 8 8 8 bufObliv.spaceBound bufObliv.peakSpaceBound
      bufObliv.encodeOp bufObliv.outLen bufObliv.decodeOp
      [.halt] [] [.len] (PMF.pure t₀) (PMF.pure t₁) T_prog :=
  Randomized.not_execProgramSteps_halt (t := ⟨⟨(), 0, []⟩, store, []⟩) (by simp)
    fun a hdec _ u hu hpref => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hu
      have ha0 : a = 0 := Option.some.inj <| by
        simpa [bufObliv, StateTransitionImpl.toRandomized,
          Randomized.StateTransitionImpl.toObliviousSequenceImpl, bufDecode, bufOutLen,
          zeroAddressSpace, AddressSpace.read?] using hdec.symm
      subst ha0
      simp at hpref

/-! ### Witness 2: Genuine randomized fixed-capacity (`.fixed`) witness using `CodeExecDist.rand` -/

private def coinCode : DSCode .fixed .standard 2 where
  initCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.op (.store .state rfl 0 1)))
  opCode :=
    .seq (.op (.const 1 1))
      (.seq (.rand 1 1)
        (.seq (.op (.store .state rfl 0 1))
          (.seq (.op (.const 1 1))
            (.op (.store .output rfl 0 1)))))

private abbrev pingSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), (1 : ℕ))

private def coinInitData (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  ⟨Function.update (fun _ : Fin 2 => 0) 1 k.val,
    Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩⟩

private def coinStepData (st : AddressSpace) (k : Fin 2) : Data ThreeAddressSpacePort 2 :=
  let s0 := callStore st (.empty 8) 8 1
  let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 k.val⟩
  ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
    Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩

private theorem coin_init_code :
    CodeExecDist 8 coinCode.initCode (.init (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0))
      (threeAddressSpacePeak 1 0 0) 3 ((ProbComp.unifFin 1).eval.map coinInitData) := by
  let init := callStore (zeroAddressSpace 8 1) (.empty 8) 8 0
  have hpeak : ∀ p, (init p).frontier ≤ threeAddressSpacePeak 1 0 0 p := fun p => by
    cases p <;> exact le_rfl
  have h1 : Fits 8 1 := by decide
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) init).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.op (.store .state rfl 0 1)))
      x1 (threeAddressSpacePeak 1 0 0) 2
      ((ProbComp.unifFin 1).eval.map coinInitData) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      ⟨Function.update (fun _ : Fin 2 => 0) 1 (z.regs 1),
        Function.update init .state ⟨8, 1, Function.update (fun _ => 0) 0 (z.regs 1)⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 0) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 1) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      have hev : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, postFn, Data.init, Data.set, Data.setAddressSpace, init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?, hk8,
          Function.update_idem]
      simpa only [Nat.cast_one] using CodeExecDist.of_codeExecPeak (.op hev ⟨rfl, fun p => by
        cases p <;> simp [x1, postFn, init, Data.set, Data.init, callStore, threeAddressSpaceStore,
          packDSStore, zeroAddressSpace, AddressSpace.empty, threeAddressSpacePeak]⟩)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init init) (threeAddressSpacePeak 1 0 0) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) init)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, fun p => max_le (hpeak p) (hpeak p)⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

private theorem coin_step_code {st : AddressSpace} (hw : st.width = 8) (hf : st.frontier = 1) :
    CodeExecDist 8 coinCode.opCode (.init (callStore st (.empty 8) 8 1))
      (threeAddressSpacePeak 1 0 1) 5 ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
  let s0 := callStore st (.empty 8) 8 1
  have h1 : Fits 8 1 := by decide
  have hpeak : ∀ q, (s0 q).frontier ≤ threeAddressSpacePeak 1 0 1 q := fun q => by
    cases q <;> simp [s0, callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
      threeAddressSpacePeak, AddressSpace.empty, hf]
  let x1 : Data ThreeAddressSpacePort 2 := (Data.init (r := 2) s0).set 1 1
  have hrest : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.seq (.rand 1 1) (.seq (.op (.store .state rfl 0 1))
      (.seq (.op (.const 1 1)) (.op (.store .output rfl 0 1)))))
      x1 (threeAddressSpacePeak 1 0 1) 4
      ((ProbComp.unifFin 1).eval.map (coinStepData st)) := by
    let postFn (z : Data ThreeAddressSpacePort 2) : Data ThreeAddressSpacePort 2 :=
      let s1 := Function.update s0 .state ⟨8, 1, Function.update st.mem 0 (z.regs 1)⟩
      ⟨Function.update (fun _ : Fin 2 => 0) 1 1,
        Function.update s1 .output ⟨8, 1, Function.update (fun _ => 0) 0 1⟩⟩
    have hrand : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
        8 (.rand 1 1) x1 (threeAddressSpacePeak 1 0 1) 1
        ((ProbComp.unifFin 1).eval.map fun k => x1.set 1 k.val) :=
      CodeExecDist.rand hpeak h1
    refine (CodeExecDist.seq_const (B₂ := 3) (μ₂ := fun z => PMF.pure (postFn z)) hrand
      (fun z hz => ?_) (fun _ _ => le_rfl)).congr_dist ?_ (by norm_num)
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hk8 : Fits 8 k.val := Nat.lt_trans k.isLt (by decide)
      let st1 : AddressSpace := ⟨8, 1, Function.update st.mem 0 k.val⟩
      let x2 : Data ThreeAddressSpacePort 2 := (x1.set 1 k.val).setAddressSpace .state st1
      have hpeak2 : ∀ q, (x2.addressSpaces q).frontier ≤ threeAddressSpacePeak 1 0 1 q := by
        intro q
        cases q <;> simp [x2, x1, st1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, threeAddressSpacePeak,
          AddressSpace.empty]
      have hev1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .state rfl 0 1) (x1.set 1 k.val) = some x2 := by
        simp [Op.eval, x1, x2, st1, Data.init, Data.set, Data.setAddressSpace, s0, callStore,
          threeAddressSpaceStore, packDSStore, AddressSpace.write?, hw, hf, hk8]
      have hev3 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
          8 (.store .output rfl 0 1) (x2.set 1 1) = some (postFn (x1.set 1 k.val)) := by
        simp [Op.eval, x1, x2, st1, postFn, Data.init, Data.set, Data.setAddressSpace, s0,
          callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          h1, Function.update_idem]
      refine (CodeExecDist.seq_pure
          (.of_codeExecPeak (.op hev1 ⟨rfl, fun q => max_le (hpeak q) (hpeak2 q)⟩))
        (CodeExecDist.seq_pure
          (.of_codeExecPeak (.op (y := x2.set 1 1) (by simp [Op.eval, Data.put, h1])
            ⟨rfl, fun q => max_le (hpeak2 q) (hpeak2 q)⟩))
          (.of_codeExecPeak (.op hev3 ⟨rfl, fun q => max_le (hpeak2 q) (by
            cases q <;> simp [postFn, s0, callStore, threeAddressSpaceStore, packDSStore,
              AddressSpace.empty, threeAddressSpacePeak])⟩)))).congr_dist rfl (by norm_num)
    · rw [PMF.bind_map]
      exact PMF.bind_pure_comp (fun k : Fin 2 => postFn (x1.set 1 k.val)) (ProbComp.unifFin 1).eval
  have h0 : CodeExecDist (σ := ThreeAddressSpaceSig (.readWrite .fixed)) (B := .standard)
      8 (.op (.const 1 1)) (.init s0) (threeAddressSpacePeak 1 0 1) 1 (PMF.pure x1) := by
    simpa only [Nat.cast_one] using
      CodeExecDist.of_codeExecPeak (w := 8) (x := Data.init (r := 2) s0)
        (.op (by simp [Op.eval, Data.put, h1, x1]) ⟨rfl, fun p => max_le (hpeak p) (hpeak p)⟩)
  exact (CodeExecDist.seq_pure h0 hrest).congr_dist rfl (by norm_num)

private def coinRep (θ : Fin 2) (_ : Unit) (st : AddressSpace) : Prop :=
  st.Bounded ∧ st.width = 8 ∧ st.frontier = 1 ∧ st.mem 0 = θ.val

private theorem coin_init_exec (_ : Fits 8 1) :
    ∃ ν₀ : PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort),
      Randomized.CodeExecStore 8 coinCode.initCode
        (callStore (zeroAddressSpace 8 1) (.empty 8) 8 0)
        (threeAddressSpacePeak 1 0 0) 3 (ν₀.map Prod.snd) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ) ∧
      ∀ p ∈ ν₀.support, coinRep p.1 () (p.2 .state) ∧ 0 ≤ 0 := by
  let ν₀ := (ProbComp.unifFin 1).eval.map fun k => (k, (coinInitData k).addressSpaces)
  refine ⟨ν₀, .of_codeExecDist coin_init_code ?_,
    fun θ => by simp [ν₀, PMF.map_comp], fun _ hp => ?_⟩
  · rw [PMF.map_comp, PMF.map_comp]
    rfl
  obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have hst : (coinInitData k).addressSpaces .state = ⟨8, 1, Function.update (fun _ => 0) 0 k.val⟩ :=
    by simp [coinInitData]
  refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩, le_rfl⟩
  · simp only [hst] at ha ⊢
    obtain rfl : a = 0 := by omega
    exact Nat.lt_trans k.isLt (by decide)
  · simp only [hst] at ha ⊢
    simp [show a ≠ 0 by omega]

private theorem coin_step_exec {s : Unit} (_ : Unit) (ν : PMF (Fin 2 × AddressSpace))
    (_ : pingSpec.valid s ()) (_ : Fits 8 1)
    (_ : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * (ProbComp.unifFin 1).eval θ)
    (hsupp : ∀ p ∈ ν.support, coinRep p.1 s p.2) :
    ∃ (μ_step : Fin 2 × AddressSpace → PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort))
      (T_step : Fin 2 × AddressSpace → ℝ≥0∞),
      (∀ p ∈ ν.support,
        Randomized.CodeExecStore 8 coinCode.opCode (callStore p.2 (.empty 8) 8 1)
          (threeAddressSpacePeak 1 0 1) (T_step p) ((μ_step p).map Prod.snd) ∧
        ∀ q ∈ (μ_step p).support,
          (q.2 .output).read? 0 = some (pingSpec.stepFn s ()).2 ∧
          coinRep q.1 (pingSpec.stepFn s ()).1 (q.2 .state)) ∧
      (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ 1 * (ProbComp.unifFin 1).eval θ') ∧
      (∑' p, ν p * (T_step p + ∑' q, μ_step p q * ((0 : ℕ) : ℝ≥0∞))) ≤
        ((5 : ℕ) : ℝ≥0∞) + ∑' p, ν p * ((0 : ℕ) : ℝ≥0∞) := by
  let μ_step (p : Fin 2 × AddressSpace) :=
    (ProbComp.unifFin 1).eval.map fun k => (k, (coinStepData p.2 k).addressSpaces)
  refine ⟨μ_step, fun _ => 5, fun p hp => ?_, fun θ' => ?_,
    by simp [ENNReal.tsum_mul_right, ν.tsum_coe]⟩
  · obtain ⟨hb, hw, hf, _⟩ := hsupp p hp
    refine ⟨.of_codeExecDist (coin_step_code hw hf) ?_, fun _ hq => ?_⟩
    · rw [PMF.map_comp, PMF.map_comp]
      rfl
    · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      have hst : (coinStepData p.2 k).addressSpaces .state =
          ⟨8, 1, Function.update p.2.mem 0 k.val⟩ := by simp [coinStepData]
      refine ⟨by simp [coinStepData, AddressSpace.read?],
        ⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [hst], by simp [hst], by simp [hst]⟩
      · simp only [hst] at ha ⊢
        obtain rfl : a = 0 := by omega
        exact Nat.lt_trans k.isLt (by decide)
      · simp only [hst] at ha ⊢
        simp [show a ≠ 0 by omega, hb.2 a (by omega)]
  · have hconst : (fun p => (μ_step p).map Prod.fst) = fun _ => (ProbComp.unifFin 1).eval :=
      funext fun _ => by
        rw [PMF.map_comp]
        exact PMF.map_id _
    rw [PMF.map_bind, hconst, PMF.bind_const, one_mul]

private noncomputable abbrev coinImpl : Randomized.StateTransitionImpl coinCode pingSpec 8 8 () :=
  Randomized.StateTransitionImpl.ofFn
    (Seed := Fin 2)
    (seedLaw := fun _ => (ProbComp.unifFin 1).eval)
    (seedSlack_ne_top := ENNReal.one_ne_top)
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 3)
    (charge := fun _ _ => 5)
    (rep := coinRep)
    (initInput := AddressSpace.empty 8)
    (encodeOp := fun _ => AddressSpace.empty 8)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 8)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 8)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := coin_init_exec)
    (step_exec := coin_step_exec)

example :
    ∃ (ν₀ : PMF (coinImpl.Seed × AddressSpaceStore ThreeAddressSpacePort))
      (ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog C_ops : ℝ≥0∞),
      ExecProgramDist 8 coinCode.initProg ⟨0, .init coinImpl.initStore⟩ coinImpl.initPeakBound 4
        (ν₀.map Prod.snd) ∧
      coinImpl.ExecProgramSteps coinCode.opProg [(), ()] (ν₀.map (CoupledState.lift ()))
        ν_final T_prog C_ops ∧
      T_prog ≤ C_ops + 2 := by
  have h1 : Fits 8 1 := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, _, hex, _, hamort⟩ :=
    coinImpl.seq_toExecProgramDist [(), ()] h1
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨h1, fun _ _ _ => ⟨h1, fun _ _ _ => trivial⟩⟩
  refine ⟨ν₀, ν_final, T_prog, C_ops, ?_, hex, ?_⟩
  · norm_num at hinit
    exact hinit
  · norm_num at hamort ⊢
    simpa using hamort

example {store : AddressSpaceStore ThreeAddressSpacePort}
    {ν_final : PMF (CoupledState coinImpl.Seed Unit (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog C_ops : ℝ≥0∞} :
    ¬coinImpl.ExecProgramSteps [.halt] [()] (PMF.pure ⟨(0 : Fin 2), (), store⟩)
      ν_final T_prog C_ops :=
  coinImpl.not_execProgramSteps_halt (t := ⟨(0 : Fin 2), (), store⟩) (by simp)
    fun _ _ a hstep ⟨hdec, _⟩ => by
      obtain ⟨_, rfl⟩ := Prod.ext_iff.mp ((pingSpec.step_iff_stepFn () () _ a).mp hstep)
      simp [zeroAddressSpace, AddressSpace.read?, pingSpec] at hdec

/-! ### Witness 3: Two-register reductions (`RegisterReduce`) -/

section RegisterReduce

open Cslib.WordRAM.RegisterReduce
  (exactAdditiveSimExact exactAdditiveSimStandard arity_le_two_exact arity_le_two_standard)
open Cslib.WordRAM.AddressSpace.RegisterReduce
  (dilation clearCost growZeroCost growZeroPrefix growZeroPrefix_init_execPeak
    growZeroPrefix_size emb shiftPeak)
open Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

private def latchCode : DSCode .full .exact 3 where
  initCode := .seq (.op (.const 2 1)) (.op (.store .state rfl 0 2))
  opCode := .seq (.op (.load 2 .state 0)) (.op (.store .output rfl 0 2))

private def latchRep (_ : Unit) (st : AddressSpace) : Prop :=
  st.Bounded ∧ st.width = 6 ∧ st.frontier = 1 ∧ st.mem 0 = 1

private abbrev latchImpl : StateTransitionImpl latchCode pingSpec 4 6 () :=
  StateTransitionImpl.ofFn
    (spaceBound := fun _ => 1)
    (peakSpaceBound := fun _ _ => 1)
    (initFrontier := 1)
    (initTime := 2)
    (initPotential := 1)
    (charge := fun _ _ => 2)
    (rep := latchRep)
    (potential := fun _ => 1)
    (outWidth := 2)
    (initInput := AddressSpace.empty 5)
    (encodeOp := fun _ => AddressSpace.empty 5)
    (outLen := fun _ => 1)
    (decodeOp := fun _ out => out.read? 0)
    (initInput_bounded := AddressSpace.bounded_empty 5)
    (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 5)
    (bounded := fun ⟨hb, hw, _, _⟩ => ⟨hb, hw⟩)
    (frontier_le := fun ⟨_, _, hf, _⟩ => hf.le)
    (init_exec := fun _ => by
      let s0 := callStore (zeroAddressSpace 6 1) (.empty 5) 2 0
      let x1 : Data ThreeAddressSpacePort 3 := (Data.init (r := 3) s0).set 2 1
      let st1 : AddressSpace := ⟨6, 1, Function.update (fun _ => 0) 0 1⟩
      let y : Data ThreeAddressSpacePort 3 := x1.setAddressSpace .state st1
      have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.const 2 1) (Data.init (r := 3) s0) = some x1 := by
        simp [Op.eval, Data.put, x1, show Fits 4 1 by decide]
      have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.store .state rfl 0 2) x1 = some y := by
        simp [Op.eval, x1, y, st1, s0, Data.init, Data.set, Data.setAddressSpace, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          show Fits 6 1 by decide]
      have he : CodeExecPeak 4 latchCode.initCode (.init s0)
          (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 0 0 p) 2 :=
        seqOp h1 (.op h2 ⟨rfl, fun p => by
          cases p <;> simp [y, st1, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
            threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.empty,
            threeAddressSpacePeak]⟩)
      refine ⟨y.addressSpaces,
        he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
        ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, by simp [y, Data.setAddressSpace, st1],
          by simp [y, Data.setAddressSpace, st1], by simp [y, Data.setAddressSpace, st1]⟩, le_rfl⟩
      · simp only [y, Data.setAddressSpace, Function.update_self, st1] at ha ⊢
        obtain rfl : a = 0 := by omega
        decide
      · simp only [y, Data.setAddressSpace, Function.update_self, st1] at ha ⊢
        simp [show a ≠ 0 by omega])
    (step_exec := fun {s st} _ ⟨hb, hw, hf, hm⟩ _ _ => by
      let s0 := callStore st (.empty 5) 2 1
      let x1 : Data ThreeAddressSpacePort 3 := (Data.init (r := 3) s0).set 2 1
      let out1 : AddressSpace := ⟨2, 1, Function.update (fun _ => 0) 0 1⟩
      let y : Data ThreeAddressSpacePort 3 := x1.setAddressSpace .output out1
      have h1 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.load 2 .state 0) (Data.init (r := 3) s0) = some x1 := by
        simp [Op.eval, x1, s0, Data.init, callStore, threeAddressSpaceStore, packDSStore,
          AddressSpace.read?, Data.put, hf, hm, show Fits 4 1 by decide]
      have h2 : Op.eval (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
          4 (.store .output rfl 0 2) x1 = some y := by
        simp [Op.eval, x1, y, out1, s0, Data.init, Data.set, Data.setAddressSpace, callStore,
          threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.write?,
          show Fits 2 1 by decide]
      have hst : y.addressSpaces .state = st := by
        simp [y, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
          threeAddressSpaceStore, packDSStore]
      have he : CodeExecPeak 4 latchCode.opCode (.init s0)
          (fun z peak => z = y ∧ ∀ p, peak p ≤ threeAddressSpacePeak 1 0 1 p) 2 :=
        seqOp h1 (.op h2 ⟨rfl, fun p => by
          cases p <;> simp [y, out1, x1, s0, Data.setAddressSpace, Data.set, Data.init, callStore,
            threeAddressSpaceStore, packDSStore, zeroAddressSpace, AddressSpace.empty,
            threeAddressSpacePeak, hf]⟩)
      refine ⟨y.addressSpaces, 2,
        he.program_halts.mono (fun _ _ ⟨_, hs, rfl, hp⟩ => ⟨hs.symm, hp⟩) le_rfl,
        by simp [y, out1, Data.setAddressSpace, AddressSpace.read?],
        hst.symm ▸ ⟨hb, hw, hf, hm⟩, le_rfl⟩)

example :
    ¬(reduceDSCode exactAdditiveSimExact latchCode).ReadsWidth ∧
      ¬(reduceDSCodeGrow exactAdditiveSimExact bufCode).ReadsWidth :=
  ⟨reduceDSCode_not_readsWidth exactAdditiveSimExact fun h => by
      rcases h with h | h <;>
        simp [latchCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h,
    reduceDSCodeGrow_not_readsWidth exactAdditiveSimExact fun h => by
      rcases h with h | h <;> simp [bufCode, Code.ReadsWidth, Atom.ReadsWidth, Op.ReadsWidth] at h⟩

example :
    let C' := reduceStateTransition exactAdditiveSimExact arity_le_two_exact (by decide) latchImpl
    C'.initFrontier = 4 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 4 (reduceDSCode exactAdditiveSimExact latchCode).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 25 ∧
        C'.ExecProgramSteps (reduceDSCode exactAdditiveSimExact latchCode).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        st_fin.frontier = 4 ∧ st_fin.mem 2 = 0 ∧ st_fin.mem 3 = 1 ∧ t_prog ≤ 25 := by
  intro C'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, hf, hm⟩,
    hbound⟩ := C'.seq_program_amortized [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (pingSpec.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', reduceStateTransition, DSSim.liftDet, reduceDSSim, dilation, clearCost, pingSpec,
    StateTransitionSpec.canonicalTranscript, StateTransitionSpec.totalCostTranscript] at hbound
  have hfr : st_fin.frontier = 4 := by
    have hge := hzp.1
    dsimp only [reduceDSSim, dropBank] at hf
    omega
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hfr, hzp.2 2 (by decide), hm,
    by omega⟩

example :
    let C' := reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact
      (by decide) latchImpl
    C'.initFrontier = 1 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 4 (reduceDSCodeGrow exactAdditiveSimExact latchCode).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 29 ∧
        C'.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact latchCode).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        HasZeroPrefix 3 st_fin ∧ st_fin.mem 3 = 1 ∧ t_prog ≤ 25 := by
  intro C'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, _, hm⟩,
    hbound⟩ := C'.seq_program_amortized [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (pingSpec.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim, dilation,
    clearCost, pingSpec, StateTransitionSpec.canonicalTranscript,
    StateTransitionSpec.totalCostTranscript] at hbound
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hzp, hm, by omega⟩

private abbrev bufRedGrow :=
  reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl bufImpl

example :
    bufRedGrow.initFrontier = 0 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 8 (reduceDSCodeGrow exactAdditiveSimExact bufCode).initProg
          (.init bufRedGrow.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ bufRedGrow.initPeakBound p) 8 ∧
        bufRedGrow.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact bufCode).opProg
          0 (fin₀ .state) [.push ⟨5, by decide⟩, .len] tr s_fin st_fin t_prog ∧
        st_fin.frontier = 3 ∧ t_prog ≤ 118 := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, ⟨hzp, _, _, hf⟩,
    hbound⟩ := bufRedGrow.seq_program_amortized [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, fun s₁ a hs => by
        obtain ⟨rfl, _⟩ := Prod.ext_iff.mp ((bufSpec.step_iff_stepFn _ _ s₁ a).mp hs)
        exact ⟨by decide, fun _ _ _ => trivial⟩⟩
  obtain ⟨_, hs_eq, htr_eq⟩ := (bufSpec.validTranscript_iff_run 0 tr s_fin).mp htr
  rw [hops] at hs_eq htr_eq
  rw [htr_eq] at hbound
  simp only [reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim, dilation,
    clearCost, bufSpec, StateTransitionSpec.canonicalTranscript, StateTransitionSpec.stepFn,
    StateTransitionSpec.totalCostTranscript, bufStep] at hbound
  have hfr : st_fin.frontier = 3 := by
    have hge := hzp.1
    simp only [bufSpec, StateTransitionSpec.run, StateTransitionSpec.stepFn, bufStep] at hs_eq
    dsimp only [reduceGrowDSSim, reduceDSSim, dropBank] at hf
    omega
  exact ⟨rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, hfr, by omega⟩

example :
    let C' := reduceRandStateTransition exactAdditiveSimStandard arity_le_two_standard
      le_rfl coinImpl
    C'.initFrontier = 3 ∧
      ∃ (ν₀ : PMF (Fin 2 × AddressSpaceStore ThreeAddressSpacePort))
        (ν_final : PMF (CoupledState (Fin 2) Unit (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog C_ops : ℝ≥0∞),
        ExecProgramDist 8 (reduceDSCode exactAdditiveSimStandard coinCode).initProg
          ⟨0, .init C'.initStore⟩ C'.initPeakBound 32 (ν₀.map Prod.snd) ∧
        C'.ExecProgramSteps (reduceDSCode exactAdditiveSimStandard coinCode).opProg
          [(), ()] (ν₀.map (CoupledState.lift ())) ν_final T_prog C_ops ∧
        (∀ q ∈ ν_final.support,
          (q.data .state).frontier = 3 ∧ (q.data .state).mem 2 = q.seed.val) ∧
        T_prog ≤ C_ops + 2 := by
  intro C'
  have hf3 : Fits 8 (1 + 2) := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, _, hex, hfin, hamort⟩ :=
    C'.seq_toExecProgramDist [(), ()] hf3
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨hf3, fun _ _ _ => ⟨hf3, fun _ _ _ => trivial⟩⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, C_ops, ?_, hex, fun q hq => ?_, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceRandStateTransition, DSSim.liftRand, reduceDSSim, dilation, clearCost])
  · obtain ⟨hzp, _, _, hf, hm⟩ := hfin q hq
    have hge := hzp.1
    dsimp only [reduceDSSim, dropBank] at hf hm
    exact ⟨by omega, hm⟩
  · simpa [C', reduceRandStateTransition, DSSim.liftRand, reduceDSSim] using hamort

example :
    let C' := reduceRandStateTransitionGrow exactAdditiveSimExact arity_le_two_exact
      (by decide) latchImpl.toRandomized
    let P' := reduceDSCodeGrow exactAdditiveSimExact latchCode
    C'.initFrontier = 1 ∧
      ∃ (ν₀ : PMF (Unit × AddressSpaceStore ThreeAddressSpacePort))
        (ν_final : PMF (CoupledState Unit Unit (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog C_ops : ℝ≥0∞),
        ExecProgramDist 4 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 29
          (ν₀.map Prod.snd) ∧
        (⨆ t : ℕ, (evalRand 4 P'.initProg t ⟨0, .init C'.initStore⟩).toOuterMeasure
          (Outcome.haltedSet ThreeAddressSpacePort 2)) = 1 ∧
        (∀ t store, .halt store ∈ (evalRand 4 P'.initProg t ⟨0, .init C'.initStore⟩).support →
          HasZeroPrefix 3 (store .state) ∧ (store .state).mem 3 = 1) ∧
        C'.ExecProgramSteps P'.opProg [()] (ν₀.map (CoupledState.lift ())) ν_final T_prog C_ops ∧
        T_prog ≤ C_ops + 1 := by
  intro C' P'
  have hf4 : Fits 4 (1 + 3) := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, hinit, hinit_supp, hex, _, hamort⟩ :=
    C'.seq_toExecProgramDist [()] hf4 ⟨trivial, fun _ _ _ => trivial⟩
      ⟨hf4, fun _ _ _ => trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, C_ops,
    hinit.mono (by
      norm_num [C', reduceRandStateTransitionGrow, DSSim.liftRand, reduceGrowDSSim, reduceDSSim,
        StateTransitionImpl.toRandomized, dilation, clearCost, growZeroCost]),
    hinit.almostSurelyHalts, fun t store hmem => ?_, hex, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp (hinit.mem_support_of_halted hmem)
    obtain ⟨hzp, _, _, _, hm⟩ := hinit_supp p hp
    exact ⟨hzp, hm⟩
  · have hpot : ∀ q : CoupledState C'.Seed pingSpec.State
        (AddressSpaceStore ThreeAddressSpacePort),
        (C'.potential q.seed (q.data .state) : ℝ≥0∞) = ((9 : ℕ) : ℝ≥0∞) := fun _ => rfl
    simp_rw [hpot] at hamort
    rw [ENNReal.tsum_mul_right, ν_final.tsum_coe, one_mul,
      show (C'.initPotential : ℝ≥0∞) = ((9 : ℕ) : ℝ≥0∞) from rfl,
      List.length_singleton, Nat.cast_one, add_assoc, add_comm ((9 : ℕ) : ℝ≥0∞)] at hamort
    exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top 9)).mp hamort

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    let C' := reduceObliviousSequence exactAdditiveSimExact arity_le_two_exact le_rfl bufObliv
    let P' := reduceDSCode exactAdditiveSimExact bufCode
    C'.initFrontier = 2 ∧
      ∃ (ν₀ : PMF (LatentState C'.Latent (AddressSpaceStore ThreeAddressSpacePort)))
        (ν_final : PMF (SeqOutcome C'.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog : ℝ≥0∞),
        ExecProgramDist 8 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 5
          (ν₀.map LatentState.data) ∧
        S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
        Randomized.ExecProgramSteps S C'.Latent 8 8 8 C'.spaceBound C'.peakSpaceBound
          C'.encodeOp C'.outLen C'.decodeOp P'.opProg [] [.push ⟨5, by decide⟩, .len]
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
        (∀ t ∈ ν_final.support, (t.data .state).frontier ≤ 4) ∧
        T_prog ≤ 118 := by
  intro S C' P'
  obtain ⟨ν₀, ν_final, T_prog, hinit, hex, hfin, hcon, hcost⟩ :=
    C'.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, by decide, trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, ?_, hcon, hex, fun t ht => (hfin t ht).2.2, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceObliviousSequence, DSSim.liftObliv, reduceDSSim, bufObliv,
        StateTransitionImpl.toRandomized, Randomized.StateTransitionImpl.toObliviousSequenceImpl,
        dilation, clearCost])
  · simp only [C', reduceObliviousSequence, DSSim.liftObliv, reduceDSSim, bufObliv,
      StateTransitionImpl.toRandomized, Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      Randomized.ObliviousSequenceImpl.totalCharge, dilation, clearCost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hcost
    norm_num at hcost
    exact hcost

example :
    let S := bufSpec.toObliviousSequenceSpec 0
    let C' := reduceObliviousSequenceGrow exactAdditiveSimExact arity_le_two_exact le_rfl bufObliv
    let P' := reduceDSCodeGrow exactAdditiveSimExact bufCode
    C'.initFrontier = 0 ∧
      ∃ (ν₀ : PMF (LatentState C'.Latent (AddressSpaceStore ThreeAddressSpacePort)))
        (ν_final : PMF (SeqOutcome C'.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
        (T_prog : ℝ≥0∞),
        ExecProgramDist 8 P'.initProg ⟨0, .init C'.initStore⟩ C'.initPeakBound 8
          (ν₀.map LatentState.data) ∧
        (⨆ t : ℕ, (evalRand 8 P'.initProg t ⟨0, .init C'.initStore⟩).toOuterMeasure
          (Outcome.haltedSet ThreeAddressSpacePort 2)) = 1 ∧
        Randomized.ExecProgramSteps S C'.Latent 8 8 8 C'.spaceBound C'.peakSpaceBound
          C'.encodeOp C'.outLen C'.decodeOp P'.opProg [] [.push ⟨5, by decide⟩, .len]
          (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
        S.Contract [.push ⟨5, by decide⟩, .len] (ν_final.map SeqOutcome.transcript) ∧
        T_prog ≤ 118 := by
  intro S C' P'
  obtain ⟨ν₀, ν_final, T_prog, hinit, hex, _, hcon, hcost⟩ :=
    C'.seq_toExecProgramDist [.push ⟨5, by decide⟩, .len] (by decide)
      ⟨trivial, fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩
      ⟨by decide, by decide, trivial⟩
  refine ⟨rfl, ν₀, ν_final, T_prog, ?_, hinit.almostSurelyHalts, hex, hcon, ?_⟩
  · exact hinit.mono (by
      norm_num [C', reduceObliviousSequenceGrow, DSSim.liftObliv, reduceGrowDSSim, reduceDSSim,
        bufObliv, StateTransitionImpl.toRandomized,
        Randomized.StateTransitionImpl.toObliviousSequenceImpl, dilation, clearCost, growZeroCost])
  · simp only [C', reduceObliviousSequenceGrow, DSSim.liftObliv, reduceGrowDSSim, reduceDSSim,
      bufObliv, StateTransitionImpl.toRandomized,
      Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      Randomized.ObliviousSequenceImpl.totalCharge, dilation, clearCost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hcost
    norm_num at hcost
    exact hcost

example :
    let P₀ : DSCode .full .exact 0 := ⟨.skip, .skip⟩
    let D₀ : StateTransitionSpec := StateTransitionSpec.ofFn fun (_ : Unit) (_ : Unit) => ((), ())
    let C₀ : StateTransitionImpl P₀ D₀ 0 0 () :=
      StateTransitionImpl.ofFn (spaceBound := fun _ => 0) (peakSpaceBound := fun _ _ => 0)
        (initTime := 0) (charge := fun _ _ => 0)
        (rep := fun _ st => st.Bounded ∧ st.width = 0 ∧ st.frontier = 0)
        (initInput := .empty 0) (encodeOp := fun _ => .empty 0) (outLen := fun _ => 0)
        (decodeOp := fun _ _ => some ()) (initInput_bounded := AddressSpace.bounded_empty 0)
        (encodeOp_bounded := fun _ _ => AddressSpace.bounded_empty 0)
        (bounded := fun ⟨hb, hw, _⟩ => ⟨hb, hw⟩) (frontier_le := fun ⟨_, _, hf⟩ => hf.le)
        (init_exec := fun _ => ⟨_, .halt rfl ⟨rfl, fun p => by cases p <;> exact le_rfl⟩,
          ⟨bounded_zeroAddressSpace 0 0, rfl, rfl⟩, le_rfl⟩)
        (step_exec := fun _ ⟨hb, hw, hf⟩ _ _ => ⟨_, 0, .halt rfl ⟨rfl, fun p => by
            cases p <;> simp [Data.init, callStore, threeAddressSpaceStore, packDSStore,
              zeroAddressSpace, AddressSpace.empty, threeAddressSpacePeak, hf]⟩,
          rfl, ⟨hb, hw, hf⟩, le_rfl⟩)
    let C' := reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl C₀
    C'.initFrontier = 0 ∧ C'.initTime = 0 ∧ C'.charge () () = 0 ∧
      ∃ fin₀ tr s_fin st_fin t_prog,
        HaltsPeak 0 (reduceDSCodeGrow exactAdditiveSimExact P₀).initProg
          (.init C'.initStore)
          (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C'.initPeakBound p) 1 ∧
        C'.ExecProgramSteps (reduceDSCodeGrow exactAdditiveSimExact P₀).opProg
          () (fin₀ .state) [()] tr s_fin st_fin t_prog ∧
        t_prog ≤ 1 := by
  intro P₀ D₀ C₀ C'
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, hinit, _, hsteps, hops, htr, _, hbound⟩ :=
    C'.seq_program_amortized [()] (fits_zero 0) ⟨trivial, fun _ _ _ => trivial⟩
      ⟨fits_zero 0, fun _ _ _ => trivial⟩
  obtain ⟨_, _, htr_eq⟩ := (D₀.validTranscript_iff_run () tr s_fin).mp htr
  rw [hops] at htr_eq
  rw [htr_eq] at hbound
  simp only [C', C₀, D₀, reduceStateTransitionGrow, DSSim.liftDet, reduceGrowDSSim, reduceDSSim,
    dilation, clearCost, StateTransitionSpec.canonicalTranscript,
    StateTransitionSpec.totalCostTranscript] at hbound
  exact ⟨rfl, rfl, rfl, fin₀, tr, s_fin, st_fin, t_prog, hinit, hsteps, by omega⟩

-- `r = 0` boundary: `growZeroPrefix` executes unconditionally on a nonzero, non-fitting bank.
example :
    let st : AddressSpaceStore ThreeAddressSpacePort :=
      callStore (AddressSpace.ofList 4 [7, 9]) (.empty 0) 0 0
    (growZeroPrefix (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      .state rfl 0).size = 0 ∧
    (growZeroPrefix (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact)
      .state rfl 3).size = 4 ∧
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) 0
      (growZeroPrefix .state rfl 0) (.init st)
      (fun u pk => u = emb .state (Data.init (r := 0) st) ∧
        pk = shiftPeak 0 .state (fun t => (st t).frontier)) 0 ∧
    CodeExecPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (B := .exact) 0
      (growZeroPrefix .state rfl 0) (.init (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0))
      (fun u pk => u = .init (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0) ∧
        ∀ p, pk p ≤ (callStore (zeroAddressSpace 4 2) (.empty 0) 0 0 p).frontier) 0 :=
  ⟨growZeroPrefix_size (σ := ThreeAddressSpaceSig (.readWrite .full))
      ThreeAddressSpacePort.state rfl 0,
    growZeroPrefix_size (σ := ThreeAddressSpaceSig (.readWrite .full))
      ThreeAddressSpacePort.state rfl 3,
    growZeroPrefix_init_execPeak (σ := ThreeAddressSpaceSig (.readWrite .full)) (r := 0)
      ThreeAddressSpacePort.state rfl (fun h => absurd h (Nat.lt_irrefl 0))
      (fun h => absurd h (Nat.lt_irrefl 0)),
    growZeroPrefix_callStore_execPeak (r := 0) (.empty 0) (fun h => absurd h (Nat.lt_irrefl 0))⟩

end RegisterReduce

section RandomizedWordSize

open Cslib.WordRAM.AddressSpace.RegisterReduce (growZeroPrefix)
open Cslib.WordRAM.WordSize (packedWords wordBasis)
open Cslib.WordRAM.WordSize.AddressSpace (asMultiRandRetryProb asMultiRandStepFactor
  asSingleStepFactor)
open Cslib.DataStructure.SeedCoupled (PrefixExecSteps StepOutcome
  forall_support_map_ofLatentState)
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized (CodeExecStore latentStatePort)
open Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce (growZeroPrefix_callStore_execPeak)
open Cslib.DataStructure.WordRAM.AddressSpace.WordSize
open Cslib.Probability.PMF (tsum_mul_const)

private abbrev exRandSpec (w : ℕ) : StateTransitionSpec where
  State := ℕ
  Op := ℕ
  Result _ := ℕ
  valid _ o := Fits w o
  step _ o s' a := s' = o ∧ a ≤ o

private def exRandCode (rm : ResizeMode) (isExact : Bool) : DSCode rm (wordBasis isExact) 2 where
  initCode := match rm with
    | .fixed => .skip
    | .full => growZeroPrefix .state rfl 1
  opCode :=
    .seq (.op (.load 1 .input 0)) <|
    .seq (.rand 1 1) <|
    .seq (.op (.store .state rfl 0 1)) <|
    .op (.store .output rfl 0 1)

private def exRandPost (st : Cslib.WordRAM.AddressSpace) (w o j : ℕ) :
    AddressSpaceStore ThreeAddressSpacePort :=
  (((Data.init (r := 2) (callStore st (.ofList w [o]) w 1)).write .state 0 j).write
    .output 0 j).addressSpaces

private theorem exRand_init_store (rm : ResizeMode) (isExact : Bool) (w : ℕ) (hfit : Fits w 1) :
    CodeExecStore w (exRandCode rm isExact).initCode
      (callStore (zeroAddressSpace w (1 - stateBase rm)) (.empty w) w 0)
      (threeAddressSpacePeak 1 0 0)
      ((2 * stateBase rm : ℕ) : ℝ≥0∞)
      (PMF.pure (callStore (zeroAddressSpace w 1) (.empty w) w 0)) := by
  refine CodeExecStore.of_codeExecDist (.of_codeExecPeak ?_)
    (PMF.pure_map Data.addressSpaces (Data.init _))
  cases rm with
  | fixed => exact .skip ⟨rfl, fun p => by cases p <;> exact le_rfl⟩
  | full =>
    refine (growZeroPrefix_callStore_execPeak (B := wordBasis isExact) (r := 1) (w := w)
      (stateWidth := w) (initFrontier := 0) (outWidth := w) (initOutLen := 0)
      (.empty w) (fun _ => hfit)).mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun p => ?_⟩) le_rfl
    exact (hpk p).trans (by cases p <;> exact le_rfl)

private theorem exRand_op_store (rm : ResizeMode) (isExact : Bool) {w o : ℕ}
    {st : Cslib.WordRAM.AddressSpace} (hb : st.Bounded) (hw : st.width = w)
    (hf : st.frontier = 1) (hv : Fits w o) :
    CodeExecStore w (exRandCode rm isExact).opCode (callStore st (.ofList w [o]) w 1)
      (threeAddressSpacePeak 1 1 1) 4
      ((ProbComp.unifFin o).eval.map fun j => exRandPost st w o j.val) ∧
    ∀ j : Fin (o + 1),
      (exRandPost st w o j.val .state).Bounded ∧
      (exRandPost st w o j.val .state).width = w ∧
      (exRandPost st w o j.val .state).frontier = 1 ∧
      (exRandPost st w o j.val .state).mem 0 = j.val ∧
      (exRandPost st w o j.val .output).read? 0 = some j.val := by
  let σ := ThreeAddressSpaceSig (.readWrite rm)
  let x0 : Data ThreeAddressSpacePort 2 := .init (callStore st (.ofList w [o]) w 1)
  have hfr0 : ∀ p, (x0.addressSpaces p).frontier ≤ threeAddressSpacePeak 1 1 1 p := fun
    | .state => hf.le | .input => le_rfl | .output => le_rfl
  have e0 : CodeExecDist (σ := σ) (B := wordBasis isExact) w (.op (.load 1 .input 0)) x0
      (threeAddressSpacePeak 1 1 1) ((1 : ℕ) : ℝ≥0∞) (PMF.pure (x0.set 1 o)) :=
    .of_codeExecPeak ((CodeExecPeak.load (σ := σ) (B := wordBasis isExact) (x := x0)
      (d := 1) (a := 0) (t := .input) (show 0 < 1 by decide)
      (show Fits w o from hv)).mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, fun p => hp p ▸ hfr0 p⟩) le_rfl)
  have hr1 : (x0.set 1 o).regs 1 = o := by simp [Data.set]
  have e1 := (CodeExecDist.rand (σ := σ) (B := wordBasis isExact) (x := x0.set 1 o)
    (dst := 1) (src := 1) hfr0 (hr1.symm ▸ hv)).congr_dist (by rw [hr1]) le_rfl
  let wr (z : Data ThreeAddressSpacePort 2) :=
    (z.write .state 0 (z.regs 1)).write .output 0 (z.regs 1)
  have e23 : ∀ z ∈ ((ProbComp.unifFin o).eval.map fun j => (x0.set 1 o).set 1 j.val).support,
      CodeExecDist (σ := σ) (B := wordBasis isExact) w
        (.seq (.op (.store .state rfl 0 1)) (.op (.store .output rfl 0 1))) z
        (threeAddressSpacePeak 1 1 1) ((2 : ℕ) : ℝ≥0∞) (PMF.pure (wr z)) := by
    intro z hz
    supp_cases hz with ⟨j, _, rfl⟩
    have hj : Fits w j.val := by fits [j.isLt]
    have hs1 := CodeExecPeak.store (σ := σ) (B := wordBasis isExact) (w := w)
      (x := (x0.set 1 o).set 1 j.val) (t := .state) (ht := rfl) (a := 0) (s := 1)
      (show 0 < st.frontier by omega) (show Fits st.width j.val from hw.symm ▸ hj)
    have hs2 := CodeExecPeak.store (σ := σ) (B := wordBasis isExact) (w := w)
      (x := ((x0.set 1 o).set 1 j.val).write .state 0 j.val) (t := .output) (ht := rfl)
      (a := 0) (s := 1) (by simp [x0, Data.set, Data.init, callStore, threeAddressSpaceStore,
        packDSStore, zeroAddressSpace])
      (by simpa [x0, Data.set, Data.init, callStore, threeAddressSpaceStore, packDSStore,
        zeroAddressSpace] using hj)
    exact .of_codeExecPeak ((CodeExecPeak.seq_eq_same hs1 (fun p => by rw [Data.write_frontier])
      hs2).mono (fun _ _ ⟨hze, hp⟩ => ⟨by simpa [wr, Data.set, x0, Data.init] using hze,
        fun p => by simpa only [hp p, Data.write_frontier, Data.set] using hfr0 p⟩) le_rfl)
  have hrun := (e0.seq_pure (e1.seq_const (B₂ := ((2 : ℕ) : ℝ≥0∞)) e23 fun _ _ => le_rfl)).mono
    (by norm_num : ((1 : ℕ) : ℝ≥0∞) + (1 + ((2 : ℕ) : ℝ≥0∞)) ≤ 4)
  have hx0b : x0.Bounded w := Data.bounded_init w (bounded_callStore hb
    (Cslib.WordRAM.AddressSpace.bounded_ofList_iff.mpr fun _ hx =>
      List.mem_singleton.mp hx ▸ hv))
  refine ⟨.of_codeExecDist hrun ?_, fun j => ?_⟩
  · change (((ProbComp.unifFin o).eval.map _).map wr).map Data.addressSpaces = _
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun j => by
      simp [Function.comp_apply, wr, exRandPost, x0, Data.write, Data.setAddressSpace, Data.set])
  · have hj : Fits w j.val := by fits [j.isLt]
    have hne : exRandPost st w o j.val .state = (x0.write .state 0 j.val).addressSpaces .state :=
      Data.write_addressSpaces_ne (x0.write .state 0 j.val) (t := ThreeAddressSpacePort.output)
        (i := ThreeAddressSpacePort.state) (fun h => nomatch h) 0 j.val
    have hwb := Data.Bounded.write (t := ThreeAddressSpacePort.state) (a := 0) (v := j.val) hx0b
      (show 0 < st.frontier by omega) (show Fits st.width j.val from hw.symm ▸ hj)
    refine ⟨hne ▸ hwb.2 .state, ?_, ?_, ?_, ?_⟩
    · exact (congrArg Cslib.WordRAM.AddressSpace.width hne).trans ((Data.write_width ..).trans hw)
    · exact (congrArg Cslib.WordRAM.AddressSpace.frontier hne).trans
        ((Data.write_frontier ..).trans hf)
    · simp only [hne, Data.write_mem_self, Function.update_self]
    · simp [exRandPost, Cslib.WordRAM.AddressSpace.read?, Data.init, callStore,
        threeAddressSpaceStore, packDSStore, zeroAddressSpace]

private theorem exRand_step_exec (rm : ResizeMode) (isExact : Bool) (w o : ℕ)
    (ν : PMF (CoupledState ℕ ℕ Cslib.WordRAM.AddressSpace))
    (hsupp : ∀ t ∈ ν.support, Fits w o ∧
      (t.data.Bounded ∧ t.data.width = w ∧ t.data.frontier = 1 ∧ t.data.mem 0 = t.seed ∧
        t.seed ≤ t.state) ∧ Fits w 1) :
    ∃ (μ_step : CoupledState ℕ ℕ Cslib.WordRAM.AddressSpace →
        PMF (CoupledState ℕ ℕ (AddressSpaceStore ThreeAddressSpacePort)))
      (T_step : CoupledState ℕ ℕ Cslib.WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν.support,
        CodeExecStore w (exRandCode rm isExact).opCode (callStore t.data (.ofList w [o]) w 1)
          (threeAddressSpacePeak 1 (Cslib.WordRAM.AddressSpace.ofList w [o]).frontier 1)
          (T_step t) ((μ_step t).map CoupledState.data) ∧
        ∀ q ∈ (μ_step t).support, ∃ res : ℕ,
          (q.state = o ∧ res ≤ o) ∧ (q.data .output).read? 0 = some res ∧
          ((q.data .state).Bounded ∧ (q.data .state).width = w ∧ (q.data .state).frontier = 1 ∧
            (q.data .state).mem 0 = q.seed ∧ q.seed ≤ q.state)) ∧
      (∀ s', (∀ q ∈ (ν.bind μ_step).support, q.state = s') →
        ∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤
          1 * ((ProbComp.unifFin s').eval.map Fin.val) θ') ∧
      (True → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * ((0 : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν t * (((4 : ℕ) : ℝ≥0∞) + ((0 : ℕ) : ℝ≥0∞)) := by
  let μ_step (t : CoupledState ℕ ℕ Cslib.WordRAM.AddressSpace) :=
    (ProbComp.unifFin o).eval.map fun j =>
      (⟨j.val, o, exRandPost t.data w o j.val⟩ : CoupledState ℕ ℕ _)
  refine ⟨μ_step, fun _ => 4, fun t ht => ?_, fun s' hs' θ' => ?_,
    fun _ => ⟨o, fun _ hq => by
      supp_cases hq [μ_step] with ⟨_, _, _, _, rfl⟩
      rfl⟩,
    by simp⟩
  · obtain ⟨hv, ⟨hb, hw, hf, _, _⟩, _⟩ := hsupp t ht
    obtain ⟨he, hpost⟩ := exRand_op_store rm isExact hb hw hf hv
    refine ⟨by simpa only [μ_step, PMF.map_comp, Function.comp_def,
        Cslib.WordRAM.AddressSpace.ofList, List.length_singleton] using he, fun _ hq => ?_⟩
    supp_cases hq [μ_step] with ⟨j, _, rfl⟩
    obtain ⟨hjb, hjw, hjf, hjm, hjr⟩ := hpost j
    exact ⟨j.val, ⟨rfl, Nat.le_of_lt_succ j.isLt⟩, hjr, hjb, hjw, hjf, hjm,
      Nat.le_of_lt_succ j.isLt⟩
  · obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
    obtain ⟨j₀, hj₀⟩ := (ProbComp.unifFin o).eval.support_nonempty
    have hs_eq : o = s' := hs' ⟨j₀.val, o, exRandPost t₀.data w o j₀.val⟩
      ((PMF.mem_support_bind_iff _ _ _).mpr
        ⟨t₀, ht₀, (PMF.mem_support_map_iff _ _ _).mpr ⟨j₀, hj₀, rfl⟩⟩)
    subst hs_eq
    simp only [μ_step, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const, one_mul,
      le_rfl]

private noncomputable abbrev exRandCert (rm : ResizeMode) (isExact : Bool) (w : ℕ) :
    Randomized.StateTransitionImpl (exRandCode rm isExact) (exRandSpec w) w w 0 where
  Seed := ℕ
  seedLaw s := (ProbComp.unifFin s).eval.map Fin.val
  seedSlack := 1
  seedSlack_ne_top := ENNReal.one_ne_top
  spaceBound _ := 1
  peakSpaceBound _ _ := 1
  initFrontier := 1 - stateBase rm
  initPeak := 1
  initTime := ((2 * stateBase rm : ℕ) : ℝ≥0∞)
  initPotential := 0
  charge _ _ := 4
  rep θ s st := st.Bounded ∧ st.width = w ∧ st.frontier = 1 ∧ st.mem 0 = θ ∧ θ ≤ s
  potential _ _ := 0
  outWidth := w
  initInput := .empty w
  initOutLen := 0
  encodeOp o := .ofList w [o]
  outLen _ := 1
  decodeOp _ out := out.read? 0
  singleState := True
  initInput_bounded := Cslib.WordRAM.AddressSpace.bounded_empty w
  encodeOp_bounded _ hv := Cslib.WordRAM.AddressSpace.bounded_ofList_iff.mpr fun _ hx =>
    List.mem_singleton.mp hx ▸ hv
  bounded hr := ⟨hr.1, hr.2.1⟩
  frontier_le hr := hr.2.2.1.le
  init_exec hfit := by
    refine ⟨PMF.pure (0, callStore (zeroAddressSpace w 1) (.empty w) w 0),
      by simpa only [PMF.pure_map, Cslib.WordRAM.AddressSpace.empty] using
        exRand_init_store rm isExact w hfit,
      fun θ => ?_, fun _ hp => ?_⟩
    · have h0 : (ProbComp.unifFin 0).eval.map Fin.val = PMF.pure 0 := by
        rw [show (Fin.val : Fin 1 → ℕ) = Function.const (Fin 1) 0 from
          funext fun j => Fin.val_eq_zero j, PMF.map_const]
      simp only [PMF.pure_map, h0, one_mul, le_rfl]
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
      exact ⟨⟨bounded_zeroAddressSpace w 1, rfl, rfl, rfl, le_rfl⟩, le_rfl⟩
  step_exec o ν _ _ hsupp := by exact exRand_step_exec rm isExact w o ν hsupp

private theorem ppf_shrink {b w₁ w₂ len : ℕ} (hle : w₂ ≤ w₁)
    (h : Fits w₂ (b + packedWords len w₁ w₂)) : PackedPortFits b w₁ w₂ len :=
  ⟨h, fun hlt => by omega⟩

-- `.full` shrinking witness (`5 -> 3`, `C = 2`, `a = 1`, non-dyadic `rand` bound `10 >= 2 ^ 3`)
-- composed with `.toStandard` and `seq_expected_amortized`.
example (isExact : Bool) :
    let M := adjustRandDSSim (C := 2) (a := 1) (w₁ := 5) (w₂ := 3)
      (exRandCode .full isExact) 5 0 1 0 (.empty 5)
      (fun _ => by decide) (fun _ => by decide) (fun _ _ _ _ => rfl) rfl
      (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
      (fun _ _ _ _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
    let P := (adjustRandDSCode isExact 2 1 (exRandCode .full isExact)).toStandard
    let C : Randomized.StateTransitionImpl P (exRandSpec 5) 3 3 0 :=
      (adjustRandStateTransition (C := 2) (a := 1) (w₂ := 3) (exRandCert .full isExact 5)
        (fun _ => by decide) (fun _ => by decide) (fun _ => rfl) rfl
        (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
        (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
        (fun h => by omega)
        (fun _ _ _ _ _ _ _ => ⟨rfl,
          ppf_shrink (b := inputBase false) (len := 1) (by omega) (by decide),
          ppf_shrink (b := 0) (len := 1) (by omega) (by decide)⟩)
        (fun h => by omega)).toStandard
    M.qInit = 1 / 8 ∧ M.qOp = 1 / 8 ∧ M.ovInit = 17 ∧ M.ovOp = 14 ∧
      C.initFrontier = 0 ∧ C.spaceBound 0 = 3 ∧ C.peakSpaceBound 0 10 = 3 ∧
      C.charge 0 10 = 2 * asMultiRandStepFactor 2 1 0 * 4 + 14 ∧ Fits 3 C.initPeak ∧
      ∃ (ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort)) (ν_final : _)
        (T_ops C_ops : ℝ≥0∞),
        CodeExecStore 3 P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map Prod.snd) ∧
        C.ExecSteps [10] (ν₀.map (CoupledState.lift 0)) ν_final T_ops C_ops ∧
        (∀ θ, (ν_final.map CoupledState.seed) θ ≤ ((ProbComp.unifFin 10).eval.map Fin.val) θ) ∧
        T_ops ≤ C_ops := by
  intro M P C
  have hf : Fits 3 (stateBase .full + packedWords 1 5 3) := by decide
  have hb : stateBase .full + packedWords 1 5 3 = 3 := by decide
  have hq : asMultiRandRetryProb 1 3 = 1 / 8 := by
    change min (1 / 2 : ℝ≥0∞) (1 / ((2 ^ (1 * 3) : ℕ) : ℝ≥0∞)) = 1 / 8
    norm_num
  obtain ⟨ν₀, νf, T_ops, C_ops, hi, _, hex, hseed, _, ham⟩ :=
    C.seq_expected_amortized [10] hf ⟨show Fits 5 10 by decide, fun _ _ _ => trivial⟩
      ⟨hf, fun _ _ _ => trivial⟩
  have hst10 : ∀ q ∈ νf.support, q.state = 10 := by
    cases hex with
    | cons hstep hrest =>
      cases hrest
      intro q hq
      supp_cases hq with ⟨t, ht, hqt⟩
      obtain ⟨_, ⟨hqs, _⟩, _⟩ := (hstep t ((PMF.mem_support_map_iff _ _ _).mpr ht)).2 q hqt
      exact hqs
  have hpot0 : C.initPotential = 0 := Nat.mul_zero _
  have hsl : C.seedSlack = 1 := rfl
  refine ⟨hq, hq, rfl, rfl, show packedWords 0 5 3 = 0 by decide, hb, hb, rfl, hf,
    ν₀, νf, T_ops, C_ops, hi, hex, fun θ => ?_, ?_⟩
  · refine (hseed 10 hst10 θ).trans_eq ?_
    rw [hsl, one_mul]
    rfl
  · rw [hpot0, Nat.cast_zero, zero_add] at ham
    exact le_self_add.trans ham

-- `.full` growing witness with `C = 0`, `a = 0` (`2 -> 4`, non-dyadic `rand` bound `2`), exercising
-- the `w₂ < w₁` guards on `hC` and `hw₁_fit`.
example (isExact : Bool) :
    let P := adjustRandDSCode isExact 0 0 (exRandCode .full isExact)
    let C : Randomized.StateTransitionImpl P (exRandSpec 2) 4 4 0 :=
      adjustRandStateTransition (C := 0) (a := 0) (w₂ := 4) (exRandCert .full isExact 2)
        (fun h => by omega) (fun h => by omega) (fun _ => rfl) rfl
        (show PackedPortFits (inputBase true) 2 4 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ => show PackedPortFits 0 2 4 0 from ⟨by decide, fun _ => by decide⟩)
        (fun _ _ => show Fits 2 1 by decide)
        (fun _ _ _ _ _ _ _ => ⟨rfl,
          show PackedPortFits (inputBase false) 2 4 1 from ⟨by decide, fun _ => by decide⟩,
          show PackedPortFits 0 2 4 1 from ⟨by decide, fun _ => by decide⟩⟩)
        (fun _ {_ _ _} _ _ _ _ _ => show Fits 2 1 by decide)
    C.initFrontier = 0 ∧ C.spaceBound 0 = 2 ∧ C.initTime = 159 ∧ C.charge 0 2 = 298 ∧
      Fits 4 C.initPeak ∧
      ∃ (ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort)) (ν_final : _)
        (T_ops C_ops : ℝ≥0∞),
        CodeExecStore 4 P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map Prod.snd) ∧
        C.ExecSteps [2] (ν₀.map (CoupledState.lift 0)) ν_final T_ops C_ops ∧
        ∀ q ∈ ν_final.support, C.rep q.seed q.state (q.data .state) := by
  intro P C
  have hf : Fits 4 (stateBase .full + packedWords 1 2 4) := by decide
  obtain ⟨ν₀, νf, T_ops, C_ops, hi, _, hex, _, hrep, _⟩ :=
    C.seq_expected_amortized [2] hf ⟨show Fits 2 2 by decide, fun _ _ _ => trivial⟩
      ⟨hf, fun _ _ _ => trivial⟩
  have hinitT : C.initTime = 159 := by
    change ((asSingleStepFactor : ℕ) : ℝ≥0∞) * ((2 : ℕ) : ℝ≥0∞) + ((17 : ℕ) : ℝ≥0∞) = 159
    norm_num [asSingleStepFactor]
  exact ⟨show packedWords 0 2 4 = 0 by decide,
    show stateBase .full + packedWords 1 2 4 = 2 by decide, hinitT, rfl, hf,
    ν₀, νf, T_ops, C_ops, hi, hex, hrep⟩

-- `.fixed` shrinking witness (`5 -> 3`, `initFrontier = 1`): zero `.state` header slack and
-- preserved packed frontier `2` across `initCode` and `opCode`.
example (isExact : Bool) :
    let P := adjustRandDSCode isExact 2 1 (exRandCode .fixed isExact)
    let C : Randomized.StateTransitionImpl P (exRandSpec 5) 3 3 0 :=
      adjustRandStateTransition (C := 2) (a := 1) (w₂ := 3) (exRandCert .fixed isExact 5)
        (fun _ => by decide) (fun _ => by decide) (fun _ => rfl) rfl
        (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
        (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
        (fun h => by omega)
        (fun _ _ _ _ _ _ _ => ⟨rfl,
          ppf_shrink (b := inputBase true) (len := 1) (by omega) (by decide),
          ppf_shrink (b := 0) (len := 1) (by omega) (by decide)⟩)
        (fun h => by omega)
    stateBase .fixed = 0 ∧ C.initFrontier = 2 ∧ C.spaceBound 0 = 2 ∧ Fits 3 C.initPeak ∧
      ∃ (ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort)) (ν_final : _)
        (T_ops C_ops : ℝ≥0∞),
        CodeExecStore 3 P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map Prod.snd) ∧
        C.ExecSteps [10] (ν₀.map (CoupledState.lift 0)) ν_final T_ops C_ops ∧
        ∀ q ∈ ν_final.support, (q.data .state).frontier = 2 := by
  intro P C
  have hf : Fits 3 (stateBase .fixed + packedWords 1 5 3) := by decide
  have hb : stateBase .fixed + packedWords 1 5 3 = 2 := by decide
  obtain ⟨ν₀, νf, T_ops, C_ops, hi, _, hex, _, hrep, _⟩ :=
    C.seq_expected_amortized [10] hf ⟨show Fits 5 10 by decide, fun _ _ _ => trivial⟩
      ⟨hf, fun _ _ _ => trivial⟩
  refine ⟨rfl, show packedWords 1 5 3 = 2 by decide, hb, hf, ν₀, νf, T_ops, C_ops, hi, hex,
    fun q hq => ?_⟩
  obtain ⟨⟨_, hsteq⟩, _⟩ := hrep q hq
  exact (congrArg Cslib.WordRAM.AddressSpace.frontier hsteq).trans hb

private noncomputable def exUnifTr : List ℕ → PMF (List (Sigma fun _ : ℕ => ℕ))
  | [] => PMF.pure []
  | o :: os => (ProbComp.unifFin o).eval.bind fun j => (exUnifTr os).map (⟨o, j.val⟩ :: ·)

private noncomputable abbrev exRandOblivSpec (w : ℕ) : ObliviousSequenceSpec where
  Op := ℕ
  Result _ := ℕ
  ValidOpSeq ops := ∀ o ∈ ops, Fits w o
  Contract ops μ := μ = exUnifTr ops

private theorem exRandObliv_steps (isExact : Bool) (w : ℕ) (rem : List ℕ) :
    ∀ (pref : List ℕ)
      (ν : PMF (SeqOutcome Unit (fun _ : ℕ => ℕ) (AddressSpaceStore ThreeAddressSpacePort))),
      (∀ o ∈ rem, Fits w o) →
      (∀ t ∈ ν.support, (t.data .state).Bounded ∧ (t.data .state).width = w ∧
        (t.data .state).frontier = 1) →
      ∃ νf,
        Randomized.ExecSteps (exRandCode .full isExact) (exRandOblivSpec w) Unit w w w
          (fun _ => 1) (fun _ _ => 1) (fun o => .ofList w [o]) (fun _ => 1)
          (fun _ out => out.read? 0) pref rem ν νf ((4 * rem.length : ℕ) : ℝ≥0∞) ∧
        νf.map SeqOutcome.transcript =
          (ν.map SeqOutcome.transcript).bind fun tr => (exUnifTr rem).map (tr ++ ·) := by
  induction rem with
  | nil =>
    intro pref ν _ _
    refine ⟨ν, by simpa using PrefixExecSteps.nil pref ν, ?_⟩
    simp [exUnifTr, PMF.pure_map, PMF.bind_pure]
  | cons o os ih =>
    intro pref ν hv hsp
    have hvo : Fits w o := hv o List.mem_cons_self
    let μ_step (t : SeqOutcome Unit (fun _ : ℕ => ℕ) (AddressSpaceStore ThreeAddressSpacePort)) :=
      (ProbComp.unifFin o).eval.map fun j =>
        (⟨(), exRandPost (t.data .state) w o j.val, j.val⟩ : StepOutcome ..)
    let ν₁ := ν.bind fun t => (μ_step t).map (t.appendStep o)
    obtain ⟨νf, hrest, htr⟩ := ih (pref ++ [o]) ν₁
      (fun o' ho => hv o' (List.mem_cons_of_mem _ ho)) fun _ hu => by
        supp_cases hu [ν₁, μ_step] with ⟨t, ht, _, ⟨j, _, rfl⟩, rfl⟩
        obtain ⟨hb, hw, hf⟩ := hsp t ht
        obtain ⟨hjb, hjw, hjf, _, _⟩ := (exRand_op_store .full isExact hb hw hf hvo).2 j
        exact ⟨hjb, hjw, hjf⟩
    have htime : (∑' t, ν t * (4 : ℝ≥0∞)) + ((4 * os.length : ℕ) : ℝ≥0∞) =
        ((4 * (o :: os).length : ℕ) : ℝ≥0∞) := by
      rw [tsum_mul_const]
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_ofNat, add_comm]
    refine ⟨νf, htime ▸ PrefixExecSteps.cons (μ_step := μ_step) (T_step := fun _ => 4)
      (fun t ht => ?_) hrest, ?_⟩
    · obtain ⟨hb, hw, hf⟩ := hsp t ht
      obtain ⟨he, hpost⟩ := exRand_op_store .full isExact hb hw hf hvo
      refine ⟨hb, hw, Cslib.WordRAM.AddressSpace.bounded_ofList_iff.mpr fun _ hx =>
          List.mem_singleton.mp hx ▸ hvo,
        by simpa only [μ_step, PMF.map_comp, Function.comp_def,
          Cslib.WordRAM.AddressSpace.ofList, List.length_singleton] using he, fun _ hq => ?_⟩
      supp_cases hq [μ_step] with ⟨j, _, rfl⟩
      obtain ⟨hjb, hjw, hjf, _, hjr⟩ := hpost j
      exact ⟨hjb, hjw, hjf.le, hjr⟩
    · rw [htr]
      simp only [ν₁, μ_step, exUnifTr, pmf_norm, SeqOutcome.appendStep, List.append_assoc,
        List.singleton_append]

private noncomputable abbrev exRandOblivCert (isExact : Bool) (w : ℕ) :
    Randomized.ObliviousSequenceImpl (exRandCode .full isExact) (exRandOblivSpec w) w w where
  Latent := Unit
  spaceBound _ := 1
  peakSpaceBound _ _ := 1
  initFrontier := 0
  initPeak := 1
  initTime := ((2 : ℕ) : ℝ≥0∞)
  charge _ := 4
  initInv ν := ∀ t ∈ ν.support, t.data.Bounded ∧ t.data.width = w ∧ t.data.frontier = 1
  initInput := .empty w
  encodeOp o := .ofList w [o]
  outLen _ := 1
  decodeOp _ out := out.read? 0
  initInput_bounded := Cslib.WordRAM.AddressSpace.bounded_empty w
  bounded hinv t ht := ⟨(hinv t ht).1, (hinv t ht).2.1⟩
  frontier_le hinv t ht := (hinv t ht).2.2.le
  init_exec hfit := by
    refine ⟨PMF.pure ⟨(), callStore (zeroAddressSpace w 1) (.empty w) w 0⟩, ?_, fun _ ht => ?_⟩
    · rw [PMF.pure_map]
      exact exRand_init_store .full isExact w hfit
    supp_cases ht
    exact ⟨bounded_zeroAddressSpace w 1, rfl, rfl⟩
  steps_exec ops ν₀ hv _ hinv := by
    obtain ⟨νf, hex, htr⟩ := exRandObliv_steps isExact w ops [] (ν₀.map SeqOutcome.ofLatentState) hv
      (forall_support_map_ofLatentState fun t ht =>
        hinv (latentStatePort t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩))
    refine ⟨νf, _, hex, ?_, ?_⟩
    · rw [htr, PMF.map_comp, PMF.bind_map]
      simp only [Function.comp_def, SeqOutcome.ofLatentState, List.nil_append, PMF.bind_const]
      exact PMF.map_id _
    · simp [List.map_const', List.sum_replicate, Nat.mul_comm]

-- `.full` shrinking `ObliviousSequenceImpl` witness (`5 -> 3`, `C = 2`, `a = 1`) preserving the
-- exact uniform transcript distribution on both `ops = []` and `ops = [10, 2]`.
example (isExact : Bool) :
    let P := (adjustRandDSCode isExact 2 1 (exRandCode .full isExact)).toStandard
    let C : Randomized.ObliviousSequenceImpl P (exRandOblivSpec 5) 3 3 :=
      (adjustObliviousSequence (C := 2) (a := 1) (w₂ := 3) (exRandOblivCert isExact 5)
        (fun _ => by decide) (fun _ => by decide) (fun _ => rfl) rfl
        (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
        (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
        (fun h => by omega)
        (fun _ _ _ _ _ _ _ _ _ => ⟨rfl,
          ppf_shrink (b := inputBase false) (len := 1) (by omega) (by decide),
          ppf_shrink (b := 0) (len := 1) (by omega) (by decide)⟩)
        (fun h => by omega)).toStandard
    C.initFrontier = 0 ∧ Fits 3 C.initPeak ∧ C.spaceBound [10, 2] = 3 ∧
      (∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort))) (νf : _)
          (T_ops : ℝ≥0∞),
        CodeExecStore 3 P.initCode C.initStore C.initPeakBound C.initTime
          (ν₀.map LatentState.data) ∧
        Randomized.ExecSteps P (exRandOblivSpec 5) C.Latent 3 3 C.outWidth C.spaceBound
          C.peakSpaceBound C.encodeOp C.outLen C.decodeOp [] []
          (ν₀.map SeqOutcome.ofLatentState) νf T_ops ∧
        νf.map SeqOutcome.transcript = PMF.pure [] ∧ T_ops = 0) ∧
      (∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort))) (νf : _)
          (T_ops : ℝ≥0∞),
        CodeExecStore 3 P.initCode C.initStore C.initPeakBound C.initTime
          (ν₀.map LatentState.data) ∧
        Randomized.ExecSteps P (exRandOblivSpec 5) C.Latent 3 3 C.outWidth C.spaceBound
          C.peakSpaceBound C.encodeOp C.outLen C.decodeOp [] [10, 2]
          (ν₀.map SeqOutcome.ofLatentState) νf T_ops ∧
        νf.map SeqOutcome.transcript = exUnifTr [10, 2] ∧
        T_ops ≤ (C.totalCharge [10, 2] : ℝ≥0∞)) := by
  intro P C
  have hf : Fits 3 (stateBase .full + packedWords 1 5 3) := by decide
  have hpot0 : C.initPotential = 0 := Nat.mul_zero _
  obtain ⟨ν₀, νf, T₀, hi₀, hex₀, _, hc₀, ht₀⟩ := C.seq_expected [] hf (by simp) trivial
  obtain ⟨ν₁, νf₁, T₁, hi₁, hex₁, _, hc₁, ht₁⟩ := C.seq_expected [10, 2] hf
    (by decide : ∀ o ∈ [10, 2], Fits 5 o) ⟨hf, hf, trivial⟩
  have htc0 : C.totalCharge [] = 0 := rfl
  rw [hpot0, htc0, Nat.cast_zero, add_zero] at ht₀
  rw [hpot0, Nat.cast_zero, zero_add] at ht₁
  exact ⟨show packedWords 0 5 3 = 0 by decide, hf,
    show stateBase .full + packedWords 1 5 3 = 3 by decide,
    ⟨ν₀, νf, T₀, hi₀, hex₀, hc₀, le_antisymm ht₀ zero_le⟩,
    ⟨ν₁, νf₁, T₁, hi₁, hex₁, hc₁, ht₁⟩⟩

end RandomizedWordSize

/-! ### Witness 5: Direct `RegisterReduce` and `WordSize` composition -/

section WordSizeRegisterReduce

open Cslib.WordRAM.RegisterReduce (exactAdditiveSimExact arity_le_two_exact)
open Cslib.WordRAM.WordSize (oversampleCap packedWords)
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized (CodeExecStore)
open Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce
open Cslib.DataStructure.WordRAM.AddressSpace.WordSize

private abbrev bufAdj :=
  adjustStateTransition (isExact := true) (C := 2) (w₂ := 7) bufImpl
    (fun _ => by decide) (fun _ => by decide) rfl rfl
    (fun o _ => by cases o <;> rfl)
    (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
    (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
    (fun h => by omega)
    (fun o _ _ => match o with
      | .push _ => ppf_shrink (b := inputBase false) (len := 2) (by omega) (by decide)
      | .len => ppf_shrink (b := inputBase false) (len := 1) (by omega) (by decide))
    (fun o _ _ => match o with
      | .push _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide)
      | .len => ppf_shrink (b := 0) (len := 1) (by omega) (by decide))
    (fun h => by omega)

example :
    let P : DSCode .full .exact 2 :=
      reduceDSCode exactAdditiveSimExact (adjustDSCode true 2 bufCode)
    let C : StateTransitionImpl P bufSpec 7 7 0 :=
      reduceStateTransition exactAdditiveSimExact arity_le_two_exact le_rfl bufAdj
    C.initFrontier = packedWords 0 8 7 + adjustRegs 2 2 ∧ Fits 7 C.initPeak ∧
      ∃ (y₀ y₁ y₂ : AddressSpaceStore ThreeAddressSpacePort) (n₁ n₂ : ℕ),
        HaltsPeak 7 P.initProg (.init C.initStore)
          (fun store pk => store = y₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
        HaltsPeak 7 P.opProg (.init (C.opStore (.push 5) (y₀ .state)))
          (fun store pk => store = y₁ ∧ ∀ p, pk p ≤ C.opPeakBound 0 (.push 5) p) (n₁ + 1) ∧
        HaltsPeak 7 P.opProg (.init (C.opStore .len (y₁ .state)))
          (fun store pk => store = y₂ ∧ ∀ p, pk p ≤ C.opPeakBound 1 .len p) (n₂ + 1) ∧
        C.decodeOp .len (y₂ .output) = some 1 := by
  intro P C
  have hf₀ : Fits 7 (stateBase .full + packedWords 0 8 7 + adjustRegs 2 2) := by decide
  have hf₁ : Fits 7 (stateBase .full + packedWords 1 8 7 + adjustRegs 2 2) := by decide
  obtain ⟨y₀, he₀, hr₀, _⟩ := C.init_exec hf₀
  obtain ⟨y₁, s₁, _, n₁, he₁, hs₁, _, hr₁, _⟩ := C.step_exec (.push 5) hr₀ trivial hf₁
  obtain rfl : s₁ = 1 := congrArg Prod.fst hs₁
  obtain ⟨y₂, _, a₂, n₂, he₂, hs₂, hdec, _, _⟩ := C.step_exec .len hr₁ trivial hf₁
  obtain rfl : a₂ = 1 := congrArg Prod.snd hs₂
  exact ⟨rfl, hf₀, y₀, y₁, y₂, n₁, n₂, he₀, he₁, he₂, hdec⟩

example :
    let P : DSCode .full .exact 2 :=
      reduceDSCodeGrow exactAdditiveSimExact (adjustDSCode true 2 bufCode)
    let C : StateTransitionImpl P bufSpec 7 7 0 :=
      reduceStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl bufAdj
    let Cs : StateTransitionImpl P.toStandard bufSpec 7 7 0 := C.toStandard
    C.initFrontier = 0 ∧ Fits 7 C.initPeak ∧
      (∃ (y₀ y₁ y₂ : AddressSpaceStore ThreeAddressSpacePort) (n₁ n₂ : ℕ),
        HaltsPeak 7 P.initProg (.init C.initStore)
          (fun store pk => store = y₀ ∧ ∀ p, pk p ≤ C.initPeakBound p) (C.initTime + 1) ∧
        HaltsPeak 7 P.opProg (.init (C.opStore (.push 5) (y₀ .state)))
          (fun store pk => store = y₁ ∧ ∀ p, pk p ≤ C.opPeakBound 0 (.push 5) p) (n₁ + 1) ∧
        HaltsPeak 7 P.opProg (.init (C.opStore .len (y₁ .state)))
          (fun store pk => store = y₂ ∧ ∀ p, pk p ≤ C.opPeakBound 1 .len p) (n₂ + 1) ∧
        C.decodeOp .len (y₂ .output) = some 1) ∧
      ∃ ys : AddressSpaceStore ThreeAddressSpacePort,
        HaltsPeak 7 P.toStandard.initProg (.init Cs.initStore)
          (fun store pk => store = ys ∧ ∀ p, pk p ≤ Cs.initPeakBound p) (Cs.initTime + 1) := by
  intro P C Cs
  have hf₀ : Fits 7 (stateBase .full + packedWords 0 8 7 + adjustRegs 2 2) := by decide
  have hf₁ : Fits 7 (stateBase .full + packedWords 1 8 7 + adjustRegs 2 2) := by decide
  obtain ⟨y₀, he₀, hr₀, _⟩ := C.init_exec hf₀
  obtain ⟨y₁, s₁, _, n₁, he₁, hs₁, _, hr₁, _⟩ := C.step_exec (.push 5) hr₀ trivial hf₁
  obtain rfl : s₁ = 1 := congrArg Prod.fst hs₁
  obtain ⟨y₂, _, a₂, n₂, he₂, hs₂, hdec, _, _⟩ := C.step_exec .len hr₁ trivial hf₁
  obtain rfl : a₂ = 1 := congrArg Prod.snd hs₂
  obtain ⟨ys, hes, _, _⟩ := Cs.init_exec hf₀
  exact ⟨show packedWords 0 8 7 = 0 by decide, hf₀,
    ⟨y₀, y₁, y₂, n₁, n₂, he₀, he₁, he₂, hdec⟩, ⟨ys, hes⟩⟩

example (isExact : Bool) :
    let P : DSCode .full .exact 2 :=
      reduceDSCodeGrow exactAdditiveSimExact
        (adjustRandDSCode isExact 2 1 (exRandCode .full isExact))
    let C : Randomized.StateTransitionImpl P (exRandSpec 12) 10 10 0 :=
      reduceRandStateTransitionGrow exactAdditiveSimExact arity_le_two_exact le_rfl
        (adjustRandStateTransition (C := 2) (a := 1) (w₂ := 10) (exRandCert .full isExact 12)
          (fun _ => by decide) (fun _ => by decide) (fun _ => rfl) rfl
          (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
          (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
          (fun h => by omega)
          (fun _ _ _ _ _ _ _ => ⟨rfl,
            ppf_shrink (b := inputBase false) (len := 1) (by omega) (by decide),
            ppf_shrink (b := 0) (len := 1) (by omega) (by decide)⟩)
          (fun h => by omega))
    C.initFrontier = 0 ∧ Fits 10 C.initPeak ∧
      ∃ ν₀ : PMF (C.Seed × AddressSpaceStore ThreeAddressSpacePort),
        CodeExecStore 10 P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map Prod.snd) ∧
        ∀ p ∈ ν₀.support, C.rep p.1 0 (p.2 .state) := by
  intro P C
  have hf : Fits 10 (stateBase .full + packedWords 1 12 10 + adjustRegs 2 (oversampleCap 2 1)) := by
    decide
  obtain ⟨ν₀, hi, _, hsupp⟩ := C.init_exec hf
  exact ⟨show packedWords 0 12 10 = 0 by decide, hf, ν₀, hi, fun p hp => (hsupp p hp).1⟩

example (isExact : Bool) :
    let P : DSCode .full .exact 2 :=
      reduceDSCodeGrow exactAdditiveSimExact
        (adjustRandDSCode isExact 2 1 (exRandCode .full isExact))
    let C : Randomized.ObliviousSequenceImpl P (exRandOblivSpec 12) 10 10 :=
      reduceObliviousSequenceGrow exactAdditiveSimExact arity_le_two_exact le_rfl
        (adjustObliviousSequence (C := 2) (a := 1) (w₂ := 10) (exRandOblivCert isExact 12)
          (fun _ => by decide) (fun _ => by decide) (fun _ => rfl) rfl
          (ppf_shrink (b := inputBase true) (len := 0) (by omega) (by decide))
          (fun _ => ppf_shrink (b := 0) (len := 0) (by omega) (by decide))
          (fun h => by omega)
          (fun _ _ _ _ _ _ _ _ _ => ⟨rfl,
            ppf_shrink (b := inputBase false) (len := 1) (by omega) (by decide),
            ppf_shrink (b := 0) (len := 1) (by omega) (by decide)⟩)
          (fun h => by omega))
    C.initFrontier = 0 ∧ Fits 10 C.initPeak ∧
      ∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort))) (νf : _)
          (T_ops : ℝ≥0∞),
        CodeExecStore 10 P.initCode C.initStore C.initPeakBound C.initTime
          (ν₀.map LatentState.data) ∧
        Randomized.ExecSteps P (exRandOblivSpec 12) C.Latent 10 10 C.outWidth C.spaceBound
          C.peakSpaceBound C.encodeOp C.outLen C.decodeOp [] [1500, 2]
          (ν₀.map SeqOutcome.ofLatentState) νf T_ops ∧
        νf.map SeqOutcome.transcript = exUnifTr [1500, 2] ∧
        T_ops ≤ (C.totalCharge [1500, 2] : ℝ≥0∞) := by
  intro P C
  have hf : Fits 10 (stateBase .full + packedWords 1 12 10 + adjustRegs 2 (oversampleCap 2 1)) := by
    decide
  obtain ⟨ν₀, hi, hinv⟩ := C.init_exec hf
  obtain ⟨νf, T_ops, hex, hcon, ht⟩ := C.steps_exec [1500, 2] ν₀
    (by decide : ∀ o ∈ [1500, 2], Fits 12 o) ⟨hf, hf, trivial⟩ hinv
  have hpot0 : C.initPotential = 0 := by
    change _ * (_ * 0) = 0
    simp
  rw [hpot0, Nat.cast_zero, zero_add] at ht
  exact ⟨show packedWords 0 12 10 = 0 by decide, hf, ν₀, νf, T_ops, hi, hex, hcon, ht⟩

end WordSizeRegisterReduce

end CslibFrontierTests.DataStructure.WordRAMAddressSpace

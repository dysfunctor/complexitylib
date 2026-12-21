/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInner
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPrepared

/-! # Aligning all coefficient expansions to a common width plan -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open RecordWords.NativeLinked

attribute [local instance] degreeIndexFintype

namespace DiagonalMachines

variable {K D : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] {T : BlockTables K D} (P : DiagonalMachines T)

/-- The processor counts exactly the accepting local jobs for these machines. -/
@[expose] def Processes (c d : ℕ) (processor : Desc) : Prop :=
  letI := P.bucketStates
  letI := P.relayStates
  DiagonalLocalProcessor (compactCatalog T) T.degree
    (desc P.eBucket eBit P.bucketMachine) (desc P.eRelay eBit P.relayMachine)
    P.emit P.addr P.sel P.cmp P.family P.alu P.program P.dst c d processor

end DiagonalMachines

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D_tab F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D_tab] [DecidableEq D_tab]
  [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D_tab} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- The integer weight shared by the verifier column and the wiring coefficient for one query. -/
noncomputable abbrev DiagonalInstance.queryWeight (P_loc : Desc) (advice : X.Advice)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) : ℤ :=
  diagonalInner X.tally.eval P.v P.eD X.expansion P.emit P.addr P.sel P.cmp
    P.family P.alu X.w X.n X.clock P.program 0 X.row advice P.dst X.checker X.innerProcessor
    P_loc (clockRoot X.m) X.m X.padded X.layout.qDir X.R X.wc X.sz X.low X.clockC
    X.kBus X.mLit X.startRow (codedExponent m_e)

/-- The wiring coefficient for each source uses the fixed template weight. The actual
coefficient network has the same widths and starts on the same public row. -/
theorem diagonal_query_eq {P_loc : Desc} {C e budget hdrBound c_loc d_loc : ℕ}
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (hexp : DiagonalExpands P.v P.eD X.r X.k X.m X.wc X.clockC X.Rc)
    (hLoc : P.Processes c_loc d_loc P_loc)
    (ready : X.Prepared hdrBound)
    (hB : P.bucketThreshold ≤ X.m) (hR : P.relayThreshold ≤ X.m)
    (advice : X.Advice) (hlen : advice.length = X.layout.adviceLen)
    (description : ℕ → ℕ)
    (hh : 2 * ((Cslib.Encoding.delimit (eDesc X.checker)).length + 1) ≤ X.n)
    (hp : 16 * (eDesc X.innerProcessor).length + 64 ≤ X.n)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) :
    let st : Registers P.registerCount := ⟨0, X.regs⟩
    let hcap := ready.capacity advice hlen
    let Dg := verifierDiagram (augmentedExteriorSpec X.w X.n X.clock st) hscale.large hh hp
      (augmentedReadOutputIndex P.registerCount X.wc X.n X.clock)
      (augmentedReadOutputIndex_injective P.registerCount X.wc X.n X.clock)
      description hcap
    ((wiringRecords X.sz (diagramWords Dg) (codedExponent m_e)).card : ZMod p₀) =
      (X.queryWeight P_loc advice m_e : ZMod p₀) := by
  intro st hcap Dg
  let graph := augmentedGraphCircuit P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
    P.program st advice P.dst ready.writer
  let _ := P.bucketStates
  let _ := P.relayStates
  have hrV : 1 ≤ P.registerCount := by
    unfold DiagonalMachines.registerCount LocalGuardTail.totalRegs
    omega
  let F := augmentedFreeDiagramComputable P.emit P.addr P.sel P.cmp P.family P.alu
    X.w X.n X.clock P.program st advice P.dst (Nat.le_trans (by decide) hscale.clockMin)
    ready.writer X.checker X.innerProcessor
    0 X.R hscale.large hh hp description hcap
  obtain ⟨hlinks, hclock, hlenC, hquery⟩ :=
    diagonal_freeDiagram_fits F (lt_of_lt_of_le (by decide) hscale.large)
      hscale.parser hscale.space hscale.tape
  have hcol : X.colL ≤ X.R * (2 * X.n - 1) := by simp [DiagonalInstance.colL]
  obtain ⟨hν, hb, hcapC⟩ := hquery hcol m_e
  let ν := codedExponent m_e
  let input := freeDiagramInput (2 * X.n - 1) F ν
  let adviceC := literalAdvice X.mLit hlenC input (fun a _ => hb a)
  let N := freeCoefficientClock (R := K) F ν X.hhigh hscale.degree X.clockC adviceC hcapC
    P.cmp P.family P.alu
  have hw : ∀ a, N.width a = paddedButterflyWidth X.Wd a := by
    intro a
    unfold N
    rw [freeCoefficientClock_width]
    rfl
  obtain ⟨expansion⟩ := hexp X.hhigh N hw
  -- The register row is independent of the coefficient tape.
  let layout := nativeLayout graph
    (rectangle graph X.checker X.innerProcessor 0 X.n X.R).circuitBase
  have hinit := diagonal_start_regs P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
    P.program st advice P.dst ready.writer X.wc X.sz X.R layout.consumers
    X.layout.adviceLen hlen input
  have hrow : _ = X.startRow := congrArg (fun regs =>
    PublicBuses.initialRow X.kBus (⟨0, regs⟩ : Registers 115)) hinit
  have jobs := hscale.jobs
  unfold DiagonalInstance.queryWeight
  rw [← diagonalInner_eq_of_width X.tally.eval P.v P.eD expansion X.expansion (funext hw), ← hrow]
  refine freeDiagramCoefficient_eq_localGuardFlatSum T P.v P.eD P.eBucket P.eRelay P.bucketMachine
    P.relayMachine P.hBucket P.hRelay P.emit P.addr P.sel P.cmp P.family P.alu
    X.w X.n X.clock P.program st advice P.dst hrV hscale.clockMin ready.writer
    X.checker X.innerProcessor 0 X.R hscale.large hh hp description X.row
    (diagonalOrigStartRow_getD _ _ _ _ _ _ _) hLoc hcap hlinks (wc := X.wc) (r := X.r)
    (depth := X.k + 1) (low := X.low) (clock := X.clockC) (m := X.m) (root := clockRoot X.m)
    (Wd := X.Wd) (qDir := X.layout.qDir) (Rc := X.Rc) (digits := X.m.log2) (padded := X.padded)
    ν X.hhigh hscale.degree hscale.operand hscale.space hν hclock hlenC hb hcapC P.cmp
    P.family P.alu expansion.terminal expansion.decision expansion.fixed expansion.value
    expansion.bound expansion.width expansion.extent hscale.profile hB hR
    jobs.compile jobs.clock jobs.padded jobs.low
    expansion.hidden expansion.claim ?_ X.tally.eval (X.red.mono ?_)
  · intro c _ dir _ claims x
    exact (diagonal_job_room P.v P.eD expansion.fixed P.emit P.addr P.sel P.cmp P.family P.alu
      X.w X.n X.clock P.program 0 X.row advice P.dst X.R X.sz ν X.checker X.innerProcessor
      X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.low X.clockC X.kBus X.wc X.mLit hdrBound
      _ (fun a => (hw a).trans_le (paddedButterflyWidth_le _ _))
      ((Nat.le_add_right ..).trans hscale.profile.clockWidth)
      ((Nat.le_add_left ..).trans hscale.profile.clockWidth) hscale.profile.busWidth
      ready.literals.clock ready.literals.advice ready.checker ready.processor
      (ready.windows advice hlen m_e) jobs.budget _ c _ dir x (claims x)).2
  · change Fintype.card (NumberedPosition X.layout.outB X.r) * _ + 1 ≤ _
    rw [Fintype.card_congr (positionNumber _ _), Fintype.card_fin]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hscale.directory.totals)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

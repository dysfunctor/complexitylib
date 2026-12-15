/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPrepared
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGatherCost
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom

/-! # Gather and issue certificate for a single diagonal coefficient -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open CompressorClaims

attribute [local instance] degreeIndexFintype
attribute [local irreducible] BlockTables.widthIteration

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D_tab F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D_tab] [DecidableEq D_tab]
  [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D_tab} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- The job of one coefficient query at a numbered position.
The decoder supplies the layout and final level. -/
noncomputable abbrev DiagonalInstance.queryJob (advice : X.Advice)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1))
    (lam : List (List Bool)) (level : Level X.layout.outB T.degree X.r)
    (c : BitString X.layout.G)
    (dir : DirectoryTape.Rec X.layout.outB T.degree X.r X.layout.qDir X.Rc)
    (cA : Fin (ScalarIndex.size K * X.layout.J) → BitString X.m.log2)
    (i : Fin X.layout.J) : Segments :=
  let x := (positionNumber X.layout.outB X.r).symm i
  orbitLocalJobSegments P.v P.eD X.expansion.fixed P.emit P.addr P.sel P.cmp P.family P.alu
    X.w X.n X.clock P.program 0 X.row advice P.dst X.checker X.innerProcessor X.Wd
    (clockRoot X.m) X.m X.padded X.layout.qDir X.R X.wc X.sz X.low X.clockC X.kBus X.mLit
    X.startRow (codedExponent m_e) lam c x
    (DirectoryTape.recvList level x dir) (guessedClaims cA i)

/-- Window requests made by a query at a base and a suffix. -/
noncomputable abbrev DiagonalInstance.queryWindows (advice : X.Advice)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) (idx : X.plan.Index)
    (b : Fin X.layout.outB) (s : BitString X.r) :=
  (orbitLocalJobLane P.v X.expansion.fixed P.emit P.addr P.sel P.cmp P.family P.alu
    X.w X.n X.clock P.program 0 X.row advice P.dst X.checker X.R X.wc X.sz X.low X.clockC
    X.mLit (codedExponent m_e) (X.plan.paths idx).layouts (b, s)).windowParams

/-- The template expansion gives enough room to gather and issue every admitted query. -/
theorem diagonal_gather_certificate {C e budget hdrBound c_loc d_loc : ℕ}
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (ready : X.Prepared hdrBound)
    (advice : X.Advice) (hlen : advice.length = X.layout.adviceLen)
    (m_e : Param (X.n * 2) X.sz X.n → Fin (X.colL + 1)) (idx : X.plan.Index)
    (c : BitString X.layout.G)
    (dir : DirectoryTape.Rec X.layout.outB T.degree X.r X.layout.qDir X.Rc)
    (cA : Fin (ScalarIndex.size K * X.layout.J) → BitString X.m.log2)
    (hpub : DirectoryTape.PubOK dir) :
    let L := X.layout
    let lam := (X.plan.paths idx).layouts
    let lamFin := planLayoutFin T P.v X.hhigh X.template.width idx
    let wps := X.queryWindows advice m_e idx
    let segs := List.ofFn (X.queryJob advice m_e lam (X.plan.final idx) c dir cA)
    let wFn (i : ℕ) : ℕ :=
      if h : i < L.E then DirectoryTape.width dir ((arcNumber L.outB T.degree X.r).symm ⟨i, h⟩)
      else 0
    let out := packStaticRegion X.input
    (∀ b s win, some win ∈ wps b s →
      L.winBuf + (eFreeWindowParamsBin win).length ≤ L.laneBuf) ∧
    (∀ b s, L.laneBuf + (eLocalJobLane ⟨List.replicate (X.lanes - X.r) false ++ List.ofFn s,
      wps b s⟩).length ≤ L.recsBase) ∧
    Fits X.wc (L.arenaBase + (segs.map LocalDirectoryGather.jobArena).sum) ∧
    LocalDirectoryGather.totalTicks out.gcfg out.wcfg X.input.prefBits.length rfl
      (out.baseEntries lamFin) (X.input.halos lamFin) (X.input.recvs lamFin) wps wFn ≤
        X.gather hdrBound ∧
    (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ X.issue hdrBound ∧
    (∀ sg ∈ segs, sg.bits.length ≤ X.n.sqrt) := by
  intro L lam lamFin wps segs wFn out
  have lit := ready.literals
  have hwin := ready.windows advice hlen m_e
  have hticks := diagonal_orbit_windows_le P.v X.expansion.fixed X.expansion.decision
    (fun _ _ => rfl) P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock P.program 0 X.row
    advice P.dst X.checker X.R X.wc X.sz X.low X.clockC X.mLit (codedExponent m_e) idx
    hscale.clockMin ready.writer hscale.large lit.time hscale.registers (hlen.trans_le ready.advice)
    (by rw [hlen]; exact ready.width) hwin
  rw [hlen] at hticks
  obtain ⟨hbuf, hlane, hspace, htime, hbits⟩ :=
    diagonal_segment_bounds P.v P.eD X.expansion.fixed P.emit P.addr P.sel P.cmp P.family P.alu
      X.w X.n X.clock P.program 0 X.row advice P.dst X.R X.sz (codedExponent m_e) X.checker
      X.innerProcessor X.Wd (clockRoot X.m) X.m X.padded L.qDir X.low X.clockC X.kBus X.wc X.mLit
      hdrBound X.startRow (paddedButterflyWidth_le _)
      ((Nat.le_add_right ..).trans hscale.profile.clockWidth)
      ((Nat.le_add_left ..).trans hscale.profile.clockWidth)
      hscale.profile.busWidth lit.clock lit.advice ready.checker ready.processor hwin
      hscale.jobs.budget lam c (X.plan.final idx) dir hpub (guessedClaims cA) X.windows hticks.2
  exact ⟨fun b s win hw => Nat.add_le_add_left (hbuf b s win hw) _,
    fun b s => Nat.add_le_add_left (hlane b s) _,
    ready.run.arenaEnd.of_le (Nat.add_le_add_left hspace _),
    diagonal_gather_ticks_le X.input lamFin
      (X.plan.final (pickPlanIndex T P.v X.hhigh X.template.width lamFin)) dir hpub rfl wps
      (X.baseLength hdrBound) (unionLengthBound T (X.k + 1) X.Wd) X.windows
      (ready.directory.base lamFin) (ready.directory.halos lamFin) rfl hticks.1,
    htime, hbits⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

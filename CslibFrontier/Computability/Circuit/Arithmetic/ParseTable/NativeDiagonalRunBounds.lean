/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPublicBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalLayoutBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission

/-! # Joint time and address certificate for diagonal admission and execution -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.WordRAM.GuessFrame

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

noncomputable abbrev DiagonalInstance.baseLength (hdrBound : ℕ) :=
  diagonalBaseLength T (X.k + 1) X.Wd (clockRoot X.m) X.m X.padded X.layout.qDir X.wc hdrBound

noncomputable abbrev DiagonalInstance.windows :=
  diagonalWindowBudget X.wc X.lanes X.n X.layout.adviceLen X.layout.h

/-- Space for all jobs at the fixed directory width. -/
noncomputable abbrev DiagonalInstance.arena (hdrBound : ℕ) :=
  let overhead := diagonalSegmentOverhead (X.baseLength hdrBound) X.wc X.layout.Kcard X.m.log2
    (unionLengthBound T (X.k + 1) X.Wd)
  diagonalArenaBudget X.layout.J X.layout.E X.layout.qDir X.Rc overhead X.windows

noncomputable abbrev DiagonalInstance.gather (hdrBound : ℕ) :=
  diagonalGatherBudget X.layout.outB X.r (X.lanes - X.r) T.degree X.layout.qDir X.Rc
    (X.baseLength hdrBound) (unionLengthBound T (X.k + 1) X.Wd) X.windows

noncomputable abbrev DiagonalInstance.issue (hdrBound : ℕ) :=
  diagonalIssueBudget X.layout.J (X.arena hdrBound)

/-- Time to decode the selection and check its directory before gathering the jobs. -/
noncomputable abbrev DiagonalInstance.admissionTime :=
  AdmissionAndDirectory.ticks T P.iDec P.tDec P.extraDec P.perDec X.layout.tier3Base
    X.r X.k X.Wd X.layout.E X.layout.qDir X.Rc

/-- Admission, storage and execution use the same addresses and job budgets. -/
structure DiagonalInstance.RunBounds (hdrBound : ℕ) : Prop where
  decision : Fits X.wc (shiftedBound T P.iDec P.tDec P.extraDec X.layout.tier3Base X.r X.k X.Wd)
  source : Fits X.wc (shiftedSource X.layout.tier3Base (X.k + 1) + X.layout.G)
  stages :
    let stages := shiftedLayoutStages T P.iDec P.tDec X.layout.tier3Base X.r X.k X.Wd
    let Wmax := shiftedMaxWidth T P.iDec P.tDec X.layout.tier3Base X.r X.k X.Wd
    ∀ j : Fin stages.length,
      Fits X.wc (stages[j.val].1 + 8 * stages[j.val].2) ∧
      Fits X.wc (stages[j.val].2 * (41 * Wmax ^ 2))
  initWords : ∀ x ∈ List.ofFn
    (shiftedInitRegs T P.iDec P.tDec P.extraDec X.layout.tier3Base X.r X.k X.Wd), Fits X.wc x
  stageWords : ∀ p ∈ shiftedLayoutStages T P.iDec P.tDec X.layout.tier3Base X.r X.k X.Wd,
    Fits X.wc p.1 ∧ Fits X.wc p.2
  tier : X.layout.tier3Base ≤ X.clock
  arenaEnd : Fits X.wc (X.layout.arenaBase + X.arena hdrBound)
  time :
    let L := X.layout
    max (10 * (L.h + 2) + 3)
      (PackedWords.ticks X.wc (NativeColumnGuess.words L.h) +
        NativeColumnGuessCopy.ticks L.h L.copyLayout +
        LocalGuardTail.tailClock X.m.log2 L.Kcard L.J L.guardBits
          X.admissionTime (X.gather hdrBound) (X.issue hdrBound)
          (X.entryTime + X.tally.extra) + 2) +
      2 ≤ X.clock

private theorem decision_le_diagonal_regs {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) (i t : Params) (extra cartier : ℕ) :
    decisionRegs T i t extra ≤
      LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) cartier := by
  unfold LocalGuardTail.totalRegs LocalGuardTail.qRegs AdmissionAndDirectory.regs
    AdmissionAndDirectory.lowSize
  omega

/-- Apply the asymptotic work and admission bounds to the exact memory map. -/
theorem diagonal_run_bounds {C e hdrBound c_loc d_loc budget : ℕ}
    (s : X.AtScale C e hdrBound c_loc d_loc budget)
    (hadm : DiagonalAdmission T P.iDec P.tDec P.extraDec P.perDec C e)
    (hf : Fits X.wc (4 * X.clock))
    (htime : X.entryTime + X.tally.extra ≤ 2 * budget)
    (hadv : 100000 * (X.wc + 1) ^ 4 * ((6 * X.n + 144) * X.layout.adviceLen) ≤ X.clock / 16) :
    X.RunBounds hdrBound := by
  let L := X.layout
  let step := DecisionRoot.ticksPerPosition T P.iDec P.tDec P.perDec X.Wd
  let halo := unionLengthBound T (X.k + 1) X.Wd
  have hst := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (Nat.le_of_lt s.directory.layouts)
  obtain ⟨hb, ha⟩ := diagonal_layout_bounds L X.wc X.lanes (X.baseLength hdrBound) halo
    X.m.log2 step C X.n X.clock s.inputTime s.word rfl rfl
    ((Nat.le_add_left ..).trans s.layout.time) hadv
  have htier := (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans hb)
  have adm := hadm L.tier3Base X.r X.k X.Wd
  obtain ⟨hd, hs, hstages, hi, hwds⟩ := diagonal_admission_fits T P.iDec P.tDec P.extraDec
    P.perDec L.tier3Base X.r X.k X.Wd X.wc C e X.n X.R adm s.directory.stage
    (htier.trans s.clockMax) s.directory.decision
  refine ⟨hd, hs, hstages, hi, hwds, (Nat.le_add_right ..).trans htier, hf.of_le ha, ?_⟩
  have hrl : X.r ≤ X.lanes := by
    unfold DiagonalInstance.lanes
    rw [T.inputLanes_eq]
    exact Nat.le_add_left ..
  have hreg :=
    (decision_le_diagonal_regs T P.iDec P.tDec P.extraDec P.rCartier).trans s.registers
  obtain ⟨_, hticks, hsum, _⟩ := adm
  have hat := diagonal_admission_ticks T P.iDec P.tDec P.extraDec P.perDec L.tier3Base
    X.r X.k X.Wd L.E L.qDir L.Rc C X.wc hreg hst hticks hsum
  exact diagonal_verifier_clock L X.wc X.lanes (X.baseLength hdrBound) halo X.m.log2 step C _
    (X.entryTime + X.tally.extra) X.clock X.n s.layout.outputs hrl
    ((Nat.le_add_right ..).trans s.profile.clockWidth) s.lanes s.word hat
    ((Nat.add_le_add htime le_rfl).trans s.layout.time) hadv

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

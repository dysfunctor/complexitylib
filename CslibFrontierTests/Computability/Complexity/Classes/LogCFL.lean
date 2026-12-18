/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogCFL.BalancedEncoding
import CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan
import CslibFrontier.Init

/-!
# LogCFL Concrete Witnesses

Consolidated concrete balanced-encoding, scan-machine, and uniform-scan AuxPDA tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.BalancedEncoding

open Cslib.Complexity.LogCFL.BalancedEncoding

example : bS2 3 = 9 := rfl

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.BalancedEncoding

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.ScanMachine

open Cslib.Complexity.LogCFL.UniformScan
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Sample `ScanState` constructor used by concrete callback tests. -/
def sampleState (ph : ScanPhase) (res : Bool := false)
    (pushBit : Bool := false) (guessRem : ℕ := 0) : ScanState :=
  { cfg := ⟨0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 0, []⟩⟩
    phase := ph
    resultAccept := res
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, pushBit, 0, guessRem, 0, false⟩ }

example : phaseList.length = 17 ∧ phaseCode .initSeed = 0 ∧ phaseCode .haltDone = 16 :=
  ⟨rfl, rfl, rfl⟩

example (ph : ScanPhase) : phaseList.getD (phaseCode ph) .haltReject = ph :=
  phaseList_getD_phaseCode ph

example :
    scanHalted (sampleState .haltDone true) = true ∧
    scanAccept (sampleState .haltDone true) = true ∧
    scanAccept (sampleState .haltDone false) = false ∧
    scanHalted (sampleState .haltReject true) = true ∧
    scanAccept (sampleState .haltReject true) = false ∧
    scanHalted (sampleState .initSeed) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    scanBranches (sampleState .scanBranch) = true ∧
    scanBranches (sampleState .dfsGuessOr false false 2) = true ∧
    scanBranches (sampleState .dfsGuessOr false false 0) = false ∧
    scanBranches (sampleState .dfsStep) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    scanStackOp (sampleState .dfsPushDelim) = .push none ∧
    scanStackOp (sampleState .dfsPushBit false true) = .push (some true) ∧
    scanStackOp (sampleState .dfsPushBit false false) = .push (some false) ∧
    scanStackOp (sampleState .dfsPopBit) = .pop ∧
    scanStackOp (sampleState .dfsPopDone) = .pop ∧
    scanStackOp (sampleState .outerLoop) = .stay :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : encScanState (sampleState .initSeed) ≠ encScanState (sampleState .haltDone) :=
  fun h => by cases encScanState.injective h

example (M : AuxPDA 1 Bool Bool Bool) (w : List Bool) :
    (scanStart encBits M 1 1 1 w).phase = .initSeed ∧
    (scanStart encBits M 1 1 1 w).resultAccept = false :=
  ⟨rfl, rfl⟩

example (M : AuxPDA 1 Bool Bool Bool) (cSpace At Dt : ℕ) (targetAccept : Bool) :
    ComputableInSpaceWithOutput (scanStart encBits M cSpace At Dt) encBits encScanState
      (fun w => Nat.log2 (encBits w).length + 1) ∧
    ComputableInSpaceWithOutput (scanQuery (k := 1) (StackSym := Bool) (State := Bool) cSpace)
      encScanState encNat (fun st => (encScanState st).length) ∧
    ComputableInSpaceWithOutput scanHalted encScanState encBool
      (fun st => (encScanState st).length) ∧
    ComputableInSpaceWithOutput scanAccept encScanState encBool
      (fun st => (encScanState st).length) ∧
    ComputableInSpaceWithOutput scanBranches encScanState encBool
      (fun st => (encScanState st).length) ∧
    ComputableInSpaceWithOutput scanStackOp encScanState encStackOp
      (fun st => (encScanState st).length) ∧
    ComputableInSpaceWithOutput (scanMachine M cSpace targetAccept).next
      (encProd encScanState encStepEnv) encScanState
      (fun p => (encProd encScanState encStepEnv p).length) :=
  ⟨scanStart_inSpace encBits M cSpace At Dt, scanQuery_inSpace cSpace, scanHalted_inSpace,
   scanAccept_inSpace, scanBranches_inSpace, scanStackOp_inSpace,
   scanNext_inSpace M cSpace targetAccept⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.ScanMachine

namespace CslibFrontierTests.Computability.Complexity.Classes.LogCFL.UniformScan

open Cslib.Complexity.LogCFL.UniformScan
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM

/-- Single-step halting action that emits `true` iff the scanned input symbol is `some true`. -/
def firstBitAction (inp : Option Bool) : AuxPDA.Action 0 Bool Unit Unit :=
  ⟨{ inputTape := 0, workTapes := Fin.elim0,
     output := if inp = some true then some true else none, state := none }, .stay⟩

/-- One-step zero-work-tape `AuxPDA` accepting binary words that start with `true`. -/
def firstBitAuxPDA : AuxPDA 0 Bool Unit Unit where
  q₀ := ()
  Tr _ inp _ _ act := act = firstBitAction inp

private lemma init_inputSymbol_eq_head? (w : List Bool) :
    (firstBitAuxPDA.initCfg w).tapes.inputSymbol = w.head? := by
  have hpos : (firstBitAuxPDA.initCfg w).tapes.inputPos.val = 1 := by
    change 1 % (w.length + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  cases w with
  | nil => exact Turing.inputSymbol_eq_none_of_boundary (Or.inr hpos)
  | cons b bs => exact Turing.inputSymbolInner 0 hpos (Nat.zero_lt_succ _)

private lemma firstBitAuxPDA_spec (w : List Bool) :
    firstBitAuxPDA.RunsInSpace w 0 ∧
    firstBitAuxPDA.RunsInTime w 1 ∧
    (w.head? = some true ↔ firstBitAuxPDA.Accepts w) := by
  let c1 : AuxPDA.Cfg 0 Bool Unit Unit w :=
    ⟨(firstBitAction w.head?).tape.apply (firstBitAuxPDA.initCfg w).tapes, []⟩
  have hstepEq : ∀ c, firstBitAuxPDA.Step (firstBitAuxPDA.initCfg w) c ↔ c = c1 := by
    intro c
    change (∃ act, act = firstBitAction (firstBitAuxPDA.initCfg w).tapes.inputSymbol ∧
      act.apply? (firstBitAuxPDA.initCfg w) = some c) ↔ c = c1
    rw [init_inputSymbol_eq_head?]
    simp only [exists_eq_left, AuxPDA.Action.apply?, AuxPDA.initCfg, AuxPDA.Cfg.init,
      firstBitAction, AuxPDA.StackOp.apply?_stay, Option.map_some, Option.some.injEq, eq_comm, c1]
  have hrun : ∀ (p : firstBitAuxPDA.RunPath w),
      p.head = firstBitAuxPDA.initCfg w → 1 ≤ p.time → p.last = c1 := by
    intro p hhd hle
    induction p using RelSeries.inductionOn' with
    | singleton c => simp [AuxPDA.RunPath.time] at hle
    | snoc p c hstep ih =>
      simp only [AuxPDA.RunPath.time, RelSeries.head_snoc, RelSeries.last_snoc,
        RelSeries.snoc_length] at hhd hle ⊢
      rcases Nat.eq_or_lt_of_le (Nat.zero_le p.length) with h0 | hpos
      · have hp : p.last = p.head := by
          simp only [RelSeries.last, RelSeries.head, Fin.last]
          congr 1; exact Fin.ext h0.symm
        rw [hp, hhd] at hstep
        exact (hstepEq c).mp hstep
      · have hprev := ih hhd hpos
        rw [hprev] at hstep
        exact (AuxPDA.step_of_halt (M := firstBitAuxPDA) (rfl : c1.Halted)).mp hstep
  refine ⟨AuxPDA.runsInSpace_zero_tapes _ _ _, ?_, ?_⟩
  · intro p hp
    rw [hrun p.toRunPath p.head_eq (by simpa [AuxPDA.ComputationPath.time] using hp)]
    rfl
  · constructor
    · intro hw
      refine ⟨⟨(RelSeries.singleton _ (firstBitAuxPDA.initCfg w)).snoc c1
        ((hstepEq c1).mpr rfl), rfl⟩, rfl, ?_⟩
      simp only [c1, firstBitAction, RelSeries.last_snoc, Turing.Action.apply_output,
        AuxPDA.initCfg, AuxPDA.Cfg.init, Turing.Cfg.init, List.nil_append, hw, ↓reduceIte,
        Option.toList_some]
    · rintro ⟨p, hhalt, hout⟩
      by_cases h0 : p.time = 0
      · have hlast : p.last = p.head := by
          simp only [RelSeries.last, RelSeries.head, Fin.last]
          congr 1; exact Fin.ext h0
        rw [hlast, p.head_eq] at hhalt
        exact nomatch hhalt
      · rw [hrun p.toRunPath p.head_eq (Nat.pos_of_ne_zero h0)] at hout
        simp only [c1, firstBitAction, Turing.Action.apply_output, AuxPDA.initCfg, AuxPDA.Cfg.init,
          Turing.Cfg.init, List.nil_append] at hout
        by_cases hw : w.head? = some true
        · exact hw
        · simp [hw] at hout

private lemma firstBitAuxPDA_decides :
    firstBitAuxPDA.DecidesInTimeAndSpace encBits {w : List Bool | w.head? = some true}
      (fun w => 0 * (Nat.log2 (encBits w).length + 1))
      (fun w => 1 * ((encBits w).length + 1) ^ 0) := by
  intro w
  obtain ⟨hs, ht, ha⟩ := firstBitAuxPDA_spec (encBits w)
  refine ⟨by simpa only [Nat.zero_mul] using hs,
    by simpa only [Nat.pow_zero, Nat.mul_one] using ht, ?_⟩
  have hmem : (w ∈ {w : List Bool | w.head? = some true}) ↔ (encBits w).head? = some true := by
    simp only [Set.mem_ofPred_eq, encBits_apply]
  exact hmem.trans ha

example :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State')
      (A_cnt : CountingAuxPDA k' Bool BitStackSym State') (c' : ℕ) (tNat : List Bool → ℕ),
      PolyBounded (fun w => (encBits w).length) tNat ∧
      (∀ w, A_cnt.toAuxPDA.RunsInSpace (encBits w) (c' * (Nat.log2 (encBits w).length + 1))) ∧
      A_cnt.acceptCount (tNat [true, false]) (A_cnt.toAuxPDA.initCfg (encBits [true, false])) = 1 ∧
      A_cnt.acceptCount (tNat [false, true]) (A_cnt.toAuxPDA.initCfg (encBits [false, true])) = 0 ∧
      A_cnt.acceptCount (tNat []) (A_cnt.toAuxPDA.initCfg (encBits [])) = 0 := by
  obtain ⟨k', State', hfin', A_cnt, c', tNat, hpoly, hcnt⟩ :=
    exists_unambiguous_countingAuxPDA encBits firstBitAuxPDA 0 1 0 true firstBitAuxPDA_decides
  refine ⟨k', State', hfin', A_cnt, c', tNat, hpoly, fun w => (hcnt w).1, ?_, ?_, ?_⟩
  · exact (hcnt [true, false]).2.2.symm.trans (by simp)
  · exact (hcnt [false, true]).2.2.symm.trans (by simp)
  · exact (hcnt []).2.2.symm.trans (by simp)

example :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State')
      (A_cnt : CountingAuxPDA k' Bool BitStackSym State') (c' : ℕ) (tNat : List Bool → ℕ),
      PolyBounded (fun w => (encBits w).length) tNat ∧
      (∀ w, A_cnt.toAuxPDA.RunsInSpace (encBits w) (c' * (Nat.log2 (encBits w).length + 1))) ∧
      A_cnt.acceptCount (tNat [true, false]) (A_cnt.toAuxPDA.initCfg (encBits [true, false])) = 0 ∧
      A_cnt.acceptCount (tNat [false, true]) (A_cnt.toAuxPDA.initCfg (encBits [false, true])) = 1 ∧
      A_cnt.acceptCount (tNat []) (A_cnt.toAuxPDA.initCfg (encBits [])) = 1 := by
  obtain ⟨k', State', hfin', A_cnt, c', tNat, hpoly, hcnt⟩ :=
    exists_unambiguous_countingAuxPDA encBits firstBitAuxPDA 0 1 0 false firstBitAuxPDA_decides
  refine ⟨k', State', hfin', A_cnt, c', tNat, hpoly, fun w => (hcnt w).1, ?_, ?_, ?_⟩
  · exact (hcnt [true, false]).2.2.symm.trans (by simp)
  · exact (hcnt [false, true]).2.2.symm.trans (by simp)
  · exact (hcnt []).2.2.symm.trans (by simp)

end CslibFrontierTests.Computability.Complexity.Classes.LogCFL.UniformScan

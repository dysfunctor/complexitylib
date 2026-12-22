/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPrepared

/-! # Preparing the fixed verifier at the selected scale -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open NativeBoundary

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- Instantiate the uniform Cartier budget at the verifier's actual entry address. -/
theorem diagonal_entry_bounds {budget : ℕ}
    (hH : 2 * X.H < 2 ^ X.wc) (ha : X.a ≤ 2 ^ X.wc) (hL : X.colL < 2 ^ X.wc)
    (hentry : DiagonalEntryRoom P.T_entry P.sd P.se P.U X.W_e X.I_e X.M_e budget
      X.B_e X.axes X.V_e X.seed X.circuit) :
    X.EntryBounds budget := by
  obtain ⟨hI, hM, ha', _, _, hbits, hguess, hres, htime⟩ := hentry X.layout.tier3Base
  refine ⟨hH, ha, hL, hI, hM, ha', hbits, ?_, ?_, ?_⟩
  all_goals
    dsimp only [DiagonalInstance.entrySpace, DiagonalInstance.entryTime,
      DiagonalInstance.input, diagonalStaticInput]
  · exact hguess
  · exact hres
  · exact htime

private theorem diagonal_entry_end {wc clock budget tier bits res : ℕ}
    (hf : Fits wc (4 * clock)) (h : tier ≤ clock)
    (hb : budget ≤ clock / 4) (hi : bits ≤ budget) (hr : res ≤ budget) :
    Fits wc (tier + bits + res) := hf.of_le (by omega)

/-- The public capacity and time estimates suffice for all sources at this seed. -/
theorem diagonal_prepare_at_scale {C e hdrBound c_loc d_loc budget : ℕ}
    (pad : ℕ → ℕ) (hpad : X.pad = pad (X.sz + X.n + X.wc))
    (room : X.tally.Room X.wc budget) (entry : X.EntryBounds budget)
    (hadm : DiagonalAdmission T P.iDec P.tDec P.extraDec P.perDec C e)
    (s : X.AtScale C e hdrBound c_loc d_loc budget)
    (hh : 2 * ((Cslib.Encoding.delimit (eDesc X.checker)).length + 1) ≤ X.n)
    (hcheck : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ hdrBound)
    (hproc : (Cslib.Encoding.delimit (eDesc X.innerProcessor)).length ≤ hdrBound)
    (hwriter : WriterFits P.registerCount X.wc X.n X.clock) :
    let M := X.sz + X.n + X.wc
    let lim := diagonalVerifierBudget P.program.length pad M
    X.layout.graphAdvLen ≤ columnAdviceBudget M →
    DiagonalCapacity P.emit P.addr P.sel P.cmp P.family P.alu P.program P.dst hwriter X.R lim →
    Fits X.wc (4 * (lim + X.clock)) →
    (∀ len ≤ lim, 100000 * (X.wc + 1) ^ 4 * ((6 * X.n + 144) * len) ≤ X.clock / 16) →
    X.Prepared hdrBound := by
  intro M lim hgraph hcap hfour hadvice
  have hb := diagonal_advice_budget X pad hpad hgraph
  have hlen := (Nat.le_add_left ..).trans hb
  have hpack : X.Packed hwriter :=
    fun adv hlen => hcap X.regs adv (hlen.symm ▸ hb)
  have hb4 : budget ≤ X.clock / 4 :=
    (Nat.le_mul_of_pos_left budget (by decide : 0 < 2)).trans
      ((Nat.le_add_right ..).trans s.layout.time)
  have hf : Fits X.wc (4 * X.clock) := hfour.of_le (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  have htime : X.entryTime + X.tally.extra ≤ 2 * budget :=
    (Nat.add_le_add entry.time room.time).trans_eq (two_mul budget).symm
  have run := diagonal_run_bounds X s hadm hf htime (hadvice _ hlen)
  have hbud : Fits X.wc (budget + 1) := hf.of_le (by have := s.clockMin; omega)
  exact diagonal_prepared X room s entry run hwriter
    (hfour.of_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen _))) hbud
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans hh)) hcheck hproc hpack
    (diagonal_entry_end hf run.tier hb4 entry.bits entry.space)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

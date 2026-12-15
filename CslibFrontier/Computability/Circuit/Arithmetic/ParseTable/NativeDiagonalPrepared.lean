/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowCertificate

/-! # Concrete diagonal verifier and local windows -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- Everything needed to run the verifier on any source with the selected seed.
The query proof need not inspect the admission, memory or clock estimates. -/
structure DiagonalInstance.Prepared (hdrBound : ℕ) : Prop where
  checker : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ hdrBound
  processor : (Cslib.Encoding.delimit (eDesc X.innerProcessor)).length ≤ hdrBound
  literals : X.Literals
  registers : ∀ j, Fits X.wc (X.regs j)
  writer : WriterFits P.registerCount X.wc X.n X.clock
  capacity : ∀ adv : X.Advice, adv.length = X.layout.adviceLen →
    let C := augmentedGraphCircuit P.emit P.addr P.sel P.cmp P.family P.alu
      X.w X.n X.clock P.program ⟨0, X.regs⟩ adv P.dst writer
    (rectangle C X.checker X.innerProcessor 0 X.n X.R).checkerCount +
      processorCount X.wc X.n X.clock ≤ X.R
  height : 2 * X.H < 2 ^ X.wc
  dimension : X.a ≤ 2 ^ X.wc
  column : X.colL < 2 ^ X.wc
  cartierEnd : Fits X.wc (X.layout.tier3Base + X.bits + X.entrySpace)
  rawLength : (packStaticRegion X.input).rawWords.length ≤ X.pad
  static : X.StaticFits
  run : X.RunBounds hdrBound
  directory : GatherDirectoryBounds X.input (X.baseLength hdrBound)
    (unionLengthBound T (X.k + 1) X.Wd)
  advice : X.layout.adviceLen ≤ 2 ^ X.wc
  width : Nat.clog 2 (X.layout.adviceLen + X.clock) - 1 ≤ X.wc + 1
  windows : X.WindowRoom

/-- Assemble the static input and window certificates from one run's bounds. -/
theorem diagonal_prepared {C e hdrBound c_loc d_loc budget : ℕ}
    (room : X.tally.Room X.wc budget)
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (entry : X.EntryBounds budget) (run : X.RunBounds hdrBound)
    (hwriter : WriterFits P.registerCount X.wc X.n X.clock)
    (hfour : Fits X.wc (4 * (X.layout.adviceLen + X.clock)))
    (hbud : Fits X.wc (budget + 1))
    (hhead : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ X.n)
    (hc : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ hdrBound)
    (hp : (Cslib.Encoding.delimit (eDesc X.innerProcessor)).length ≤ hdrBound)
    (hpack : X.Packed hwriter)
    (hend : Fits X.wc (X.layout.tier3Base + X.bits + X.entrySpace)) :
    X.Prepared hdrBound := by
  have lit := diagonal_literal_bounds X hscale
  have har := run.arenaEnd.of_le (Nat.le_add_right ..)
  have hca := har.of_le (X.layout.cABase_le_tier3Base.trans X.layout.tier3Base_le_arenaBase)
  have ha : 0 < X.a := by
    have hpos := Module.finrank_pos (R := ZMod p₀) (M := F_e)
    rwa [Module.finrank_eq_card_basis X.B_e, Fintype.card_fin] at hpos
  have hreg : ∀ j, Fits X.wc (X.regs j) :=
    diagonalStartRegs_fits _ _ _ hca entry.height entry.dimension ha entry.column
  have hpref : diagonalPrefixBudget P.registerCount X.wc ≤ X.pad :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans hscale.layout.header))
  obtain ⟨hpl, hw, harg, hgate, hla, hlg, h2, hd, hwin⟩ :=
    diagonal_window_certificate X hscale lit hhead hfour hca hreg entry.column hwriter hpref hpack
  have hg : Fits X.wc X.layout.G := run.source.of_le (Nat.le_add_left ..)
  have he : Fits X.wc X.layout.E :=
    hscale.directory.arcs.of_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hdir := diagonal_static_directory X hdrBound
    ((Nat.le_add_right ..).trans hscale.profile.clockWidth)
    ((Nat.le_add_left ..).trans hscale.profile.clockWidth)
    hscale.profile.busWidth lit.clock lit.advice hc hp hg lit.lanes he
  have hlen := diagonal_static_length X room hscale hdir hla hlg hpl
    (X.pinsBit_length.trans_le entry.bits) entry.guesses
  have fits := diagonal_verifier_fits X room hscale lit entry run
    hbud hdir hlen hw harg hgate h2 hend
  refine ⟨hc, hp, lit, hreg, hwriter, ?_, entry.height, entry.dimension, entry.column,
    hend, hlen, fits, run, hdir.toGatherDirectoryBounds,
    (hfour.of_le (show X.layout.adviceLen ≤ _ by omega)).le, hd, hwin⟩
  intro adv hlen C
  rw [← packedProcessorCount_eq_rectangle]
  exact hpack adv hlen

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

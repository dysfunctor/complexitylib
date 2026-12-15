/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierFits
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAgreement

/-! # Uniform window resources for the fixed verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- The zero-filled advice used to size the tables can be replaced by any advice of that length
when constructing the per-query windows. -/
theorem diagonal_window_certificate {C e hdrBound c_loc d_loc budget : ℕ}
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (lit : X.Literals)
    (hhead : (Cslib.Encoding.delimit (eDesc X.checker)).length ≤ X.n)
    (hfour : Fits X.wc (4 * (X.layout.adviceLen + X.clock)))
    (hca : Fits X.wc X.layout.cABase) (hreg : ∀ j, Fits X.wc (X.regs j))
    (hcol : X.colL < 2 ^ X.wc)
    (hfit : WriterFits P.registerCount X.wc X.n X.clock)
    (hpref : diagonalPrefixBudget P.registerCount X.wc ≤ X.pad) (hpack : X.Packed hfit) :
    let inp := X.input
    inp.prefBits.length ≤ diagonalPrefixBudget P.registerCount X.wc ∧
    (∀ x ∈ inp.wcfgTemplate.toList, Fits X.wc x) ∧
    (∀ e ∈ inp.argTbl, Fits X.wc (e.1 + e.2)) ∧
    (∀ e ∈ inp.gateTbl, Fits X.wc (e.1 + e.2)) ∧
    inp.argTbl.length ≤ X.wc ∧ inp.gateTbl.length ≤ X.wc ∧
    Fits X.wc (2 * 2 ^ inp.wcfgTemplate.dSub1) ∧
    Nat.clog 2 (X.layout.adviceLen + X.clock) - 1 ≤ X.wc + 1 ∧ X.WindowRoom := by
  intro inp
  have hadv : Fits X.wc X.layout.adviceLen := hfour.of_le (by omega)
  have ht' : Fits X.wc X.clock := hfour.of_le (by omega)
  have hmf : Fits X.wc X.mLit :=
    lit.first.of_le ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hRn : Fits X.wc (X.R * X.n + 2) := lit.first.of_le (Nat.add_le_add
    ((((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans X.mLit_eq.ge).trans
      (Nat.le_add_right ..)) (by decide))
  have hpre : inp.prefBits.length ≤ diagonalPrefixBudget P.registerCount X.wc := by
    dsimp only [inp, DiagonalInstance.input, diagonalStaticInput]
    exact diagonal_prefix_length X.R X.colL X.w X.clock X.layout
      (AdmissionAndDirectory.regs T P.iDec P.tDec P.extraDec) P.rCartier
      lit.input ht' hadv lit.processors lit.size hreg
  have hpre' : Fits X.wc inp.prefBits.length := hadv.of_le
    (hpre.trans (hpref.trans ((Nat.le_add_left ..).trans (diagonal_layout_order X.layout).1)))
  let dummy : X.Advice := List.replicate X.layout.adviceLen (0, 0)
  have hlen : dummy.length = X.layout.adviceLen := List.length_replicate
  have hmBase : Fits X.wc X.layout.mBase := hca.of_le (Nat.le_add_right ..)
  have htbs := diagonal_window_tables P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
    P.program ⟨0, X.regs⟩ dummy P.dst X.checker X.R X.sz X.lanes X.low X.clockC X.mLit
    inp.prefBits.length X.layout.mBase X.wc hscale.clockMin ((by decide : 24 ≤ 4096).trans
      hscale.large) hfit (hpack dummy hlen) (by rw [hlen]; exact hfour) hpre' hmBase hRn
    lit.input hhead X.mLit_eq hmf hscale.base
  rw [hlen] at htbs
  obtain ⟨hw, harg, hgate, hla, hlg, h2⟩ := htbs
  have hd := (diagonal_clog_fits hscale.clockMin hfour).1
  refine ⟨hpre, hw, harg, hgate, hla, hlg, h2, (Nat.sub_le ..).trans (Nat.le.step hd), ?_⟩
  intro adv hlen' m_e ℓ
  exact diagonal_window_bounds P.emit P.addr P.sel P.cmp P.family P.alu X.w X.n X.clock
    P.program 0 X.row adv P.dst X.checker X.R X.sz X.lanes X.low X.clockC X.mLit
    (codedExponent m_e) ℓ hscale.clockMin hfit lit.input ht' (Nat.two_pow_pos _)
    (by rw [hlen']; exact hadv) lit.processors lit.size (Nat.le_of_lt hmf)
    List.length_ofFn.le (diagonalOrigStartRow_bits hreg) fun j => by
      rw [codedExponent_apply]
      exact (Nat.le_of_lt_succ (m_e j).isLt).trans_lt hcol

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

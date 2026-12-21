/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalSeed
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalScales
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalProcessor
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAdmissionBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Excluding degree-bounded approximation with the fixed diagonal verifier

An approximation selects a seed for which every family of words must disagree with
the binary column somewhere. Running the fixed verifier at this seed produces one
family whose signed counts agree with that column everywhere.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open NativeBoundary RecordWords
open Filter Real

attribute [local instance] degreeIndexFintype

/-- At the actual public width, one prime serves both the graph column and
the tally. Neither the fixed instructions nor the polynomial cost may depend on it. -/
@[expose] def DiagonalColumns (K : Type) [Field K] [ScalarIndex K]
    (branch : ∀ rA rC, LocalGuardTail.TallyCode rA rC) (F : Type) [Field F]
    (N : ℕ) (extra : ℕ → ℕ) : Prop :=
  ∀ {n R sz wc budget : ℕ}, 1 ≤ n → N ≤ n → 0 < wc → extra (sz + n + wc) ≤ budget →
    ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom F) (Signed.polynomial n)) n sz →
    ∃ (p : ℕ) (hprime : p.Prime),
      letI : Fact p.Prime := ⟨hprime⟩
      Nat.clog 2 p ≤ columnPrimeBits (sz + n + wc) ∧
      HasEffectiveGraphColumn.{0} (Fin R) (counterIndex (n * 2) sz n) p ∧
      TallyData.Supplied K branch p wc budget

/-- The program and processor are fixed before the input length. The assumption of
approximation then supplies a disagreeing seed, while execution proves agreement there. -/
theorem diagonal_border_of_machines
    {K D_tab : Type} [Field K] [ScalarIndex K]
    [Fintype D_tab] [DecidableEq D_tab]
    (T : BlockTables K D_tab) [IndexedTables T] (P : DiagonalMachines T)
    (hT : PolynomiallyBounded P.T_entry) (hsd : PolynomiallyBounded P.sd)
    (hse : PolynomiallyBounded P.se) (hU : PolynomiallyBounded P.U)
    (F : Type) [Field F] {N : ℕ} {extra : ℕ → ℕ} (hx : PolynomiallyBounded extra)
    (columns : DiagonalColumns K P.branch F N extra) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom F) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  let _ := P.bucketStates
  let _ := P.relayStates
  -- Choose the program, descriptions and polynomial costs before the input length.
  let prog := P.program
  let rV := P.registerCount
  obtain ⟨c_loc, d_loc, P_loc, hLoc⟩ := exists_localProcessor (compactCatalog T) T.degree
    (desc P.eBucket eBit P.bucketMachine) (desc P.eRelay eBit P.relayMachine)
    P.emit P.addr P.sel P.cmp P.family P.alu prog P.dst
  obtain ⟨checker, innerProcessor, threshold, _, _, _, hcheck, _, hag⟩ :=
    exists_diagonal_agreement P_loc
  let hdrBound := max (Cslib.Encoding.delimit (eDesc checker)).length
    (Cslib.Encoding.delimit (eDesc innerProcessor)).length
  let ready := max threshold (max P.bucketThreshold P.relayThreshold)
  obtain ⟨C, e, hadm⟩ := exists_shiftedAdmission_bounds T P.v P.iDec P.tDec P.extraDec P.perDec
  obtain ⟨cost, hc, hcost⟩ := exists_cartier_poly_budget P.T_entry P.sd P.se P.U hT hsd hse hU
  -- The same allocation covers the Cartier circuit and the characteristic-specific tally.
  let budget := cost + extra
  obtain ⟨b, ρ, σ, pad, hb1, hρb, hσ, hσρ, hpad, hres, hscales⟩ :=
    exists_diagonal_scales T P.v P.eD P.iDec P.tDec P.perDec C e rV prog.length hdrBound ready
      c_loc d_loc P.emit P.addr P.sel P.cmp P.family P.alu budget (hc.add hx)
  have reserved := hres σ hσ hσρ _ _
    (polynomiallyBounded_diagonalVerifierBudget prog.length hpad) hpad
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hscales, reserved,
    eventually_border_diagonalVerifier_inputs hσ hσρ (hρb.trans hb1).le prog pad hpad,
    eventually_ge_atTop N] with n hn hcapacity hinputs hnN
  intro happrox
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let sz := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  -- The writer expects a successor width. Change all three reservations together.
  dsimp only at hn hcapacity hinputs
  generalize ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊ = wc at hn hcapacity hinputs
  obtain ⟨hready, hfour, hadv, m, clockC, r, k, Rc, hm, hscale, hexp⟩ := hn
  obtain ⟨hlarge, hreg, h40, hfields, hsource⟩ := hinputs
  obtain ⟨_, hOp, _, hcapacity⟩ := hcapacity
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : wc ≠ 0)
  obtain ⟨hwriter, hcap⟩ := hcapacity w rfl rV hreg _ le_rfl
  -- An approximation gives a graph column and a tally over the same prime.
  obtain ⟨p₀, hprime₀, hprime, heff, htally⟩ :=
    columns (R := R) (sz := sz) (wc := w + 1) (budget := budget (sz + n + (w + 1)))
      (le_trans (by decide) hlarge) hnN (Nat.succ_pos _) (Nat.le_add_left ..) happrox
  let : Fact p₀.Prime := ⟨hprime₀⟩
  obtain ⟨eAdv, u, seed, hu, hdis, hS, hgrid, hdim, hgraph, hH, ha, hL, hwords⟩ :=
    hsource hprime heff
  let F_e := graphAdviceField p₀ (n * 2) sz n
  let B_e := Module.finBasis (ZMod p₀) F_e
  have hthr : threshold ≤ n := (le_max_left ..).trans hready
  have hbr : max P.bucketThreshold P.relayThreshold ≤ m := (le_max_right ..).trans hm
  -- Use the graph's actual seed and exponent for both verifier identities.
  obtain ⟨regs, hinput, hregs, output⟩ :=
    exists_diagonal_output_at (u := u) (R := R) T P checker innerProcessor P_loc
      B_e eAdv pad htally hLoc hadm hscale hexp
      ((le_max_left ..).trans hbr) ((le_max_right ..).trans hbr) (hcheck.trans hthr)
      (le_max_left ..) (le_max_right ..) hwriter
      (hcost (Nat.le_add_right ..)) seed
      hu hS hgrid hprime hdim hgraph hH ha hL
      (fun regs advice hlen =>
        (hcap prog ⟨0, regs⟩ advice P.dst (Nat.two_pow_pos _) hlen).2.1)
      (by
        intro words hlen param store target input
        obtain ⟨advice, hlen', _, _, haddr, _, haddrs, hvals, hmem⟩ :=
          (hwords words hlen.le).2 target
        exact ⟨advice, hlen', haddr, haddrs, hvals, hmem⟩)
      hfour hadv
  -- The seed must defeat this family too, at its own encoding width.
  let g := eAdv.equations
  obtain ⟨A, _, word, hagree⟩ :=
    hag P.emit P.addr P.sel P.cmp P.family P.alu B_e (counterIndex (n * 2) sz n) g u
      prog regs P.dst hwriter hthr (lt_of_lt_of_le (by decide) hscale.clockMin)
      hinput hOp hfields hregs seed output
  obtain ⟨hbox, hbasis, hdegree, hdiff⟩ := hdis
  obtain ⟨target, hne⟩ := hdiff word
  exact hne (hagree hbox hbasis hdegree target)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

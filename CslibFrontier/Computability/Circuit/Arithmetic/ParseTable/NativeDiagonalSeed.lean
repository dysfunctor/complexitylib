/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalExecution
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJoin

/-!
# Uniform entry circuits at the actual diagonal seed

`exists_diagonal_output_at` selects the circuit and builds a single `DiagonalInstance` at the
given seed. The resource proof `diagonal_prepare_at_scale` supplies its `Prepared`
certificate. The independent coefficient calculation joins the verifier in
`diagonal_output`, which uses that certificate for every source.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open NativeBoundary CartierRow RecordWords

attribute [local instance] degreeIndexFintype

/-- At any seed with the stated bounds, one choice of initial registers realizes both
verifier identities. No property of the signed count at that seed is required. -/
theorem exists_diagonal_output_at
    {p₀ : ℕ} [Fact p₀.Prime]
    {K D_tab F_e : Type} [Field K] [ScalarIndex K]
    [Fintype D_tab] [DecidableEq D_tab]
    [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
    (T : BlockTables K D_tab) [IndexedTables T] (P : DiagonalMachines T)
    (checker innerProcessor P_loc : Desc)
    {n R sz a u w clock : ℕ}
    (B_e : Module.Basis (Fin a) (ZMod p₀) F_e)
    (eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) F_e)
    {r k m clockC Rc C e hdrBound c_loc d_loc : ℕ}
    (pad : ℕ → ℕ) {budget : ℕ}
    (htally : TallyData.Supplied K P.branch p₀ (w + 1) budget)
    (hLoc : P.Processes c_loc d_loc P_loc)
    (hadm : DiagonalAdmission T P.iDec P.tDec P.extraDec P.perDec C e)
    (hscale : DiagonalScale T P.iDec P.tDec P.perDec C e P.registerCount hdrBound
      c_loc d_loc n R sz (w + 1) clock clockC m r k Rc (pad (sz + n + (w + 1))) budget)
    (hexp : DiagonalExpands P.v P.eD r k m (w + 1) clockC Rc)
    (hB : P.bucketThreshold ≤ m) (hR : P.relayThreshold ≤ m)
    (hh' : 2 * ((Cslib.Encoding.delimit (eDesc checker)).length + 1) ≤ n)
    (hcheck : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hproc : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    (hwriter : WriterFits P.registerCount (w + 1) n clock)
    (hcost : CartierBudget P.T_entry P.sd P.se P.U n sz (w + 1) budget) :
    let wc := w + 1
    let prog := P.program
    let h := counterSpan (n * 2) sz n
    let g := eAdv.equations
    let S := ∑ i, (g i).totalDegree
    let colL := Fintype.card (Fin R) * (2 * n - 1)
    let H := 4 * (colL + S + 2)
    let D := graphDisplacementFieldBudget (n * 2) sz n
    let M := sz + n + wc
    let lim := diagonalVerifierBudget prog.length pad M
    ∀ seed : Index (Param (n * 2) sz n) (Fin a) H,
      p₀ ^ u ≤ Nat.card F_e * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S)) →
      S ≤ h * (2 * n) → Nat.card F_e ≤ p₀ * max D 1 →
      Nat.clog 2 p₀ ≤ columnPrimeBits M → a ≤ columnGridWidth M →
      (graphColumnAdviceWords B_e eAdv).length ≤ columnAdviceBudget M →
      2 * H < 2 ^ wc → a ≤ 2 ^ wc → colL < 2 ^ wc →
      DiagonalCapacity P.emit P.addr P.sel P.cmp P.family P.alu prog P.dst hwriter R lim →
      DiagonalWrites (V := w + 1) (R := R) prog colL (pad M) B_e eAdv seed →
      Fits wc (4 * (lim + clock)) →
      (∀ len ≤ lim, 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16) →
      ∃ regs : Fin P.registerCount → ℕ, Fits wc n ∧ (∀ i, Fits wc (regs i)) ∧
        DiagonalOutput P.emit P.addr P.sel P.cmp P.family P.alu B_e (counterIndex (n * 2) sz n)
          g u prog regs P.dst hwriter checker innerProcessor P_loc R S colL H seed := by
  intro wc prog h g S colL H D M lim seed hu hS hgrid hprime hdim hgraph hH ha hL hcap hwrites
    hf hadv
  -- Use the entry code for this exponent and seed, with the budget fixed before either.
  let param := counterIndex (n * 2) sz n
  obtain ⟨axes, b_e, V_e, circuit, hpow, hdim', hwidth, hcode, hcir⟩ :=
    exists_diagonal_entry_code (H := H) (S := S) (u := u) param B_e eAdv hgrid hu
  have hentry := hcost (R := Fintype.card (Fin R)) (u := u) (S := S)
    B_e axes V_e seed circuit (le_trans (by decide) hscale.large) (counterSpan_eq_card ..)
    (by simpa only [Fintype.card_fin] using hscale.grid) hS hprime hdim hpow hdim' hwidth hcode
  -- Construct the run once. Both the capacity proof and the coefficient identity use X.
  let W := inputPortSize (T.inputLanes r (k + 1)) (m.log2 / 20) 115
    (RowAdjacency.busWidth 115 wc 0 clockC) wc
  obtain ⟨expansion⟩ := hexp hscale.lanes (diagonalTemplateNetwork K hscale.lanes T.degree W)
    (fun _ => rfl)
  obtain ⟨tally, valid, room, red⟩ := htally
  let X : DiagonalInstance (p₀ := p₀) P F_e := {
    checker, innerProcessor, n, R, sz, w, clock, clockC, m, r, k, Rc, pad := pad M
    a, H, u, S, b_e, B_e, eAdv, axes, V_e, seed, circuit
    tally, valid, red, hhigh := hscale.lanes, expansion }
  have entry := diagonal_entry_bounds X hH ha hL hentry
  have ready := diagonal_prepare_at_scale X pad rfl room entry hadm hscale hh' hcheck hproc
    hwriter hgraph hcap hf hadv
  refine ⟨X.regs, ready.literals.input, ready.registers, ?_⟩
  exact diagonal_output X hcir hscale hexp hLoc ready hwrites hB hR

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

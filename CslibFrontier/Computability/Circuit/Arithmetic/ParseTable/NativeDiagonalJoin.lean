/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalQueryColumn

/-! # The fixed verifier and its wiring coefficients agree on every source -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open NativeBoundary CartierRow RecordWords

attribute [local instance] degreeIndexFintype

/-- Both sides of the diagonal argument, for a single choice of graph advice. -/
theorem diagonal_output
    {p₀ : ℕ} [Fact p₀.Prime]
    {K D_tab F_e : Type} [Field K] [ScalarIndex K]
    [Fintype D_tab] [DecidableEq D_tab]
    [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
    {T : BlockTables K D_tab} [IndexedTables T] {P : DiagonalMachines T}
    (X : DiagonalInstance (p₀ := p₀) P F_e)
    {P_loc : Desc} {C e budget hdrBound c_loc d_loc : ℕ}
    (hCircuit : DiagonalEntryCorrect X.B_e X.eAdv X.axes X.u X.S X.H X.W_e X.V_e X.circuit)
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (hexp : DiagonalExpands P.v P.eD X.r X.k X.m X.wc X.clockC X.Rc)
    (hLoc : P.Processes c_loc d_loc P_loc)
    (ready : X.Prepared hdrBound)
    (hwrites : DiagonalWrites (V := X.wc) (R := X.R) P.program X.colL X.pad X.B_e X.eAdv X.seed)
    (hB : P.bucketThreshold ≤ X.m) (hR : P.relayThreshold ≤ X.m) :
    let g := X.eAdv.equations
    DiagonalOutput P.emit P.addr P.sel P.cmp P.family P.alu X.B_e (counterIndex (X.n * 2) X.sz X.n)
      g X.u P.program X.regs P.dst ready.writer X.checker X.innerProcessor P_loc
      X.R X.S X.colL X.H X.seed := by
  intro g
  let param := counterIndex (X.n * 2) X.sz X.n
  let input := fun target : Index (Param (X.n * 2) X.sz X.n) (Fin X.a) X.H =>
    description ready.store param target
  choose adv halen haddr haddrs hvals hmem using fun src =>
    hwrites ready.words ready.words_length src
  have hlen : ∀ src, (adv src).length = X.layout.adviceLen := by
    intro src
    rw [halen]
    change (description ready.store param src).length = X.layout.adviceLen
    simp only [description, List.length_append, List.length_ofFn, ready.store_length,
      DiagonalLayout.adviceLen]
  refine ⟨adv, fun src => X.queryWeight P_loc (adv src), haddr, ?_⟩
  simp only [hmem]
  exact ⟨diagonal_column_queries X P_loc hCircuit hscale ready adv hlen haddrs hvals,
    fun src => ready.capacity (adv src) (hlen src),
    fun src _ hh hp => diagonal_query_eq X hscale hexp hLoc ready hB hR
      (adv src) (hlen src) (fun j => (input src)[j]?.getD 0) hh hp⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

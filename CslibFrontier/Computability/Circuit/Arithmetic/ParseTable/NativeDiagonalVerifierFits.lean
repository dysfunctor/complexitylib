/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalRunBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalStaticFits

/-! # Resource certificate for the fixed diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- Every word of the packed input fits, and the window queries use valid ranges. -/
structure DiagonalInstance.StaticFits : Prop where
  raw : ∀ x ∈ (packStaticRegion X.input).rawWords, Fits X.wc x
  ranges : ∀ ℓ < 2 ^ X.lanes,
    ComputeWindowRanges.FitsSpec X.wc (X.layout.topPtr + 48) X.layout.tier3Base ℓ
      (packStaticRegion X.input).wcfg X.input.argTbl X.input.gateTbl

/-- Combine the static word bounds and window ranges at the chosen scale. -/
theorem diagonal_verifier_fits {C e hdrBound c_loc d_loc budget : ℕ}
    (room : X.tally.Room X.wc budget)
    (hscale : X.AtScale C e hdrBound c_loc d_loc budget)
    (lit : X.Literals) (entry : X.EntryBounds budget) (run : X.RunBounds hdrBound)
    (hbud : Fits X.wc (budget + 1))
    {baseB seedB haloB recvB : ℕ} :
    let inp := X.input
    StaticDirectoryBounds inp X.wc baseB seedB haloB recvB →
    (packStaticRegion inp).rawWords.length ≤ X.pad →
    (∀ x ∈ inp.wcfgTemplate.toList, Fits X.wc x) →
    (∀ e ∈ inp.argTbl, Fits X.wc (e.1 + e.2)) →
    (∀ e ∈ inp.gateTbl, Fits X.wc (e.1 + e.2)) →
    Fits X.wc (2 * 2 ^ inp.wcfgTemplate.dSub1) →
    Fits X.wc (X.layout.tier3Base + X.bits + X.entrySpace) →
    X.StaticFits := by
  intro inp dir hlen hw harg hgate hpow hc
  have har := run.arenaEnd.of_le (Nat.le_add_right ..)
  have hc' : Fits X.wc (X.layout.tier3Base + inp.pinsBit.length +
      entryReservation inp.pinsGuess.length inp.sdN inp.uN inp.seU) := by
    rw [show inp.pinsBit.length = X.bits from X.pinsBit_length]
    dsimp only [DiagonalInstance.entrySpace, inp, DiagonalInstance.input,
      diagonalStaticInput] at hc ⊢
    exact hc
  have hinit : ∀ x ∈ inp.initTab, Fits X.wc x := by
    dsimp only [inp, DiagonalInstance.input, diagonalStaticInput]
    exact run.initWords
  have hstage : ∀ p ∈ inp.stages, Fits X.wc p.1 ∧ Fits X.wc p.2 := by
    dsimp only [inp, DiagonalInstance.input, diagonalStaticInput]
    exact run.stageWords
  have hrawEnd : Fits X.wc (inp.topPtr + (packStaticRegion inp).rawWords.length) := by
    have h := ((Nat.add_le_add_left hlen X.layout.topPtr).trans
      (diagonal_layout_order X.layout).1).trans X.layout.adviceLen_le_cABase
    exact har.of_le (h.trans (X.layout.cABase_le_tier3Base.trans X.layout.tier3Base_le_arenaBase))
  refine ⟨diagonal_static_fits X room entry hscale.layout.outputs hscale.digits
    hscale.directory.width lit.lanes run.source har hbud dir hrawEnd hw hinit hstage harg hgate hc',
    ?_⟩
  have hout := har.of_le (diagonal_layout_order X.layout).2.2.2.1
  exact diagonal_range_fits inp X.wc _ hscale.word hrawEnd hout
    hscale.base lit.first hpow harg hgate X.mLit_eq.symm.le

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

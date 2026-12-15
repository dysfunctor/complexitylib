/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalScale
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalInstance
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBorderDiagonalInput

/-! # Public dimensions for a single diagonal verifier run -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open NativeBoundary RecordWords

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  (X : DiagonalInstance (p₀ := p₀) P F_e)

/-- Numerical reservation for the parameters that determine this instance. -/
abbrev DiagonalInstance.AtScale (C e hdrBound c_loc d_loc budget : ℕ) : Prop :=
  DiagonalScale T P.iDec P.tDec P.perDec C e P.registerCount hdrBound c_loc d_loc X.n X.R
    X.sz X.wc X.clock X.clockC X.m X.r X.k X.Rc X.pad budget

private theorem diagonal_counter_span (n sz wc : ℕ) :
    counterSpan (n * 2) sz n ≤ columnParameterBudget (sz + n + wc) := by
  rw [counterSpan_eq_card]
  exact card_signedColumnParam_le (by omega) (by omega)

/-- Each serialized instruction occupies four words in addition to its public copy. -/
theorem diagonal_advice_budget (pad : ℕ → ℕ) (hw : X.pad = pad (X.sz + X.n + X.wc))
    (hg : X.layout.graphAdvLen ≤ columnAdviceBudget (X.sz + X.n + X.wc)) :
    P.program.length + X.layout.adviceLen ≤
      diagonalVerifierBudget P.program.length pad (X.sz + X.n + X.wc) := by
  have hspan := diagonal_counter_span X.n X.sz X.wc
  simp only [DiagonalLayout.adviceLen, DiagonalLayout.storeLen, DiagonalLayout.seedBase,
    hw, diagonalVerifierBudget, diagonalWordsPtr] at hg ⊢
  omega

/-- The public literals shared by static serialization, the windows and the column proof. -/
structure DiagonalInstance.Literals : Prop where
  first : Fits X.wc (X.mLit + 2 ^ X.low + 7)
  advice : X.mLit.size ≤ X.wc + 1
  clock : X.clockC.size ≤ X.wc + 1
  time : 2 ^ X.low + 1 ≤ X.clock
  lanes : Fits X.wc (2 ^ X.lanes)
  input : Fits X.wc X.n
  processors : Fits X.wc X.R
  size : Fits X.wc X.sz

/-- Specialize the public numerical reservation once, before selecting any query. -/
theorem diagonal_literal_bounds {C e hdrBound c_loc d_loc budget : ℕ}
    (s : X.AtScale C e hdrBound c_loc d_loc budget) : X.Literals := by
  have hfit : Fits X.wc (X.mLit + 2 ^ X.low + 7) := by
    rw [X.mLit_eq]
    exact s.first.of_le (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (diagonal_counter_span X.n X.sz X.wc) _) _) _)
  have htape := s.tape
  rw [pow_add] at htape
  have hc : Fits X.wc X.clockC :=
    s.base.of_le (((Nat.le_add_left ..).trans htape).trans (Nat.le_add_right ..))
  have hm := s.ambient
  have hlog : 8 ≤ X.m.log2 := (Nat.le_log2 (by omega)).mpr hm
  have hl := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show X.low < X.m.log2 by unfold DiagonalInstance.low; omega)
  have hspace := s.space
  exact ⟨hfit, Nat.le.step (Nat.size_le.mpr (hfit.of_le
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))),
    Nat.le.step (Nat.size_le.mpr hc),
    hl.trans_le ((Nat.log2_self_le (by omega : X.m ≠ 0)).trans (s.size.trans s.inputTime)),
    s.base.of_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (Nat.le_add_right ..)),
    hspace.of_le (by omega), hspace.of_le (by omega), hspace.of_le (by omega)⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

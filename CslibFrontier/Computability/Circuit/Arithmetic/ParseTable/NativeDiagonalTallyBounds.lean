/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalTally

/-! # Resource bounds for diagonal tallies and the finite-field implementation -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM LocalGuardTail CompressorMatrix
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace TallyData

/-- A single allowance covers the two variable blocks beyond the finite-field
baseline and the additional time needed to process them. -/
structure Room {s : ℕ} (A : TallyData s) (w budget : ℕ) : Prop where
  q_le : A.q ≤ s
  one_lt : A.oneCode < s
  field_end : 2 * (A.q * A.q) + A.q ≤ A.table.length
  scalar_length : ∀ J ca addr, (A.scalars J ca addr).length ≤ s + budget
  table_length : A.table.length ≤ 2 * s * s + s + budget
  time : A.extra ≤ budget
  fits : ∀ inp : StaticRegionInput,
    Fits w (inp.cABase + s * inp.J) →
    Fits w (inp.topPtr + (packStaticRegion (A.install inp)).rawWords.length) →
    Fits w A.q →
    (∀ v ∈ (A.install inp).scalars, Fits w v) ∧ (∀ v ∈ A.table, Fits w v)

/-- The code is fixed before the prime, word width and budget are chosen. -/
@[expose] def Supplied (K : Type) [Field K] [ScalarIndex K] (branch : ∀ rA rC, TallyCode rA rC)
    (p w budget : ℕ) : Prop :=
  ∃ A : TallyData (ScalarIndex.size K), A.Valid branch w ∧ A.Room w budget ∧
    ReducesTo (ScalarIndex.scalar (K := K)) (fun t => (A.eval t : ZMod p)) (2 ^ w)

variable {p : ℕ} [Fact p.Prime]

theorem field_supplied {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (enc : K ≃ Fin (Fintype.card K)) (φ : K →ₗ[ZMod p] ZMod p) (hφ : φ 1 = 1)
    (w budget : ℕ) : Supplied K fieldCode p w budget := by
  have hp : p ≤ Fintype.card K := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (algebraMap (ZMod p) K)
      (algebraMap (ZMod p) K).injective
  let a := ScalarIndex.scalar (K := K)
  refine ⟨field enc φ a, field_valid w enc φ a (fun x => (ZMod.val_lt _).trans_le hp),
    ?_, by
      simp only [field, ZMod.natCast_zmod_val]
      exact reducesTo_linear_one φ hφ _ _⟩
  refine ⟨le_rfl, (enc 1).isLt, (CompressorFieldTally.length_tableWords enc φ).ge,
    ?_, ?_, Nat.zero_le _, ?_⟩
  · intro J ca addr
    simp only [field, List.length_ofFn]
    exact Nat.le_add_right ..
  · simp only [field, CompressorFieldTally.length_tableWords, CompressorFieldTally.tableSize,
      Nat.mul_assoc]
    exact Nat.le_add_right ..
  · intro inp _ _ hq
    constructor
    · intro x hx
      simp only [install, field, List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hq.of_le (enc (a j)).isLt.le
    · exact fun x hx => hq.of_le (CompressorFieldTally.lt_of_mem_tableWords enc φ hp x hx).le

end TallyData

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

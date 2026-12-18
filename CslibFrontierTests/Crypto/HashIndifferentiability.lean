/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Sponge and Hub Indifferentiability

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto` sponge indifferentiability:

* `witness_sponge_r4_c8_Q4`: random-transformation sponge upper bound `1 / 16 < 1` (`r = 4`,
  `c = 8`, `k = 1`, `Q = 4`), together with concrete `D := concreteSpongeRFDistinguisher` and
  `S := simSpongeRF 1 (spongeUnpad10Star 4)` (`simSpongeRF_queryBounded`).
* `witness_spongeRP_r4_c8_Q4`: random-permutation sponge upper bound `1 / 16 + 3 / 2048 < 1`
  (`r = 4`, `c = 8`, `k = 1`, `Q = 4`), together with concrete `D := concreteSpongeRPDistinguisher`
  and `S := simSpongeRP 1 (spongeUnpad10Star 4)` (`simSpongeRP_queryBounded`).
* Concrete checks for `spongePad10Star` / `spongeUnpad10Star`, `spongeDecodePos` suffix decoding
  and out-of-range rejection, and non-prefix-freeness of `spongePad10Star`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashIndifferentiability

open Cslib Cslib.Crypto Cslib.Crypto.Sponge Cslib.RandomPermutation Cslib.OracleComp

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Non-vacuous sponge indifferentiability witnesses -/

private def concreteSpongeRFDistinguisher :
    ProbOracleComp
      (IndiffSpec (List Bool) (Fin 2 → BitString 4)
        (BitString 4 × BitString 8) (BitString 4 × BitString 8))
      Bool := do
  let h ← indiffQueryH ([] : List Bool)
  let y₁ ← indiffQueryP ((0 : BitString 4), (0 : BitString 8))
  let y₂ ← indiffQueryP (y₁.1 + h 1, y₁.2)
  return decide (h 0 = y₁.1 ∧ h 1 = y₂.1)

private theorem concreteSpongeRFDistinguisher_costBounded :
    IndiffDistinguisher.CostBounded (spongeRFCost (spongePad10Star 4) 1)
      concreteSpongeRFDistinguisher 4 := by
  let spec := IndiffSpec (List Bool) (Fin 2 → BitString 4)
    (BitString 4 × BitString 8) (BitString 4 × BitString 8)
  unfold concreteSpongeRFDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : (spongePad10Star 4 []).length + 1 + (1 + (1 + 0)) ≤ 4)
  exact (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
    (.inl [])).bind fun h =>
      (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
        (.inr (0, 0))).bind fun y₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRFCost (spongePad10Star 4) 1)
          (.inr (y₁.1 + h 1, y₁.2))).bind fun _ => .pure _ 0

private def concreteSpongeRPDistinguisher :
    ProbOracleComp
      (IndiffSpec (List Bool) (Fin 2 → BitString 4)
        (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
      Bool := do
  let h ← indiffQueryH ([] : List Bool)
  let y₁ ← indiffQueryP (.forward ((0 : BitString 4), (0 : BitString 8)))
  let x₂ ← indiffQueryP (.inverse y₁)
  return decide (h 0 = y₁.1 ∧ x₂ = (0, 0))

private theorem concreteSpongeRPDistinguisher_costBounded :
    IndiffDistinguisher.CostBounded (spongeRPCost (spongePad10Star 4) 1)
      concreteSpongeRPDistinguisher 4 := by
  let spec := IndiffSpec (List Bool) (Fin 2 → BitString 4)
    (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
  unfold concreteSpongeRPDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine .mono ?_ (by decide : (spongePad10Star 4 []).length + 1 + (1 + (1 + 0)) ≤ 4)
  exact (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
    (.inl [])).bind fun h =>
      (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
        (.inr (.forward (0, 0)))).bind fun y₁ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) (spongeRPCost (spongePad10Star 4) 1)
          (.inr (.inverse y₁))).bind fun _ => .pure _ 0

/-- Concrete random-transformation sponge upper bound: Sponge RF with `pad10star`, rate `r = 4`,
capacity `c = 8` (`2^c = 256`), 2-block squeeze (`k = 1`), and budget `Q = 4` has
indifferentiability advantage at most `16 / 256 = 1 / 16 < 1`, instantiated at the concrete
distinguisher `concreteSpongeRFDistinguisher` and simulator `simSpongeRF 1 (spongeUnpad10Star 4)`
(`QueryBounded 1`). -/
theorem witness_sponge_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star 4) 1) 4) :
    (simSpongeRF (M := List Bool) (R := BitString 4) (C := BitString 8)
      1 (spongeUnpad10Star 4)).QueryBounded 1 ∧
      indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRF 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 ∧
      indiffAdvantage (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRF 1 (spongeUnpad10Star 4)) concreteSpongeRFDistinguisher ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  have h1 := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  have h2 := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1
    concreteSpongeRFDistinguisher 4 concreteSpongeRFDistinguisher_costBounded
  rw [card_bitString] at h1 h2
  norm_num at h1 h2
  exact ⟨simSpongeRF_queryBounded (M := List Bool) (R := BitString 4) (C := BitString 8)
    1 (spongeUnpad10Star 4), h1, h2, by norm_num⟩

/-- Concrete random-permutation sponge upper bound: Sponge RP over an invertible random permutation
on `BitString 4 × BitString 8` (`r = 4`, `c = 8`) with `pad10star`, 2-block squeeze (`k = 1`), and
budget `Q = 4` has indifferentiability advantage at most `1 / 16 + 3 / 2048 < 1`, instantiated at
`concreteSpongeRPDistinguisher` and simulator `simSpongeRP 1 (spongeUnpad10Star 4)`
(`QueryBounded 1`). -/
theorem witness_spongeRP_r4_c8_Q4
    (D : IndiffDistinguisher (List Bool) (Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8))
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star 4) 1) 4) :
    (simSpongeRP (M := List Bool) (R := BitString 4) (C := BitString 8)
      1 (spongeUnpad10Star 4)).QueryBounded 1 ∧
      indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRP 1 (spongeUnpad10Star 4)) D ≤ 1 / 16 + 3 / 2048 ∧
      indiffAdvantage (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
        (simSpongeRP 1 (spongeUnpad10Star 4)) concreteSpongeRPDistinguisher ≤ 1 / 16 + 3 / 2048 ∧
      ((1 : ℝ) / 16 + 3 / 2048 < 1) := by
  have h1 := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 4 hQ
  have h2 := spongeRP_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1
    concreteSpongeRPDistinguisher 4 concreteSpongeRPDistinguisher_costBounded
  rw [card_bitString, card_bitString] at h1 h2
  norm_num at h1 h2
  exact ⟨simSpongeRP_queryBounded (M := List Bool) (R := BitString 4) (C := BitString 8)
    1 (spongeUnpad10Star 4), by linarith, by linarith, by norm_num⟩

/-! ### Padding, decoding, and forward-lifting boundary checks -/

/-- `spongeUnpad10Star` inverts `spongePad10Star` on empty and multi-block bit strings, and
`spongePad10Star 4` is not prefix-free (`[true, false, false]` is a prefix of
`[true, false, false, true]` after padding). -/
example :
    spongeUnpad10Star 4 (spongePad10Star 4 []) = some [] ∧
    spongeUnpad10Star 4 (spongePad10Star 4 [true, false, true, true, false]) =
      some [true, false, true, true, false] ∧
    spongePad10Star 4 [true, false, false] <+:
      spongePad10Star 4 [true, false, false, true] := by
  refine ⟨(spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl,
    (spongeUnpad10Star_eq_some_iff (r := 4) (by decide) _ _).mpr rfl, ?_⟩
  decide

/-- `spongeDecodePos` recovers `(msg, j)` for `j ≤ k` and rejects out-of-range zero suffixes or
malformed unpadded block lists. -/
example :
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0]) =
      some ([true], ⟨1, by decide⟩) ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) (spongePad10Star 4 [true] ++ [0, 0]) = none ∧
    spongeDecodePos 1 (spongeUnpad10Star 4) ([] : List (BitString 4)) = none := by
  refine ⟨?_, ?_, ?_⟩
  · exact (spongeDecodePos_eq_some_iff (isSpongePadding_pad10star (r := 4) (by decide))
      (spongeUnpad10Star_eq_some_iff (r := 4) (by decide)) 1 _ [true] ⟨1, by decide⟩).mpr rfl
  · decide
  · decide

end CslibFrontierTests.Crypto.HashIndifferentiability

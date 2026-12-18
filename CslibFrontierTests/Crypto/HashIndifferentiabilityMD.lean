/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Merkle–Damgård Indifferentiability

Concrete non-vacuity and boundary witnesses for `Cslib.Crypto` Merkle–Damgård indifferentiability:

* `witness_plainMD_attack_b8_n8`: universal plain MD lower bound plus concrete instances of both
  the distinguisher (`mdIndiffLenExtDistinguisher`, certified by
  `mdIndiffLenExtDistinguisher_isQueryBounded` and `mdIndiffLenExtDistinguisher_costBounded`) and
  a `1`-query simulator `concreteLenExtSim` (`1 - 11 / 256 > 1 / 2`).
* `witness_prefixFreeMD_stopBit_b8_n8_Q4`: concrete prefix-free MD upper bound (`1 / 16 < 1`)
  for `D := concreteStopBitDistinguisher` and `S := simPrefixFreeMD 0 stopBitDecode` (certified by
  `simPrefixFreeMD_queryBounded`).
* Concrete `stopBitDecode` malformed-input check.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HashIndifferentiabilityMD

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.OracleComp

/-! ### Non-vacuous indifferentiability witnesses with concrete D and S -/

private def concreteLenExtSim :
    IndiffSimulator (List (BitString 8)) (BitString 8)
      (BitString 8 × BitString 8) (BitString 8) where
  State := Unit
  init := ()
  sim p _ := do
    let y ← ProbOracleComp.query (spec := fun _ : List (BitString 8) => BitString 8) [p.2]
    pure (y, ())

private theorem concreteLenExtSim_queryBounded : concreteLenExtSim.QueryBounded 10 := by
  intro p _
  refine ((ProbOracleComp.isCostBounded_query _ [p.2]).bind fun y => .pure (y, ()) 0).mono ?_
  decide

/-- Concrete plain Merkle–Damgård lower bound: on 8-bit blocks and 8-bit chaining values
(`|B| = |H| = 256`), every `10`-query simulator suffers advantage at least `1 - 11 / 256 > 1 / 2`
against `mdIndiffLenExtDistinguisher`, realized concretely by `concreteLenExtSim` and budgets
`IsQueryBounded 3` / `CostBounded _ 4`. -/
theorem witness_plainMD_attack_b8_n8
    (S : IndiffSimulator (List (BitString 8)) (BitString 8)
      (BitString 8 × BitString 8) (BitString 8))
    (hS : ∀ h₁ : BitString 8, ProbOracleComp.IsQueryBounded (S.sim (h₁, 0) S.init) 10) :
    (1 : ℝ) - 11 / 256 ≤
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) S
          (mdIndiffLenExtDistinguisher (0 : BitString 8)) ∧
      (1 : ℝ) / 2 <
        indiffAdvantage (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
          concreteLenExtSim (mdIndiffLenExtDistinguisher (0 : BitString 8)) ∧
      ProbOracleComp.IsQueryBounded
        (mdIndiffLenExtDistinguisher (H := BitString 8) (0 : BitString 8)) 3 ∧
      IndiffDistinguisher.CostBounded (fun | .inl ms => ms.length | .inr _ => 1)
        (mdIndiffLenExtDistinguisher (H := BitString 8) (0 : BitString 8)) 4 := by
  have h1 := le_indiffAdvantage_mdIter (0 : BitString 8) (0 : BitString 8) S 10 hS
  have h2 := le_indiffAdvantage_mdIter (0 : BitString 8) (0 : BitString 8)
    concreteLenExtSim 10 fun h₁ => concreteLenExtSim_queryBounded (h₁, 0) concreteLenExtSim.init
  rw [BitString.card] at h1 h2
  norm_num at h1 h2
  refine ⟨by linarith, by linarith,
    mdIndiffLenExtDistinguisher_isQueryBounded (H := BitString 8) (0 : BitString 8), ?_⟩
  exact (mdIndiffLenExtDistinguisher_costBounded (H := BitString 8) (0 : BitString 8)).of_le
    fun q => by rcases q with _ | (ms | p) <;> rfl

private def concreteStopBitDistinguisher :
    ProbOracleComp (IndiffSpec {m : List (BitString 7) // m ≠ []} (BitString 8)
      (BitString 8 × BitString 8) (BitString 8)) Bool := do
  let h ← indiffQueryH ⟨[(0 : BitString 7), 1], by decide⟩
  let y₁ ← indiffQueryP (0, Fin.snoc (0 : BitString 7) false)
  let y₂ ← indiffQueryP (y₁, Fin.snoc (1 : BitString 7) true)
  return decide (h = y₂)

private theorem concreteStopBitDistinguisher_budgets :
    IndiffDistinguisher.CostBounded mdIndiffCountH concreteStopBitDistinguisher 1 ∧
      ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe 2) concreteStopBitDistinguisher ∧
      IndiffDistinguisher.CostBounded mdIndiffCountP concreteStopBitDistinguisher 2 := by
  let spec := IndiffSpec {m : List (BitString 7) // m ≠ []} (BitString 8)
    (BitString 8 × BitString 8) (BitString 8)
  unfold concreteStopBitDistinguisher indiffQueryH indiffQueryP IndiffDistinguisher.CostBounded
  refine ⟨?_, ?_, ?_⟩
  · refine .mono ?_ (by decide : 1 + (0 + (0 + 0)) ≤ 1)
    exact (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountH
      (.inl ⟨[(0 : BitString 7), 1], by decide⟩)).bind fun _ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountH
          (.inr (0, Fin.snoc (0 : BitString 7) false))).bind fun y₁ =>
          (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountH
            (.inr (y₁, Fin.snoc (1 : BitString 7) true))).bind fun _ => .pure _ 0
  · refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (spec := spec)
      (by simp [mdIndiffPayloadLenLe])) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (spec := spec)
      (by simp [mdIndiffPayloadLenLe])) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query (spec := spec)
      (by simp [mdIndiffPayloadLenLe])) fun _ => OracleComp.QueriesSatisfy.pure _
  · refine .mono ?_ (by decide : 0 + (1 + (1 + 0)) ≤ 2)
    exact (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountP
      (.inl ⟨[(0 : BitString 7), 1], by decide⟩)).bind fun _ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountP
          (.inr (0, Fin.snoc (0 : BitString 7) false))).bind fun y₁ =>
          (ProbOracleComp.isCostBounded_query (spec := spec) mdIndiffCountP
            (.inr (y₁, Fin.snoc (1 : BitString 7) true))).bind fun _ => .pure _ 0

/-- Concrete prefix-free Merkle–Damgård upper bound: with `stopBitEncode` on 7-bit payload blocks
(8-bit encoded blocks), 8-bit chaining values (`|H| = 256`), and budget `qH = 1`, `L = 2`,
`qF = 2` (`Q = 4`), `simPrefixFreeMD 0 stopBitDecode` satisfies `QueryBounded 1` and
`concreteStopBitDistinguisher` has advantage `≤ 1 / 16 < 1`. -/
theorem witness_prefixFreeMD_stopBit_b8_n8_Q4 :
    (simPrefixFreeMD (0 : BitString 8) (stopBitDecode (n := 7))).QueryBounded 1 ∧
      indiffAdvantage
        (prefixFreeMDConstruction (0 : BitString 8)
          (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8))
        (simPrefixFreeMD (0 : BitString 8) (stopBitDecode (n := 7)))
        concreteStopBitDistinguisher ≤ 1 / 16 ∧
      ((1 : ℝ) / 16 < 1) := by
  obtain ⟨hH, hLen, hF⟩ := concreteStopBitDistinguisher_budgets
  have h := indiffAdvantage_prefixFreeMD_stopBitEncode_le (n := 7) (0 : BitString 8)
    concreteStopBitDistinguisher 1 2 2 hH hLen hF
  rw [BitString.card] at h
  norm_num at h
  exact ⟨simPrefixFreeMD_queryBounded (0 : BitString 8) (stopBitDecode (n := 7)), h, by norm_num⟩

/-! ### Stop-bit decoder malformed-input check -/

/-- Malformed inputs to `stopBitDecode` (empty list, non-terminal `false` in single block, or
premature `true` in non-final block) return `none`. -/
example :
    stopBitDecode (n := 7) [] = none ∧
    stopBitDecode [Fin.snoc (0 : BitString 7) false] = none ∧
    stopBitDecode [Fin.snoc (0 : BitString 7) true, Fin.snoc (1 : BitString 7) true] = none := by
  refine ⟨rfl, ?_, ?_⟩
  · decide
  · decide

end CslibFrontierTests.Crypto.HashIndifferentiabilityMD

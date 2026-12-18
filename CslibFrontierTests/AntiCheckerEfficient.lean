/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.RandomFunction
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.MCSP.AntiChecker.Efficient
import CslibFrontier.Computability.MCSP.AntiChecker.Generator
import CslibFrontier.Computability.MCSP.AntiChecker.Oracle.PolyTime
import CslibFrontier.Computability.MCSP.Magnification.AntiChecker

/-!
# Tests for efficient anti-checkers, anti-checker oracles, and the generator

Covers OPS Lemma 4.1, Gap-MCSP oracle circuits, contradictory vs. empty oracle queries, and the
anti-checker generator under `P/poly` and empty oracles.
-/

namespace CslibFrontierTests.AntiCheckerEfficient

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.MCSP.AntiChecker
  Cslib.Complexity Turing.MultiTapeTM Filter

-- OPS Lemma 4.1 at `β = 1 / 100`: for all large `n`, a circuit with `2 ^ (n + k n / 100)` gates
-- outputs `⌊2 ^ (n / 10)⌋₊` strings that catch every small circuit on a hard function.
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ C : Circuit signature (2 ^ n) (⌊(2 : ℝ) ^ (10 * (1 / 100 : ℝ) * n)⌋₊ * n),
        (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + k * (1 / 100 : ℝ) * n) ∧
        ∀ f : BooleanFunction n,
          ⌊(2 : ℝ) ^ ((1 / 100 : ℝ) * n)⌋₊ < complexity interpretation (single f) →
          IsAntiChecker (computableFunctions n ⌊(2 : ℝ) ^ ((1 / 100 : ℝ) * n) / (10 * n)⌋₊) f
            (Set.range fun i =>
              BitString.block (C.eval interpretation (MCSP.truthTable n f)) i) := by
  obtain ⟨k, hk⟩ := exists_antiChecker_circuit_of_NP_subset_PPoly hNP
  exact ⟨k, hk _ (by norm_num)⟩

-- One extra output block exercises padding, retaining correctness for the same circuit.
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c : ℕ, ∀ n s : ℕ, 0 < n →
      ∃ C : Circuit signature (2 ^ n) ((antiCheckerRounds n s + 1) * n),
        C.size ≤ 2 ^ n * c * (n + s + 1) ^ c ∧
        ∀ f : BooleanFunction n, n * s + complexity interpretation (single (strictMajority n)) <
            complexity interpretation (single f) →
          IsAntiChecker (computableFunctions n s) f
            (Set.range fun i =>
              BitString.block (C.eval interpretation (MCSP.truthTable n f)) i) := by
  obtain ⟨c, hc⟩ := exists_antiChecker_circuit_le_of_NP_subset_PPoly hNP
  exact ⟨c, fun n s hn => hc n s (antiCheckerRounds n s + 1) hn (Nat.le_succ _)⟩

-- Gap-MCSP oracle circuits at `n = 1` with thresholds `1` and `9`, the least `s₂` the gap allows:
-- the circuit accepts the truth table of a constant function, which has one gate. At `n = 1` every
-- function has fewer than `9` gates, so this checks only the accepting side.
example : ∃ E : Circuit oracleSignature (2 ^ 1) 1,
    E.size ≤ 5000 * 2 ^ 1 * 9 ^ 5 ∧
    E.eval (oracleInterpretation antiCheckerOracle) (MCSP.truthTable 1 fun _ => false) 0 =
      true := by
  obtain ⟨E, hsize, -, -, -, hyes, -⟩ :=
    exists_oracleCircuit_gapMCSP (s₁ := fun _ => 1) (s₂ := fun _ => 9) (n := 1) (by norm_num)
  refine ⟨E, hsize, hyes _ ?_⟩
  rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, complexity_const]

-- The thresholds of OPS Lemma 4.1 meet the gap condition for all large `n`, so
-- `Gap-MCSP[⌊2 ^ (β n) / 10 n⌋₊, ⌊2 ^ (β n)⌋₊]` has the oracle circuits for all large `n`.
example {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Circuit oracleSignature (2 ^ n) 1,
      E.size ≤ 5000 * 2 ^ n * ⌊(2 : ℝ) ^ (β * n)⌋₊ ^ 5 ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.yesSet (fun n => ⌊(2 : ℝ) ^ (β * n) / (10 * n)⌋₊) →
        E.eval (oracleInterpretation antiCheckerOracle) T 0 = true) ∧
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.noSet (fun n => ⌊(2 : ℝ) ^ (β * n)⌋₊) →
        E.eval (oracleInterpretation antiCheckerOracle) T 0 = false) := by
  filter_upwards [eventually_mul_floor_div_add_le_floor hβ] with n hn
  obtain ⟨E, hsize, -, -, -, hyes, hno⟩ :=
    exists_oracleCircuit_gapMCSP (s₁ := fun n => ⌊(2 : ℝ) ^ (β * n) / (10 * n)⌋₊)
      (s₂ := fun n => ⌊(2 : ℝ) ^ (β * n)⌋₊) hn
  exact ⟨E, hsize, hyes, hno⟩

-- Both sides are inhabited at n = 400, β = 1/10. The no-instance comes from the
-- average-case lower bound, independently of the oracle circuit construction.
example :
    ∃ E : Circuit oracleSignature (2 ^ 400) 1, ∃ Y N : BitString (2 ^ 400),
      List.ofFn Y ∈ GapMCSP.yesSet (fun _ => 2 ^ 40 / 4000) ∧
      List.ofFn N ∈ GapMCSP.noSet (fun _ => 2 ^ 40) ∧
      E.eval (oracleInterpretation antiCheckerOracle) Y 0 = true ∧
      E.eval (oracleInterpretation antiCheckerOracle) N 0 = false := by
  -- Keep the truth-table arity symbolic during the self-agreement argument.
  generalize hn : (400 : ℕ) = n
  obtain ⟨f, S, hS, hf⟩ := exists_forall_complexity_le_card_agree_lt (n := n) hn.le
  have hS_pow : (2 ^ 40 : ℝ) ≤ S := by
    rw [show (n : ℝ) / 10 = (40 : ℕ) by rw [← hn]; norm_num, Real.rpow_natCast] at hS
    exact hS
  have hS_nat : 2 ^ 40 ≤ S := by exact_mod_cast hS_pow
  have hN : List.ofFn (MCSP.truthTable n f) ∈ GapMCSP.noSet (fun _ => 2 ^ 40) := by
    rw [GapMCSP.ofFn_mem_noSet_iff, Equiv.symm_apply_apply]
    apply lt_of_not_ge
    intro hle
    have h := hf f (hle.trans hS_nat)
    have hall : (Finset.univ.filter fun x => f x = f x).card = 2 ^ n := by
      simp [BitString]
    rw [hall, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)] at h
    have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast (by omega : 2 ≤ S)
    have hi : 1 / (S : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hS2
    linarith only [h, hi]
  have hY : List.ofFn (MCSP.truthTable n fun _ => false) ∈
      GapMCSP.yesSet (fun _ => 2 ^ 40 / 4000) := by
    rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, complexity_const]
    decide
  obtain ⟨E, -, -, -, -, hyes, hno⟩ := exists_oracleCircuit_gapMCSP
    (n := n) (s₁ := fun _ => 2 ^ 40 / 4000) (s₂ := fun _ => 2 ^ 40) (by subst n; decide)
  exact ⟨E, _, _, hY, hN, hyes _ hY, hno _ hN⟩

section OracleAndGenerator

-- Contradictory samples at one input are a yes-query at power `1` and threshold `0`.
example (n s : ℕ) (x : BitString n) :
    encQuery (Query.ofSamples n s 1 0 [(x, false), (x, true)]) ∈ antiCheckerOracle := by
  by_contra h
  obtain ⟨g, -, hg⟩ := encQuery_ofSamples_one_zero_notMem_antiCheckerOracle_iff.1 h
  have h0 := hg (x, false) (by simp)
  have h1 := hg (x, true) (by simp)
  simp_all

-- No samples are a no-query at power `1` and threshold `0` for circuits with one gate.
example (n : ℕ) : encQuery (Query.ofSamples n 1 1 0 []) ∉ antiCheckerOracle :=
  encQuery_ofSamples_one_zero_notMem_antiCheckerOracle_iff.2
    ⟨fun _ => true, mem_computableFunctions_iff_complexity_le.2 (complexity_const true).le,
      by simp⟩

-- One P/poly oracle serves both roles simultaneously, across all powers and input sizes.
open scoped Classical in
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ O ∈ PPoly,
      (∀ n s ℓ : ℕ, 0 < ℓ →
        IsThresholdOracle (validCertificates n s) (certificateFunction n s) ℓ
          (fun P u => decide (encQuery (Query.ofSamples n s ℓ u P) ∈ O))) ∧
      ∀ n s : ℕ, 0 < n → ∀ f : BooleanFunction n,
        n * s + complexity interpretation (single (strictMajority n)) <
            complexity interpretation (single f) →
          IsAntiChecker (computableFunctions n s) f
            {x | x ∈ (samplesOf ((generator n s (antiCheckerPower n s) (antiCheckerRounds n s)).eval
              (oracleInterpretation O) (MCSP.truthTable n f))).map Prod.fst} := by
  obtain ⟨O, hO, h⟩ := exists_mem_PPoly_agrees_antiCheckerOracle hNP
  refine ⟨O, hO, fun n s ℓ hℓ => isThresholdOracle_of_eq_true_iff hℓ fun P u => ?_,
    fun n s hn f hf => isAntiChecker_samplesOf_generator hn h hf⟩
  rw [decide_eq_true_iff]
  exact h _

-- A query with one sample on three inputs has `2 (3 + 2 + 4 + 5) + 4 + (4 · 3 + 5) = 49` bits.
example (P : List (BitString 3 × Bool)) (hP : P.length = 1) :
    (encQuery (Query.ofSamples 3 2 4 5 P)).length = 49 := by
  rw [length_encQuery_ofSamples, hP]

-- Under the empty oracle no query is accepted, so one round picks the default input.
example (n s ℓ : ℕ) (f : BooleanFunction n) :
    samplesOf ((generator n s ℓ 1).eval (oracleInterpretation 0) (MCSP.truthTable n f)) =
      [(default, f default)] := by
  have hnone : ∀ P u, queryOracle (0 : Language Bool) n s ℓ P u = false := fun P u => by
    rw [Bool.eq_false_iff, ne_eq, queryOracle_eq_true_iff]
    exact Language.notMem_zero _
  have hfind : (BitString.enum n).find? (fun _ => false) = none := List.find?_eq_none.2 (by simp)
  rw [samplesOf_eval_generator]
  simp [greedy, AntiChecker.step, AntiChecker.select, hnone, hfind]

example (s ℓ : ℕ) : (generator 1 s ℓ 2).size = 36 ∧
    (generator 1 s ℓ 2).program.cost OracleOp.queryWeight = 4 := by
  constructor <;> norm_num [size_generator, cost_generator]

/-- Non-vacuity of the Gap-MCSP locality bound at `s₁ n = n`, `n = 100`: each oracle gate reads
strictly fewer than `2 ^ 100` bits. -/
example : ∃ E : Circuit oracleSignature (2 ^ 100) 1,
    E.FanInAtMost (5000 * (100 * 100 + 2 + 2 * 100 * (100 + 2)) ^ 5) ∧
    5000 * (100 * 100 + 2 + 2 * 100 * (100 + 2)) ^ 5 < 2 ^ 100 ∧
    (∀ T : BitString (2 ^ 100), List.ofFn T ∈ GapMCSP.yesSet id →
      E.eval (oracleInterpretation antiCheckerOracle) T 0 = true) ∧
    (∀ T : BitString (2 ^ 100),
      List.ofFn T ∈ GapMCSP.noSet (fun n => n * n + 2 + 2 * n * (n + 2)) →
      E.eval (oracleInterpretation antiCheckerOracle) T 0 = false) := by
  obtain ⟨E, -, -, hfan, -, hyes, hno⟩ := exists_oracleCircuit_gapMCSP (n := 100)
    (s₁ := id) (s₂ := fun n => n * n + 2 + 2 * n * (n + 2)) le_rfl
  exact ⟨E, hfan, by norm_num, hyes, hno⟩

end OracleAndGenerator

end CslibFrontierTests.AntiCheckerEfficient

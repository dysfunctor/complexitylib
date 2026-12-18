/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Combinatorics.Sunflower.Closure
import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import CslibFrontier.Computability.Circuit.Monotone.Clique.LogarithmicPetals

/-! # Monotone clique lower-bound closure and parameter tests -/

namespace CslibFrontierTests.MonotoneCliqueClosure

open Cslib.BitString.Graph
open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.Logic.PL

/-- Two singletons form an implication-minimal family for `3`. -/
example : IsImplicationMinimal 3 ({{0}, {1}} : Finset (Finset (Fin 2))) := by
  unfold IsImplicationMinimal ImpliedBy
  decide

/-- The family bound is attained: `2 = (3 - 1) ^ 1` sets of one element. -/
example : ({{0}, {1}} : Finset (Finset (Fin 2))).card = (3 - 1) ^ 1 := by decide

/-- For `2` implying sets, the two singletons imply their intersection `∅`, so they are not
implication-minimal. -/
example : ¬IsImplicationMinimal 2 ({{0}, {1}} : Finset (Finset (Fin 2))) := by
  unfold IsImplicationMinimal ImpliedBy
  decide

/-- An implication-minimal family for `2` has at most one member. -/
example {F : Finset (Finset (Fin 5))} (hF : IsImplicationMinimal 2 F) : F.card ≤ 1 := by
  simpa using card_le_pow_of_isImplicationMinimal le_rfl (k := 5) (fun W _ => W.card_le_univ.trans
    (by simp)) hF

/-- For `r ≤ 1`, implication reduces to upward closure and the empty family implies nothing. -/
example :
    ¬ImpliedBy 1 ({{1, 2}} : Finset (Finset ℕ)) ∅ ∧
    ¬ImpliedBy 0 (∅ : Finset (Finset ℕ)) ∅ ∧
    IsImplicationMinimal 1 ({{1}} : Finset (Finset ℕ)) ∧
    ImplicationClosure.IsClosed 0 ({{0}} : Finset (Finset ℕ)) ∅ := by
  refine ⟨?_, not_impliedBy_empty, ?_, ImplicationClosure.isClosed_empty⟩
  · rw [impliedBy_iff_of_le_one le_rfl]
    decide
  · intro W hW U hUW hU
    rw [Finset.mem_singleton] at hW
    subst hW
    obtain ⟨V, hV, hVU⟩ := (impliedBy_iff_of_le_one le_rfl).1 hU
    rw [Finset.mem_singleton] at hV
    subst hV
    exact hUW.not_superset hVU

/-- `n = 2 ^ 21` is below `513 ^ 4`, the vertex count the Razborov bound needs. -/
example : 2 ^ 21 < 513 ^ 4 := by norm_num

/-- **The `2 ^ l` bound instantiated** at `l = 16`, `k = 513` and `n = 2 ^ 21`, on an actual
monotone circuit computing `513`-clique. -/
example : (∃ C : Circuit Monotone.signature (edgeCount (2 ^ 21)) 1,
    C.Computes Monotone.interpretation (single (clique (2 ^ 21) 513))) ∧
    ∀ C : Circuit Monotone.signature (edgeCount (2 ^ 21)) 1,
      C.Computes Monotone.interpretation (single (clique (2 ^ 21) 513)) →
      2 ^ 16 < C.size := by
  obtain ⟨C, hC⟩ := Monotone.exists_computes_clique (2 ^ 21) 513
  refine ⟨⟨C, hC⟩, fun D hD => ?_⟩
  refine Monotone.two_pow_lt_size_of_computes_clique (by norm_num) (by norm_num) ?_ hD
  rw [Nat.log_pow (by norm_num)]
  norm_num

/-- **Fewer colours than `k - 1`**: on `2 ^ 21` vertices, every resolution refutation of
`Clique_{n,600} ∧ Color_{n,512}` has more than `2 ^ 16 / 2` lines. -/
example {s : ℕ} (h : (CNF.cliqueColoring (2 ^ 21) 600 512).RefutableInSize s) :
    2 ^ 16 < 2 * s := by
  refine CNF.two_pow_lt_two_mul_of_refutableInSize_cliqueColoring (by norm_num) (by norm_num)
    (by norm_num) ?_ h
  rw [Nat.log_pow (by norm_num)]
  norm_num

/-- `⌊√(2 ^ 40)⌋ = 2 ^ 20`. -/
private theorem sqrt_two_pow_forty : (2 ^ 40 : ℕ).sqrt = 2 ^ 20 := by
  rw [show (2 : ℕ) ^ 40 = (2 ^ 20) ^ 2 by norm_num]
  exact Nat.sqrt_eq' _

/-- `⌊√(2 ^ 20)⌋ = 2 ^ 10`. -/
private theorem sqrt_two_pow_twenty : (2 ^ 20 : ℕ).sqrt = 2 ^ 10 := by
  rw [show (2 : ℕ) ^ 20 = (2 ^ 10) ^ 2 by norm_num]
  exact Nat.sqrt_eq' _

/-- **The `n^{1/4}` resolution bound instantiated** at `n = 2 ^ 40` and `k = ⌊√n⌋ + 1`: the
clique–colouring formula is refutable, and every refutation has more than `2 ^ 512 / 2` lines. -/
example : (∃ s, (CNF.cliqueColoring (2 ^ 40) (2 ^ 20 + 1) (2 ^ 20)).RefutableInSize s) ∧
    ∀ s, (CNF.cliqueColoring (2 ^ 40) (2 ^ 20 + 1) (2 ^ 20)).RefutableInSize s →
      2 ^ 512 < 2 * s := by
  refine ⟨CNF.exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (by norm_num)), fun s h => ?_⟩
  have := CNF.two_pow_lt_two_mul_of_refutableInSize_cliqueColoring_of_sqrt_lt (n := 2 ^ 40)
    (k := 2 ^ 20 + 1) le_rfl (by rw [sqrt_two_pow_forty]; norm_num)
    (by rw [sqrt_two_pow_forty]; norm_num) h
  rwa [sqrt_two_pow_forty, sqrt_two_pow_twenty, show (2 ^ 10 / 2 : ℕ) = 512 by norm_num] at this

end CslibFrontierTests.MonotoneCliqueClosure

namespace CslibFrontierTests.MonotoneCliqueParameters

open Cslib.BitString.Graph
open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.Circuits.Monotone

/-- A real monotone implementation exists, and the stronger bound applies to it. -/
example : (∃ C : Circuit signature (edgeCount (262145 ^ 4)) 1,
    C.Computes interpretation (single (clique (262145 ^ 4) 262145))) ∧
    ∀ C : Circuit signature (edgeCount (262145 ^ 4)) 1,
      C.Computes interpretation (single (clique (262145 ^ 4) 262145)) →
      2 ^ 2048 < C.size := by
  obtain ⟨C, hC⟩ := exists_computes_clique (262145 ^ 4) 262145
  refine ⟨⟨C, hC⟩, fun D hD => ?_⟩
  have hbound := two_pow_mul_two_pow_lt_size_of_computes_clique (t := 8)
    (by norm_num) (by norm_num) (by rfl) hD
  simpa only [show (8 : ℕ) * 2 ^ 8 = 2048 by norm_num] using hbound

private abbrev widerVertexCount : ℕ := 1024 * 8 ^ 2 * 256 ^ 4 * 262145

/-- This vertex count is outside the old fourth-power range. -/
example : widerVertexCount < 262145 ^ 4 := by norm_num [widerVertexCount]

/-- The new range yields a finite circuit complexity above `64 ^ 256`, rather than a bound
that holds only because no monotone circuit computes the function. -/
example : ecomplexity interpretation (single (clique widerVertexCount 262145)) ≠ ⊤ ∧
    ((64 ^ 256 : ℕ) : ℕ∞) <
      ecomplexity interpretation (single (clique widerVertexCount 262145)) := by
  refine ⟨ecomplexity_clique_ne_top _ _, ?_⟩
  have hbound := sixtyFour_pow_two_pow_lt_ecomplexity_clique
    (n := widerVertexCount) (k := 262145) (t := 8)
    (by norm_num) (by norm_num) (by norm_num [widerVertexCount])
  simpa only [show (2 : ℕ) ^ 8 = 256 by norm_num] using hbound

end CslibFrontierTests.MonotoneCliqueParameters

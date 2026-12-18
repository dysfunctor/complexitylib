/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.MatchingDepth
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# Verification tests for Raz–Wigderson matching monotone depth and formula lower bounds

Checks non-vacuity and boundary behavior of general-graph `perfectMatching`, `kMatching`, and
`bipartiteKMatching` on small graphs, pairs existence of monotone formulas with concrete
exponential lower bounds (`n = 2 ^ 20`), and exercises monotone circuit depth bounds at concrete
even and odd vertex counts.
-/

namespace CslibFrontierTests.MatchingDepth

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Monotone Cslib.Complexity

/-! ### Non-vacuity and boundary witnesses on small graphs -/

/-- The empty graph on `0` vertices has a perfect matching. -/
example : perfectMatching 0 (fun _ => false) = true := by
  rw [perfectMatching_eq_true_iff]
  exact ⟨⊥, fun v => v.elim0, fun v => v.elim0⟩

/-- Every complete graph on `2` vertices has a perfect matching, while the empty graph on `2`
vertices does not. -/
example : perfectMatching 2 (fun _ => true) = true := by
  rw [perfectMatching_eq_true_iff]
  refine ⟨⊤, fun v _ => ?_, fun _ => trivial⟩
  fin_cases v
  · exact ⟨1, by simp [graph_true], fun w hw => by fin_cases w <;> simp_all [graph_true]⟩
  · exact ⟨0, by simp [graph_true], fun w hw => by fin_cases w <;> simp_all [graph_true]⟩

example : perfectMatching 2 (fun _ => false) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨M, hM, hspan⟩ := (perfectMatching_eq_true_iff _).mp h
  obtain ⟨w, hvw, -⟩ := hM (hspan 0)
  have hadj := M.adj_sub hvw
  simp [graph_false] at hadj

/-- No graph on `3` vertices has a perfect matching, yet `K_3` has a `1`-matching and no
`2`-matching. -/
example : perfectMatching 3 (fun _ => true) = false :=
  perfectMatching_eq_false_of_odd ⟨1, rfl⟩ _

example : kMatching 3 1 (fun _ => true) = true := by
  rw [kMatching_eq_true_iff, Matching.hasMatchingOfSize_iff_exists_edgeFinset]
  refine ⟨{s((0 : Fin 3), (1 : Fin 3))}, by simp, ?_, by simp⟩
  intro e he
  simp only [Finset.mem_singleton] at he
  subst he
  simp [graph_true]

example : kMatching 3 2 (fun _ => true) = false :=
  kMatching_eq_false_of_lt (by omega) _

/-- `bipartiteKMatching 2 1` accepts a single edge in `K_{2,2}` and rejects the empty graph. -/
example : bipartiteKMatching 2 1 (fun _ => true) = true := by
  decide

example : bipartiteKMatching 2 1 (fun _ => false) = false := by
  decide

/-! ### Paired non-vacuity and concrete numerical bounds -/

/-- Paired non-vacuity at `n = 2 ^ 20`: there exists a monotone formula computing
`perfectMatching (2 * 2 ^ 20)`, and every such formula has more than `2 ^ 31` leaves and at least
`2 ^ 31` gates. -/
example :
    (∃ F : Formula signature (edgeCount (2 * 2 ^ 20)),
      F.Computes interpretation (perfectMatching (2 * 2 ^ 20))) ∧
    ∀ F : Formula signature (edgeCount (2 * 2 ^ 20)),
      F.Computes interpretation (perfectMatching (2 * 2 ^ 20)) →
      2 ^ 31 < F.leafSize ∧ 2 ^ 31 ≤ F.size := by
  obtain ⟨F, hF⟩ := exists_computes_of_monotone (monotone_perfectMatching (2 * 2 ^ 20))
  refine ⟨⟨F, hF⟩, fun G hG => ?_⟩
  exact ⟨two_pow_lt_leafSize_perfectMatching (n := 2 ^ 20) (by decide) hG,
    two_pow_le_size_perfectMatching (n := 2 ^ 20) (by decide) hG⟩

/-- At `n = 2 ^ 16` (`131,072` vertices), every monotone circuit for general-graph perfect matching
has depth at least `6`. -/
example (C : Circuit signature (edgeCount (2 * 2 ^ 16)) 1)
    (hC : C.Computes interpretation (single (perfectMatching (2 * 2 ^ 16)))) :
    6 ≤ C.depth := by
  have h := le_mul_depth_circuit_perfectMatching_add (2 ^ 16) C hC
  omega

/-- At `N = 2 * 2 ^ 16 + 1` (odd vertex count) and `k = 2 ^ 16`, every monotone circuit for
general-graph `k`-matching has depth at least `6`. -/
example (C : Circuit signature (edgeCount (2 * 2 ^ 16 + 1)) 1)
    (hC : C.Computes interpretation (single (kMatching (2 * 2 ^ 16 + 1) (2 ^ 16)))) :
    6 ≤ C.depth := by
  have h := le_mul_depth_circuit_kMatching_add (by omega) C hC
  omega

/-- Paired non-vacuity for `bipartitePerfectMatching (2 ^ 20)`: a monotone formula exists,
and each such formula has more than `2 ^ 31` leaves. -/
example :
    (∃ F : Formula signature (2 ^ 20 * 2 ^ 20),
      F.Computes interpretation (bipartitePerfectMatching (2 ^ 20))) ∧
    ∀ F : Formula signature (2 ^ 20 * 2 ^ 20),
      F.Computes interpretation (bipartitePerfectMatching (2 ^ 20)) →
      2 ^ 31 < F.leafSize := by
  obtain ⟨F, hF⟩ := exists_computes_of_monotone (monotone_bipartitePerfectMatching (n := 2 ^ 20))
  refine ⟨⟨F, hF⟩, fun G hG => ?_⟩
  exact two_pow_lt_leafSize_bipartitePerfectMatching (n := 2 ^ 20) (by decide) hG

end CslibFrontierTests.MatchingDepth

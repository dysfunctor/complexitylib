/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Circuit.Formula
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity

/-!
# Tests: monotone depth and formula size of undirected st-connectivity

On three vertices, the graph with the single edge `{0, 2}` connects `0` to `2` and the graph with
no edges does not. A vertex is always reachable from itself, by a formula of depth zero, so the
bound needs distinct vertices. Monotone formulas exist for every pair of vertices. For distinct
vertices among `2 ^ 1000` the monotone formula depth is at least `7781`, a monotone circuit
computing the function exists and has depth at least `7781`, and a monotone formula computing it
exists and has at least `2 ^ 1944` leaves.
-/

namespace CslibFrontierTests.MonotoneSTConnectivity

open Cslib Cslib.Circuits Cslib.Circuits.Monotone Cslib.BitString.Graph

/-- The single edge `{0, 2}` makes `2` reachable from `0`. -/
example : stConnectivity (0 : Fin 3) 2 (ofGraph (SimpleGraph.edge 0 2)) = true := by
  rw [stConnectivity_eq_true, graph_ofGraph]
  exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.edge_adj])

/-- Without edges it is not. -/
example : stConnectivity (0 : Fin 3) 2 (ofGraph ⊥) = false := by
  rw [Bool.eq_false_iff, Ne, stConnectivity_eq_true, graph_ofGraph, SimpleGraph.reachable_bot]
  decide

/-- With `s = t` the function is constantly `true`, so its monotone formula depth is zero: the
bound needs `s ≠ t`. -/
example {N : ℕ} (s : Fin N) : eformulaDepth (stConnectivity s s) = 0 := by
  have h : (const true : Formula Monotone.signature (edgeCount N)).Computes interpretation
      (stConnectivity s s) := fun x => by
    rw [eval_const]
    exact (stConnectivity_eq_true.2 (.refl _)).symm
  exact nonpos_iff_eq_zero.1 ((Formula.minDepthWith_le h).trans (by simp))

/-- Every pair of vertices has a monotone formula for st-connectivity, so the depth bounded below
by the headline is finite. -/
example {N : ℕ} (s t : Fin N) : eformulaDepth (stConnectivity s t) ≠ ⊤ :=
  eformulaDepth_ne_top_iff.2 (monotone_stConnectivity s t)

-- `omega` evaluates `2 ^ 1000`, beyond the default `exponentiation.threshold` of `256`.
set_option exponentiation.threshold 1024 in
/-- There are distinct vertices among `2 ^ 1000`, so the two instances below are not empty. -/
example : ∃ s t : Fin (2 ^ 1000), s ≠ t :=
  Fintype.exists_pair_of_one_lt_card
    (by rw [Fintype.card_fin]; exact Nat.one_lt_two_pow (by omega))

/-- **The bound instantiated** on `2 ^ 1000` vertices: `1000 ² ≤ 128 d + 4096` forces
`7781 ≤ d`. -/
example {s t : Fin (2 ^ 1000)} (hst : s ≠ t) :
    (7781 : ℕ∞) ≤ eformulaDepth (stConnectivity s t) := by
  have h := sq_log_le_mul_eformulaDepth_stConnectivity_add hst
  rw [Nat.log_pow one_lt_two] at h
  cases hd : eformulaDepth (stConnectivity s t) using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    rw [hd] at h
    have : 1000 ^ 2 ≤ 2 ^ 7 * d + 2 ^ 12 := by exact_mod_cast h
    exact_mod_cast (by omega : 7781 ≤ d)

/-- **The circuit bound instantiated** on an actual monotone circuit, the formula of
`Cslib.Circuits.Monotone.exists_computes_of_monotone`. -/
example {s t : Fin (2 ^ 1000)} (hst : s ≠ t) :
    (∃ C : Circuit Monotone.signature (edgeCount (2 ^ 1000)) 1,
      C.Computes interpretation (single (stConnectivity s t))) ∧
      ∀ C : Circuit Monotone.signature (edgeCount (2 ^ 1000)) 1,
        C.Computes interpretation (single (stConnectivity s t)) →
        7781 ≤ C.depthWith binaryCost := by
  obtain ⟨F, hF⟩ := exists_computes_of_monotone (monotone_stConnectivity s t)
  refine ⟨⟨F.toCircuit, hF.toCircuit⟩, fun D hD => ?_⟩
  have h := sq_log_le_mul_depthWith_add_of_computes_stConnectivity hst hD
  rw [Nat.log_pow one_lt_two] at h
  omega

/-- **The formula size bound instantiated** on an actual monotone formula:
`1000 ² / 2 ^ 9 - 9 = 1944`. -/
example {s t : Fin (2 ^ 1000)} (hst : s ≠ t) :
    (∃ F : Formula Monotone.signature (edgeCount (2 ^ 1000)),
      F.Computes interpretation (stConnectivity s t)) ∧
      ∀ F : Formula Monotone.signature (edgeCount (2 ^ 1000)),
        F.Computes interpretation (stConnectivity s t) →
        2 ^ 1944 ≤ F.leafSize := by
  obtain ⟨F, hF⟩ := exists_computes_of_monotone (monotone_stConnectivity s t)
  refine ⟨⟨F, hF⟩, fun G hG => ?_⟩
  have h := two_pow_le_leafSize_of_computes_stConnectivity hst hG
  rw [Nat.log_pow one_lt_two, show (1000 ^ 2 / 2 ^ 9 - 9 : ℕ) = 1944 by norm_num] at h
  exact h

end CslibFrontierTests.MonotoneSTConnectivity

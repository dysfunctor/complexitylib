/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
import Mathlib.Tactic.NormNum

/-!
# Endpoint tests for Rossman (2008) clique lower bound and `FO^v[arb]` hierarchy

Concrete witnesses covering:
* `cliqueTwoCircuit` positive (planted edge) and negative (empty graph) evaluations (`LowerBound`);
* `HasClique 3` positive (`K₃`) and negative (`⊥`) graph witnesses (`FirstOrderHierarchy`);
* `clique_size_lower_bound` in the `k ≥ 8` regime (`(k + 1) / 4 > 2`), where the lower bound
  strictly exceeds `edgeCount n`;
* free-`.not` boundary: negating all `edgeCount n` input wires inflates `C.size` above
  `n ^ ((3 + 1) / 4 - 1 / 4)` while keeping `C.program.cost Unbounded.andOrCost = 1` and
  `C.depthWith Unbounded.andOrCost ≤ 1`, so `rossman_avg_distinguish_le` applies non-vacuously.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Circuits.Boolean.RossmanClique

/-! ### `cliqueTwoCircuit` and `HasClique` positive and negative witnesses -/

example :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3)))) 0 = true ∧
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (∅ : Finset (Edge 3))) 0 = false ∧
    HasClique 3 3 (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ HasClique 3 3 (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨?_, ?_, ⟨Finset.univ, fun _ _ _ _ huv => huv, by simp⟩, ?_⟩
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3))))) 0
    rw [h, single_apply]
    exact clique_toBitString_plantClique ∅ (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (∅ : Finset (Edge 3)))) 0
    rw [h, single_apply, Bool.eq_false_iff]
    intro ht
    obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 3))).mp ht
    have hce : (cliqueEdges X).card = 1 := by
      rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
    have hle := card_le_card hsub
    simp only [card_empty, hce] at hle
    omega
  · rintro ⟨s, hcl, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hcl hu hv huv

/-! ### `k ≥ 8` regime (`(k + 1) / 4 > 2`, strictly above `edgeCount n`) -/

example :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.Computes Unbounded.interpretation (single (clique n 8)) →
        C.depthWith Unbounded.andOrCost ≤ 2 →
        (edgeCount n : ℝ) < (n : ℝ) ^ (((8 : ℝ) + 1) / 4 - 1 / 8) ∧
          (n : ℝ) ^ (((8 : ℝ) + 1) / 4 - 1 / 8) < (C.program.cost Unbounded.andOrCost : ℝ) := by
  have hlb := clique_size_lower_bound (k := 8) (d := 2) (η := 1 / 8) (by decide) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 2, hlb] with n hn hC C hComp hDep
  refine ⟨?_, hC C hComp hDep⟩
  have hedge_lt : (edgeCount n : ℝ) < (n : ℝ) ^ (2 : ℕ) := by
    have hnat : edgeCount n < n ^ 2 := by
      rw [edgeCount_eq_choose, Nat.choose_two_right, sq]
      have hsub : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hdiv : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
      omega
    exact_mod_cast hnat
  have hpow : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (((8 : ℝ) + 1) / 4 - 1 / 8) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  exact hedge_lt.trans_le hpow

/-! ### Free-`.not` boundary: `edgeCount n` input negations do not inflate `andOrCost` -/

/-- Witness circuit negating all `edgeCount n` input edge bits before a single unbounded OR gate. -/
private def negInputsOrCircuit (n : ℕ) : Circuit Unbounded.signature (edgeCount n) 1 :=
  (cliqueTwoCircuit n).comp
    (Circuit.pi fun i => Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i)

example :
    ∀ᶠ n in Filter.atTop,
      (negInputsOrCircuit n).size = edgeCount n + 1 ∧
        (negInputsOrCircuit n).program.cost Unbounded.andOrCost = 1 ∧
        (negInputsOrCircuit n).depthWith Unbounded.andOrCost ≤ 1 ∧
        (n : ℝ) ^ (((3 : ℝ) + 1) / 4 - 1 / 4) < ((negInputsOrCircuit n).size : ℝ) ∧
        |bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha 3))
            (fun G => (negInputsOrCircuit n).eval Unbounded.interpretation (toBitString G) 0 =
              true) -
          bernExpect (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha 3))
            (fun G => sliceProb (univ : Finset (Fin n)) 3
              (fun X => (negInputsOrCircuit n).eval Unbounded.interpretation
                (toBitString (plantClique G X)) 0 = true))| ≤ 1 / 4 := by
  have havg := rossman_avg_distinguish_le (k := 3) (d := 1) (η := 1 / 4) (ε := 1 / 4)
    (by decide) (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 4, havg] with n hn hdist
  have hsz : (negInputsOrCircuit n).size = edgeCount n + 1 := by
    simp [negInputsOrCircuit, cliqueTwoCircuit, Nat.add_comm]
  have hcost : (negInputsOrCircuit n).program.cost Unbounded.andOrCost = 1 := by
    rw [negInputsOrCircuit, Circuit.cost_program_comp, Circuit.cost_program_pi]
    have hneg : ∑ i : Fin (edgeCount n),
        (Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i).program.cost
          Unbounded.andOrCost = 0 :=
      Finset.sum_eq_zero fun i _ =>
        Circuit.cost_program_oneGate (σ := Unbounded.signature) .not (fun _ => i)
          Unbounded.andOrCost
    have htwo : (cliqueTwoCircuit n).program.cost Unbounded.andOrCost = 1 := by
      simp [cliqueTwoCircuit, Program.cost_gate, Program.cost_empty]
    omega
  have hdep : (negInputsOrCircuit n).depthWith Unbounded.andOrCost ≤ 1 := by
    have hcomp := Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost
      (cliqueTwoCircuit n)
      (Circuit.pi fun i : Fin (edgeCount n) =>
        Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i)
    have hneg_dep : (Circuit.pi fun i : Fin (edgeCount n) =>
        Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i).depthWith
          Unbounded.andOrCost ≤ 0 :=
      Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost
        (fun i : Fin (edgeCount n) =>
          Circuit.oneGate (σ := Unbounded.signature) .not fun _ => i)
        fun i =>
          (Circuit.depthWith_oneGate (σ := Unbounded.signature) Unbounded.andOrCost .not
            (fun _ => i)).le
    have htwo_dep : (cliqueTwoCircuit n).depthWith Unbounded.andOrCost = 1 :=
      (clique_two_depth_one_size_one n).2.1
    rw [negInputsOrCircuit]
    rw [htwo_dep] at hcomp
    exact hcomp.trans (Nat.add_le_add_left hneg_dep 1)
  have hcost_le : ((negInputsOrCircuit n).program.cost Unbounded.andOrCost : ℝ) ≤
      (n : ℝ) ^ (((3 : ℝ) + 1) / 4 - 1 / 4) := by
    rw [hcost, Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hsz_gt : (n : ℝ) ^ (((3 : ℝ) + 1) / 4 - 1 / 4) < ((negInputsOrCircuit n).size : ℝ) := by
    have hrpow_le : (n : ℝ) ^ (((3 : ℝ) + 1) / 4 - 1 / 4) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (by norm_num : (((3 : ℝ) + 1) / 4 - 1 / 4) ≤ 1)
    have hnat : n < edgeCount n + 1 := by
      rw [edgeCount_eq_choose, Nat.choose_two_right]
      have hmul : 2 * n ≤ n * (n - 1) := by
        calc 2 * n = n * 2 := Nat.mul_comm 2 n
          _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      omega
    have hlt : (n : ℝ) < ((negInputsOrCircuit n).size : ℝ) := by
      rw [hsz]
      exact_mod_cast hnat
    exact hrpow_le.trans_lt hlt
  exact ⟨hsz, hcost, hdep, hsz_gt, hdist (negInputsOrCircuit n) hdep hcost_le⟩

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

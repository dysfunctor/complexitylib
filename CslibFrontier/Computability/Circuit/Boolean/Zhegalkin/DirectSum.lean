/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.XorPower
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Counting
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Synthesis
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of the XOR direct sum for multiplicative complexity

This original argument uses a large batch. At width `n`, start with a table of AND cost
at least a constant times `2 ^ (n / 2)`. At the opposite endpoint, the existing sorting
circuit answers `2 ^ n` independent queries with cost at most `2 ^ n` times a polynomial.
Some doubling between these endpoints must cost at most a factor arbitrarily close to
the square root of two. The witness is itself a Boolean function on a tuple of blocks.
The circuit can reuse intermediate values across any of the blocks.

## Main results

* `Cslib.Circuits.Boolean.Zhegalkin.exists_multiplicativeComplexity_xorPower_two_lt`: for every
  cost floor `K` and real `c > 1`, there is a Boolean function `u` with
  `K < multiplicativeComplexity (single u)` whose two-copy XOR has squared multiplicative
  complexity strictly below `2 * c * (multiplicativeComplexity (single u) : ℝ) ^ 2`.
-/

namespace Cslib.Circuits.Boolean.Zhegalkin

open Filter

variable {n : ℕ}

private theorem cost_congr {m : ℕ} {f : BooleanFunction n} {g : BooleanFunction m}
    (e : n = m) (he : ∀ x, f x = g (x ∘ Fin.cast e.symm)) :
    multiplicativeComplexity (single f) = multiplicativeComplexity (single g) := by
  subst m
  rw [show f = g from funext he]

private theorem cost_mul (f : BooleanFunction n) (a b : ℕ) :
    multiplicativeComplexity (single (xorPower f (a * b))) =
      multiplicativeComplexity (single (xorPower (xorPower f b) a)) := by
  apply cost_congr (Nat.mul_assoc a b n)
  intro x
  simp only [xorPower_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := a) (n := b)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext u
  simp only [BitString.block_apply, Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val, Fin.val_cast]
  ring

private theorem cost_one (f : BooleanFunction n) :
    multiplicativeComplexity (single (xorPower f 1)) = multiplicativeComplexity (single f) := by
  apply cost_congr (one_mul n)
  intro x
  rw [xorPower_apply, Fin.sum_univ_one]
  congr 1

-- Only a constant-factor change of basis is needed.
private theorem lookup_bound :
    ∃ B : ℕ, ∀ (n : ℕ) (f : BooleanFunction n) (t : ℕ), 0 < t →
      multiplicativeComplexity (single (xorPower f t)) ≤
        B * (t + 2 ^ n) * (Nat.clog 2 (t + 2 ^ n) + 1) ^ 2 * (n + 2) := by
  obtain ⟨w, hw⟩ := simulates_deMorgan
  let b := ∑ op : Boolean.Op, w op
  refine ⟨b * 48, fun n f t ht => ?_⟩
  have sim : interpretation.SimulatesWithCost Boolean.interpretation (fun _ => b) := by
    intro op
    obtain ⟨d, hd, hb⟩ := hw op
    exact ⟨d, hd, hb.trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ op))⟩
  obtain ⟨c, hc, hsize⟩ := (batchLookupCircuit (single f) t).exists_simulation_le sim
  let select := fun i : Fin t => finProdFinEquiv (i, (0 : Fin 1))
  have : NeZero t := ⟨ht.ne'⟩
  obtain ⟨d, hd, _, hcost⟩ := (nonempty_sum_of_mem (G := Bool) (I := interpretation)
    (w := andCost) (addOp := Op.xor) rfl (fun _ => rfl) rfl
    (s := inputs (t * 1)) Finset.univ Finset.univ_nonempty
    (fun i x => x (select i)) (fun i _ => ⟨select i, rfl⟩)).exists_circuit
  have he : (d.comp c).Computes interpretation (single (xorPower f t)) := by
    intro x
    rw [Circuit.eval_comp, hc, eval_batchLookupCircuit, hd]
    funext j
    simp only [single, select, blockMap_apply, xorPower_apply]
  apply (multiplicativeComplexity_le_of_computes _ he).trans
  rw [Circuit.cost_program_comp, Nat.eq_zero_of_le_zero hcost, Nat.add_zero]
  apply (cost_andCost_le _).trans
  apply hsize.trans
  apply (Nat.mul_le_mul_left b (size_batchLookupCircuit_le (single f) t)).trans
  exact le_of_eq (by ring)

private theorem hard_table (p : ℕ) (hp : 4 ≤ p) :
    ∃ f : BooleanFunction (2 * p + 4), 2 ^ p < multiplicativeComplexity (single f) := by
  apply exists_lt_multiplicativeComplexity
  have h : 2 * p + 4 ≤ 2 ^ p := by
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ p _ ih => rw [pow_succ]; omega
  rw [pow_add, mul_comm 2 p, pow_mul]
  nlinarith

private theorem large_width (B K : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ p : ℕ, 4 ≤ p ∧ K ≤ 2 ^ p ∧
      (64 * (B : ℝ) ^ 2) * (↑(2 * p + 4 : ℕ) + 2 : ℝ) ^ 6 < c ^ (2 * p + 4) := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 6 hc
  have hε : 0 < (1 : ℝ) / (64 * (B : ℝ) ^ 2 * c ^ 2 + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  let p := N + K + 4
  have h := hN (2 * p + 4 + 2) (by unfold p; omega)
  refine ⟨p, by unfold p; omega, le_trans (by unfold p; omega : K ≤ p)
    (Nat.lt_two_pow_self).le, ?_⟩
  change (↑(2 * p + 4 + 2 : ℕ) : ℝ) ^ 6 / c ^ (2 * p + 4 + 2) < _ at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_add c (2 * p + 4),
    Nat.cast_add, Nat.cast_ofNat] at h
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ c ^ 2)
  nlinarith [show 0 ≤ (↑(2 * p + 4 : ℕ) + 2 : ℝ) ^ 6 by positivity]

/-- For any squared cost ratio strictly above two and any cost floor, some function
above the floor beats that ratio for the XOR of two disjoint copies. In particular
taking `c = 2` gives strict subadditivity at arbitrarily large AND counts. -/
public theorem exists_multiplicativeComplexity_xorPower_two_lt (K : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ (m : ℕ) (u : BooleanFunction m), K < multiplicativeComplexity (single u) ∧
      (multiplicativeComplexity (single (xorPower u 2)) : ℝ) ^ 2 <
        2 * c * (multiplicativeComplexity (single u) : ℝ) ^ 2 := by
  obtain ⟨B, upper⟩ := lookup_bound
  obtain ⟨p, hp, hK, hbig⟩ := large_width B K hc
  obtain ⟨f, hf⟩ := hard_table p hp
  let n := 2 * p + 4
  let a (j : ℕ) := multiplicativeComplexity (single (xorPower f (2 ^ j)))
  by_contra! h
  have grow (j : ℕ) : K < a j ∧ (2 * c) ^ j * (2 ^ p : ℝ) ^ 2 ≤ (a j : ℝ) ^ 2 := by
    induction j with
    | zero =>
      have hz : a 0 = multiplicativeComplexity (single f) := cost_one f
      rw [hz, pow_zero, one_mul]
      exact ⟨hK.trans_lt hf, by exact_mod_cast Nat.pow_le_pow_left hf.le 2⟩
    | succ j ih =>
      have step := h _ (xorPower f (2 ^ j)) ih.1
      rw [← cost_mul, ← pow_succ'] at step
      change 2 * c * (a j : ℝ) ^ 2 ≤ (a (j + 1) : ℝ) ^ 2 at step
      constructor
      · apply ih.1.trans_le
        by_contra! hlt
        have hh : (a (j + 1) : ℝ) < a j := Nat.cast_lt.mpr hlt
        nlinarith [mul_nonneg (show 0 ≤ 2 * c - 1 by linarith) (sq_nonneg (a j : ℝ))]
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih.2 (by positivity)).trans step
  have hu := upper n f (2 ^ n) (by positivity)
  rw [← two_mul, ← pow_succ', Nat.clog_pow _ _ Nat.one_lt_two] at hu
  have hreal : (a n : ℝ) ≤ B * 2 ^ (n + 1) * ((n : ℝ) + 2) ^ 2 * (n + 2) := by
    exact_mod_cast hu
  have hn : (2 : ℝ) ^ n = (2 ^ p : ℝ) ^ 2 * 16 := by
    unfold n
    rw [pow_add, mul_comm 2 p, pow_mul]
    norm_num
  have hlow := (grow n).2.trans (pow_le_pow_left₀ (by positivity) hreal 2)
  rw [mul_pow, pow_succ (2 : ℝ) n, hn] at hlow
  change 64 * (B : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 6 < c ^ n at hbig
  exact (not_lt.mpr hlow) (by
    convert mul_lt_mul_of_pos_left hbig (by positivity : 0 < (2 ^ p : ℝ) ^ 4 * 16) using 1 <;>
      ring)

end Cslib.Circuits.Boolean.Zhegalkin

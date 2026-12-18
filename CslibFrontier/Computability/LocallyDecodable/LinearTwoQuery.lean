/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.BooleanAnalysis.EdgeIsoperimetry
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Lower Bound for Linear 2-Query Decoding Matchings

This module formalizes the combinatorial matching-family lower bound of
[Goldreich, Karloff, Schulman, and Trevisan, §3.2, Lemma 3.3][GoldreichKarloffSchulmanTrevisan2006]
(checked against ECCC TR01-080 / author copy dated November 14, 2001, p. 9): if a linear map
`C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` with `1 ≤ n` admits `2`-uniform
pairwise-disjoint families `H i` of decoding pairs (`∑ v ∈ e, C b v = b i` for all `b`) with
average matching size `(∑ i, |H i|) / k ≥ δ * n` (stated without division as
`δ * n * k ≤ ∑ i, (H i).card`), then `2 ^ (2 * δ * k) ≤ n`.

## Provenance and scope

In [GoldreichKarloffSchulmanTrevisan2006] (ECCC TR01-080, Section 3.2, Lemma 3.3, p. 9,
"Furthermore" average-matching-size version), message length is `n` (Lean `k`), codeword length is
`m` (Lean `n`), and the average matching density is `γ` (Lean `δ`, counting matching edges rather
than matched vertices). Identifying `C` with its `n` generator columns `a_v ∈ (Fin k → ZMod 2)`,
linear decoding `∑ v ∈ {u, v}, C b v = b i` for all `b` is equivalent to `a_u + a_v = e_i`.
GKST Lemma 3.3 states `m ≥ 2 ^ (γ * n)` (via a multiplicity/edge-counting argument in Section 3.3,
pp. 9–11, and an entropy proof by Samorodnitsky in Section 3.4, p. 11). Bounding the generator
column multiplicities directly by the sharp weighted hypercube edge-isoperimetric inequality
`Cslib.BitString.sum_mul_logb_add_sum_min_le` yields the factor-of-2 sharper bound
`2 ^ (2 * δ * k) ≤ n` for all real `δ`, which implies `2 ^ (δ * k) ≤ n` for `0 ≤ δ` and attains
equality on the Hadamard code of dimension `k` (`n = 2 ^ k`, `δ = 1 / 2`).

This module proves only the combinatorial matching-family bound (`IsLinearWeakLDC` → blocklength),
not the full reduction from `Cslib.Code.IsLocallyDecodable` (GKST Lemmas 3.1–3.2, Corollary 3.4,
and Theorem 1.3), which remains open under #2929. By contrast, Ben-Aroya, Regev, and de Wolf
(2008, §6) prove the exponential lower bound for general (non-linear) 2-query LDCs via matrix
hypercontractivity.

## Main definitions

* `Cslib.Code.IsLinearWeakLDC`: existence of `q`-uniform pairwise-disjoint linear-decoding families
  `H i` with total size at least `δ * n * k`.

## Main results

* `Cslib.Code.linear_two_wldc_lower_bound`: every linear `(2, δ)`-weak locally decodable code
  `C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` with `1 ≤ n` satisfies
  `(2 : ℝ) ^ (2 * δ * k) ≤ n`.

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, L. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*][GoldreichKarloffSchulmanTrevisan2006],
  Section 3.2 (Lemma 3.3) and Sections 3.3–3.4; checked against ECCC TR01-080 / author copy dated
  November 14, 2001, pp. 9–11 (published journal pagination unverified)
-/

public section

namespace Cslib.Code

open Finset
open scoped BigOperators

/-- A linear map `C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` is a linear `(q, δ)`-weak
locally decodable code if there exist `q`-uniform pairwise-disjoint families `H i` of subsets of
`Fin n` with total size at least `δ * n * k` such that every hyperedge `e ∈ H i` linearly decodes
message bit `i`.

For `q = 2`, this is the average-matching-size premise of
[Goldreich, Karloff, Schulman, and Trevisan, Lemma 3.3][GoldreichKarloffSchulmanTrevisan2006]
(ECCC TR01-080, §3.2, p. 9), with `k`, `n`, `δ` matching GKST's `n`, `m`, `γ`. -/
def IsLinearWeakLDC {k n : ℕ} (C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (q : ℕ) (δ : ℝ) : Prop :=
  ∃ H : Fin k → Finset (Finset (Fin n)),
    (∀ i, ∀ e ∈ H i, e.card = q) ∧
    (∀ i, (H i : Set (Finset (Fin n))).PairwiseDisjoint id) ∧
    δ * (n : ℝ) * (k : ℝ) ≤ (∑ i : Fin k, (H i).card : ℝ) ∧
    ∀ i : Fin k, ∀ e ∈ H i, ∀ b : Fin k → ZMod 2, ∑ v ∈ e, C b v = b i

/-- Characterization of `IsLinearWeakLDC`. -/
theorem isLinearWeakLDC_iff {k n : ℕ} {C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    {q : ℕ} {δ : ℝ} :
    IsLinearWeakLDC C q δ ↔
      ∃ H : Fin k → Finset (Finset (Fin n)),
        (∀ i, ∀ e ∈ H i, e.card = q) ∧
        (∀ i, (H i : Set (Finset (Fin n))).PairwiseDisjoint id) ∧
        δ * (n : ℝ) * (k : ℝ) ≤ (∑ i : Fin k, (H i).card : ℝ) ∧
        ∀ i : Fin k, ∀ e ∈ H i, ∀ b : Fin k → ZMod 2, ∑ v ∈ e, C b v = b i := by
  rfl

/-- **GKST Combinatorial Lemma** ([Goldreich, Karloff, Schulman, and Trevisan, Lemma 3.3]
[GoldreichKarloffSchulmanTrevisan2006], ECCC TR01-080, §3.2, p. 9): every linear `(2, δ)`-weak
locally decodable code `C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` with `1 ≤ n` satisfies
the sharp exponential blocklength bound `(2 : ℝ) ^ (2 * δ * k) ≤ n`.

This sharpens GKST's stated `2 ^ (δ * k) ≤ n` by a factor of `2` in the exponent (attaining
equality for the Hadamard code at `δ = 1 / 2`) and requires no sign hypothesis on `δ`. -/
theorem linear_two_wldc_lower_bound {k n : ℕ}
    (C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) {δ : ℝ}
    (hn : 1 ≤ n) (hC : IsLinearWeakLDC C 2 δ) :
    (2 : ℝ) ^ (2 * δ * (k : ℝ)) ≤ (n : ℝ) := by
  classical
  obtain ⟨H, hu, hm, htot, hdec⟩ := hC
  let col : Fin n → Fin k → Bool := fun v i => decide (C (Pi.single i 1) v = 1)
  let wNat : (Fin k → Bool) → ℕ := fun x => (univ.filter fun v : Fin n => col v = x).card
  let w : (Fin k → Bool) → ℝ := fun x => (wNat x : ℝ)
  have hsum_w : ∑ x : Fin k → Bool, w x = (n : ℝ) := by
    have hnat : ∑ x : Fin k → Bool, wNat x = n := by
      simpa only [wNat, mem_univ, filter_true, card_univ, Fintype.card_fin] using
        Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin n)))
          (t := (univ : Finset (Fin k → Bool))) (g := col)
    dsimp only [w]
    exact_mod_cast hnat
  have hz1 : ∀ x y : ZMod 2, x + y = 1 → decide (y = 1) = !decide (x = 1) := by decide
  have hz0 : ∀ x y : ZMod 2, x + y = 0 → decide (y = 1) = decide (x = 1) := by decide
  have hcard_Hi (i : Fin k) :
      ((H i).card : ℝ) ≤ ∑ x ∈ univ.filter (fun x : Fin k → Bool => x i = false),
        min (w x) (w (Function.update x i true)) := by
    have hedge (e : H i) : ∃ u v : Fin n, u ∈ e.val ∧ v ∈ e.val ∧
        col u i = false ∧ col v = Function.update (col u) i true := by
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (hu i e.val e.property)
      have hcol_rel (j : Fin k) : col b j = if j = i then !col a j else col a j := by
        have h1 := hdec i e.val e.property (Pi.single j 1)
        rw [heq, Finset.sum_pair hab, Pi.single_apply] at h1
        split_ifs with hji
        · rw [ite_eq_left hji.symm] at h1; exact hz1 _ _ h1
        · rw [ite_eq_right (Ne.symm hji)] at h1; exact hz0 _ _ h1
      have hflip : col b = Function.update (col a) i (!col a i) := by
        funext j; by_cases hji : j = i <;> simp [hji, hcol_rel]
      by_cases ha : col a i = false
      · exact ⟨a, b, by simp [heq], by simp [heq], ha, by simpa [ha] using hflip⟩
      · have ha' : col a i = true := by simpa using ha
        have hb : col b i = false := by simpa [ha'] using hcol_rel i
        refine ⟨b, a, by simp [heq], by simp [heq], hb, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp [ha']
        · simp [hji, hcol_rel j]
    choose u v hu_mem hv_mem hcolu hcolv using hedge
    have hmem_inj {f : H i → Fin n} (hf : ∀ e, f e ∈ e.val) : Function.Injective f := by
      intro e₁ e₂ hEq
      exact Subtype.ext (by_contra fun hne =>
        Finset.disjoint_left.mp (hm i e₁.property e₂.property hne) (hf e₁) (hEq ▸ hf e₂))
    have hcard_fiber_le {f : H i → Fin n} (hf : Function.Injective f)
        {x y : Fin k → Bool} (hmap : ∀ e : H i, col (u e) = x → col (f e) = y) :
        (univ.filter fun e : H i => col (u e) = x).card ≤ wNat y := by
      calc (univ.filter fun e : H i => col (u e) = x).card
          = ((univ.filter fun e : H i => col (u e) = x).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ wNat y := Finset.card_le_card fun z hz => by
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_filter.mpr ⟨mem_univ _, hmap e (Finset.mem_filter.mp he).2⟩
    have hpart : (H i).card =
        ∑ x ∈ univ.filter (fun x : Fin k → Bool => x i = false),
          (univ.filter fun e : H i => col (u e) = x).card := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset (H i)))
        (t := univ.filter (fun x : Fin k → Bool => x i = false)) (g := fun e => col (u e))
      have hfilt : (univ.filter fun e : H i => col (u e) ∈
          univ.filter (fun x : Fin k → Bool => x i = false)) = univ := by
        ext e; simp [hcolu e]
      rw [hfilt, card_univ, Fintype.card_coe] at h1
      exact h1.symm
    rw [hpart, Nat.cast_sum]
    exact Finset.sum_le_sum fun x _ => le_min
      (Nat.cast_le.mpr (hcard_fiber_le (hmem_inj hu_mem) fun _ h => h))
      (Nat.cast_le.mpr (hcard_fiber_le (hmem_inj hv_mem) fun e h => by rw [hcolv e, h]))
  have hdouble (i : Fin k) :
      2 * ∑ x ∈ univ.filter (fun x : Fin k → Bool => x i = false),
          min (w x) (w (Function.update x i true)) =
        ∑ x : Fin k → Bool, min (w x) (w (Function.update x i !x i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x : Fin k → Bool => x i = false), two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by
        simp only [(Finset.mem_filter.mp hx).2, Bool.not_false]
    · let f : (Fin k → Bool) → (Fin k → Bool) := fun x => Function.update x i (!x i)
      have hf_inv : Function.Involutive f := fun x => by
        funext j; by_cases hji : j = i <;> simp [f, hji]
      refine Finset.sum_nbij f ?_ hf_inv.injective.injOn ?_ ?_
      · intro x hx; simp [f, (Finset.mem_filter.mp hx).2]
      · intro y hy; exact ⟨f y, by simp [f, (Finset.mem_filter.mp hy).2], hf_inv y⟩
      · intro x hx
        have hxi : x i = false := (Finset.mem_filter.mp hx).2
        simp only [f, hxi, Bool.not_false, Function.update_self, Bool.not_true,
          Function.update_idem]
        rw [← hxi, Function.update_eq_self, min_comm]
  have hiso := Cslib.BitString.sum_mul_logb_add_sum_min_le w fun _ => Nat.cast_nonneg _
  have hent_nn : 0 ≤ ∑ x : Fin k → Bool, w x * Real.logb 2 (w x) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (Real.log_natCast_nonneg (wNat x)) (Real.log_nonneg one_le_two))
  have htot_le : 2 * (δ * (n : ℝ) * (k : ℝ)) ≤
      ∑ x : Fin k → Bool, ∑ i : Fin k, min (w x) (w (Function.update x i !x i)) := by
    rw [Finset.sum_comm]
    calc 2 * (δ * (n : ℝ) * (k : ℝ))
        ≤ 2 * (∑ i : Fin k, (H i).card : ℝ) := by linarith
      _ ≤ 2 * ∑ i : Fin k, ∑ x ∈ univ.filter (fun x : Fin k → Bool => x i = false),
            min (w x) (w (Function.update x i true)) := by
          gcongr with i; exact hcard_Hi i
      _ = ∑ i : Fin k, ∑ x : Fin k → Bool, min (w x) (w (Function.update x i !x i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hdouble i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : 2 * δ * (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [hsum_w] at hiso
    exact le_of_mul_le_mul_left
      (by linarith : (n : ℝ) * (2 * δ * (k : ℝ)) ≤ (n : ℝ) * Real.logb 2 n) hn_pos
  exact (Real.le_logb_iff_rpow_le one_lt_two hn_pos).mp hlog

end Cslib.Code

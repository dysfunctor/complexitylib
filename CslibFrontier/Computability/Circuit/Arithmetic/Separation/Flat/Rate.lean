/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.GridSum
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.NetworkTensor
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.Convexity
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.LowerBound
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.InnerProductSpace.Basic
import CslibFrontier.Foundations.Analysis.Normed.Module.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Network projections, Theorem E.6, and the flat-case rate

Wire endpoints at facet centres of the cube `[-1/2, 1/2] ^ k` (`Flat.cubeEndPoint`), affine
projections from grid-complete families and the permanent to `f_{k,ℓ}` (Lemma E.3,
`Flat.isAffineProjection_networkPolynomial`, `Flat.computedWithin_networkPolynomial`), the
superpolynomial permanent lower bound (Theorem E.6, `Flat.not_computedWithin_permFamily`), the
explicit-rate network bound (Proposition E.10, `Flat.networkPolynomial_size_ge_of_sqrt_le`), and
the `2 ^ ((log m)^{4/3} / 1600²)` flat-case lower bound for grid-complete families and the
permanent (Theorem E.11, `Flat.size_gt_of_gridComplete`, `TwoCases.FlatCase.perm_size_gt`).

## Main definitions

* `Flat.cubeEndPoint`: wire endpoints at facet centres of the cube.
* `Flat.NodeView`, `Flat.networkPolynomialOnViews`: node views and `f_{k,ℓ}` in view variables.

## Main results

* `Flat.dist_cubeEndPoint`, `Flat.exists_norm_eq_sum_dist_cubeEndPoint_le`: cube-facet endpoints
  and balanced hubs.
* `Flat.rename_networkPolynomialOnViews`, `Flat.isAffineProjection_networkPolynomial`,
  `Flat.computedWithin_networkPolynomial`: Lemma E.3.
* `Flat.not_computedWithin_permFamily`: Theorem E.6.
* `Flat.networkPolynomial_size_ge_of_sqrt_le`, `Flat.networkPolynomial_approx_size_ge_of_sqrt_le`:
  Proposition E.10 (exact and approximate).
* `Flat.exists_two_rpow_lt_of_networkPolynomial`, `Flat.size_gt_of_gridComplete`,
  `Flat.approx_size_gt_of_gridComplete`, `TwoCases.FlatCase.perm_size_gt`: Theorem E.11 (exact and
  approximate).

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Corollary E.2 (p. 32), Lemma E.3 (p. 33), Theorem E.6 (p. 35), Lemma E.7 (p. 35), Proposition
  E.10 (pp. 36–37), Theorem E.11 (p. 37) and their extension to approximation (§N.2, p. 62).
  Both network bounds use the printed denominator 16. The source formalization also proves a
  stronger bound with denominator 14 (§Q.3, p. 68). The view variables pad each row to `k`
  strings with a zero diagonal. See `rename_networkPolynomialOnViews`.
-/

/-! ## Cube-facet endpoints and hubs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset

variable {k : ℕ}

/-- The place of the end `i` of the wire between the nodes `a < b`: `e_a / 2` for the end at `a`
(`i = 0`), and `-e_a / 2` for the end at `b`. -/
@[expose] noncomputable def cubeEndPoint (e : Pair k) (i : Fin 2) : EuclideanSpace ℝ (Fin k) :=
  (if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) • EuclideanSpace.single e.low 1

/-- The two ends of a wire are at distance one. -/
theorem dist_cubeEndPoint (e : Pair k) : dist (cubeEndPoint e 0) (cubeEndPoint e 1) = 1 := by
  simp only [cubeEndPoint, ite_true, Fin.reduceEq, ite_false, dist_eq_norm, ← sub_smul,
    norm_smul]
  norm_num

/-- The sign of a node: `1` on `A` and `-1` outside. -/
private noncomputable def sign (A : Finset (Fin k)) (a : Fin k) : ℝ := if a ∈ A then 1 else -1

/-- The direction of the hubs: at the node `a`, the number of wires to nodes `b > a` on the other
side of `A`, with the sign of `a`. -/
private noncomputable def cubeHubDir (A : Finset (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∑ e : Pair k with ¬(e.low ∈ A ↔ e.high ∈ A), sign A e.low • EuclideanSpace.single e.low 1

private theorem inner_cubeHubDir (A : Finset (Fin k)) (w : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (cubeHubDir A) w =
      ∑ e : Pair k, if ¬(e.low ∈ A ↔ e.high ∈ A) then sign A e.low * w e.low else 0 := by
  rw [cubeHubDir, sum_inner, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp

/-- The number of wires that a set of nodes separates. -/
private theorem sum_separated (A : Finset (Fin k)) :
    ∑ e : Pair k, (if ¬(e.low ∈ A ↔ e.high ∈ A) then (1 : ℝ) else 0) =
      A.card * ((k : ℝ) - A.card) := by
  have h (e : Pair k) : (if ¬(e.low ∈ A ↔ e.high ∈ A) then (1 : ℝ) else 0) =
      (if e.low ∈ A ∧ e.high ∉ A then (1 : ℝ) else 0) +
        if e.high ∈ A ∧ e.low ∉ A then (1 : ℝ) else 0 := by
    by_cases ha : e.low ∈ A <;> by_cases hb : e.high ∈ A <;> simp [ha, hb]
  have hrow (a : Fin k) : (∑ b : Fin k, if a = b then (0 : ℝ) else
      if a ∈ A ∧ b ∉ A then 1 else 0) = if a ∈ A then (k : ℝ) - A.card else 0 := by
    by_cases ha : a ∈ A
    · have hterm (b : Fin k) : (if a = b then (0 : ℝ) else if a ∈ A ∧ b ∉ A then 1 else 0) =
          if b ∈ A then 0 else 1 := by
        by_cases hab : a = b
        · subst hab; simp [ha]
        · by_cases hb : b ∈ A <;> simp [ha, hb, hab]
      rw [sum_congr rfl fun b _ => hterm b]
      simp only [ha, ite_true, Fintype.sum_ite_mem_const, Fintype.card_fin]
      ring
    · simp [ha]
  rw [sum_congr rfl fun e _ => h e, sum_pair_add_swap fun a b => if a ∈ A ∧ b ∉ A then (1 : ℝ)
    else 0]
  simp only [hrow, Fintype.sum_ite_mem_const, Fintype.card_fin]
  ring

/-- The direction of the hubs is long, by the Cauchy–Schwarz inequality. -/
private theorem le_norm_cubeHubDir (hk : 1 ≤ k) (A : Finset (Fin k)) (h1 : k ≤ 3 * A.card)
    (h2 : 3 * A.card ≤ 2 * k) : 2 / 9 * ((k : ℝ) * √k) ≤ ‖cubeHubDir A‖ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs1 : (k : ℝ) ≤ 3 * A.card := by exact_mod_cast h1
  have hs2 : 3 * (A.card : ℝ) ≤ 2 * k := by exact_mod_cast h2
  set w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (sign A)
  have hwn : ‖w‖ = √k := by
    have (a : Fin k) : w a ^ 2 = 1 := by simp only [w, sign]; split_ifs <;> norm_num
    rw [EuclideanSpace.norm_eq]
    simp [this]
  have hin : inner ℝ (cubeHubDir A) w = (A.card : ℝ) * ((k : ℝ) - A.card) := by
    rw [inner_cubeHubDir, ← sum_separated]
    refine sum_congr rfl fun e _ => ?_
    split_ifs
    · rfl
    · simp only [w, sign]; split_ifs <;> norm_num
  have hcs := real_inner_le_norm (cubeHubDir A) w
  rw [hwn, hin] at hcs
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hk0)
  calc 2 / 9 * ((k : ℝ) * √k) * √k = 2 / 9 * (k : ℝ) ^ 2 := by
        rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hk0.le]; ring
    _ ≤ (A.card : ℝ) * ((k : ℝ) - A.card) := by
        have hpos := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)
        linarith [show (3 * (A.card : ℝ) - k) * (2 * k - 3 * A.card) =
          9 * (A.card * (k - A.card)) - 2 * k ^ 2 by ring]
    _ ≤ _ := hcs

/-- **Two hubs for a balanced set** ([AnthropicVPVNP2026], proof of Proposition E.10). For a set
`A` of nodes with `k / 3 ≤ |A| ≤ 2 k / 3` there is a point `x` of norm `2 / (9 √k)` such that the
distances from the ends at the nodes of `A` to `x` and from the other ends to `-x` add up to at
most `k (k - 1) / 2 - 4 k / 81`. -/
theorem exists_norm_eq_sum_dist_cubeEndPoint_le (hk : 1 ≤ k) (A : Finset (Fin k))
    (h1 : k ≤ 3 * A.card) (h2 : 3 * A.card ≤ 2 * k) :
    ∃ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 2 / (9 * √k) ∧
      ∑ e : Pair k, (dist (cubeEndPoint e 0) (if e.low ∈ A then x else -x) +
        dist (cubeEndPoint e 1) (if e.high ∈ A then x else -x)) ≤
        (k : ℝ) * (k - 1) / 2 - 4 / 81 * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hv := le_norm_cubeHubDir hk A h1 h2
  have hv0 : 0 < ‖cubeHubDir A‖ := lt_of_lt_of_le (by positivity) hv
  set γ : ℝ := 2 / (9 * √k)
  have hγ0 : 0 < γ := by positivity
  set x := (γ / ‖cubeHubDir A‖) • cubeHubDir A
  have hn : ‖x‖ = γ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ hv0.ne'
  refine ⟨x, hn, ?_⟩
  have hterm (e : Pair k) : dist (cubeEndPoint e 0) (if e.low ∈ A then x else -x) +
      dist (cubeEndPoint e 1) (if e.high ∈ A then x else -x) ≤ (1 + 2 * γ ^ 2) -
        2 * (if ¬(e.low ∈ A ↔ e.high ∈ A) then sign A e.low * x e.low else 0) := by
    have e0 : cubeEndPoint e 0 = (1 / 2 : ℝ) • EuclideanSpace.single e.low 1 := by
      simp [cubeEndPoint]
    have e1 : cubeEndPoint e 1 = (1 / 2 : ℝ) • -EuclideanSpace.single e.low 1 := by
      simp [cubeEndPoint, smul_neg, neg_smul]
    rw [e0, e1]
    refine (add_le_add (dist_half_smul_le (by simp) _) (dist_half_smul_le (by simp) _)).trans
      (le_of_eq ?_)
    by_cases ha : e.low ∈ A <;> by_cases hb : e.high ∈ A <;>
      simp [sign, ha, hb, EuclideanSpace.inner_single_left, inner_neg_left, hn] <;> ring
  refine (sum_le_sum fun e _ => hterm e).trans ?_
  have hN : ∑ _e : Pair k, (1 + 2 * γ ^ 2) = (k : ℝ) * (k - 1) / 2 * (1 + 2 * γ ^ 2) := by
    rw [← sum_pair_one, sum_mul]; simp
  rw [sum_sub_distrib, ← mul_sum, ← inner_cubeHubDir, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hN,
    show γ / ‖cubeHubDir A‖ * ‖cubeHubDir A‖ ^ 2 = γ * ‖cubeHubDir A‖ by field_simp]
  have hgain : 4 / 81 * (k : ℝ) ≤ γ * ‖cubeHubDir A‖ :=
    calc 4 / 81 * (k : ℝ) = γ * (2 / 9 * ((k : ℝ) * √k)) := by dsimp only [γ]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hγ0.le
  have hloss : (k : ℝ) * (k - 1) * γ ^ 2 ≤ 4 / 81 * k := by
    have hγ2 : γ ^ 2 * k = 4 / 81 := by
      dsimp only [γ]; rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; field_simp; norm_num
    calc (k : ℝ) * ((k : ℝ) - 1) * γ ^ 2 = γ ^ 2 * k * ((k : ℝ) - 1) := by ring
      _ = 4 / 81 * ((k : ℝ) - 1) := by rw [hγ2]
      _ ≤ _ := by linarith
  linarith

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Network polynomial as a grid-sum projection (Lemma E.3) -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial

variable {k ℓ : ℕ}

/-- What a node of the complete network sees: the strings on its wires to the other nodes, and the
zero string for itself. -/
@[ext]
structure NodeView (k ℓ : ℕ) where
  /-- The node. -/
  node : Fin k
  /-- The strings that the node sees, one for each node. -/
  strings : Fin k → BitString ℓ
  /-- The string for the node itself is zero. -/
  strings_node : strings node = fun _ => false
  deriving DecidableEq

noncomputable instance : Fintype (NodeView k ℓ) :=
  Fintype.ofInjective (fun v => (v.node, v.strings)) fun _ _ h =>
    NodeView.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The polynomial of the complete network in the variables of the views, as printed in the
paper: the sum, over the strings on all wires, of the product of the variables of what the nodes
see. -/
noncomputable def networkPolynomialOnViews (F : Type*) [CommSemiring F] (k ℓ : ℕ) :
    MvPolynomial (NodeView k ℓ) F :=
  ∑ s : Pair k → BitString ℓ, ∏ a, X ⟨a, assemble (fun e _ => s e) a, assemble_self _ a⟩

/-- Renaming the views to the pairs of a node and strings gives the network polynomial. -/
theorem rename_networkPolynomialOnViews (F : Type*) [CommSemiring F] :
    rename (fun v : NodeView k ℓ => (v.node, v.strings)) (networkPolynomialOnViews F k ℓ) =
      networkPolynomial F k ℓ := by
  simp only [networkPolynomialOnViews, networkPolynomial, map_sum, map_prod, rename_X]

/-! ### The clause sum -/

/-- The wire between a node `a` and another node `b`. -/
private def wireAt (a b : Fin k) (h : b ≠ a) : Pair k :=
  if hab : a < b then ⟨a, b, hab⟩ else ⟨b, a, lt_of_le_of_ne (not_lt.1 hab) h⟩

private theorem assemble_wireAt (s : Pair k → BitString ℓ) {a b : Fin k} (h : b ≠ a) :
    assemble (fun e _ => s e) a b = s (wireAt a b h) := by
  unfold assemble wireAt
  split_ifs <;> first | rfl | omega

/-- The literals of the clause of a view: every bit of every string that the node sees is the bit
of the string on the wire. -/
private noncomputable def lits (v : NodeView k ℓ) : List ((Pair k × Fin ℓ) × Bool) :=
  (univ : Finset ({b // b ≠ v.node} × Fin ℓ)).toList.map fun p =>
    ((wireAt v.node p.1 p.1.prop, p.2), v.strings p.1 p.2)

private theorem forall_lits (v : NodeView k ℓ) (x : Pair k × Fin ℓ → Bool) :
    (∀ l ∈ lits v, x l.1 = l.2) ↔ v.strings = assemble (fun e _ i => x (e, i)) v.node := by
  simp only [lits, List.forall_mem_map, mem_toList, mem_univ, forall_const, Prod.forall,
    Subtype.forall]
  constructor
  · refine fun h => funext fun b => ?_
    by_cases hb : b = v.node
    · rw [hb, v.strings_node, assemble_self]
    · rw [assemble_wireAt (fun e i => x (e, i)) hb]
      exact funext fun i => (h b hb i).symm
  · rintro h b hb i
    rw [h, assemble_wireAt (fun e i => x (e, i)) hb]

/-- The network polynomial is the clause sum of the views, each with its variable as weight. -/
private theorem clauseSum_lits (F : Type*) [CommSemiring F] :
    clauseSum lits (fun v : NodeView k ℓ => (X (v.node, v.strings) : MvPolynomial _ F)) =
      networkPolynomial F k ℓ := by
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun x => ?_
  simp only [forall_lits, ← prod_filter]
  refine prod_nbij' NodeView.node (fun a => ⟨a, assemble (fun e _ i => x (e, i)) a,
    assemble_self _ a⟩) (fun _ _ => mem_univ _)
    (fun a _ => mem_filter.2 ⟨mem_univ _, rfl⟩) (fun v hv => ?_) (fun _ _ => rfl) (fun v hv => ?_)
  · exact NodeView.ext rfl (mem_filter.1 hv).2.symm
  · rw [(mem_filter.1 hv).2]
    rfl

private theorem lits_ne_nil (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (v : NodeView k ℓ) : lits v ≠ [] := by
  have := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨b, hb⟩ := exists_ne v.node
  simp only [lits, ne_eq, List.map_eq_nil_iff, toList_eq_nil, univ_eq_empty_iff, not_isEmpty_iff]
  exact ⟨(⟨b, hb⟩, ⟨0, hℓ⟩)⟩

private theorem exists_mem_lits (b : Pair k × Fin ℓ) : ∃ v, ∃ l ∈ lits v, l.1 = b := by
  obtain ⟨e, i⟩ := b
  refine ⟨⟨e.low, fun _ _ => false, rfl⟩, _, List.mem_map.2
    ⟨(⟨e.high, e.low_lt_high.ne'⟩, i), mem_toList.2 (mem_univ _), rfl⟩, ?_⟩
  simp [wireAt, e.low_lt_high]

private theorem sum_length_lits_le (hk : 1 ≤ k) :
    ∑ v : NodeView k ℓ, (lits v).length ≤ k ^ 3 * ℓ * 2 ^ (k * ℓ) := by
  have h1 (v : NodeView k ℓ) : (lits v).length ≤ k * ℓ := by
    simp only [lits, List.length_map, length_toList, card_univ, Fintype.card_prod,
      Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k))
  have h2 : Fintype.card (NodeView k ℓ) ≤ k * 2 ^ (k * ℓ) := by
    refine (Fintype.card_le_of_injective (fun v => (v.node, v.strings)) fun v w h =>
      NodeView.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).trans_eq ?_
    simp [← pow_mul, mul_comm ℓ k]
  calc ∑ v : NodeView k ℓ, (lits v).length ≤ Fintype.card (NodeView k ℓ) * (k * ℓ) := by
        simpa using sum_le_card_nsmul univ _ _ fun v _ => h1 v
    _ ≤ k * 2 ^ (k * ℓ) * (k * k * ℓ) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left k hk))
    _ = _ := by ring

/-! ### Lemma E.3 -/

variable {K : Type} [Field K]

/-- **The network polynomial is a projection of every family complete for grid sums.** If `G` is
complete for grid sums with blow-up `c`, `k ≥ 2`, `ℓ ≥ 1` and `M ≥ c k³ ℓ 2^{kℓ}`, then `f_{k,ℓ}`
is an affine projection of `G.poly M`. -/
theorem isAffineProjection_networkPolynomial {G : PolynomialFamily K} {c : ℕ}
    (hG : GridComplete G c) (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) {M : ℕ}
    (hM : c * k ^ 3 * ℓ * 2 ^ (k * ℓ) ≤ M) :
    IsAffineProjection (networkPolynomial K k ℓ) (G.poly M) := by
  rw [← clauseSum_lits]
  refine hG.isAffineProjection_clauseSum lits (lits_ne_nil hk hℓ) exists_mem_lits _
    (fun _ => Or.inl ⟨_, rfl⟩) ((Nat.mul_le_mul_left c (sum_length_lits_le (by omega))).trans ?_)
  simpa only [mul_assoc] using hM

/-- **Paper: Lemma E.3** (p. 33). Let `2 ≠ 0` in `K`, `k ≥ 2` and `ℓ ≥ 1`. If `PERM_M` is
computed by a circuit with `s` nodes and `M ≥ 3 k³ ℓ 2^{kℓ}`, then `f_{k,ℓ}` is computed by one
with `5 s` nodes. -/
theorem computedWithin_networkPolynomial (h2 : (2 : K) ≠ 0) (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) {M s : ℕ}
    (hM : 3 * k ^ 3 * ℓ * 2 ^ (k * ℓ) ≤ M) (hs : ComputedWithin ((permFamily K).poly M) s) :
    ComputedWithin (networkPolynomial K k ℓ) (5 * s) :=
  hs.of_isAffineProjection
    (isAffineProjection_networkPolynomial (gridComplete_permFamily h2) hk hℓ hM)

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Superpolynomial permanent lower bound (Theorem E.6) -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset MvPolynomial Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.TwoCases

/-- **Paper: Theorem E.6** (no circuits of polynomial size in the flat case, p. 35). In the flat
case, if `2 ≠ 0` in `K`, then for every `C` there is `m₀` such that for `m ≥ m₀` no circuit over
`K` with at most `m ^ C` nodes computes the permanent `PERM_m`. The hypothesis `2 ≠ 0` is that of
Lemma E.3, on which the paper's proof rests. -/
theorem not_computedWithin_permFamily {K : Type} [Field K] (hK : FlatCase K) (h2 : (2 : K) ≠ 0)
    (C : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ¬ ComputedWithin ((permFamily K).poly m) (m ^ C) := by
  -- `k = n ^ 2` with `n = 30 (C + 1)`, and `ℓ = ⌊log_{4^k} m⌋`
  set n := 30 * (C + 1) with hn
  have hk : 2 ≤ n ^ 2 := by nlinarith
  obtain ⟨ℓ₀, hℓ₀⟩ := networkPolynomial_size_ge hK hk
  set ℓ₁ := ℓ₀ + 3 * (n ^ 2) ^ 3 + 1
  have hb : 1 < 2 ^ (2 * n ^ 2) := Nat.one_lt_two_pow (by omega)
  refine ⟨(2 ^ (2 * n ^ 2)) ^ ℓ₁, fun m hm hP => ?_⟩
  set ℓ := Nat.log (2 ^ (2 * n ^ 2)) m
  have hℓ : ℓ₁ ≤ ℓ := Nat.le_log_of_pow_le hb hm
  have hm0 : m ≠ 0 := ((pow_pos (pow_pos two_pos _) ℓ₁).trans_le hm).ne'
  have hlow := Nat.pow_log_le_self (2 ^ (2 * n ^ 2)) hm0
  have hhigh := Nat.lt_pow_succ_log_self hb m
  -- Lemma E.3 applies at `ℓ`
  have hsize : 3 * (n ^ 2) ^ 3 * ℓ * 2 ^ (n ^ 2 * ℓ) ≤ m := by
    have h3 : 3 * (n ^ 2) ^ 3 * ℓ ≤ 2 ^ (n ^ 2 * ℓ) :=
      calc 3 * (n ^ 2) ^ 3 * ℓ ≤ 2 ^ ℓ * 2 ^ ℓ :=
            Nat.mul_le_mul ((Nat.lt_two_pow_self).le.trans' (by omega)) Nat.lt_two_pow_self.le
        _ = 2 ^ (2 * ℓ) := by rw [← pow_add, two_mul]
        _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right ℓ hk)
    calc _ ≤ 2 ^ (n ^ 2 * ℓ) * 2 ^ (n ^ 2 * ℓ) := Nat.mul_le_mul_right _ h3
      _ = (2 ^ (2 * n ^ 2)) ^ ℓ := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ m := hlow
  have h1 := hℓ₀ ℓ (by omega) _ (computedWithin_networkPolynomial h2 hk (by omega) hsize hP)
  -- and `5 m ^ C < 2 ^ (3 + 2 n² (ℓ + 1) C)`
  have h5 : 5 * m ^ C ≤ 2 ^ (3 + 2 * n ^ 2 * (ℓ + 1) * C) := by
    rw [pow_add, pow_mul, pow_mul 2]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hhigh.le C)
  -- so `ℓ n³ / 6 ≤ 3 + 2 n² (ℓ + 1) C`, which is false for `n = 30 (C + 1)`
  have h6 := h1.trans (Nat.cast_le.2 h5)
  push_cast [hn] at h6
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (by positivity) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), ← Real.rpow_natCast 2,
    Real.rpow_le_rpow_left_iff one_lt_two] at h6
  push_cast at h6
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  linarith [mul_nonneg (mul_nonneg (sq_nonneg ((C : ℝ) + 1)) (Nat.cast_nonneg C))
      (sub_nonneg.2 hℓ1),
    mul_nonneg (sq_nonneg ((C : ℝ) + 1)) (Nat.cast_nonneg C),
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := 2) (le_add_of_nonneg_left (Nat.cast_nonneg C))) hℓ1]

end Cslib.Circuits.Arithmetic.Separation.Flat

end

/-! ## Explicit rate in the flat case (Proposition E.10 and Theorem E.11) -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Flat

open Finset Cslib.PartyTensor Cslib.Circuits.Arithmetic.Separation.TwoCases

variable {k : ℕ}

/-- The last step of the proof of Proposition E.10 (p. 37): the three estimates of the wire
exponents and the estimate `c g ≤ √k + δ` of the unit exponent of the ends turn the comparison
`ℓ S1 ≤ k g + ℓ S2 + S3 lg` into `ℓ k √k / 16 ≤ lg`. -/
private theorem rate_numbers {k ℓ c N δ S1 S2 S3 g lg : ℝ} (hk1 : 1 ≤ k) (hℓ : 100 * √k ≤ ℓ)
    (hc : 0 ≤ c) (hN : N = k * (k - 1) / 2) (hδ : δ = 1 / (1000 * k)) (hlog : 0 ≤ lg)
    (hw : N * (1 - δ) ≤ c * S1) (hh : c * S2 ≤ N - 4 / 81 * k + 2 * N * δ)
    (hm : c * S3 ≤ 4 / (9 * √k) + δ) (hg : c * g ≤ √k + δ)
    (h1 : ℓ * S1 ≤ k * g + (ℓ * S2 + S3 * lg)) : ℓ * (k * √k) / 16 ≤ lg := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have h3 : ℓ * (N * (1 - δ)) ≤
      k * (√k + δ) + ℓ * (N - 4 / 81 * k + 2 * N * δ) + (4 / (9 * √k) + δ) * lg := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left hw hℓ0,
      mul_le_mul_of_nonneg_left hh hℓ0, mul_le_mul_of_nonneg_right hm hlog,
      mul_le_mul_of_nonneg_left hg (by linarith : (0 : ℝ) ≤ k)]
  obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ r ^ 2 = k :=
    ⟨√k, Real.one_le_sqrt.2 hk1, Real.sq_sqrt (by linarith)⟩
  rw [Real.sqrt_sq (by linarith)] at h3 hℓ ⊢
  subst hN hδ
  have hr0 : 0 < r := by linarith
  field_simp at h3
  nlinarith [mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ r ^ 4),
    mul_le_mul_of_nonneg_right hr hlog, mul_nonneg hℓ0 (sq_nonneg r), mul_nonneg hℓ0 hr0.le]

/-- Shared proof of Proposition E.10 (exact and approximate): any border cover of `T_{k,ℓ}` by the
two-hub tensors with hub wire dimension `s ≥ 1` forces `2 ^ (ℓ k^{3/2} / 16) ≤ s`. -/
private theorem networkPolynomial_size_ge_of_borderCoveredBy {K : Type} [Field K] (hK : FlatCase K)
    (hk : 2 ≤ k) {ℓ s D : ℕ} (hs : 1 ≤ s) (hℓ : 100 * √k ≤ ℓ)
    (hcov : (push (Sum.inl : (Σ _ : Pair k, Bool) →
      (Σ _ : Pair k, Bool) ⊕ (Finset (Fin k) × Bool)) (networkTensor K k ℓ)).BorderCoveredBy D
      fun S : balancedSets k =>
        hubTensor K ℓ s Sum.inl S (.inr (S.val, true)) (.inr (S.val, false))) :
    (2 : ℝ) ^ ((ℓ : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / 16) ≤ s := by
  classical
  choose! x hx using fun S (hS : S ∈ balancedSets k) => exists_norm_eq_sum_dist_cubeEndPoint_le
    (by omega) S (mem_balancedSets.1 hS).1 (mem_balancedSets.1 hS).2
  let pos : (Σ _ : Pair k, Bool) ⊕ (Finset (Fin k) × Bool) → EuclideanSpace ℝ (Fin k) :=
    Sum.elim (fun a => cubeEndPoint a.1 (bif a.2 then 1 else 0))
      fun o => if o.2 then x o.1 else -x o.1
  set δ : ℝ := 1 / (1000 * k) with hδ
  obtain ⟨F, c, hc, hF, hg⟩ := exists_spectralPoint_cube hK (univ.image pos)
    (univ.image fun a => pos (.inl a)) (image_subset_iff.2 fun _ _ => mem_image_of_mem _ <| by simp)
    ⟨_, mem_image_of_mem _ (mem_univ ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.2 one_pos⟩,
      false⟩)⟩
    (fun _ hy => let ⟨⟨e, d⟩, _, h⟩ := mem_image.1 hy
      ⟨e.low, !d, h ▸ by cases d <;> simp [pos, cubeEndPoint]⟩) (by positivity : 0 < δ)
  let place (z) : univ.image pos := ⟨pos z, mem_image_of_mem _ (mem_univ z)⟩
  set F' := F.pull place
  have hF' (a b) : |c * F'.wireExponent a b - dist (pos a) (pos b)| < δ :=
    F.pull_wireExponent place a b ▸ hF _ _
  have hg' : c * F'.unitExponent Sum.inl ≤ √k + δ :=
    (congrArg (c * ·) ((F.pull_unitExponent _ _).trans (F.unitExponent_congr_range _ _
      (Set.ext fun ⟨_, _⟩ => by simp [place, Subtype.ext_iff])))).trans_le hg
  have : Nonempty (balancedSets k) := (balancedSets_nonempty hk).coe_sort
  obtain ⟨A, hA, hmax⟩ := exists_max_image (balancedSets k)
    (fun S => F' (hubTensor K ℓ s Sum.inl S (.inr (S, true)) (.inr (S, false))))
    (balancedSets_nonempty hk)
  have h2 := (F'.apply_le_of_borderCoveredBy Sum.inl (push Sum.inl (networkTensor K k ℓ))
    (fun _ hq => @Pi.instSubsingleton _ _ fun a => False.elim (hq ⟨a.val, a.property⟩))
    hcov fun S : balancedSets k => hmax S S.property).trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (y := (2 : ℝ) ^ k) (Nat.cast_nonneg _)
      (by exact_mod_cast (Fintype.card_coe _).trans_le (card_balancedSets_le k))
      (F'.unitExponent_nonneg _)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le])) (F'.nonneg _))
  rw [apply_push_networkTensor, apply_hubTensor F' hs, ← Real.rpow_add two_pos,
    Real.rpow_le_rpow_left_iff one_lt_two] at h2
  obtain ⟨hxn, hxs⟩ := hx A hA
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg k) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow, ← Real.le_logb_iff_rpow_le one_lt_two (mod_cast hs)]
  refine rate_numbers (by exact_mod_cast (by omega : 1 ≤ k)) hℓ hc rfl hδ
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hs)) ?_ ?_ ?_ hg' h2
  · rw [← sum_pair_one, sum_mul, mul_sum]
    refine sum_le_sum fun e _ => ?_
    have h3 : dist (pos (.inl ⟨e, false⟩)) (pos (.inl ⟨e, true⟩)) = 1 := dist_cubeEndPoint e
    linarith [(abs_lt.1 (hF' (.inl ⟨e, false⟩) (.inl ⟨e, true⟩))).1]
  · have h3 (e : Pair k) (b : Bool) : c * F'.wireExponent (.inl ⟨e, b⟩)
        (if e.node b ∈ A then .inr (A, true) else .inr (A, false)) ≤
        dist (pos (.inl ⟨e, b⟩)) (if e.node b ∈ A then x A else -x A) + δ := by
      have h4 := (abs_lt.1 (hF' (.inl ⟨e, b⟩)
        (if e.node b ∈ A then .inr (A, true) else .inr (A, false)))).2
      split_ifs at h4 ⊢ <;> exact (sub_lt_iff_lt_add'.1 h4).le
    rw [mul_sum, Fintype.sum_sigma]
    refine (sum_le_sum fun e _ =>
      (Fintype.sum_bool _).trans_le (add_le_add (h3 e true) (h3 e false))).trans ?_
    refine (le_of_eq ?_).trans (add_le_add hxs (le_refl (2 * ((k : ℝ) * (k - 1) / 2) * δ)))
    have hN : (Fintype.card (Pair k) : ℝ) = k * (k - 1) / 2 := by simpa using sum_pair_one (k := k)
    simp only [pos, Sum.elim_inl, Bool.cond_true, Bool.cond_false, Pair.node, sum_add_distrib,
      sum_const, card_univ, nsmul_eq_mul, hN]
    convert (fun a b c d : ℝ => (by ring : b + c * d + (a + c * d) = a + b + 2 * c * d)) _ _ _ _
    all_goals exact if_congr Iff.rfl rfl rfl
  · have h3 : dist (pos (.inr (A, true))) (pos (.inr (A, false))) = 2 * ‖x A‖ := dist_self_neg (x A)
    have h4 : 2 * (2 / (9 * √k)) = 4 / (9 * √k) := by ring
    linarith [hxn, (abs_lt.1 (hF' (.inr (A, true)) (.inr (A, false)))).2]

/-- **Lower bound for the network polynomial** (Proposition E.10 of [AnthropicVPVNP2026], p. 36).
In the flat case, for `k ≥ 2` and `ℓ ≥ 100 √k`, every circuit over `K` for `f_{k,ℓ}` has at least
`2 ^ (ℓ k^{3/2} / 16)` nodes. -/
theorem networkPolynomial_size_ge_of_sqrt_le {K : Type} [Field K] (hK : FlatCase K) (hk : 2 ≤ k)
    {ℓ s : ℕ} (hℓ : 100 * √k ≤ ℓ) (hP : ComputedWithin (networkPolynomial K k ℓ) s) :
    (2 : ℝ) ^ ((ℓ : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / 16) ≤ s :=
  networkPolynomial_size_ge_of_borderCoveredBy hK hk hP.pos hℓ
    (networkTensor_coveredBy_hubTensor hP hk Sum.inl (fun S => .inr (S, true))
      fun S => .inr (S, false)).borderCoveredBy

/-- **Lower bound for approximating circuits of the network polynomial** (Appendix N of
[AnthropicVPVNP2026], Proposition E.10 for approximating circuits). In the flat case, for `k ≥ 2`
and `ℓ ≥ 100 √k`, every circuit approximating `f_{k,ℓ}` has at least `2 ^ (ℓ k^{3/2} / 16)`
nodes. -/
theorem networkPolynomial_approx_size_ge_of_sqrt_le {K : Type} [Field K] (hK : FlatCase K)
    (hk : 2 ≤ k) {ℓ s : ℕ} (hℓ : 100 * √k ≤ ℓ)
    (hP : ApproximatedWithin (networkPolynomial K k ℓ) s) :
    (2 : ℝ) ^ ((ℓ : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / 16) ≤ s :=
  let ⟨_, hcov⟩ := networkTensor_borderCoveredBy_hubTensor hP hk Sum.inl (fun S => .inr (S, true))
    fun S => .inr (S, false)
  networkPolynomial_size_ge_of_borderCoveredBy hK hk hP.pos hℓ hcov

/-! ### Theorem E.11 -/

/-- **From the network polynomial to the bound** (proof of Theorem E.11, p. 37). There is `m₀`,
depending only on `κ`, with the following property for every `P : ℕ → ℕ → Prop`, such as
`P m s`: some circuit with `s` nodes computes the member `m` of a family. Suppose that `P m s`
gives the bound of Proposition E.10 for `5 s`, `2 ^ (ℓ k^{3/2} / 16) ≤ 5 s`, whenever `k ≥ 2`,
`ℓ ≥ 1`, `ℓ ≥ 100 √k` and `κ k³ ℓ 2^{kℓ} ≤ m`. Then `P m s` implies
`2 ^ ((log m)^{4/3} / 1600²) < s` for `m ≥ m₀`. The proof takes `k = r²` and `ℓ = 100 r` for the
largest `r` with `200 r³ ≤ ⌊log m⌋`. -/
theorem exists_two_rpow_lt_of_networkPolynomial (κ : ℕ) : ∃ m₀ : ℕ, ∀ P : ℕ → ℕ → Prop,
    (∀ k ℓ m s : ℕ, 2 ≤ k → 1 ≤ ℓ → 100 * √k ≤ ℓ → κ * k ^ 3 * ℓ * 2 ^ (k * ℓ) ≤ m → P m s →
      (2 : ℝ) ^ ((ℓ : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) / 16) ≤ ((5 * s : ℕ) : ℝ)) →
    ∀ m ≥ m₀, ∀ s, P m s → (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) < s := by
  refine ⟨2 ^ (200 * (κ + 3) ^ 3), fun P hP m hm s hs => ?_⟩
  -- `r` is the largest number with `200 r³ ≤ B = ⌊log m⌋`
  have hm0 : 0 < m := (Nat.two_pow_pos _).trans_le hm
  set B := Nat.log 2 m
  set r := Nat.nthRoot 3 (B / 200)
  have hB : 200 * (κ + 3) ^ 3 ≤ B := Nat.le_log_of_pow_le one_lt_two hm
  have hr : κ + 3 ≤ r := (Nat.le_nthRoot_iff (by norm_num)).2 (by omega)
  have hr3 : 200 * r ^ 3 ≤ B := by
    have : r ^ 3 ≤ B / 200 := Nat.pow_nthRoot_le_iff.2 (.inl (by norm_num))
    omega
  have hBr : B + 1 ≤ 1600 * r ^ 3 := by
    have h1 : B / 200 < (r + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by norm_num) _
    have h2 : (r + 1) ^ 3 ≤ 8 * r ^ 3 :=
      (Nat.pow_le_pow_left (show r + 1 ≤ 2 * r by omega) 3).trans_eq (by ring)
    omega
  -- Lemma E.3 and Proposition E.10 apply to `k = r²` and `ℓ = 100 r`
  have hfit : κ * (r ^ 2) ^ 3 * (100 * r) * 2 ^ (r ^ 2 * (100 * r)) ≤ m := by
    have h1 : κ * (r ^ 2) ^ 3 * (100 * r) ≤ 2 ^ (100 * r ^ 3) :=
      calc κ * (r ^ 2) ^ 3 * (100 * r) ≤ r * (r ^ 2) ^ 3 * (100 * r) := by gcongr; omega
        _ = 100 * r ^ 8 := by ring
        _ ≤ 2 ^ 7 * (2 ^ r) ^ 8 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8)
        _ = 2 ^ (7 + 8 * r) := by ring
        _ ≤ 2 ^ (100 * r ^ 3) := Nat.pow_le_pow_right two_pos
          (by have := Nat.le_self_pow (by norm_num : 3 ≠ 0) r; omega)
    calc _ ≤ 2 ^ (100 * r ^ 3) * 2 ^ (100 * r ^ 3) := by
          rw [show r ^ 2 * (100 * r) = 100 * r ^ 3 by ring]
          exact Nat.mul_le_mul_right _ h1
      _ = 2 ^ (200 * r ^ 3) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hr3
      _ ≤ m := Nat.pow_log_le_self 2 hm0.ne'
  have hlow := hP (r ^ 2) (100 * r) m s (by cast_nlinarith) (by omega)
    (by push_cast; rw [Real.sqrt_sq (by cast_linarith)]) hfit hs
  rw [Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul (by cast_linarith),
    show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hlow
  push_cast at hlow
  -- `log m ≤ 1600 r³ ≤ (12 r)³`, so `(log m)^{4/3} / 1600² ≤ (12 r)⁴ / 1600² ≤ r⁴`
  have hL : Real.logb 2 m ≤ ((12 * r : ℕ) : ℝ) ^ (3 : ℕ) := by
    refine ((Real.logb_lt_iff_lt_rpow one_lt_two (by exact_mod_cast hm0)).2 ?_).le.trans
      (b := ((B + 1 : ℕ) : ℝ)) (by exact_mod_cast hBr.trans (by ring_nf; omega))
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two m
  have hL4 : Real.logb 2 m ^ (4 / 3 : ℝ) ≤ ((12 * r : ℕ) : ℝ) ^ 4 := by
    refine (Real.rpow_le_rpow (Real.logb_nonneg one_lt_two (by exact_mod_cast hm0)) hL
      (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  -- and `8 · 2 ^ (r⁴) ≤ 2 ^ (25 r⁴ / 4) ≤ 5 s`
  have h8 : (2 : ℝ) ^ ((r : ℝ) ^ 4 + 3) ≤ 5 * s :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by cast_nlinarith [one_le_pow₀ (n := 4) (by cast_linarith : (1 : ℝ) ≤ r)])).trans hlow
  rw [Real.rpow_add two_pos] at h8; norm_num at h8
  calc (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) ≤ 2 ^ ((r : ℝ) ^ 4) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by
          rw [div_le_iff₀ (by norm_num)]
          cast_nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 4])
    _ < s := by linarith [Real.rpow_pos_of_pos two_pos ((r : ℝ) ^ 4)]

/-- **The flat case for every family complete for grid sums** (Theorem E.11, p. 37, with
Corollary E.2, p. 32). There is `m₀`, depending only on `κ`, such that in the flat case, for every
family `G` complete for grid sums with blow-up `κ` and `m ≥ m₀`, every circuit for `G.poly m` has
more than `2 ^ ((log m)^{4/3} / 1600²)` nodes. -/
theorem size_gt_of_gridComplete (κ : ℕ) : ∃ m₀ : ℕ, ∀ (K : Type) [Field K], FlatCase K →
    ∀ G : PolynomialFamily K, GridComplete G κ → ∀ m ≥ m₀, ∀ s,
      ComputedWithin (G.poly m) s → (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) < s := by
  obtain ⟨m₀, h⟩ := exists_two_rpow_lt_of_networkPolynomial κ
  exact ⟨m₀, fun K _ hK G hG => h _ fun k ℓ m s hk hℓ hℓk hm hs =>
    networkPolynomial_size_ge_of_sqrt_le hK hk hℓk
      (hs.of_isAffineProjection (isAffineProjection_networkPolynomial hG hk hℓ hm))⟩

/-- **The flat case for approximating circuits of every family complete for grid sums**
(Appendix N of [AnthropicVPVNP2026], Theorem E.11 for approximating circuits). There is `m₀`,
depending only on `κ`, such that in the flat case, for every family `G` complete for grid sums with
blow-up `κ` and `m ≥ m₀`, every circuit approximating `G.poly m` has more than
`2 ^ ((log m)^{4/3} / 1600²)` nodes. -/
theorem approx_size_gt_of_gridComplete (κ : ℕ) : ∃ m₀ : ℕ, ∀ (K : Type) [Field K], FlatCase K →
    ∀ G : PolynomialFamily K, GridComplete G κ → ∀ m ≥ m₀, ∀ s,
      ApproximatedWithin (G.poly m) s → (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) < s := by
  obtain ⟨m₀, h⟩ := exists_two_rpow_lt_of_networkPolynomial κ
  exact ⟨m₀, fun K _ hK G hG => h _ fun k ℓ m s hk hℓ hℓk hm hs =>
    networkPolynomial_approx_size_ge_of_sqrt_le hK hk hℓk
      (hs.of_isAffineProjection (isAffineProjection_networkPolynomial hG hk hℓ hm))⟩

end Cslib.Circuits.Arithmetic.Separation.Flat

namespace Cslib.Circuits.Arithmetic.Separation.TwoCases

/-- **Lower bound for the permanent in the flat case** (Theorem E.11 of [AnthropicVPVNP2026],
p. 37). In the flat case, if `2 ≠ 0` in `K`, there is `m₀` such that for `m ≥ m₀` every circuit
over `K` for the permanent `PERM_m` has more than `2 ^ ((log m)^{4/3} / 1600²)` nodes. -/
theorem FlatCase.perm_size_gt {K : Type} [Field K] (hK : FlatCase K) (h2 : (2 : K) ≠ 0) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, ComputedWithin ((permFamily K).poly m) s →
      (2 : ℝ) ^ (Real.logb 2 m ^ (4 / 3 : ℝ) / 1600 ^ 2) < s :=
  let ⟨m₀, h⟩ := Flat.size_gt_of_gridComplete 3
  ⟨m₀, h K hK _ (gridComplete_permFamily h2)⟩

end Cslib.Circuits.Arithmetic.Separation.TwoCases

end

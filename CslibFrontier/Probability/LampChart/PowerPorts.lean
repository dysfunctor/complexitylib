/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PowerObstructionGraph
public import CslibFrontier.Foundations.Geometry.CAT0.PowerSubclass
public import CslibFrontier.Probability.LampChart.Placement
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
import CslibFrontier.Foundations.Combinatorics.Expander.PoincareSuperposition

/-!
# The power-realizable subclass has no ports

In Section 6 of [OpenAI2026HamiltonianPermanent], superpose a fixed-degree spectral expander
on each proposed port graph. This supplies connectedness and the Euclidean comparison in
the graph obstruction. Every power-realizable table occurs in the power-realizable subclass.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.CAT0.HadamardClass

open Cslib.Probability.LampChart Cslib.RotationOrbit Cslib.CAT0.GridLaw

private theorem comparison {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [Nonempty D] (G : RotationMap A D) {Y : Type*} [MetricSpace Y]
    {b : ℝ} (hG : G.HasPoincareBound Y b) (f : A → Y) {d : A → A → ℝ}
    (hf : ∀ i j, dist (f i) (f j) = d i j) :
    profVar d ≤ b * profEnergy (energyW G) d := by
  rw [profVar, profEnergy, sum_energyW_mul]
  have hh := hG f
  rw [Fintype.expect_prod_type] at hh
  simpa only [← hf, RotationMap.neighbor] using hh

/-- A graph comparison holds for a class precisely when it holds on every allowed table
of its vertices. -/
theorem forall_hasPoincareBound_iff_allowed (M : HadamardClass) {A D : Type} [Fintype A]
    [DecidableEq A] [Nonempty A] [Fintype D] [Nonempty D] (G : RotationMap A D) (b : ℝ) :
    (∀ i : Member M, G.HasPoincareBound i.Y b) ↔
      ∀ d, M.Allowed d → profVar d ≤ b * profEnergy (energyW G) d := by
  constructor
  · rintro h d ⟨Y, _, f, hY, hf⟩
    exact comparison G (h ⟨Y, hY, Nonempty.map f inferInstance⟩) f hf
  · intro h i f
    have hh := h _ (allowed_dist i.mem f)
    rw [profEnergy, sum_energyW_mul] at hh
    rw [Fintype.expect_prod_type]
    exact hh

/-- If the ambient class has no ports, neither does its power-realizable subclass.
The expander used for the Euclidean comparison has degree 120 at every order. -/
theorem not_hasPorts_powerSubclass (M : HadamardClass)
    (hno : ¬RotationMap.HasPorts fun i : Member M => i.Y) :
    ¬RotationMap.HasPorts fun i : Member M.powerSubclass => i.Y := by
  classical
  rintro ⟨D, _, _, b, hb, family⟩
  let C := max b 360000
  have hc : 0 ≤ C := hb.trans (le_max_left _ _)
  let B := C * (Fintype.card D + Fintype.card (Fin 120) : ℝ)
  apply false_of_graphs (M := M) (fun i : Member M => i.Y) (fun i => i.mem) hno
    (Dg := D ⊕ Fin 120) (b := B) (by dsimp [B]; positivity)
  intro N
  obtain ⟨A, _, _, G, hcard, bound⟩ := family (max N 2)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_of_lt_of_le (by omega : 1 < max N 2) hcard)
  let H := RotationMap.expander A
  have conn : H.toSimpleGraph.Connected := H.connected_toSimpleGraph_of_edgeExpansion_pos
    (lt_of_lt_of_le (by norm_num) (RotationMap.le_edgeExpansion_expander A))
  have leGraph : H.toSimpleGraph ≤ (G.union H).toSimpleGraph := by
    rintro i j ⟨hne, k, hk⟩
    exact ⟨hne, .inr k, hk⟩
  have widen {Y : Type} [MetricSpace Y] (d : ℕ) (hd : 0 < d)
      (h : (G.union H).HasPoincareBound Y
        (C * ((Fintype.card D + Fintype.card (Fin 120)) / (d : ℝ)))) :
      (G.union H).HasPoincareBound Y B := by
    intro f
    exact (h f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by exact_mod_cast hd)) hc)
      (expect_nonneg fun _ _ => sq_nonneg _))
  refine ⟨A, inferInstance, inferInstance, inferInstance, G.union H, (le_max_left _ _).trans hcard,
    conn.mono leGraph, ?_, ?_⟩
  · intro ρ hρ _
    obtain ⟨Y, _, f, hY, hf⟩ := hρ.allowed_powerSubclass
    let m : Member M.powerSubclass := ⟨Y, hY, Nonempty.map f inferInstance⟩
    have hcG : G.HasPoincareBound Y C := fun u =>
      (bound m u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (expect_nonneg fun _ _ => sq_nonneg _))
    exact comparison _ (widen _ Fintype.card_pos
      ((G.hasPoincareBound_union H hc).1 hcG)) f hf
  · intro v
    have hE := H.hasPoincareBound_euclidean (by norm_num : (0 : ℝ) < 1 / 360000)
      (RotationMap.spectralExpansion_expander_le A) (A × A)
    have hcH : H.HasPoincareBound (EuclideanSpace ℝ (A × A)) C := by
      intro u
      refine (hE u).trans (mul_le_mul_of_nonneg_right ?_ (expect_nonneg fun _ _ => sq_nonneg _))
      exact le_trans (by norm_num) (le_max_right _ _)
    exact comparison _ (widen _ Fintype.card_pos
      ((G.hasPoincareBound_union H hc).2 hcH)) v fun i j =>
      (dist_comm _ _).trans (dist_eq_norm _ _)

/-- **Lemma 6.3** of [OpenAI2026HamiltonianPermanent]. In a class without ports, no fixed-degree
family of unbounded order has a uniform Poincaré bound on its power-realizable distance tables. -/
theorem false_of_powerRealizable_graphs (M : HadamardClass)
    (hno : ¬RotationMap.HasPorts fun i : Member M => i.Y) {D : Type} [Fintype D] [Nonempty D]
    {b : ℝ} (hb : 0 ≤ b) (family : ∀ N : ℕ, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (_ : Nonempty A) (G : RotationMap A D), N ≤ Fintype.card A ∧
        ∀ d : A → A → ℝ, M.PowerRealizable d → (∀ i j, 0 ≤ d i j) →
          profVar d ≤ b * profEnergy (energyW G) d) : False := by
  apply M.not_hasPorts_powerSubclass hno
  refine ⟨D, inferInstance, inferInstance, b, hb, fun N => ?_⟩
  obtain ⟨A, _, _, _, G, hN, hG⟩ := family N
  refine ⟨A, inferInstance, inferInstance, G, hN, fun i f => ?_⟩
  have hp := powerRealizable_of_allowed_powerSubclass (allowed_dist i.mem f)
  have hh := hG _ hp (fun _ _ => dist_nonneg)
  rw [profEnergy, sum_energyW_mul] at hh
  rw [Fintype.expect_prod_type]
  exact hh

end Cslib.CAT0.HadamardClass

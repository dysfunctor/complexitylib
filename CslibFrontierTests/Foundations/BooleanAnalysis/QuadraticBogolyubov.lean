/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.AdditiveEnergy
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Bogolyubov
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.U3Inverse

import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties

/-!
# Tests for `QuadraticBogolyubov`

Strict `module` client checks verifying:
* concrete finite-dimensional `𝔽₂ⁿ` quadratic variety witnesses (`n = 2` and `n = 4`):
  non-vacuous carriers (`|W₂| = 3`, `|W₄| = 10`), exact algebraic degree `≤ 2`, polar forms,
  7-point quadratic self-correction (`quad_seven_point_recovery`), and 3-vertex sumset recovery
  (`cube_three_vertices_sum`);
* non-vacuous theorem instantiations on dense half-spaces `A_n = {x ∈ 𝔽₂ⁿ : x₀ = 0}` above each
  theorem's quantitative dimension threshold for `robust_linear_bogolyubov` (`n = 34`, retaining
  `finrank ≥ 2`), `PureQuadraticFactor.local_koopman_von_neumann_f2_exp` (retaining `quadCount`,
  `finrank ≥ 2`, `U³`-uniformity `≤ 1 / 4`, plus the negative witness `trivial_factor_halfSpace_u3`
  showing that the trivial factor has `U³`-norm `1 / 2 > 1 / 4`), and `quadratic_bogolyubov_f2_exp`
  (retaining complexity and `4 ≤ |W|`);
* concrete finite-dimensional instantiations of `u3_inverse_f2` on the two-variable quadratic phase
  `(-1)^{x₀ x₁}` on `𝔽₂²` (`concrete_u3_inverse_instantiation`), and of `regularisation_step`
  regularising `varAnd2` against the disjoint singleton `{![1, 1]}`
  (`regularisation_step_subset_witness`, verifying sub-variety carrier and direction inclusion).
-/

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.QuadraticBogolyubov

open Finset Cslib.BooleanAnalysis.DicksonBent Cslib.BooleanAnalysis.QuadraticBogolyubov
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### 1. Concrete `𝔽₂²` and `𝔽₂⁴` quadratic variety witnesses -/

/-- The canonical rank-2 quadratic `q(x) = x₀ x₁` on `𝔽₂²`. -/
@[expose] def quadAnd2 : (Fin 2 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1

/-- The canonical rank-4 quadratic `q(x) = x₀ x₁ + x₂ x₃` on `𝔽₂⁴`. -/
@[expose] def quadAnd4 : (Fin 4 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 2 * x 3

/-- Concrete proof that `quadAnd2` has algebraic degree at most `2`. -/
theorem boolAlgDeg_quadAnd2_le : boolAlgDeg quadAnd2 ≤ 2 := by decide

/-- Concrete proof that `quadAnd4` has algebraic degree at most `2`. -/
theorem boolAlgDeg_quadAnd4_le : boolAlgDeg quadAnd4 ≤ 2 := by decide

/-- Concrete quadratic variety `W₂ = {x ∈ 𝔽₂² : x₀ x₁ = 0}` with `|W₂| = 3` and `0 ∈ W₂`. -/
@[expose] noncomputable def varAnd2 : QuadraticVariety 2 where
  origin := 0
  dir := ⊤
  quadCount := 1
  quads := ![quadAnd2]
  quads_deg := fun j => by
    fin_cases j
    exact boolAlgDeg_quadAnd2_le
  rhs := ![0]

/-- Concrete quadratic variety `W₄ = {x ∈ 𝔽₂⁴ : x₀ x₁ + x₂ x₃ = 0}` with `|W₄| = 10`, `0 ∈ W₄`. -/
@[expose] noncomputable def varAnd4 : QuadraticVariety 4 where
  origin := 0
  dir := ⊤
  quadCount := 1
  quads := ![quadAnd4]
  quads_deg := fun j => by
    fin_cases j
    exact boolAlgDeg_quadAnd4_le
  rhs := ![0]

/-- Non-vacuous finite-dimensional checks on `W₂` and `W₄`: exact cardinalities, membership of `0`,
and exact 7-point self-correction and 3-vertex sumset recovery on `quadAnd2`. -/
theorem concrete_variety_witnesses :
    0 ∈ varAnd2.carrier ∧
    varAnd2.carrier.card = 3 ∧
    0 ∈ varAnd4.carrier ∧
    varAnd4.carrier.card = 10 ∧
    (∀ w x₁ x₂ x₃ : Fin 2 → ZMod 2,
      (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
      quadAnd2 w = quadAnd2 (w + x₁) + quadAnd2 (w + x₂) + quadAnd2 (w + x₃) +
        quadAnd2 (w + x₁ + x₂) + quadAnd2 (w + x₁ + x₃) + quadAnd2 (w + x₂ + x₃) +
        quadAnd2 (w + x₁ + x₂ + x₃)) := by
  have h02 : 0 ∈ varAnd2.carrier := by
    rw [QuadraticVariety.mem_carrier]
    refine ⟨trivial, fun j => by
      fin_cases j
      decide⟩
  have hc2 : varAnd2.carrier.card = 3 := by
    have hset : varAnd2.carrier = univ.filter fun x : Fin 2 → ZMod 2 => x 0 * x 1 = 0 := by
      ext x
      simp [varAnd2, quadAnd2]
    rw [hset]
    decide
  have h04 : 0 ∈ varAnd4.carrier := by
    rw [QuadraticVariety.mem_carrier]
    refine ⟨trivial, fun j => by
      fin_cases j
      decide⟩
  have hc4 : varAnd4.carrier.card = 10 := by
    have hset : varAnd4.carrier =
        univ.filter fun x : Fin 4 → ZMod 2 => x 0 * x 1 + x 2 * x 3 = 0 := by
      ext x
      simp [varAnd4, quadAnd4]
    rw [hset]
    decide
  exact ⟨h02, hc2, h04, hc4, fun w x₁ x₂ x₃ =>
    ⟨cube_three_vertices_sum w x₁ x₂,
      quad_seven_point_recovery boolAlgDeg_quadAnd2_le w x₁ x₂ x₃⟩⟩

/-! ### 2. Non-degenerate theorem instantiations on symbolic dense half-spaces -/

/-- The coordinate half-space `A_n = {x ∈ 𝔽₂ⁿ : x 0 = 0}` for `n ≠ 0`. -/
@[expose] def halfSpace (n : ℕ) [NeZero n] : Finset (Fin n → ZMod 2) :=
  univ.filter fun x => x 0 = 0

/-- The half-space `halfSpace n ⊆ 𝔽₂ⁿ` (`n ≠ 0`) has exact density `1 / 2`. -/
theorem halfSpace_density (n : ℕ) [NeZero n] :
    ((halfSpace n).card : ℝ) / (2 : ℝ) ^ n = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hcard : (halfSpace (m + 1)).card = 2 ^ m := by
    calc (halfSpace (m + 1)).card
        = (univ : Finset (Fin m → ZMod 2)).card := by
            refine (Finset.card_bij (fun y _ => Fin.cons (0 : ZMod 2) y)
              (fun y _ => mem_filter.mpr ⟨mem_univ _, Fin.cons_zero _ _⟩)
              (fun y₁ _ y₂ _ h => funext fun i => by
                simpa using congrFun h i.succ)
              (fun x hx => ⟨Fin.tail x, mem_univ _, funext (Fin.cases (mem_filter.mp hx).2.symm
                fun _ => rfl)⟩)).symm
      _ = 2 ^ m := by simp [Fintype.card_fin, ZMod.card]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Negative witness showing the trivial pure quadratic factor (`dir = ⊤`, `quadCount = 0`) has
exact `U³`-norm `1 / 2 > 1 / 4` on `halfSpace n` for every `n ≠ 0` (including
`n = kvNExpMaxSteps (1 / 4) (1 / 4) * 2 + 2`). -/
theorem trivial_factor_halfSpace_u3 (n : ℕ) [NeZero n] :
    let B₀ : PureQuadraticFactor n :=
      { origin := 0, dir := ⊤, quadCount := 0, quads := Fin.elim0,
        quads_deg := fun j => Fin.elim0 j }
    let f : B₀.dir → ℂ := fun v =>
      indicatorC (halfSpace n) (B₀.origin + v.val) -
        (B₀.condExpect (halfSpace n) (B₀.origin + v.val) : ℂ)
    ∀ [Fintype B₀.dir], gowersNorm 3 f = 1 / 2 ∧ (1 / 4 : ℝ) < gowersNorm 3 f := by
  classical
  intro B₀ f _
  have hce : ∀ x : Fin n → ZMod 2, B₀.condExpect (halfSpace n) x = 1 / 2 := by
    intro x
    have hatom : B₀.atom (fun j => B₀.quads j x) = univ := by
      ext y
      simp [B₀]
    rw [PureQuadraticFactor.condExpect_eq, PureQuadraticFactor.atomDensity_eq, hatom,
      relDensity_univ, halfSpace_density]
  have hf_eq : f = fun v : B₀.dir => (1 / 2 : ℂ) * zmod2SignC (v.val 0) := by
    funext v
    dsimp only [f]
    rw [show B₀.origin = 0 from rfl, zero_add, hce]
    by_cases hv : v.val 0 = 0
    · have hmem : v.val ∈ halfSpace n := mem_filter.mpr ⟨mem_univ _, hv⟩
      simp only [indicatorC, hmem, ite_true, hv, zmod2SignC_zero]
      norm_num
    · have hv1 : v.val 0 = 1 :=
        (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (v.val 0) hv
      have hnot : v.val ∉ halfSpace n := by
        simp [halfSpace, hv]
      simp only [indicatorC, hnot, ite_false, hv1, zmod2SignC_one]
      norm_num
  let χ : AddChar B₀.dir ℂ :=
    { toFun := fun v => zmod2SignC (v.val 0)
      map_zero_eq_one' := zmod2SignC_zero
      map_add_eq_mul' := fun x y => zmod2SignC_add (x.val 0) (y.val 0) }
  have hu3 : gowersNorm 3 f = 1 / 2 := by
    calc gowersNorm 3 f
        = gowersNorm 3 (fun v : B₀.dir => (1 / 2 : ℂ) * χ v) := congrArg (gowersNorm 3) hf_eq
      _ = gowersNorm 3 (fun _ : B₀.dir => (1 / 2 : ℂ)) :=
            gowersNorm_mul_addChar (by decide) (fun _ => (1 / 2 : ℂ)) χ
      _ = ‖(1 / 2 : ℂ)‖ := gowersNorm_const 3 (1 / 2 : ℂ)
      _ = 1 / 2 := by norm_num
  exact ⟨hu3, by linarith⟩

/-- Non-degenerate instantiations of `robust_linear_bogolyubov` (`n = 34`),
`PureQuadraticFactor.local_koopman_von_neumann_f2_exp`
(`n = kvNExpMaxSteps (1 / 4) (1 / 4) * 2 + 2`), and `quadratic_bogolyubov_f2_exp`
(`n = quadBogolyubovExpComplexity (1 / 2) + 3`) on the symbolic half-space `halfSpace`,
retaining dimension, factor complexity, `U³`-uniformity, and variety cardinality outputs above
each theorem's threshold. -/
theorem concrete_bogolyubov_instantiation :
    (∃ V : Submodule (ZMod 2) (Fin 34 → ZMod 2),
      2 ≤ Module.finrank (ZMod 2) V ∧
      ∀ u ∈ V, (1 / 2 : ℝ) ^ 5 * (2 : ℝ) ^ (3 * 34) ≤ (fourSumCount (halfSpace 34) u : ℝ)) ∧
    (let K := PureQuadraticFactor.kvNExpMaxSteps (1 / 4) (1 / 4)
     let AK : Finset (Fin (K * 2 + 2) → ZMod 2) := halfSpace (K * 2 + 2)
     ∃ B : PureQuadraticFactor (K * 2 + 2),
       1 / 4 ≤ B.affineDensity AK ∧
       B.quadCount ≤ K ∧
       2 ≤ Module.finrank (ZMod 2) B.dir ∧
       B.RankAtLeast 2 ∧
       ∀ [Fintype B.dir],
         gowersNorm 3 (fun v : B.dir =>
           indicatorC AK (B.origin + v.val) - (B.condExpect AK (B.origin + v.val) : ℂ)) ≤ 1 / 4) ∧
    (let D := quadBogolyubovExpComplexity (1 / 2)
     let AQ : Finset (Fin (D + 3) → ZMod 2) := halfSpace (D + 3)
     ∃ W : QuadraticVariety (D + 3),
       W.carrier.Nonempty ∧
       W.complexity ≤ D ∧
       4 ≤ W.carrier.card ∧
       ∀ w ∈ W.carrier,
         ∃ x₁ x₂ x₃ : Fin (D + 3) → ZMod 2,
           w + x₁ ∈ AQ ∧ w + x₂ ∈ AQ ∧ w + x₃ ∈ AQ ∧
           w + x₁ + x₂ ∈ AQ ∧ w + x₁ + x₃ ∈ AQ ∧ w + x₂ + x₃ ∈ AQ ∧
           w + x₁ + x₂ + x₃ ∈ AQ ∧
           (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
           ∀ q : (Fin (D + 3) → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
             q w = q (w + x₁) + q (w + x₂) + q (w + x₃) +
               q (w + x₁ + x₂) + q (w + x₁ + x₃) + q (w + x₂ + x₃) + q (w + x₁ + x₂ + x₃)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hA_mul : (1 / 2 : ℝ) * (2 : ℝ) ^ 34 ≤ ((halfSpace 34).card : ℝ) := by
      have hd := halfSpace_density 34
      have hpos : (0 : ℝ) < (2 : ℝ) ^ 34 := by positivity
      have heq := (div_eq_iff hpos.ne').mp hd
      linarith
    have hstep : ∀ {n : ℕ} (A : Finset (Fin n → ZMod 2)),
        (1 / 2 : ℝ) * (2 : ℝ) ^ n ≤ (A.card : ℝ) →
        ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
          ((n : ℝ) - 4 / (1 / 2 : ℝ) ^ 3 ≤ (Module.finrank (ZMod 2) V : ℝ)) ∧
          ∀ u ∈ V, (1 / 2 : ℝ) ^ 5 * (2 : ℝ) ^ (3 * n) ≤ (fourSumCount A u : ℝ) := by
      intro n A hA
      classical
      let R : Finset (Fin n → ZMod 2) := univ.filter fun r =>
        r ≠ 0 ∧ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖
      have ⟨hdim, hfour⟩ := robust_linear_bogolyubov A (by norm_num : (0 : ℝ) < 1 / 2) hA R
        (fun r hr0 hge => mem_filter.mpr ⟨mem_univ r, hr0, hge⟩)
        (fun r hr => by
          obtain ⟨_, hr0, hge⟩ := mem_filter.mp hr
          exact ⟨hr0, by linarith [hge, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) by positivity]⟩)
      exact ⟨annihilatorSubmodule R, hdim, hfour⟩
    obtain ⟨V, hdim, hfour⟩ := hstep (halfSpace 34) hA_mul
    have hdim2 : 2 ≤ Module.finrank (ZMod 2) V := by
      have h32 : ((34 : ℕ) : ℝ) - 4 / (1 / 2 : ℝ) ^ 3 = 2 := by norm_num
      rw [h32] at hdim
      exact_mod_cast hdim
    exact ⟨V, hdim2, hfour⟩
  · dsimp only
    set K := PureQuadraticFactor.kvNExpMaxSteps (1 / 4) (1 / 4)
    obtain ⟨B, hBd, hBq, hBl, hBr, hBu3⟩ := PureQuadraticFactor.local_koopman_von_neumann_f2_exp
      (halfSpace (K * 2 + 2)) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4) 2
    have hdens : 1 / 4 ≤ B.affineDensity (halfSpace (K * 2 + 2)) := by
      have hAK := halfSpace_density (K * 2 + 2)
      linarith
    have hcod := B.linCodim_add_finrank
    exact ⟨B, hdens, hBq, by omega, hBr, hBu3⟩
  · dsimp only
    set D := quadBogolyubovExpComplexity (1 / 2)
    have hdens : (1 / 2 : ℝ) ≤ ((halfSpace (D + 3)).card : ℝ) / (2 : ℝ) ^ (D + 3) :=
      (halfSpace_density (D + 3)).ge
    obtain ⟨W, hW_ne, hW_comp, hW_card, hW_rec⟩ :=
      quadratic_bogolyubov_f2_exp (halfSpace (D + 3)) (by norm_num : (0 : ℝ) < 1 / 2) hdens
    have hcard4 : 4 ≤ W.carrier.card := by
      have hexp : (((D + 3 : ℕ) : ℝ) - (D : ℝ) - 1) = (2 : ℝ) := by
        push_cast
        ring
      rw [hexp] at hW_card
      have h4 : (4 : ℝ) ≤ (W.carrier.card : ℝ) := by
        have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith
      exact_mod_cast h4
    exact ⟨W, hW_ne, hW_comp, hcard4, hW_rec⟩

/-- Non-vacuous instantiation of `u3_inverse_f2` on the quadratic phase `(-1)^{x₀ x₁}` on `𝔽₂²`
(which has `U³`-norm equal to `1`). -/
theorem concrete_u3_inverse_instantiation :
    ∃ q : (Fin 2 → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      u3InverseBound (1 / 2) ≤
        ‖𝔼 x : Fin 2 → ZMod 2, zmod2SignC (quadAnd2 x) * zmod2SignC (q x)‖ := by
  have hf : ∀ x : Fin 2 → ZMod 2, ‖zmod2SignC (quadAnd2 x)‖ ≤ 1 := fun x => by
    rw [norm_zmod2SignC]
  have hu3 : gowersNorm 3 (fun x : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 x)) = 1 := by
    have hall : ∀ (h : Fin 3 → (Fin 2 → ZMod 2)) (x : Fin 2 → ZMod 2),
        iterMulDeriv h (fun y : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 y)) x = 1 := fun h x => by
      have hconj : ∀ a : ZMod 2, (starRingEnd ℂ) (zmod2SignC a) = zmod2SignC a := fun a => by
        unfold zmod2SignC
        simp
      have h1_idx : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
      have h2_idx : ((Fin.succ (0 : Fin 1)).succ : Fin 3) = 2 := rfl
      simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, hconj,
        ← zmod2SignC_add, h1_idx, h2_idx]
      have h7 := quad_seven_point_recovery boolAlgDeg_quadAnd2_le x (h 0) (h 1) (h 2)
      have hsum : quadAnd2 (x + h 0 + h 1 + h 2) + quadAnd2 (x + h 0 + h 1) +
          (quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 0)) +
          (quadAnd2 (x + h 1 + h 2) + quadAnd2 (x + h 1) +
            (quadAnd2 (x + h 2) + quadAnd2 x)) = 0 := by
        have hrearr :
            quadAnd2 (x + h 0 + h 1 + h 2) + quadAnd2 (x + h 0 + h 1) +
              (quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 0)) +
              (quadAnd2 (x + h 1 + h 2) + quadAnd2 (x + h 1) +
                (quadAnd2 (x + h 2) + quadAnd2 x)) =
            quadAnd2 x + (quadAnd2 (x + h 0) + quadAnd2 (x + h 1) + quadAnd2 (x + h 2) +
              quadAnd2 (x + h 0 + h 1) + quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 1 + h 2) +
              quadAnd2 (x + h 0 + h 1 + h 2)) := by ring
        rw [hrearr, ← h7]
        exact CharTwo.add_self_eq_zero _
      rw [hsum, zmod2SignC_zero]
    have h1 : gowersNormPow 3 (fun x : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 x)) = 1 := by
      rw [gowersNormPow_eq]
      simp_rw [hall]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, mul_one]
      norm_num
    rw [gowersNorm_eq, h1, norm_one, Real.one_rpow]
  refine u3_inverse_f2 hf (by norm_num : (0 : ℝ) < 1 / 2) ?_
  rw [hu3]
  norm_num

/-- Positive witness for `regularisation_step`: regularising `varAnd2` at rank `3` against the
disjoint singleton `{![1, 1]}` yields a nonempty sub-variety `W'` with
`W'.carrier ⊆ varAnd2.carrier`, `W'.dir ≤ varAnd2.dir`, `W'.RankAtLeast 3`, and
`![1, 1] ∉ W'.carrier`. -/
theorem regularisation_step_subset_witness :
    ∃ W' : QuadraticVariety 2,
      W'.carrier.Nonempty ∧
      W'.carrier ⊆ varAnd2.carrier ∧
      W'.dir ≤ varAnd2.dir ∧
      W'.RankAtLeast 3 ∧
      ![(1 : ZMod 2), 1] ∉ W'.carrier := by
  have hne : varAnd2.carrier.Nonempty := ⟨0, concrete_variety_witnesses.1⟩
  obtain ⟨W', hW'_ne, hsub, hdir, _, _, hrank, _⟩ :=
    regularisation_step (R := 3) varAnd2 {![1, 1]} hne
  have hnot : ![(1 : ZMod 2), 1] ∉ varAnd2.carrier := by
    rw [QuadraticVariety.mem_carrier]
    rintro ⟨_, hq⟩
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [varAnd2, quadAnd2] using hq (0 : Fin 1))
  exact ⟨W', hW'_ne, hsub, hdir, hrank, fun hmem => hnot (hsub hmem)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.QuadraticBogolyubov

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.FixedPointTrig
public import CslibFrontier.Computability.PolyTime.GaussianWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polynomial-time 1-D discrete Gaussian interval masses and tree branching angles

Original deterministic multi-tape Turing machine polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime`) fixed-point evaluators for the interval-mass and
Grover–Rudolph branching-angle primitives supporting 1-D Gaussian state preparation toward Regev's
quantum worst-case to average-case lattice reduction ([Regev2009], tracking issue `#1213`).

Reuses `Cslib.GaussianWeight.{gaussianClipRadius, evalGaussWeight}` for clipped Gaussian weights
and `Cslib.FixedPointTrig.{dyadicHalfPiAngle, fixedArccosSqrt}` for binary-search `arccos(√p)`.
On any integer interval `[a, b)`, `gaussianIntervalMass` clips to `[-R, R]` and switches between
exact integer summation (when the clipped length `L ≤ max 1 quadPoints`) and composite-midpoint
quadrature otherwise, running in polynomial time even when `s = √sSq` is exponential in the
security parameter.

## Main definitions

* `Cslib.GaussianTreeAngles.exactGaussianIntervalMass`: exact integer-interval Gaussian mass.
* `Cslib.GaussianTreeAngles.gaussianIntervalMass`: clipped hybrid exact/midpoint mass evaluator.
* `Cslib.GaussianTreeAngles.gaussianIntervalAngle`: branching angle for `[a, mid) ∪ [mid, b)`.
* `Cslib.GaussianTreeAngles.GaussianTreeInput`, `Cslib.GaussianTreeAngles.dyadicLeft`,
  `Cslib.GaussianTreeAngles.dyadicMid`, `Cslib.GaussianTreeAngles.dyadicRight`,
  `Cslib.GaussianTreeAngles.gaussianTreeAngle`: framed input structure, dyadic endpoints, and
  polynomial-time dyadic tree branching angle evaluator.

## Main results

* `Cslib.GaussianTreeAngles.abs_gaussianIntervalMass_div_sub_le`,
  `Cslib.GaussianTreeAngles.computableInPolyTime_gaussianIntervalMass`: sharp interval-mass
  approximation error bound (via unimodal total variation) and polynomial-time certificate.
* `Cslib.GaussianTreeAngles.gaussianIntervalAngle_spec_of_error`,
  `Cslib.GaussianTreeAngles.gaussianTreeAngle_spec`,
  `Cslib.GaussianTreeAngles.computableInPolyTime_gaussianTreeAngle`: amplitude accuracy and
  polynomial-time certificates for `gaussianIntervalAngle` and `gaussianTreeAngle`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.GaussianTreeAngles

open Turing.MultiTapeTM ComputableInPolyTime Cslib.FixedPointTrig Cslib.GaussianWeight

/-! ### 1. Unimodal midpoint quadrature and elementary 1-D Gaussian tail bounds -/

private theorem sum_range_le_sum_shifted {f : ℝ → ℝ} (hmono : Monotone f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {u v : ℕ → ℝ} {M S : ℕ} (huv : ∀ j, u j ≤ v (j + S)) :
    ∑ j ∈ Finset.range M, f (u j) ≤ ∑ j ∈ Finset.range M, f (v j) + (S : ℝ) := by
  by_cases hSM : S ≤ M
  · conv_lhs => rw [show M = (M - S) + S from (Nat.sub_add_cancel hSM).symm, Finset.sum_range_add]
    have hhead : ∑ j ∈ Finset.range (M - S), f (u j) ≤ ∑ j ∈ Finset.range M, f (v j) := calc
      ∑ j ∈ Finset.range (M - S), f (u j) ≤
          ∑ j ∈ Finset.range (M - S), f (v (j + S)) :=
        Finset.sum_le_sum fun j _ => hmono (huv j)
      _ = ∑ j ∈ Finset.range (M - S), f (v (S + j)) :=
        Finset.sum_congr rfl fun j _ => by rw [add_comm]
      _ ≤ ∑ j ∈ Finset.range S, f (v j) + ∑ j ∈ Finset.range (M - S), f (v (S + j)) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf0 _)
      _ = ∑ j ∈ Finset.range (S + (M - S)), f (v j) := (Finset.sum_range_add _ S (M - S)).symm
      _ = ∑ j ∈ Finset.range M, f (v j) := by rw [Nat.add_sub_cancel' hSM]
    have htail : ∑ j ∈ Finset.range S, f (u (M - S + j)) ≤ (S : ℝ) :=
      (Finset.sum_le_sum fun j _ => hf1 _).trans_eq (by simp)
    linarith
  · have hMle : (M : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_of_not_ge hSM
    have h1 : ∑ j ∈ Finset.range M, f (u j) ≤ (M : ℝ) :=
      (Finset.sum_le_sum fun j _ => hf1 _).trans_eq (by simp)
    have h2 : 0 ≤ ∑ j ∈ Finset.range M, f (v j) := Finset.sum_nonneg fun j _ => hf0 _
    linarith

private theorem abs_discrete_sub_midpoint_le_of_monotone {f : ℝ → ℝ}
    (hmono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (a : ℤ) (L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    |(N : ℝ) * (∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ))) -
        (L : ℝ) * (∑ i ∈ Finset.range N,
          f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))| ≤
      (L : ℝ) + (N : ℝ) := by
  let p : ℕ → ℝ := fun j => (a : ℝ) + ((j / N : ℕ) : ℝ)
  let q : ℕ → ℝ := fun j =>
    (a : ℝ) + ((2 * (j / L) + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)
  have hsum_p : ∑ j ∈ Finset.range (L * N), f (p j) =
      (N : ℝ) * ∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ)) := by
    rw [mul_comm L N]
    simpa only [p, nsmul_eq_mul] using
      Finset.sum_range_mul_div (fun k => f ((a : ℝ) + (k : ℝ))) L N
  have hsum_q : ∑ j ∈ Finset.range (L * N), f (q j) =
      (L : ℝ) * ∑ i ∈ Finset.range N,
        f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)) := by
    simpa only [q, nsmul_eq_mul] using
      Finset.sum_range_mul_div (fun i =>
        f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ))) N L
  have h2Npos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpq (j : ℕ) : p j ≤ q (j + (L + N)) := by
    dsimp only [p, q]
    have hnat : (j / N) * (2 * N) ≤ (2 * ((j + (L + N)) / L) + 1) * L := by
      nlinarith [Nat.div_mul_le_self j N, Nat.lt_mul_div_succ (j + (L + N)) hL]
    have hr : ((j / N : ℕ) : ℝ) ≤
        ((2 * ((j + (L + N)) / L) + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ) :=
      (le_div_iff₀ h2Npos).mpr (by exact_mod_cast hnat)
    linarith
  have hqp (j : ℕ) : q j ≤ p (j + (L + N)) := by
    dsimp only [p, q]
    have hnat : (2 * (j / L) + 1) * L ≤ ((j + (L + N)) / N) * (2 * N) := by
      nlinarith [Nat.div_mul_le_self j L, Nat.lt_mul_div_succ (j + (L + N)) hN]
    have hr : ((2 * (j / L) + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ) ≤
        (((j + (L + N)) / N : ℕ) : ℝ) :=
      (div_le_iff₀ h2Npos).mpr (by exact_mod_cast hnat)
    linarith
  have hA := sum_range_le_sum_shifted hmono hf0 hf1 (M := L * N) hpq
  have hB := sum_range_le_sum_shifted hmono hf0 hf1 (M := L * N) hqp
  rw [Nat.cast_add] at hA hB
  rw [← hsum_p, ← hsum_q, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem abs_discrete_sub_midpoint_le_of_antitone {f : ℝ → ℝ}
    (hanti : Antitone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (a : ℤ) (L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    |(N : ℝ) * (∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ))) -
        (L : ℝ) * (∑ i ∈ Finset.range N,
          f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))| ≤
      (L : ℝ) + (N : ℝ) := by
  have h := abs_discrete_sub_midpoint_le_of_monotone (f := fun x => 1 - f x)
    (fun x y hxy => by linarith [hanti hxy])
    (fun x => by linarith [hf1 x]) (fun x => by linarith [hf0 x]) a L N hL hN
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, show ∀ x y : ℝ, (N : ℝ) * ((L : ℝ) - x) - (L : ℝ) * ((N : ℝ) - y) =
      -((N : ℝ) * x - (L : ℝ) * y) by intros; ring, abs_neg] using h

/-- Exact discrete Gaussian mass `∑_{z ∈ [a, b)} exp(-π z² / sSq)` on an integer interval. -/
@[expose] noncomputable def exactGaussianIntervalMass (sSq : ℝ) (a b : ℤ) : ℝ :=
  ∑ z ∈ Finset.Ico a b, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)

/-- `exactGaussianIntervalMass` is always nonnegative. -/
theorem exactGaussianIntervalMass_nonneg (sSq : ℝ) (a b : ℤ) :
    0 ≤ exactGaussianIntervalMass sSq a b :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- `exactGaussianIntervalMass` is strictly positive on every nonempty interval `a < b`. -/
theorem exactGaussianIntervalMass_pos (sSq : ℝ) {a b : ℤ} (hab : a < b) :
    0 < exactGaussianIntervalMass sSq a b :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩

/-- On a singleton interval `[a, a + 1)`, `exactGaussianIntervalMass` evaluates to the Gaussian
weight at `a`. -/
theorem exactGaussianIntervalMass_singleton (sSq : ℝ) (a : ℤ) :
    exactGaussianIntervalMass sSq a (a + 1) = Real.exp (-Real.pi * (a : ℝ) ^ 2 / sSq) := by
  unfold exactGaussianIntervalMass
  have hIco : Finset.Ico a (a + 1) = {a} := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]

/-- Additivity of `exactGaussianIntervalMass` across consecutive intervals `[a, mid) ∪ [mid, b)`. -/
theorem exactGaussianIntervalMass_add (sSq : ℝ) {a mid b : ℤ} (ham : a ≤ mid) (hmb : mid ≤ b) :
    exactGaussianIntervalMass sSq a mid + exactGaussianIntervalMass sSq mid b =
      exactGaussianIntervalMass sSq a b := by
  unfold exactGaussianIntervalMass
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a mid b),
    Finset.Ico_union_Ico_eq_Ico ham hmb]

private theorem exactGaussianIntervalMass_eq_range (sSq : ℝ) (a : ℤ) (L : ℕ) :
    exactGaussianIntervalMass sSq a (a + (L : ℤ)) =
      ∑ k ∈ Finset.range L, Real.exp (-Real.pi * ((a : ℝ) + (k : ℝ)) ^ 2 / sSq) := by
  unfold exactGaussianIntervalMass
  refine Finset.sum_nbij (fun z => (z - a).toNat) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_Ico] at hz
    rw [Finset.mem_range]
    omega
  · intro z₁ hz₁ z₂ hz₂ h
    rw [Finset.mem_coe, Finset.mem_Ico] at hz₁ hz₂
    dsimp only at h
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨a + (k : ℤ), ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega
  · intro z hz
    rw [Finset.mem_Ico] at hz
    have hcast : (z : ℝ) = (a : ℝ) + (((z - a).toNat : ℕ) : ℝ) := by
      exact_mod_cast (show z = a + ((z - a).toNat : ℤ) by omega)
    rw [hcast]

/-- Unimodal composite-midpoint quadrature error bound for `exp(-π x² / sSq)` via the
monotone/antitone decomposition `g = g₁ + g₂ - 1` on `ℝ`. -/
private theorem abs_exactGaussianIntervalMass_sub_midpoint_le {sSq : ℝ} (hsSq : 0 < sSq)
    (a : ℤ) (L N : ℕ) (hN : 0 < N) :
    |exactGaussianIntervalMass sSq a (a + (L : ℤ)) -
        ((L : ℝ) / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            Real.exp (-Real.pi *
              ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2 / sSq)| ≤
      2 * ((L : ℝ) / (N : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [exactGaussianIntervalMass]
  let g : ℝ → ℝ := fun x => Real.exp (-Real.pi * x ^ 2 / sSq)
  let g₁ : ℝ → ℝ := fun x => if x ≤ 0 then g x else 1
  let g₂ : ℝ → ℝ := fun x => g₁ (-x)
  have hg_le1 (x : ℝ) : g x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg x]) hsSq.le)
  have hg_decomp (x : ℝ) : g x = g₁ x + g₂ x - 1 := by
    dsimp only [g₁, g₂]
    split_ifs with h1 h2 h2
    · simp [g, show x = 0 by linarith]
    · ring
    · simp only [g, neg_sq]
      ring
    · linarith
  have hg₁_mono : Monotone g₁ := fun x y hxy => by
    dsimp only [g₁]
    split_ifs with hx hy hy
    · have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
      exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, hsq]) hsSq.le)
    · exact hg_le1 x
    · linarith
    · exact le_rfl
  have hg₁_nn (x : ℝ) : 0 ≤ g₁ x := by
    dsimp only [g₁]
    split_ifs <;> linarith [Real.exp_pos (-Real.pi * x ^ 2 / sSq)]
  have hg₁_le1 (x : ℝ) : g₁ x ≤ 1 := by
    dsimp only [g₁]
    split_ifs <;> linarith [hg_le1 x]
  have h1 := abs_discrete_sub_midpoint_le_of_monotone hg₁_mono hg₁_nn hg₁_le1 a L N hL hN
  have h2 := abs_discrete_sub_midpoint_le_of_antitone (fun _ _ hxy => hg₁_mono (neg_le_neg hxy))
    (fun x => hg₁_nn (-x)) (fun x => hg₁_le1 (-x)) a L N hL hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let diff (h : ℝ → ℝ) : ℝ :=
    (N : ℝ) * ∑ k ∈ Finset.range L, h ((a : ℝ) + (k : ℝ)) -
      (L : ℝ) * ∑ i ∈ Finset.range N,
        h ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ))
  have hcomb : |diff g| ≤ 2 * ((L : ℝ) + (N : ℝ)) := by
    have heq : diff g = diff g₁ + diff g₂ := by
      dsimp only [diff]
      simp_rw [hg_decomp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    exact heq ▸ (abs_add_le _ _).trans (by linarith)
  rw [exactGaussianIntervalMass_eq_range]
  have hrew :
      (∑ k ∈ Finset.range L, g ((a : ℝ) + (k : ℝ))) -
          ((L : ℝ) / (N : ℝ)) * ∑ i ∈ Finset.range N,
            g ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)) =
        diff g / (N : ℝ) := by
    dsimp only [diff]
    field_simp [hNpos.ne']
  rw [show _ = diff g / (N : ℝ) from hrew, abs_div, abs_of_pos hNpos]
  exact (div_le_div_of_nonneg_right hcomb hNpos.le).trans_eq (by field_simp [hNpos.ne'])

private theorem sum_gaussianExp_one_side_tail_le {sSq : ℝ} (hsSq : 0 < sSq) {tail R : ℕ}
    (htail : 1 ≤ tail) (hR : (tail : ℝ) * Real.sqrt sSq < (R : ℝ))
    (T : Finset ℤ) (hT : ∀ z ∈ T, R ≤ z.natAbs) (hinj : Set.InjOn Int.natAbs (T : Set ℤ)) :
    ∑ z ∈ T, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      (1 + Real.sqrt sSq) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
  set s := Real.sqrt sSq
  have hs : 0 < s := Real.sqrt_pos.mpr hsSq
  set u : ℝ := 2 * Real.pi * (tail : ℝ) / s
  have hu : 0 < u := div_pos (by cast_nlinarith only [htail, Real.pi_pos]) hs
  set r : ℝ := Real.exp (-u)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hinv_geom : 1 / (1 - r) ≤ 1 + s := by
    have hsu : 1 ≤ s * u := by
      rw [show s * u = 2 * Real.pi * (tail : ℝ) from mul_div_cancel₀ _ hs.ne']
      cast_nlinarith only [htail, Real.pi_gt_three]
    have hr_le : r ≤ (1 + u)⁻¹ := by
      rw [show r = (Real.exp u)⁻¹ from Real.exp_neg u]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
    have h1u : 1 ≤ (1 + s) * (1 - (1 + u)⁻¹) := by
      have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        field_simp
        ring
      rw [hsub, ← mul_div_assoc, one_le_div (by positivity)]
      nlinarith
    rw [div_le_iff₀ (sub_pos.mpr hr1)]
    nlinarith
  have hterm_z (z : ℤ) (hz : z ∈ T) :
      Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
        Real.exp (-Real.pi * (tail : ℝ) ^ 2) * r ^ (z.natAbs - R) := by
    set m := z.natAbs - R
    have hz_sq : ((R + m : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
      rw [Nat.add_sub_of_le (hT z hz), ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [← hz_sq, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, ← Real.sq_sqrt hsSq.le,
      div_le_iff₀ (pow_pos hs 2)]
    have hsq : ((tail : ℝ) * s) ^ 2 + 2 * ((tail : ℝ) * s) * (m : ℝ) ≤ ((R + m : ℕ) : ℝ) ^ 2 := by
      cast_nlinarith [hR, show (0 : ℝ) ≤ (tail : ℝ) * s by positivity]
    have hrew : (-Real.pi * (tail : ℝ) ^ 2 + (m : ℝ) * -u) * s ^ 2 =
        -Real.pi * (((tail : ℝ) * s) ^ 2 + 2 * ((tail : ℝ) * s) * (m : ℝ)) := by
      dsimp only [u]
      field_simp [hs.ne']
      ring
    nlinarith [Real.pi_pos, hrew]
  let M : ℕ := T.sup Int.natAbs + 1
  have hφ_inj : Set.InjOn (fun z : ℤ => z.natAbs - R) (T : Set ℤ) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have := hT z₁ hz₁
    have := hT z₂ hz₂
    dsimp only at hEq
    exact hinj hz₁ hz₂ (by omega)
  have hsub : T.image (fun z : ℤ => z.natAbs - R) ⊆ Finset.range M := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    have := Finset.le_sup (f := Int.natAbs) hz
    exact Finset.mem_range.mpr (by omega)
  have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (sub_pos.mpr hr1).le
  calc
    ∑ z ∈ T, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)
        ≤ Real.exp (-Real.pi * (tail : ℝ) ^ 2) * ∑ z ∈ T, r ^ (z.natAbs - R) :=
      (Finset.sum_le_sum hterm_z).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-Real.pi * (tail : ℝ) ^ 2) * ∑ m ∈ Finset.range M, r ^ m :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_image hφ_inj).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hr0 _))
        (Real.exp_pos _).le
    _ ≤ (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left (hgeom.trans hinv_geom) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)

/-- Elementary two-sided finite-sum tail bound for `exp(-π z² / sSq)` outside `|z| < R`. -/
private theorem sum_gaussianExp_tail_le {sSq : ℝ} (hsSq : 0 < sSq) {tail R : ℕ}
    (htail : 1 ≤ tail) (hR : (tail : ℝ) * Real.sqrt sSq < (R : ℝ))
    (S : Finset ℤ) (hS : ∀ z ∈ S, (R : ℤ) ≤ |z|) :
    ∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      2 * (1 + Real.sqrt sSq) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
  have hnat (z : ℤ) (hz : z ∈ S) : R ≤ z.natAbs := by
    have h := hS z hz
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have h1 := sum_gaussianExp_one_side_tail_le hsSq htail hR (S.filter (0 ≤ ·))
    (fun z hz => hnat z (Finset.mem_filter.mp hz).1)
    (fun z₁ hz₁ z₂ hz₂ hEq => by
      have := (Finset.mem_filter.mp hz₁).2
      have := (Finset.mem_filter.mp hz₂).2
      omega)
  have h2 := sum_gaussianExp_one_side_tail_le hsSq htail hR (S.filter (¬ 0 ≤ ·))
    (fun z hz => hnat z (Finset.mem_filter.mp hz).1)
    (fun z₁ hz₁ z₂ hz₂ hEq => by
      have := (Finset.mem_filter.mp hz₁).2
      have := (Finset.mem_filter.mp hz₂).2
      omega)
  rw [← Finset.sum_filter_add_sum_filter_not S (0 ≤ ·)]
  linarith

private theorem abs_ratio_sub_ratio_le {wL wR wLHat wRHat E : ℝ}
    (hW : 0 < wL + wR)
    (hwLHat : 0 ≤ wLHat) (hwRHat : 0 ≤ wRHat) (hWHat : 0 < wLHat + wRHat)
    (hL : |wLHat - wL| ≤ E) (hR : |wRHat - wR| ≤ E) :
    |wLHat / (wLHat + wRHat) - wL / (wL + wR)| ≤ E / (wL + wR) := by
  have hident : wLHat / (wLHat + wRHat) - wL / (wL + wR) =
      (wRHat / (wLHat + wRHat)) * ((wLHat - wL) / (wL + wR)) -
      (wLHat / (wLHat + wRHat)) * ((wRHat - wR) / (wL + wR)) := by
    field_simp [hW.ne', hWHat.ne']
    ring
  rw [hident]
  have hα0 : 0 ≤ wLHat / (wLHat + wRHat) := div_nonneg hwLHat hWHat.le
  have hβ0 : 0 ≤ wRHat / (wLHat + wRHat) := div_nonneg hwRHat hWHat.le
  calc
    _ ≤ |(wRHat / (wLHat + wRHat)) * ((wLHat - wL) / (wL + wR))| +
        |(wLHat / (wLHat + wRHat)) * ((wRHat - wR) / (wL + wR))| := abs_sub _ _
    _ = (wRHat / (wLHat + wRHat)) * (|wLHat - wL| / (wL + wR)) +
        (wLHat / (wLHat + wRHat)) * (|wRHat - wR| / (wL + wR)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hα0, abs_div, abs_div, abs_of_pos hW]
    _ ≤ (wRHat / (wLHat + wRHat)) * (E / (wL + wR)) +
        (wLHat / (wLHat + wRHat)) * (E / (wL + wR)) := by gcongr
    _ = E / (wL + wR) := by
      field_simp [hWHat.ne']
      ring

/-! ### 2. Fixed-point 1-D Gaussian interval mass and Grover–Rudolph tree angles -/

/-- Left endpoint of `[a, b)` clipped to `[-R, R]`. -/
private def clippedLeft (sSq : ℚ) (tail : ℕ) (a : ℤ) : ℤ :=
  let R := gaussianClipRadius sSq tail
  if a ≤ -(R : ℤ) then -(R : ℤ) else a

/-- Right endpoint of `[a, b)` clipped to `[-R, R]`. -/
private def clippedRight (sSq : ℚ) (tail : ℕ) (b : ℤ) : ℤ :=
  let R := gaussianClipRadius sSq tail
  if b ≤ (R : ℤ) then b else (R : ℤ)

/-- Nonnegative integer length of the clipped interval `[a', b')`. -/
private def clippedLen (sSq : ℚ) (tail : ℕ) (a b : ℤ) : ℕ :=
  (clippedRight sSq tail b - clippedLeft sSq tail a).toNat

/-- Positive quadrature budget `max 1 quadPoints`. -/
private def effQuadPoints (quadPoints : ℕ) : ℕ :=
  if quadPoints = 0 then 1 else quadPoints

/-- Exact-integer-sum branch of `gaussianIntervalMass` at common scale `2 ^ prec * Nq`. -/
private def exactSumBranch (sSq : ℚ) (tail prec Nq L : ℕ) (a' : ℤ) : ℕ :=
  Nq * ((List.range Nq).map fun i =>
    if i < L then evalGaussWeight sSq tail prec ((a' + (i : ℤ) : ℤ) : ℚ) else 0).sum

/-- Composite-midpoint branch of `gaussianIntervalMass` at common scale `2 ^ prec * Nq`. -/
private def midpointSumBranch (sSq : ℚ) (tail prec Nq L : ℕ) (a' : ℤ) : ℕ :=
  L * ((List.range Nq).map fun i =>
    evalGaussWeight sSq tail prec
      ((a' : ℚ) + ((2 * i + 1 : ℕ) : ℚ) * (L : ℚ) / ((2 * Nq : ℕ) : ℚ))).sum

/-- Clipped hybrid exact-sum / composite-midpoint fixed-point evaluator for the centered 1-D
discrete Gaussian mass on `[a, b)`, returned at common scale `2 ^ prec * max 1 quadPoints`. -/
def gaussianIntervalMass (sSq : ℚ) (tail prec quadPoints : ℕ) (a b : ℤ) : ℕ :=
  let a' := clippedLeft sSq tail a
  let L := clippedLen sSq tail a b
  let Nq := effQuadPoints quadPoints
  if L = 0 then 0
  else if L ≤ Nq then exactSumBranch sSq tail prec Nq L a'
  else midpointSumBranch sSq tail prec Nq L a'

private theorem clippedLeft_eq_max (sSq : ℚ) (tail : ℕ) (a : ℤ) :
    clippedLeft sSq tail a = max a (-(gaussianClipRadius sSq tail : ℤ)) := by
  unfold clippedLeft
  dsimp only
  by_cases h : a ≤ -(gaussianClipRadius sSq tail : ℤ)
  · rw [ite_eq_left h, max_eq_right h]
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

private theorem clippedRight_eq_min (sSq : ℚ) (tail : ℕ) (b : ℤ) :
    clippedRight sSq tail b = min b (gaussianClipRadius sSq tail : ℤ) := by
  unfold clippedRight
  dsimp only
  by_cases h : b ≤ (gaussianClipRadius sSq tail : ℤ)
  · rw [ite_eq_left h, min_eq_left h]
  · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]

section IntervalBranchBounds

private theorem abs_sum_evalGaussWeight_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec n : ℕ) (pts : ℕ → ℚ)
    (hpts : ∀ i < n, |(pts i : ℝ)| ≤ (gaussianClipRadius sSq tail : ℝ)) :
    |∑ i ∈ Finset.range n,
        ((evalGaussWeight sSq tail prec (pts i) : ℝ) / (2 : ℝ) ^ prec -
          Real.exp (-Real.pi * (pts i : ℝ) ^ 2 / (sSq : ℝ)))| ≤
      (n : ℝ) / (2 : ℝ) ^ prec := by
  have hR_bound : (gaussianClipRadius sSq tail : ℝ) ≤ ((tail : ℝ) + 3) * Real.sqrt (sSq : ℝ) := by
    linarith [gaussianClipRadius_le sSq hsSq tail]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
          |(evalGaussWeight sSq tail prec (pts i) : ℝ) / (2 : ℝ) ^ prec -
            Real.exp (-Real.pi * (pts i : ℝ) ^ 2 / (sSq : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) ^ (-(prec : ℤ)) :=
      Finset.sum_le_sum fun i hi =>
        abs_evalGaussWeight_div_sub_le sSq hsSq tail prec (pts i)
          ((hpts i (Finset.mem_range.mp hi)).trans hR_bound)
    _ = (n : ℝ) / (2 : ℝ) ^ prec := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem abs_exactSumBranch_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec Nq L : ℕ) (hNq : 1 ≤ Nq) (hLle : L ≤ Nq)
    (a' : ℤ) (ha' : -(gaussianClipRadius sSq tail : ℤ) ≤ a')
    (hb' : a' + (L : ℤ) ≤ (gaussianClipRadius sSq tail : ℤ)) :
    |(exactSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a' (a' + (L : ℤ))| ≤
      (L : ℝ) / (2 : ℝ) ^ prec := by
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr hNq
  have hscale :
      (exactSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) =
        ∑ i ∈ Finset.range L,
          (evalGaussWeight sSq tail prec ((a' + (i : ℤ) : ℤ) : ℚ) : ℝ) / (2 : ℝ) ^ prec := by
    unfold exactSumBranch
    have hfilt : (Finset.range Nq).filter (· < L) = Finset.range L := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [List.sum_map_range_eq_sum_range, ← Finset.sum_filter, hfilt,
      Nat.cast_mul, Nat.cast_sum, mul_comm ((2 : ℝ) ^ prec),
      mul_div_mul_left _ _ hNq_pos.ne', Finset.sum_div]
  rw [hscale, exactGaussianIntervalMass_eq_range, ← Finset.sum_sub_distrib]
  have hpts : ∀ i < L, |((((a' + (i : ℤ) : ℤ) : ℚ) : ℝ))| ≤ (gaussianClipRadius sSq tail : ℝ) := by
    intro i hi
    rw [Rat.cast_intCast, Int.cast_add, Int.cast_natCast, abs_le]
    exact ⟨by cast_linarith only [ha'], by cast_linarith only [hb', hi]⟩
  simpa only [Rat.cast_intCast, Int.cast_add, Int.cast_natCast, Rat.cast_add, Rat.cast_natCast]
    using abs_sum_evalGaussWeight_div_sub_le sSq hsSq hs1 tail prec L
      (fun i => ((a' + (i : ℤ) : ℤ) : ℚ)) hpts

private theorem abs_midpointSumBranch_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec Nq L : ℕ) (hNq : 1 ≤ Nq)
    (a' : ℤ) (ha' : -(gaussianClipRadius sSq tail : ℤ) ≤ a')
    (hb' : a' + (L : ℤ) ≤ (gaussianClipRadius sSq tail : ℤ)) :
    |(midpointSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a' (a' + (L : ℤ))| ≤
      (L : ℝ) / (2 : ℝ) ^ prec + 2 * ((L : ℝ) / (Nq : ℝ) + 1) := by
  have hsSq_r : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr hNq
  let xq : ℕ → ℚ := fun i =>
    (a' : ℚ) + ((2 * i + 1 : ℕ) : ℚ) * (L : ℚ) / ((2 * Nq : ℕ) : ℚ)
  have hxq_cast (i : ℕ) : (xq i : ℝ) =
      (a' : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) := by
    dsimp only [xq]
    push_cast
    rfl
  have hscale :
      (midpointSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) =
        ((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, (evalGaussWeight sSq tail prec (xq i) : ℝ) / (2 : ℝ) ^ prec := by
    unfold midpointSumBranch
    rw [List.sum_map_range_eq_sum_range, Nat.cast_mul, Nat.cast_sum, ← Finset.sum_div]
    ring
  have hpts : ∀ i < Nq, |(xq i : ℝ)| ≤ (gaussianClipRadius sSq tail : ℝ) := fun i hi => by
    rw [hxq_cast i, abs_le]
    have hfrac_le : ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) ≤ (L : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by cast_nlinarith only [show 2 * i + 1 ≤ 2 * Nq by omega])
    exact ⟨by cast_linarith only [ha',
        show (0 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) by positivity],
      by cast_linarith only [hb', hfrac_le]⟩
  have hmid_err :
      |((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, (evalGaussWeight sSq tail prec (xq i) : ℝ) / (2 : ℝ) ^ prec -
        ((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, Real.exp (-Real.pi * (xq i : ℝ) ^ 2 / (sSq : ℝ))| ≤
        (L : ℝ) / (2 : ℝ) ^ prec := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    exact (mul_le_mul_of_nonneg_left
      (abs_sum_evalGaussWeight_div_sub_le sSq hsSq hs1 tail prec Nq xq hpts)
      (by positivity)).trans_eq (by field_simp [hNq_pos.ne'])
  rw [hscale]
  refine (abs_sub_le _ (((L : ℝ) / (Nq : ℝ)) *
    ∑ i ∈ Finset.range Nq, Real.exp (-Real.pi * (xq i : ℝ) ^ 2 / (sSq : ℝ))) _).trans
    (add_le_add hmid_err ?_)
  simpa only [hxq_cast, abs_sub_comm] using
    abs_exactGaussianIntervalMass_sub_midpoint_le hsSq_r a' L Nq hNq

end IntervalBranchBounds

/-- Sharp interval-mass error bound for `gaussianIntervalMass`: tail error vanishes when
`[-R, R]` already contains `[a, b]`, and quadrature error vanishes when the clipped length
`L ≤ quadPoints`. -/
theorem abs_gaussianIntervalMass_div_sub_le
    (sSq : ℚ) (hsSq : 1 ≤ sSq)
    (tail prec quadPoints : ℕ) (htail : 1 ≤ tail) (hquad : 1 ≤ quadPoints)
    (a b : ℤ) :
    let R := gaussianClipRadius sSq tail
    let a' := max a (-(R : ℤ))
    let b' := min b (R : ℤ)
    let L := (b' - a').toNat
    let s := Real.sqrt (sSq : ℝ)
    |(gaussianIntervalMass sSq tail prec quadPoints a b : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a b| ≤
      (if -(R : ℤ) ≤ a ∧ b ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ prec +
      (if L ≤ quadPoints then 0 else 2 * ((L : ℝ) / (quadPoints : ℝ) + 1)) := by
  have hsSq0 : 0 < sSq := lt_of_lt_of_le zero_lt_one hsSq
  have hs1 : 1 ≤ Real.sqrt (sSq : ℝ) := Real.le_sqrt_of_sq_le (by cast_linarith only [hsSq])
  set R := gaussianClipRadius sSq tail
  set a' := max a (-(R : ℤ))
  set b' := min b (R : ℤ)
  set L := (b' - a').toNat
  set s := Real.sqrt (sSq : ℝ)
  have hR_gt : (tail : ℝ) * s < (R : ℝ) := by
    linarith [lt_gaussianClipRadius_sub_one sSq hsSq0 tail]
  have hsSq_r : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq0
  have htail_err :
      |exactGaussianIntervalMass (sSq : ℝ) a' b' - exactGaussianIntervalMass (sSq : ℝ) a b| ≤
        if -(R : ℤ) ≤ a ∧ b ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
    split_ifs with hinside
    · rw [show a' = a from max_eq_left hinside.1, show b' = b from min_eq_left hinside.2,
        sub_self, abs_zero]
    · have hclip_sub : Finset.Ico a' b' ⊆ Finset.Ico a b := fun z hz => by
        rw [Finset.mem_Ico] at hz ⊢
        dsimp only [a', b'] at hz
        omega
      have hdiff : exactGaussianIntervalMass (sSq : ℝ) a b -
          exactGaussianIntervalMass (sSq : ℝ) a' b' =
          ∑ z ∈ Finset.Ico a b \ Finset.Ico a' b',
            Real.exp (-Real.pi * (z : ℝ) ^ 2 / (sSq : ℝ)) := by
        unfold exactGaussianIntervalMass
        linarith [Finset.sum_sdiff hclip_sub
          (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / (sSq : ℝ)))]
      rw [abs_sub_comm, hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
      refine sum_gaussianExp_tail_le hsSq_r htail hR_gt _ fun z hz => ?_
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hz
      dsimp only [a', b'] at hz
      rw [le_abs]
      omega
  have hclip_err :
      |(gaussianIntervalMass sSq tail prec quadPoints a b : ℝ) /
            ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
          exactGaussianIntervalMass (sSq : ℝ) a' b'| ≤
        (L : ℝ) / (2 : ℝ) ^ prec +
        (if L ≤ quadPoints then 0 else 2 * ((L : ℝ) / (quadPoints : ℝ) + 1)) := by
    unfold gaussianIntervalMass clippedLen effQuadPoints
    rw [clippedLeft_eq_max, clippedRight_eq_min, ite_eq_right (by omega : quadPoints ≠ 0)]
    dsimp only
    by_cases hL0 : L = 0
    · have hempty : exactGaussianIntervalMass (sSq : ℝ) a' b' = 0 := by
        unfold exactGaussianIntervalMass
        exact Finset.sum_eq_zero fun z hz => absurd (Finset.mem_Ico.mp hz) (by omega)
      rw [ite_eq_left (show (b' - a').toNat = 0 from hL0), hempty, hL0]
      simp
    · have hb'_eq : b' = a' + (L : ℤ) := by omega
      have hb'_le : a' + (L : ℤ) ≤ (R : ℤ) := hb'_eq ▸ min_le_right _ _
      rw [ite_eq_right (show (b' - a').toNat ≠ 0 from hL0), show (b' - a').toNat = L from rfl,
        hb'_eq]
      by_cases hLle : L ≤ quadPoints
      · rw [ite_eq_left hLle, ite_eq_left hLle, add_zero]
        exact abs_exactSumBranch_div_sub_le sSq hsSq0 hs1 tail prec quadPoints L hquad hLle a'
          (le_max_right _ _) hb'_le
      · rw [ite_eq_right hLle, ite_eq_right hLle]
        exact abs_midpointSumBranch_div_sub_le sSq hsSq0 hs1 tail prec quadPoints L hquad a'
          (le_max_right _ _) hb'_le
  exact ((abs_sub_le _ (exactGaussianIntervalMass (sSq : ℝ) a' b') _).trans
    (add_le_add hclip_err htail_err)).trans_eq (by ring)

/-- Fixed-point branching angle `m ≤ 2 ^ prec` for splitting an integer interval `[a, b)` at `mid`
under the centered 1-D discrete Gaussian `exp(-π z² / sSq)`. -/
@[expose] def gaussianIntervalAngle (sSq : ℚ) (tail prec quadPoints : ℕ) (a mid b : ℤ) : ℕ :=
  let wL := gaussianIntervalMass sSq tail prec quadPoints a mid
  let wR := gaussianIntervalMass sSq tail prec quadPoints mid b
  fixedArccosSqrt prec wL (wL + wR)

/-- Input specification for a 1-D Grover–Rudolph Gaussian state-preparation tree node. -/
structure GaussianTreeInput where
  /-- Rational squared Gaussian width `s² > 0` (binary). -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier `t ≥ 1`. -/
  tail : ℕ
  /-- Unary precision `prec` (bits of accuracy for `exp`, `cos`, and `arccos`). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget `quadPoints ≥ 1`. -/
  quadPoints : ℕ
  /-- Unary total binary-tree depth `k` representing `[-2^(k-1), 2^(k-1))`. -/
  depth : ℕ
  /-- Unary current tree level `j < depth`. -/
  level : ℕ
  /-- Binary prefix index `u < 2 ^ level` selecting the node at level `level`. -/
  prefixIdx : ℕ
  deriving DecidableEq, Repr

namespace GaussianTreeInput

/-- Framing encoding of `GaussianTreeInput`: binary `sSq` and `prefixIdx`; unary `tail`, `prec`,
`quadPoints`, `depth`, and `level`. -/
enc_structure enc : GaussianTreeInput where
  sSq : encRat, tail : encUnary, prec : encUnary, quadPoints : encUnary,
  depth : encUnary, level : encUnary, prefixIdx : encNat

end GaussianTreeInput

open scoped GaussianTreeInput

/-- Left endpoint `-2^(k-1) + u * 2^(k-j)` of the dyadic tree interval specified by `inp`. -/
@[expose] def dyadicLeft (inp : GaussianTreeInput) : ℤ :=
  -((2 ^ (inp.depth - 1) : ℕ) : ℤ) + (inp.prefixIdx : ℤ) * ((2 ^ (inp.depth - inp.level) : ℕ) : ℤ)

/-- Midpoint `a + 2^(k-j-1)` splitting the dyadic tree interval of `inp` into two halves. -/
@[expose] def dyadicMid (inp : GaussianTreeInput) : ℤ :=
  dyadicLeft inp + ((2 ^ (inp.depth - inp.level - 1) : ℕ) : ℤ)

/-- Right endpoint `a + 2^(k-j)` of the dyadic tree interval specified by `inp`. -/
@[expose] def dyadicRight (inp : GaussianTreeInput) : ℤ :=
  dyadicLeft inp + ((2 ^ (inp.depth - inp.level) : ℕ) : ℤ)

private theorem two_pow_sub_eq_two_mul {d l : ℕ} (h : l < d) :
    2 ^ (d - l) = 2 * 2 ^ (d - l - 1) := by
  conv_lhs => rw [show d - l = (d - l - 1) + 1 by omega]
  rw [pow_succ']

/-- Strict left-half ordering `dyadicLeft inp < dyadicMid inp` at any internal tree node. -/
theorem dyadicLeft_lt_dyadicMid {inp : GaussianTreeInput} (_h : inp.level < inp.depth) :
    dyadicLeft inp < dyadicMid inp := by
  unfold dyadicMid
  have hpos : (0 : ℤ) < ((2 ^ (inp.depth - inp.level - 1) : ℕ) : ℤ) := by positivity
  omega

/-- Strict right-half ordering `dyadicMid inp < dyadicRight inp` at any internal tree node. -/
theorem dyadicMid_lt_dyadicRight {inp : GaussianTreeInput} (h : inp.level < inp.depth) :
    dyadicMid inp < dyadicRight inp := by
  unfold dyadicMid dyadicRight
  have hpow := two_pow_sub_eq_two_mul h
  have hpos : 0 < 2 ^ (inp.depth - inp.level - 1) := by positivity
  omega

/-- The left child's left endpoint equals the parent's left endpoint. -/
theorem dyadicLeft_leftChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicLeft { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx } =
      dyadicLeft inp := by
  unfold dyadicLeft
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- The left child's right endpoint equals the parent's midpoint. -/
theorem dyadicRight_leftChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicRight { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx } =
      dyadicMid inp := by
  unfold dyadicRight dyadicMid
  rw [dyadicLeft_leftChild inp h]
  congr 2

/-- The right child's left endpoint equals the parent's midpoint. -/
theorem dyadicLeft_rightChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicLeft { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx + 1 } =
      dyadicMid inp := by
  unfold dyadicMid dyadicLeft
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- The right child's right endpoint equals the parent's right endpoint. -/
theorem dyadicRight_rightChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicRight { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx + 1 } =
      dyadicRight inp := by
  unfold dyadicRight
  rw [dyadicLeft_rightChild inp h]
  unfold dyadicMid
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- Fixed-point 1-D Grover–Rudolph branching angle `m ≤ 2 ^ inp.prec` at the dyadic tree node
`inp`, representing half-angle `φ = m * π / 2 ^ (inp.prec + 1) ∈ [0, π / 2]` for `R_y(2 φ)`. -/
@[expose] def gaussianTreeAngle (inp : GaussianTreeInput) : ℕ :=
  gaussianIntervalAngle inp.sSq inp.tail inp.prec inp.quadPoints
    (dyadicLeft inp) (dyadicMid inp) (dyadicRight inp)

/-- `gaussianTreeAngle inp` stays in `[0, 2 ^ inp.prec]`. -/
theorem gaussianTreeAngle_le (inp : GaussianTreeInput) :
    gaussianTreeAngle inp ≤ 2 ^ inp.prec :=
  fixedArccosSqrt_le inp.prec _ _

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine Real.le_sqrt_of_sq_le ?_
  set sa := Real.sqrt a
  set sb := Real.sqrt b
  have hdiff : a - b = (sa - sb) * (sa + sb) := by
    have ha' : sa ^ 2 = a := Real.sq_sqrt ha
    have hb' : sb ^ 2 = b := Real.sq_sqrt hb
    linarith [show (sa - sb) * (sa + sb) = sa ^ 2 - sb ^ 2 by ring]
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), sq_abs]
  have h1 : |sa - sb| ≤ sa + sb := by
    rw [abs_le]
    exact ⟨by linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b],
      by linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  nlinarith [abs_nonneg (sa - sb), sq_abs (sa - sb)]

/-- Generic amplitude accuracy theorem for `gaussianIntervalAngle` given any upper bound `E` on
both half-interval mass approximation errors. -/
theorem gaussianIntervalAngle_spec_of_error
    (sSq : ℚ) (tail prec quadPoints : ℕ) (hquad : 1 ≤ quadPoints)
    (a mid b : ℤ) (ham : a ≤ mid) (hmb : mid ≤ b) (hab : a < b) {E : ℝ}
    (hEL : |(gaussianIntervalMass sSq tail prec quadPoints a mid : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a mid| ≤ E)
    (hER : |(gaussianIntervalMass sSq tail prec quadPoints mid b : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) mid b| ≤ E) :
    let wL := exactGaussianIntervalMass (sSq : ℝ) a mid
    let wR := exactGaussianIntervalMass (sSq : ℝ) mid b
    let φ := dyadicHalfPiAngle prec (gaussianIntervalAngle sSq tail prec quadPoints a mid b)
    |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
        (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
        (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hEL
  set wL := exactGaussianIntervalMass (sSq : ℝ) a mid
  set wR := exactGaussianIntervalMass (sSq : ℝ) mid b
  set mL := gaussianIntervalMass sSq tail prec quadPoints a mid
  set mR := gaussianIntervalMass sSq tail prec quadPoints mid b
  set φ := dyadicHalfPiAngle prec (fixedArccosSqrt prec mL (mL + mR))
  change |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
      (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
    |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
      (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR))
  have hwL_nn : 0 ≤ wL := exactGaussianIntervalMass_nonneg _ _ _
  have hwR_nn : 0 ≤ wR := exactGaussianIntervalMass_nonneg _ _ _
  have hW_pos : 0 < wL + wR :=
    (exactGaussianIntervalMass_add (sSq : ℝ) ham hmb).symm ▸ exactGaussianIntervalMass_pos _ hab
  have h1mp : 1 - wL / (wL + wR) = wR / (wL + wR) := by
    field_simp [hW_pos.ne']
    ring
  set S : ℝ := (2 : ℝ) ^ prec * (quadPoints : ℝ)
  have hS_pos : 0 < S := mul_pos (by positivity) (Nat.cast_pos.mpr hquad)
  by_cases hden : 0 < mL + mR
  · have harc := fixedArccosSqrt_spec prec mL (mL + mR) hden (Nat.le_add_right mL mR)
    set pHat : ℝ := (mL : ℝ) / ((mL + mR : ℕ) : ℝ)
    have hWHat_pos : 0 < (mL : ℝ) / S + (mR : ℝ) / S :=
      (add_div (mL : ℝ) (mR : ℝ) S).symm ▸ div_pos (by exact_mod_cast hden) hS_pos
    have hratio2 : |pHat - wL / (wL + wR)| ≤ 2 * E / (wL + wR) := by
      have hpHat_eq : pHat = ((mL : ℝ) / S) / ((mL : ℝ) / S + (mR : ℝ) / S) := by
        dsimp only [pHat]
        rw [← add_div, div_div_div_cancel_right₀ hS_pos.ne', Nat.cast_add]
      have hratio := abs_ratio_sub_ratio_le hW_pos (by positivity) (by positivity) hWHat_pos hEL hER
      exact (hpHat_eq ▸ hratio).trans (div_le_div_of_nonneg_right (by linarith) hW_pos.le)
    have h1mpHat0 : 0 ≤ 1 - pHat := sub_nonneg.mpr <|
      (div_le_one (by exact_mod_cast hden)).mpr (by exact_mod_cast Nat.le_add_right mL mR)
    have hsqrt_step {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : |u - v| ≤ 2 * E / (wL + wR)) :
        |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt (2 * E / (wL + wR)) :=
      (abs_sqrt_sub_sqrt_le hu hv).trans (Real.sqrt_le_sqrt huv)
    exact ⟨(abs_sub_le _ (Real.sqrt pHat) _).trans
        (add_le_add harc.1 (hsqrt_step (by positivity) (by positivity) hratio2)),
      (abs_sub_le _ (Real.sqrt (1 - pHat)) _).trans (add_le_add harc.2
        (h1mp ▸ hsqrt_step h1mpHat0 (h1mp ▸ by positivity)
          (by simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hratio2)))⟩
  · rw [show mL = 0 by omega, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg hwL_nn] at hEL
    rw [show mR = 0 by omega, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg hwR_nn] at hER
    have hsqrt1 : 1 ≤ Real.sqrt (2 * E / (wL + wR)) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hW_pos).mpr (by linarith))
    have hφ_mem := dyadicHalfPiAngle_mem_Icc (fixedArccosSqrt_le prec mL (mL + mR))
    have hunit {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
        |x - y| ≤ (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) := by
      have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |x - y| ≤ 1).trans (by linarith)
    exact ⟨hunit (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ_mem.1], hφ_mem.2⟩)
        (Real.cos_le_one φ) (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr ((div_le_one hW_pos).mpr (by linarith))),
      hunit (Real.sin_nonneg_of_nonneg_of_le_pi hφ_mem.1 (by linarith [Real.pi_pos, hφ_mem.2]))
        (Real.sin_le_one φ) (Real.sqrt_nonneg _)
        (Real.sqrt_le_one.mpr ((div_le_one hW_pos).mpr (by linarith)))⟩

/-- Sharp amplitude accuracy certificate for `gaussianTreeAngle` at any valid dyadic tree node
(`level < depth`, `1 ≤ sSq`, `1 ≤ tail`, `1 ≤ quadPoints`). Tail error vanishes whenever
`[dyadicLeft inp, dyadicRight inp] ⊆ [-R, R]`, and quadrature error vanishes whenever the clipped
half-interval length `L = min (2 ^ (depth - level - 1)) (2 * R)` satisfies `L ≤ quadPoints`
(including bottom levels `depth - 1` and `depth - 2`). -/
theorem gaussianTreeAngle_spec (inp : GaussianTreeInput)
    (hsSq : 1 ≤ inp.sSq) (htail : 1 ≤ inp.tail) (hquad : 1 ≤ inp.quadPoints)
    (hlevel : inp.level < inp.depth) :
    let R := gaussianClipRadius inp.sSq inp.tail
    let s := Real.sqrt (inp.sSq : ℝ)
    let L := min (2 ^ (inp.depth - inp.level - 1)) (2 * R)
    let wL := exactGaussianIntervalMass (inp.sSq : ℝ) (dyadicLeft inp) (dyadicMid inp)
    let wR := exactGaussianIntervalMass (inp.sSq : ℝ) (dyadicMid inp) (dyadicRight inp)
    let φ := dyadicHalfPiAngle inp.prec (gaussianTreeAngle inp)
    let E :=
      (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inp.prec +
      (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1))
    |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
        (2 : ℝ) ^ (-(inp.prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
        (2 : ℝ) ^ (-(inp.prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) := by
  set R := gaussianClipRadius inp.sSq inp.tail
  set s := Real.sqrt (inp.sSq : ℝ)
  set H := 2 ^ (inp.depth - inp.level - 1)
  set L := min H (2 * R)
  set E :=
    (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
      else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
    (L : ℝ) / (2 : ℝ) ^ inp.prec +
    (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1))
  have ham := dyadicLeft_lt_dyadicMid hlevel
  have hmb := dyadicMid_lt_dyadicRight hlevel
  have hhalf (u v : ℤ) (hu : dyadicLeft inp ≤ u) (hv : v ≤ dyadicRight inp)
      (hdiff : v - u = (H : ℤ)) :
      |(gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints u v : ℝ) /
            ((2 : ℝ) ^ inp.prec * (inp.quadPoints : ℝ)) -
          exactGaussianIntervalMass (inp.sSq : ℝ) u v| ≤ E := by
    have hsharp := abs_gaussianIntervalMass_div_sub_le inp.sSq hsSq inp.tail inp.prec
      inp.quadPoints htail hquad u v
    dsimp only at hsharp
    refine hsharp.trans ?_
    set L' := (min v (R : ℤ) - max u (-(R : ℤ))).toNat
    have hL'le : L' ≤ L := le_min
      (Int.toNat_le.mpr (by
        have := min_le_left v (R : ℤ)
        have := le_max_left u (-(R : ℤ))
        omega))
      (Int.toNat_le.mpr (by
        have := min_le_right v (R : ℤ)
        have := le_max_right u (-(R : ℤ))
        omega))
    have ht_le :
        (if -(R : ℤ) ≤ u ∧ v ≤ (R : ℤ) then (0 : ℝ)
          else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) ≤
        (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
          else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) := by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · positivity
      · exact absurd ⟨h2.1.trans hu, hv.trans h2.2⟩ h1
      · exact le_rfl
    have hp_le : (L' : ℝ) / (2 : ℝ) ^ inp.prec ≤ (L : ℝ) / (2 : ℝ) ^ inp.prec := by gcongr
    have hq_le :
        (if L' ≤ inp.quadPoints then (0 : ℝ) else 2 * ((L' : ℝ) / (inp.quadPoints : ℝ) + 1)) ≤
        (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1)) := by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · positivity
      · exact absurd (hL'le.trans h2) h1
      · gcongr
    dsimp only [E]
    linarith
  have hEL := hhalf (dyadicLeft inp) (dyadicMid inp) le_rfl hmb.le (by
    unfold dyadicMid
    omega)
  have hER := hhalf (dyadicMid inp) (dyadicRight inp) ham.le le_rfl (by
    unfold dyadicMid dyadicRight
    have hpow := two_pow_sub_eq_two_mul hlevel
    omega)
  exact gaussianIntervalAngle_spec_of_error inp.sSq inp.tail inp.prec inp.quadPoints hquad
    (dyadicLeft inp) (dyadicMid inp) (dyadicRight inp) ham.le hmb.le (ham.trans hmb) hEL hER

/-! ### 3. Polynomial-time certificates -/

section GaussianTreePolyTime
attribute [local irreducible] GaussianTreeInput.enc encRat encIntBin encNat encUnary

/-- Parameters for evaluating `exactSumBranch` and `midpointSumBranch`. -/
private structure SumBranchInput where
  sSq : ℚ
  tail : ℕ
  prec : ℕ
  nq : ℕ
  len : ℕ
  left : ℤ

private enc_structure encSumBranchInput : SumBranchInput where
  sSq : encRat, tail : encUnary, prec : encUnary, nq : encUnary, len : encNat, left : encIntBin

attribute [local irreducible] encSumBranchInput

private theorem computableInPolyTime_exactSumBranch :
    ComputableInPolyTime
      (fun q : SumBranchInput => exactSumBranch q.sSq q.tail q.prec q.nq q.len q.left)
      encSumBranchInput encNat := by
  have hnqBin := unary_to_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hrange := range_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hbody : ComputableInPolyTime
      (fun p : SumBranchInput × ℕ =>
        if p.2 < p.1.len then
          evalGaussWeight p.1.sSq p.1.tail p.1.prec ((p.1.left + (p.2 : ℤ) : ℤ) : ℚ)
        else 0)
      (encProd encSumBranchInput encNat) encNat := by
    have hcond : ComputableInPolyTime (fun p : SumBranchInput × ℕ => decide (p.2 < p.1.len))
        (encProd encSumBranchInput encNat) encBool :=
      binary_lt' (snd encSumBranchInput encNat) (encSumBranchInput_len_polyTime (fst _ _))
    polytime
  unfold exactSumBranch
  exact binary_mul' hnqBin (binary_sum.comp (mapWithInput hrange hbody))

private theorem computableInPolyTime_midpointSumBranch :
    ComputableInPolyTime
      (fun q : SumBranchInput => midpointSumBranch q.sSq q.tail q.prec q.nq q.len q.left)
      encSumBranchInput encNat := by
  have hrange := range_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hbody : ComputableInPolyTime
      (fun p : SumBranchInput × ℕ =>
        evalGaussWeight p.1.sSq p.1.tail p.1.prec
          ((p.1.left : ℚ) +
            ((2 * p.2 + 1 : ℕ) : ℚ) * (p.1.len : ℚ) / ((2 * p.1.nq : ℕ) : ℚ)))
      (encProd encSumBranchInput encNat) encNat := by
    have hf := fst encSumBranchInput encNat
    have hnq2 : ComputableInPolyTime
        (fun p : SumBranchInput × ℕ => ((2 * p.1.nq : ℕ) : ℚ))
        (encProd encSumBranchInput encNat) encRat :=
      rat_natCast.comp
        (binary_mul' (const 2) (unary_to_binary.comp (encSumBranchInput_nq_polyTime hf)))
    polytime
  unfold midpointSumBranch
  exact binary_mul' (encSumBranchInput_len_polyTime .id')
    (binary_sum.comp (mapWithInput hrange hbody))

@[local fun_prop]
private theorem computableInPolyTime_clippedLeft {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fa : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedLeft (fs x) (ft x) (fa x)) encIn encIntBin := by
  polytime [clippedLeft]

@[local fun_prop]
private theorem computableInPolyTime_clippedRight {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fb : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfb : ComputableInPolyTime fb encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedRight (fs x) (ft x) (fb x)) encIn encIntBin := by
  polytime [clippedRight]

@[local fun_prop]
private theorem computableInPolyTime_clippedLen {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fa fb : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encIntBin)
    (hfb : ComputableInPolyTime fb encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedLen (fs x) (ft x) (fa x) (fb x)) encIn encNat := by
  polytime [clippedLen]

@[local fun_prop]
private theorem computableInPolyTime_effQuadPoints :
    ComputableInPolyTime effQuadPoints encUnary encUnary := by
  have hzero : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool :=
    unary_to_binary.decide_eq' (const 0)
  exact ite_decide hzero (const 1) id'

attribute [local irreducible] gaussianClipRadius clippedLeft clippedRight clippedLen
  effQuadPoints exactSumBranch midpointSumBranch

/-- `gaussianIntervalMass` is computable in polynomial time in binary `sSq, a, b` and unary
`tail, prec, quadPoints`. -/
@[fun_prop]
theorem computableInPolyTime_gaussianIntervalMass {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft fp fq : α → ℕ} {fa fb : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfp : ComputableInPolyTime fp encIn encUnary)
    (hfq : ComputableInPolyTime fq encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encIntBin)
    (hfb : ComputableInPolyTime fb encIn encIntBin) :
    ComputableInPolyTime
      (fun x => gaussianIntervalMass (fs x) (ft x) (fp x) (fq x) (fa x) (fb x))
      encIn encNat := by
  have hleft : ComputableInPolyTime (fun x => clippedLeft (fs x) (ft x) (fa x))
      encIn encIntBin := by polytime
  have hlen : ComputableInPolyTime (fun x => clippedLen (fs x) (ft x) (fa x) (fb x))
      encIn encNat := by polytime
  have hnq : ComputableInPolyTime (fun x => effQuadPoints (fq x)) encIn encUnary := by polytime
  have hsub : ComputableInPolyTime
      (fun x =>
        (⟨fs x, ft x, fp x, effQuadPoints (fq x),
          clippedLen (fs x) (ft x) (fa x) (fb x), clippedLeft (fs x) (ft x) (fa x)⟩ :
          SumBranchInput))
      encIn encSumBranchInput := by polytime
  unfold gaussianIntervalMass
  dsimp only
  exact ite_decide (hlen.decide_eq' (const 0)) (const 0)
    (ite_decide (binary_le' hlen (unary_to_binary.comp hnq))
      (computableInPolyTime_exactSumBranch.comp hsub)
      (computableInPolyTime_midpointSumBranch.comp hsub))

attribute [local irreducible] gaussianIntervalMass

@[local fun_prop]
private theorem computableInPolyTime_dyadicLeft :
    ComputableInPolyTime dyadicLeft GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicLeft]

@[local fun_prop]
private theorem computableInPolyTime_dyadicMid :
    ComputableInPolyTime dyadicMid GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicMid]

@[local fun_prop]
private theorem computableInPolyTime_dyadicRight :
    ComputableInPolyTime dyadicRight GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicRight]

/-- The 1-D Grover–Rudolph Gaussian tree branching angle evaluator `gaussianTreeAngle` is
computable in polynomial time under `GaussianTreeInput.enc`. -/
@[fun_prop]
theorem computableInPolyTime_gaussianTreeAngle :
    ComputableInPolyTime gaussianTreeAngle GaussianTreeInput.enc encNat := by
  have hargs : ComputableInPolyTime
      (fun inp : GaussianTreeInput =>
        ((inp.prec,
          gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
            (dyadicLeft inp) (dyadicMid inp)),
         gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
           (dyadicLeft inp) (dyadicMid inp) +
         gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
           (dyadicMid inp) (dyadicRight inp)))
      GaussianTreeInput.enc (encProd (encProd encUnary encNat) encNat) := by polytime
  unfold gaussianTreeAngle gaussianIntervalAngle
  dsimp only
  exact computableInPolyTime_fixedArccosSqrt.comp hargs

end GaussianTreePolyTime

/-! ### 4. Concrete verification example -/

/-- Concrete non-vacuous regime check (`RHS < 1 / 2 < 1`): at the dyadic tree root
`⟨16, 2, 8, 8, 4, 0, 0⟩` (`[-8, 8) ⊆ [-10, 10]`, clipped half-length `L = 8 ≤ quadPoints`),
tail and quadrature errors both vanish and `gaussianTreeAngle_spec` certifies amplitude error
strictly below `1 / 2`. -/
private example :
    let inp : GaussianTreeInput := ⟨16, 2, 8, 8, 4, 0, 0⟩
    let wL := exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp)
    let wR := exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp)
    let φ := dyadicHalfPiAngle 8 (gaussianTreeAngle inp)
    gaussianTreeAngle inp ≤ 256 ∧
      |Real.cos φ - Real.sqrt (wL / (wL + wR))| < 1 / 2 ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| < 1 / 2 := by
  let inp : GaussianTreeInput := ⟨16, 2, 8, 8, 4, 0, 0⟩
  have hspec := gaussianTreeAngle_spec inp (by norm_num) (by decide) (by decide) (by decide)
  have hR : gaussianClipRadius inp.sSq inp.tail = 10 := by
    norm_num [inp, gaussianClipRadius]
    exact Nat.sqrt_eq' 8
  have hL : dyadicLeft inp = -8 := by decide
  have hM : dyadicMid inp = 0 := by decide
  have hRight : dyadicRight inp = 8 := by decide
  have hW_ge : (1 : ℝ) ≤
      exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp) := by
    have h0 : (1 : ℝ) ≤
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp) := by
      rw [hM, hRight, exactGaussianIntervalMass]
      have hmem : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) 8 := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsingle := Finset.single_le_sum
        (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / ((16 : ℚ) : ℝ)))
        (fun z _ => (Real.exp_pos _).le) hmem
      simpa using hsingle
    linarith [exactGaussianIntervalMass_nonneg ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp)]
  have hE_eq :
      (if -(gaussianClipRadius inp.sSq inp.tail : ℤ) ≤ dyadicLeft inp ∧
            dyadicRight inp ≤ (gaussianClipRadius inp.sSq inp.tail : ℤ) then (0 : ℝ)
        else 2 * (1 + Real.sqrt (inp.sSq : ℝ)) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
      ((min (2 ^ (inp.depth - inp.level - 1)) (2 * gaussianClipRadius inp.sSq inp.tail) : ℕ) : ℝ) /
        (2 : ℝ) ^ inp.prec +
      (if min (2 ^ (inp.depth - inp.level - 1)) (2 * gaussianClipRadius inp.sSq inp.tail) ≤
            inp.quadPoints then 0
        else 2 * (((min (2 ^ (inp.depth - inp.level - 1))
          (2 * gaussianClipRadius inp.sSq inp.tail) : ℕ) : ℝ) / (inp.quadPoints : ℝ) + 1)) =
      1 / 32 := by
    rw [hR, hL, hRight]
    norm_num [inp]
  have hsqrt_le : Real.sqrt (2 * (1 / 32 : ℝ) /
      (exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp))) ≤ 1 / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    norm_num at hW_ge ⊢
    linarith
  have hrhs_lt : (2 : ℝ) ^ (-(8 : ℤ)) + Real.sqrt (2 * (1 / 32 : ℝ) /
      (exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp))) < 1 / 2 := by
    norm_num at *
    linarith
  dsimp only at hspec
  rw [hE_eq] at hspec
  exact ⟨gaussianTreeAngle_le inp, lt_of_le_of_lt hspec.1 hrhs_lt, lt_of_le_of_lt hspec.2 hrhs_lt⟩

end Cslib.GaussianTreeAngles

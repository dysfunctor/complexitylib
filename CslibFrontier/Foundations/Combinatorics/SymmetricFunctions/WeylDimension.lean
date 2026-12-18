/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Fin

import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring

/-!
# Weyl Dimension Numerator, Vandermonde Alternants, and Schur Specializations

This module formalizes the classical Vandermonde-product Weyl numerator
`Δ_n(μ) = ∏_{0 ≤ i < j < n} (μ_i - μ_j + j - i)` and connects it directly to the canonical
`YoungTableaux.boundedSSYTFinset` and `YoungTableaux.schurPoly` API via the cleared-denominator
Weyl `GL_n` dimension theorem in `JacobiTrudiAndMacMahon`.

## Main definitions

* `Cslib.Combinatorics.WeylDimension.superfactorial`: the Weyl denominator
  `∏ k : Fin n, k.val !`.
* `Cslib.Combinatorics.WeylDimension.weylDelta`: the Weyl dimension numerator
  `∏_{i < j} ((μ i - i) - (μ j - j))` over an arbitrary commutative ring `R`.
* `Cslib.Combinatorics.WeylDimension.weylDeltaNat`: the natural-number shifted-part product
  `∏_{0 ≤ i < j < n} ((lam i + (n - 1 - i)) - (lam j + (n - 1 - j)))`.
* `Cslib.Combinatorics.WeylDimension.weylDimRat`: the rational Weyl `GL_n` dimension formula
  `Δ_n(lam) / ∏_{k < n} k!`.

## Main results

* `Cslib.Combinatorics.WeylDimension.prod_diff_eq_superfactorial`, `weylDelta_zero`, and
  `weylDeltaNat_zero`: identification of the unshifted Vandermonde product `∏_{i < j} (j - i)`
  with `superfactorial n`.
* `Cslib.Combinatorics.WeylDimension.weylDelta_int_pos`, `weylDeltaNat_pos`,
  `superfactorial_le_weylDelta_int`, and `superfactorial_le_weylDeltaNat`: positivity and lower
  bounds for dominant (antitone) weights.
* `Cslib.Combinatorics.WeylDimension.weylDelta_add_const`, `weylDelta_neg_rev`, and
  `weylDeltaNat_boxComplement`: determinant-twist shift invariance and contravariant duality.
* `Cslib.Combinatorics.WeylDimension.weylDelta_int_mono`, `weylDelta_int_strictMono_of_lt`,
  `weylDelta_int_add_antitone_le`, `weylDelta_int_lt_add_antitone`, and `weylDelta_int_smul_le`:
  difference monotonicity, strict growth, and scaling bounds on the dominant cone.
* `Cslib.Combinatorics.WeylDimension.weylDelta_eq_det_vandermonde`: exact identity between
  `weylDelta R μ` and `Matrix.det (Matrix.vandermonde fun i => (i : R) - μ i)`.
* `Cslib.Combinatorics.WeylDimension.card_boundedSSYTFinset_mul_superfactorial`,
  `card_boundedSSYTFinset_eq_weylDimRat`, `card_boundedSSYTFinset_ofAntitone_mul_superfactorial`,
  `superfactorial_dvd_weylDelta_int`, and `eval_one_schurPoly_mul_superfactorial`: Weyl's `GL_n`
  dimension formula and divisibility for `boundedSSYTFinset` and `schurPoly` evaluated at `1`.

## References

* H. Weyl, *The Classical Groups: Their Invariants and Representations* [Weyl1946], Weyl character
  and dimension formulas for `GL_n`.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*
  [Fulton1997], Schur polynomials and `GL_n` dimensions.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 [Stanley1999], Weyl denominator and
  hook-content / `GL_n` dimension formulas.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.WeylDimension

open scoped BigOperators
open Cslib.Combinatorics.YoungTableaux Cslib.Combinatorics.LGV

/-! ### 1. Superfactorial denominator and Weyl numerator definitions -/

/-- The Weyl denominator `∏ k : Fin n, (k : ℕ)!`. -/
@[expose] def superfactorial (n : ℕ) : ℕ :=
  ∏ k : Fin n, (k : ℕ).factorial

/-- The Weyl dimension numerator `∏_{0 ≤ i < j < n} (μ i - μ j + j - i)` over any commutative
ring `R`. -/
@[expose] def weylDelta (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((μ i - (i.val : R)) - (μ j - (j.val : R)))

/-- The natural-number Weyl numerator `∏_{0 ≤ i < j < n} ((lam i + (n - 1 - i)) -
(lam j + (n - 1 - j)))`, agreeing with `weylDelta ℤ` when `lam` is antitone. -/
@[expose] def weylDeltaNat {n : ℕ} (lam : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((lam i + (n - 1 - i.val)) - (lam j + (n - 1 - j.val)))

/-- Rational Weyl `GL_n` dimension expression `Δ_n(rowLen lam) / ∏_{k < n} k!`. -/
@[expose] def weylDimRat (lam : YoungDiagram) (n : ℕ) : ℚ :=
  (weylDelta ℤ (fun i : Fin n => (lam.rowLen i.val : ℤ)) : ℚ) / (superfactorial n : ℚ)

theorem superfactorial_zero : superfactorial 0 = 1 := by
  simp [superfactorial]

theorem superfactorial_succ (n : ℕ) :
    superfactorial (n + 1) = superfactorial n * n.factorial := by
  rw [superfactorial, Fin.prod_univ_castSucc]
  simp [superfactorial]

theorem superfactorial_pos (n : ℕ) : 0 < superfactorial n := by
  unfold superfactorial
  exact Finset.prod_pos fun k _ => Nat.factorial_pos k.val

/-- The Vandermonde pair product `∏_{0 ≤ i < j < n} (j - i)` equals `superfactorial n`. -/
theorem prod_diff_eq_superfactorial :
    ∀ n : ℕ, (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (j.val - i.val)) = superfactorial n
  | 0 => by simp [superfactorial_zero]
  | n + 1 => by
    rw [Fin.prod_univ_succ, superfactorial_succ]
    have hhead : (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (j.val - (0 : Fin (n + 1)).val)) =
        n.factorial := by
      have hbi :
          (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (j.val - (0 : Fin (n + 1)).val)) =
            ∏ k : Fin n, (k.val + 1) := by
        refine Finset.prod_bij (fun j hj => j.pred (fun h => by
            rw [Finset.mem_Ioi] at hj
            exact hj.ne' h)) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h
          exact Fin.pred_inj.mp h
        · intro k _
          refine ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_pos k), ?_⟩
          simp
        · intro j hj
          have hpos : (0 : Fin (n + 1)) < j := Finset.mem_Ioi.mp hj
          have hval : 0 < j.val := hpos
          simp only [Fin.val_pred, Fin.val_zero, Nat.sub_zero]
          omega
      rw [hbi, Fin.prod_univ_eq_prod_range (fun k => k + 1), Nat.factorial_eq_prod_range_add_one]
    have htail :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ, (j.val - i.succ.val)) =
          ∏ i : Fin n, ∏ k ∈ Finset.Ioi i, (k.val - i.val) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_bij (fun j hj => j.pred (fun h => by
          rw [Finset.mem_Ioi] at hj
          have hpos : (0 : Fin (n + 1)) < j := (Fin.zero_le i.succ).trans_lt hj
          exact hpos.ne' h)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ioi] at hj ⊢
        have hlt : i.succ.pred (Fin.succ_ne_zero i) <
            j.pred (fun h => ((Fin.zero_le i.succ).trans_lt hj).ne' h) :=
          Fin.pred_lt_pred_iff.mpr hj
        simpa using hlt
      · intro j₁ _ j₂ _ h
        exact Fin.pred_inj.mp h
      · intro k hk
        rw [Finset.mem_Ioi] at hk
        refine ⟨k.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr hk), ?_⟩
        simp
      · intro j hj
        have hlt : i.succ < j := Finset.mem_Ioi.mp hj
        have hval : i.val + 1 < j.val := hlt
        simp only [Fin.val_succ, Fin.val_pred]
        omega
    rw [hhead, htail, prod_diff_eq_superfactorial n, mul_comm]

theorem weylDelta_zero (R : Type*) [CommRing R] (n : ℕ) :
    weylDelta R (0 : Fin n → R) = (superfactorial n : R) := by
  unfold weylDelta
  rw [← prod_diff_eq_superfactorial n, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hlt : i < j := Finset.mem_Ioi.mp hj
  rw [Nat.cast_sub hlt.le]
  simp only [Pi.zero_apply, zero_sub]
  ring

theorem weylDeltaNat_zero (n : ℕ) :
    weylDeltaNat (0 : Fin n → ℕ) = superfactorial n := by
  unfold weylDeltaNat
  rw [← prod_diff_eq_superfactorial n]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hlt : i.val < j.val := hij
  have hi := i.isLt
  have hj' := j.isLt
  simp only [Pi.zero_apply, zero_add]
  omega

/-! ### 2. Positivity, shift invariance, duality, and monotonicity -/

/-- For an antitone `ℕ`-tuple, `weylDeltaNat lam` casts to `weylDelta ℤ`. -/
theorem weylDelta_cast_nat {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam) :
    (weylDeltaNat lam : ℤ) = weylDelta ℤ (fun i => (lam i : ℤ)) := by
  unfold weylDeltaNat weylDelta
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hlt : i < j := Finset.mem_Ioi.mp hj
  have hle : lam j ≤ lam i := hlam hlt.le
  have hi := i.isLt
  have hj' := j.isLt
  have hnat : lam j + (n - 1 - j.val) ≤ lam i + (n - 1 - i.val) := by
    have : i.val < j.val := hlt
    omega
  rw [Int.ofNat_sub hnat]
  have hi1 : i.val ≤ n - 1 := by omega
  have hj1 : j.val ≤ n - 1 := by omega
  push_cast [hi1, hj1]
  ring

private theorem factor_int_ge_diff {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ)
    {i j : Fin n} (hij : i < j) :
    ((j.val - i.val : ℕ) : ℤ) ≤ (μ i - (i.val : ℤ)) - (μ j - (j.val : ℤ)) := by
  have hle : μ j ≤ μ i := hμ hij.le
  have hltv : i.val ≤ j.val := hij.le
  rw [Nat.cast_sub hltv]
  linarith

/-- Every dominant (`Antitone`) integral weight has strictly positive `weylDelta`. -/
theorem weylDelta_int_pos {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) :
    0 < weylDelta ℤ μ := by
  unfold weylDelta
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have h1 : (1 : ℤ) ≤ (j.val - i.val : ℕ) := by
    have : i.val < j.val := hij
    exact_mod_cast Nat.sub_pos_of_lt this
  exact lt_of_lt_of_le (by norm_num) (h1.trans (factor_int_ge_diff hμ hij))

/-- Every antitone `ℕ`-tuple has strictly positive `weylDeltaNat`. -/
theorem weylDeltaNat_pos {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam) :
    0 < weylDeltaNat lam := by
  have hpos : (0 : ℤ) < weylDeltaNat lam := by
    rw [weylDelta_cast_nat hlam]
    exact weylDelta_int_pos fun _ _ h => Int.ofNat_le.mpr (hlam h)
  exact_mod_cast hpos

/-- For any antitone integral weight, `superfactorial n ≤ weylDelta ℤ μ`. -/
theorem superfactorial_le_weylDelta_int {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) :
    (superfactorial n : ℤ) ≤ weylDelta ℤ μ := by
  rw [← prod_diff_eq_superfactorial n, Nat.cast_prod]
  unfold weylDelta
  apply Finset.prod_le_prod₀
  · intro i _
    rw [Nat.cast_prod]
    exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  · intro i _
    rw [Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro _ _
      exact Nat.cast_nonneg _
    · intro j hj
      exact factor_int_ge_diff hμ (Finset.mem_Ioi.mp hj)

/-- For any antitone `ℕ`-tuple, `superfactorial n ≤ weylDeltaNat lam`. -/
theorem superfactorial_le_weylDeltaNat {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam) :
    superfactorial n ≤ weylDeltaNat lam := by
  have hle : (superfactorial n : ℤ) ≤ weylDeltaNat lam := by
    rw [weylDelta_cast_nat hlam]
    exact superfactorial_le_weylDelta_int fun _ _ h => Int.ofNat_le.mpr (hlam h)
  exact_mod_cast hle

/-- Constant shifts `μ ↦ fun i => μ i + c` preserve `weylDelta` (determinant twist invariance). -/
theorem weylDelta_add_const (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → R) (c : R) :
    weylDelta R (fun i => μ i + c) = weylDelta R μ := by
  unfold weylDelta
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

theorem weylDeltaNat_add_const {n : ℕ} (lam : Fin n → ℕ) (c : ℕ) :
    weylDeltaNat (fun i => lam i + c) = weylDeltaNat lam := by
  unfold weylDeltaNat
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hlt : i.val < j.val := hij
  have hi := i.isLt
  have hj' := j.isLt
  dsimp only
  omega

private theorem weylDelta_eq_prod_sigma (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → R) :
    weylDelta R μ =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun i => Finset.Ioi i),
        ((μ p.1 - (p.1.val : R)) - (μ p.2 - (p.2.val : R))) := by
  unfold weylDelta
  exact Finset.prod_sigma' Finset.univ (fun i => Finset.Ioi i)
    fun i j => (μ i - (i.val : R)) - (μ j - (j.val : R))

private theorem prod_sigma_Ioi_rev {α : Type*} [CommMonoid α] {n : ℕ} (f g : Fin n → Fin n → α)
    (h : ∀ i j : Fin n, i < j → f i j = g j.rev i.rev) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j := by
  rw [Finset.prod_sigma' Finset.univ (fun i => Finset.Ioi i) f,
    Finset.prod_sigma' Finset.univ (fun i => Finset.Ioi i) g]
  refine Finset.prod_bij (fun p _ => ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp ⊢
    exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.2⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
    rw [heq_iff_eq] at h2
    exact Sigma.ext (Fin.rev_inj.mp h2) (heq_of_eq (Fin.rev_inj.mp h1))
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    refine ⟨⟨j.rev, i.rev⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr hp.2)⟩, ?_⟩
    simp
  · rintro ⟨i, j⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    exact h i j hp.2

/-- Contravariant weight negation and reversal `i ↦ -μ i.rev` preserves `weylDelta`. -/
theorem weylDelta_neg_rev (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → R) :
    weylDelta R (fun i => -μ i.rev) = weylDelta R μ := by
  refine prod_sigma_Ioi_rev _ _ fun i j _ => ?_
  simp only [Fin.val_rev]
  have hi : i.val + 1 ≤ n := i.isLt
  have hj : j.val + 1 ≤ n := j.isLt
  have hcast : ∀ a : ℕ, a + 1 ≤ n → ((n - (a + 1) : ℕ) : R) = (n : R) - ((a : R) + 1) :=
    fun a ha => by rw [Nat.cast_sub ha, Nat.cast_add, Nat.cast_one]
  rw [hcast i.val hi, hcast j.val hj]
  ring

/-- Box complement `i ↦ M - lam i.rev` of an `M`-bounded `ℕ`-tuple preserves `weylDeltaNat`. -/
theorem weylDeltaNat_boxComplement {n : ℕ} {lam : Fin n → ℕ} (M : ℕ)
    (hM : ∀ i, lam i ≤ M) :
    weylDeltaNat (fun i => M - lam i.rev) = weylDeltaNat lam := by
  refine prod_sigma_Ioi_rev _ _ fun i j hij => ?_
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  have hMi := hM i.rev
  have hMj := hM j.rev
  simp only [Fin.val_rev]
  omega

/-- Pairwise difference dominance between antitone weights yields
`weylDelta ℤ ν ≤ weylDelta ℤ μ`. -/
theorem weylDelta_int_mono {n : ℕ} {μ ν : Fin n → ℤ} (hν : Antitone ν)
    (hle : ∀ i j : Fin n, i < j → ν i - ν j ≤ μ i - μ j) :
    weylDelta ℤ ν ≤ weylDelta ℤ μ := by
  unfold weylDelta
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.prod_nonneg fun j hj =>
      le_trans (Int.natCast_nonneg _) (factor_int_ge_diff hν (Finset.mem_Ioi.mp hj))
  · intro i _
    apply Finset.prod_le_prod₀
    · intro j hj
      exact le_trans (Int.natCast_nonneg _) (factor_int_ge_diff hν (Finset.mem_Ioi.mp hj))
    · intro j hj
      have hij := Finset.mem_Ioi.mp hj
      have h := hle i j hij
      linarith

/-- Strict pairwise difference dominance at one pair `(i₀, j₀)` yields strict inequality
`weylDelta ℤ ν < weylDelta ℤ μ`. -/
theorem weylDelta_int_strictMono_of_lt {n : ℕ} {μ ν : Fin n → ℤ} (hν : Antitone ν)
    (hle : ∀ i j : Fin n, i < j → ν i - ν j ≤ μ i - μ j)
    {i₀ j₀ : Fin n} (hij : i₀ < j₀) (hlt : ν i₀ - ν j₀ < μ i₀ - μ j₀) :
    weylDelta ℤ ν < weylDelta ℤ μ := by
  rw [weylDelta_eq_prod_sigma, weylDelta_eq_prod_sigma]
  apply Finset.prod_lt_prod₀
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    have hge := factor_int_ge_diff hν hp.2
    have hpos : (0 : ℤ) < (p.2.val - p.1.val : ℕ) := by
      have : p.1.val < p.2.val := hp.2
      exact_mod_cast Nat.sub_pos_of_lt this
    linarith
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    have h := hle p.1 p.2 hp.2
    linarith
  · refine ⟨⟨i₀, j₀⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hij⟩, ?_⟩
    linarith

/-- Adding an antitone perturbation cannot decrease `weylDelta`. -/
theorem weylDelta_int_add_antitone_le {n : ℕ} {μ ν : Fin n → ℤ}
    (hμ : Antitone μ) (hν : Antitone ν) :
    weylDelta ℤ μ ≤ weylDelta ℤ (μ + ν) :=
  weylDelta_int_mono hμ fun i j hij => by
    have hle : ν j ≤ ν i := hν hij.le
    dsimp [Pi.add_apply]
    linarith

/-- Adding a non-constant antitone perturbation strictly increases `weylDelta`. -/
theorem weylDelta_int_lt_add_antitone {n : ℕ} {μ ν : Fin n → ℤ}
    (hμ : Antitone μ) (hν : Antitone ν)
    {i₀ j₀ : Fin n} (hij : i₀ < j₀) (hlt : ν j₀ < ν i₀) :
    weylDelta ℤ μ < weylDelta ℤ (μ + ν) :=
  weylDelta_int_strictMono_of_lt hμ
    (fun i j hij' => by have hle : ν j ≤ ν i := hν hij'.le; dsimp; linarith)
    hij (by dsimp; linarith)

/-- Positive integer scaling bound
`weylDelta ℤ (fun i => c * μ i) ≤ c ^ (n * (n - 1) / 2) * weylDelta ℤ μ` for `1 ≤ c` and
antitone `μ`. -/
theorem weylDelta_int_smul_le {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) {c : ℤ} (hc : 1 ≤ c) :
    weylDelta ℤ (fun i => c * μ i) ≤ c ^ (n * (n - 1) / 2) * weylDelta ℤ μ := by
  have hcount :
      ((Finset.univ : Finset (Fin n)).sigma fun i => Finset.Ioi i).card = n * (n - 1) / 2 := by
    have hsum :
        ((Finset.univ : Finset (Fin n)).sigma fun i => Finset.Ioi i).card =
          ∑ i : Fin n, (n - 1 - i.val) := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.card_Ioi]
    rw [hsum]
    have hrev : (∑ i : Fin n, (n - 1 - i.val)) = ∑ i : Fin n, i.val := by
      refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.rev_inj.mp h) (fun j _ => ⟨j.rev, Finset.mem_univ _, by simp⟩)
        fun i _ => ?_
      simp only [Fin.val_rev]
      have := i.isLt
      omega
    rw [hrev, Fin.sum_univ_eq_sum_range (fun k : ℕ => k), Finset.sum_range_id]
  rw [weylDelta_eq_prod_sigma, weylDelta_eq_prod_sigma]
  have hpow : c ^ (n * (n - 1) / 2) =
      ∏ _p ∈ (Finset.univ : Finset (Fin n)).sigma fun i => Finset.Ioi i, c := by
    rw [Finset.prod_const, hcount]
  rw [hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    have hsmul : Antitone fun i => c * μ i := fun i j hij =>
      mul_le_mul_of_nonneg_left (hμ hij) (by linarith)
    exact le_trans (Int.natCast_nonneg _) (factor_int_ge_diff hsmul hp.2)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
    have hge : (0 : ℤ) < (p.2.val - p.1.val : ℕ) := by
      have : p.1.val < p.2.val := hp.2
      exact_mod_cast Nat.sub_pos_of_lt this
    have hnat : (p.2.val : ℤ) - (p.1.val : ℤ) = ((p.2.val - p.1.val : ℕ) : ℤ) :=
      (Nat.cast_sub hp.2.le).symm
    nlinarith

/-! ### 3. Vandermonde determinant and Weyl `GL_n` dimension bridges -/

/-- Exact Vandermonde determinant identity for `weylDelta R μ`. -/
theorem weylDelta_eq_det_vandermonde (R : Type*) [CommRing R] {n : ℕ} (μ : Fin n → R) :
    (Matrix.vandermonde fun i : Fin n => (i.val : R) - μ i).det = weylDelta R μ := by
  rw [Matrix.det_vandermonde]
  unfold weylDelta
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

/-- Weyl's `GL_n` dimension formula in cleared-denominator `ℕ` form using `superfactorial n` and
`weylDeltaNat`. -/
theorem card_boundedSSYTFinset_mul_superfactorial {n : ℕ} (lam : YoungDiagram)
    (hn : lam.colLen 0 ≤ n) :
    (boundedSSYTFinset lam n).card * superfactorial n =
      weylDeltaNat (fun i : Fin n => lam.rowLen i.val) := by
  have h := card_boundedSSYTFinset_mul_prod_diff lam hn
  rwa [prod_diff_eq_superfactorial n] at h

private theorem card_boundedSSYTFinset_mul_superfactorial_int {n : ℕ} (lam : YoungDiagram)
    (hn : lam.colLen 0 ≤ n) :
    ((boundedSSYTFinset lam n).card : ℤ) * (superfactorial n : ℤ) =
      weylDelta ℤ (fun i : Fin n => (lam.rowLen i.val : ℤ)) := by
  have hanti : Antitone fun i : Fin n => lam.rowLen i.val :=
    fun _ _ h => lam.rowLen_anti _ _ h
  rw [← weylDelta_cast_nat hanti]
  exact_mod_cast card_boundedSSYTFinset_mul_superfactorial lam hn

/-- Weyl's `GL_n` dimension formula in `ℚ` on `boundedSSYTFinset lam n`. -/
theorem card_boundedSSYTFinset_eq_weylDimRat {n : ℕ} (lam : YoungDiagram)
    (hn : lam.colLen 0 ≤ n) :
    ((boundedSSYTFinset lam n).card : ℚ) = weylDimRat lam n := by
  have hpos : (superfactorial n : ℚ) ≠ 0 := by
    exact_mod_cast (superfactorial_pos n).ne'
  unfold weylDimRat
  rw [eq_div_iff hpos]
  exact_mod_cast card_boundedSSYTFinset_mul_superfactorial_int lam hn

/-- Weyl dimension identity for an antitone `ℕ`-tuple `lam : Fin n → ℕ` via
`YoungTableaux.ofAntitone`. -/
theorem card_boundedSSYTFinset_ofAntitone_mul_superfactorial {n : ℕ} {lam : Fin n → ℕ}
    (hlam : Antitone lam) :
    (boundedSSYTFinset (ofAntitone hlam) n).card * superfactorial n = weylDeltaNat lam := by
  have h := card_boundedSSYTFinset_mul_superfactorial (ofAntitone hlam) (colLen_ofAntitone_le hlam)
  simpa [rowLen_ofAntitone] using h

/-- Cleared-denominator divisibility of `weylDelta ℤ` by `superfactorial n` for any Young
diagram. -/
theorem superfactorial_dvd_weylDelta_int {n : ℕ} (lam : YoungDiagram) :
    (superfactorial n : ℤ) ∣ weylDelta ℤ (fun i : Fin n => (lam.rowLen i.val : ℤ)) := by
  have hanti : Antitone fun i : Fin n => lam.rowLen i.val :=
    fun _ _ h => lam.rowLen_anti _ _ h
  refine ⟨((boundedSSYTFinset (ofAntitone hanti) n).card : ℤ), ?_⟩
  rw [← weylDelta_cast_nat hanti, mul_comm]
  exact_mod_cast (card_boundedSSYTFinset_ofAntitone_mul_superfactorial hanti).symm

/-- Specializing `schurPoly R n lam` at `(1, ..., 1)` yields `weylDelta R (rowLen lam)` after
multiplying by `superfactorial n`. -/
theorem eval_one_schurPoly_mul_superfactorial (R : Type*) [CommRing R] {n : ℕ}
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n) :
    MvPolynomial.eval (fun _ : Fin n => (1 : R)) (schurPoly R n lam) * (superfactorial n : R) =
      weylDelta R (fun i : Fin n => (lam.rowLen i.val : R)) := by
  have heval :
      MvPolynomial.eval (fun _ : Fin n => (1 : R)) (schurPoly R n lam) =
        ((boundedSSYTFinset lam n).card : R) := by
    rw [schurPoly_eq_sum_finSSYT, map_sum]
    have hterm : ∀ T : FinSSYT lam n,
        MvPolynomial.eval (fun _ : Fin n => (1 : R))
          (∏ c : YoungBox lam, MvPolynomial.X (T.val c)) = 1 := fun T => by
      rw [map_prod]
      exact Finset.prod_eq_one fun c _ => by simp
    rw [Finset.sum_congr rfl fun T _ => hterm T, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_coe, ← card_boundedSSYTFinset_eq_card_finSSYT]
  have hcast := congrArg (Int.castRingHom R)
    (card_boundedSSYTFinset_mul_superfactorial_int lam hn)
  have hweyl : (Int.castRingHom R) (weylDelta ℤ (fun i : Fin n => (lam.rowLen i.val : ℤ))) =
      weylDelta R (fun i : Fin n => (lam.rowLen i.val : R)) := by
    unfold weylDelta
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [heval, ← hweyl]
  simpa using hcast


/-! ### Checked inline examples -/

section Examples

open Cslib.Combinatorics.YoungTableaux

private example : superfactorial 0 = 1 ∧ superfactorial 1 = 1 ∧ superfactorial 3 = 2 ∧
    superfactorial 4 = 12 := by
  decide

private example :
    weylDeltaNat ![2, 1, 0] = 16 ∧ weylDeltaNat ![2, 1, 0] / superfactorial 3 = 8 := by
  decide

private example : weylDeltaNat ![3, 2, 1] = 16 ∧ weylDeltaNat ![3, 2, 1] / superfactorial 3 = 8 ∧
    weylDeltaNat ![3, 1, 0] = 30 ∧ weylDeltaNat ![3, 1, 0] / superfactorial 3 = 15 := by
  decide

private example :
    (Matrix.vandermonde fun i : Fin 3 => (i.val : ℤ) - ![2, 1, 0] i).det = 16 :=
  (weylDelta_eq_det_vandermonde ℤ ![2, 1, 0]).trans (by decide)

private example : weylDelta ℤ ![2, 1, 0] = 16 := by
  decide

private example :
    weylDeltaNat (fun i : Fin 3 => 2 - ![2, 1, 0] i.rev) = weylDeltaNat ![2, 1, 0] :=
  weylDeltaNat_boxComplement (lam := ![2, 1, 0]) 2 (by decide)

private example :
    weylDeltaNat (fun i : Fin 3 => 2 - ![0, 2, 1] i.rev) = weylDeltaNat ![0, 2, 1] :=
  weylDeltaNat_boxComplement (lam := ![0, 2, 1]) 2 (by decide)

private example :
    (superfactorial 2 : ℤ) ∣
      weylDelta ℤ (fun i : Fin 2 =>
        ((YoungDiagram.ofRowLens [2, 1, 1] (by decide)).rowLen i.val : ℤ)) :=
  superfactorial_dvd_weylDelta_int (n := 2) (YoungDiagram.ofRowLens [2, 1, 1] (by decide))

private example :
    let hanti : Antitone (![2, 1, 0] : Fin 3 → ℕ) := by decide
    (boundedSSYTFinset (ofAntitone hanti) 3).card = 8 := by
  intro hanti
  have hmul := card_boundedSSYTFinset_ofAntitone_mul_superfactorial hanti
  have hnum : weylDeltaNat (![2, 1, 0] : Fin 3 → ℕ) = 16 := by decide
  have hden : superfactorial 3 = 2 := by decide
  rw [hnum, hden] at hmul
  exact Nat.mul_right_cancel (by decide : 0 < 2) hmul

private example : weylDelta ℤ ![1, 0, 0] < weylDelta ℤ ![2, 1, 0] := by
  decide

end Examples

end Cslib.Combinatorics.WeylDimension

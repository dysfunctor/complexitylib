/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Ring

/-!
# Knuth–Schönhage Half-GCD and Modular Polynomial Inversion over `ZMod p`

Implements the divide-and-conquer Half-GCD recursion (`hgcd`), extended Euclidean algorithm
(`fastExtGCDCore`), and modular polynomial inversion (`fastInvMod`) for univariate polynomials
over prime fields `ZMod p` and proves their algebraic correctness. For a nonzero first input
of natural degree `d` and a second input that is zero or has smaller natural degree, Half-GCD
returns a unimodular matrix with bounded entry degrees. The second transformed polynomial is
zero or has natural degree below `(d + 1) / 2`.

## Scope and Provenance

This module is an **algebraic correctness milestone** for the Half-GCD recursion following
Knuth (1970), Schönhage (1971), and [vonZurGathenGerhard2013], Chapter 11 (fast Euclidean
algorithm). Polynomial division, remainder, and
multiplication use Mathlib's abstract `(ZMod p)[X]` operations without a machine-level
Word-RAM or multi-tape running-time certificate; certifying the `Õ(d * log p)` bit complexity in
a concrete machine model is left as future work.

## Main definitions

- `Cslib.Algorithms.PolynomialArithmetic.PolyMat2`: `2 × 2` polynomial transition matrix
  over a field with determinant and entry-degree invariants.
- `Cslib.Algorithms.PolynomialArithmetic.hgcd`, `fastExtGCDCore`, `fastInvMod`:
  divide-and-conquer Half-GCD, extended GCD, and modular polynomial inversion.

## Main results

- `Cslib.Algorithms.PolynomialArithmetic.hgcd_spec`: unimodularity, matrix entry-degree bounds,
  and a second output that is zero or has natural degree below `(d + 1) / 2`.
- `Cslib.Algorithms.PolynomialArithmetic.fastExtGCDCore_spec`: Bézout correctness and GCD
  universality for a nonzero first input and a second input that is zero or has smaller
  natural degree.
- `Cslib.Algorithms.PolynomialArithmetic.fastInvMod_spec`: for a nonzero modulus, every
  returned inverse satisfies the congruence, and coprime inputs yield an inverse.
-/
public section

namespace Cslib.Algorithms.PolynomialArithmetic

open Polynomial

/-! ### `2 × 2` Polynomial Matrices and Shift-Quotient Helpers -/

/-- A `2 × 2` matrix over `F[X]` tracking Euclidean transition steps in Half-GCD. -/
@[ext]
structure PolyMat2 (F : Type*) [Semiring F] where
  /-- Top-left entry. -/
  a : F[X]
  /-- Top-right entry. -/
  b : F[X]
  /-- Bottom-left entry. -/
  c : F[X]
  /-- Bottom-right entry. -/
  d : F[X]

namespace PolyMat2

/-- Identity `2 × 2` polynomial matrix. -/
@[expose] noncomputable def one {F : Type*} [Semiring F] : PolyMat2 F :=
  ⟨1, 0, 0, 1⟩

/-- Product of two `2 × 2` polynomial matrices. -/
@[expose] noncomputable def mul {F : Type*} [Semiring F] (M N : PolyMat2 F) : PolyMat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Single Euclidean step matrix `[[0, 1], [1, -q]]`. -/
@[expose] noncomputable def euclidStep {F : Type*} [Ring F] (q : F[X]) : PolyMat2 F :=
  ⟨0, 1, 1, -q⟩

/-- Determinant `a * d - b * c`. -/
@[expose] noncomputable def det {F : Type*} [Ring F] (M : PolyMat2 F) : F[X] :=
  M.a * M.d - M.b * M.c

/-- Matrix-vector action on a pair of polynomials. -/
@[expose] noncomputable def apply {F : Type*} [Semiring F] (M : PolyMat2 F) (u v : F[X]) :
    F[X] × F[X] :=
  (M.a * u + M.b * v, M.c * u + M.d * v)

theorem apply_one {F : Type*} [Semiring F] (u v : F[X]) :
    (one : PolyMat2 F).apply u v = (u, v) := by
  simp [apply, one]

theorem apply_mul {F : Type*} [CommRing F] (M N : PolyMat2 F) (u v : F[X]) :
    (M.mul N).apply u v = M.apply (N.apply u v).1 (N.apply u v).2 := by
  simp only [apply, mul, Prod.mk.injEq]
  constructor <;> ring

theorem apply_euclidStep {F : Type*} [Field F] (u v : F[X]) :
    (euclidStep (u / v)).apply u v = (v, u % v) := by
  simp only [apply, euclidStep, zero_mul, one_mul, zero_add, neg_mul, Prod.mk.injEq, true_and]
  have h := EuclideanDomain.div_add_mod u v
  linear_combination -h

theorem det_one {F : Type*} [Ring F] : (one : PolyMat2 F).det = 1 := by
  simp [det, one]

theorem det_euclidStep {F : Type*} [Ring F] (q : F[X]) :
    (euclidStep q).det = -1 := by
  simp [det, euclidStep]

theorem det_mul {F : Type*} [CommRing F] (M N : PolyMat2 F) :
    (M.mul N).det = M.det * N.det := by
  simp only [det, mul]
  ring

/-- Degree bound on all four entries of `M`: every entry has `natDegree ≤ k`. -/
@[expose] def EntryDegLe {F : Type*} [Semiring F] (M : PolyMat2 F) (k : ℕ) : Prop :=
  M.a.natDegree ≤ k ∧ M.b.natDegree ≤ k ∧ M.c.natDegree ≤ k ∧ M.d.natDegree ≤ k

theorem entryDegLe_one {F : Type*} [Semiring F] (k : ℕ) :
    (one : PolyMat2 F).EntryDegLe k := by
  simp [EntryDegLe, one]

theorem entryDegLe_mono {F : Type*} [Semiring F] {M : PolyMat2 F} {k₁ k₂ : ℕ}
    (h : M.EntryDegLe k₁) (hle : k₁ ≤ k₂) : M.EntryDegLe k₂ :=
  ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.1.trans hle, h.2.2.2.trans hle⟩

theorem entryDegLe_mul {F : Type*} [Semiring F] {M N : PolyMat2 F} {k₁ k₂ : ℕ}
    (hM : M.EntryDegLe k₁) (hN : N.EntryDegLe k₂) :
    (M.mul N).EntryDegLe (k₁ + k₂) := by
  obtain ⟨hma, hmb, hmc, hmd⟩ := hM
  obtain ⟨hna, hnb, hnc, hnd⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [mul] <;> nat_degree

theorem entryDegLe_euclidStep_mul {F : Type*} [Ring F] {M : PolyMat2 F} {q : F[X]} {k dq : ℕ}
    (hM : M.EntryDegLe k) (hq : q.natDegree ≤ dq) :
    ((euclidStep q).mul M).EntryDegLe (k + dq) := by
  obtain ⟨hma, hmb, hmc, hmd⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [mul, euclidStep] <;> nat_degree

/-- Every common divisor of `(u, v)` divides `(M.apply u v)`, and when `det M = ±1`, conversely. -/
theorem dvd_iff_of_det_eq_pm_one {F : Type*} [CommRing F] {M : PolyMat2 F}
    (hdet : M.det = 1 ∨ M.det = -1) (u v g : F[X]) :
    (g ∣ u ∧ g ∣ v) ↔ (g ∣ (M.apply u v).1 ∧ g ∣ (M.apply u v).2) := by
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _),
      dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)⟩
  · rintro ⟨h1, h2⟩
    have hu_eq : M.det * u = M.d * (M.apply u v).1 - M.b * (M.apply u v).2 := by
      simp only [det, apply]; ring
    have hv_eq : M.det * v = M.a * (M.apply u v).2 - M.c * (M.apply u v).1 := by
      simp only [det, apply]; ring
    have hdu : g ∣ M.det * u :=
      hu_eq ▸ dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hdv : g ∣ M.det * v :=
      hv_eq ▸ dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    rcases hdet with hd1 | hd1
    · rw [hd1, one_mul] at hdu hdv; exact ⟨hdu, hdv⟩
    · rw [hd1, neg_one_mul, dvd_neg] at hdu hdv; exact ⟨hdu, hdv⟩

end PolyMat2

/-! ### Polynomial Truncation by `X^m` -/

private theorem mod_X_pow_deg_lt {F : Type*} [Field F] (f : F[X]) {m : ℕ}
    (hm : 0 < m) : (f % X ^ m).natDegree < m := by
  simpa only [natDegree_X_pow] using
    natDegree_mod_lt f (q := X ^ m) (by simpa only [natDegree_X_pow] using hm.ne')

private theorem div_X_pow_ne_zero {F : Type*} [Field F] {f : F[X]} {m : ℕ}
    (hf : f ≠ 0) (hm : m ≤ f.natDegree) : f / X ^ m ≠ 0 := by
  rw [ne_eq, Polynomial.div_eq_zero_iff (monic_X_pow m).ne_zero,
    degree_X_pow, degree_eq_natDegree hf, Nat.cast_lt]
  exact not_lt_of_ge hm

private theorem natDegree_div_X_pow {F : Type*} [Field F] (f : F[X]) (m : ℕ) :
    (f / X ^ m).natDegree = f.natDegree - m := by
  rw [← divByMonic_eq_div f (monic_X_pow m), natDegree_divByMonic f (monic_X_pow m),
    natDegree_X_pow]

private theorem det_mul_eq_pm_one {F : Type*} [CommRing F] {M N : PolyMat2 F}
    (hM : M.det = 1 ∨ M.det = -1) (hN : N.det = 1 ∨ N.det = -1) :
    (M.mul N).det = 1 ∨ (M.mul N).det = -1 := by
  rw [PolyMat2.det_mul]
  rcases hM with hM | hM <;> rcases hN with hN | hN <;> simp [hM, hN]

private theorem apply_shift_deg {F : Type*} [Field F] {M : PolyMat2 F} {r₀ r₁ b₀ b₁ : F[X]} {m : ℕ}
    (hm : 0 < m) (hr₀ : r₀ ≠ 0) (hm_le : m ≤ r₀.natDegree)
    (hr₁_lt : r₁.natDegree < r₀.natDegree) (hm_le₁ : m ≤ r₁.natDegree)
    (happly : M.apply r₀ r₁ = (b₀, b₁))
    (hih :
      let a₀ := r₀ / X ^ m
      let a₁ := r₁ / X ^ m
      a₀ ≠ 0 → (a₁ = 0 ∨ a₁.natDegree < a₀.natDegree) →
      let a := M.apply a₀ a₁
      (M.det = 1 ∨ M.det = -1) ∧
      a.1 ≠ 0 ∧
      (a₀.natDegree + 1) / 2 ≤ a.1.natDegree ∧
      a.1.natDegree ≤ a₀.natDegree ∧
      (a.2 = 0 ∨ a.2.natDegree < (a₀.natDegree + 1) / 2) ∧
      M.EntryDegLe (a₀.natDegree - a.1.natDegree)) :
    (M.det = 1 ∨ M.det = -1) ∧
    b₀ ≠ 0 ∧
    (r₀.natDegree - m + 1) / 2 + m ≤ b₀.natDegree ∧
    b₀.natDegree ≤ r₀.natDegree ∧
    (b₁ = 0 ∨ b₁.natDegree < (r₀.natDegree - m + 1) / 2 + m) ∧
    M.EntryDegLe (r₀.natDegree - b₀.natDegree) := by
  dsimp only at hih
  set a0 := r₀ / X ^ m
  set a1 := r₁ / X ^ m
  have ha0_deg : a0.natDegree = r₀.natDegree - m := natDegree_div_X_pow r₀ m
  have ha1_deg : a1.natDegree = r₁.natDegree - m := natDegree_div_X_pow r₁ m
  obtain ⟨hMdet, ha'ne, ha'ge, ha'le, ha''lt, hMdeg⟩ :=
    hih (div_X_pow_ne_zero hr₀ hm_le) (Or.inr (by omega))
  set u0 := r₀ % X ^ m
  set u1 := r₁ % X ^ m
  set k := a0.natDegree - (M.apply a0 a1).1.natDegree
  set t := (a0.natDegree + 1) / 2
  have hr0 : r₀ = a0 * X ^ m + u0 := (EuclideanDomain.div_add_mod' r₀ (X ^ m)).symm
  have hr1 : r₁ = a1 * X ^ m + u1 := (EuclideanDomain.div_add_mod' r₁ (X ^ m)).symm
  have hu0_lt : u0.natDegree < m := mod_X_pow_deg_lt r₀ hm
  have hu1_lt : u1.natDegree < m := mod_X_pow_deg_lt r₁ hm
  have herr_lt (P₁ P₂ : F[X]) (h₁ : P₁.natDegree ≤ k) (h₂ : P₂.natDegree ≤ k) :
      (P₁ * u0 + P₂ * u1).natDegree < k + m := by nat_degree
  have hb1_eq : b₀ = (M.apply a0 a1).1 * X ^ m + (M.a * u0 + M.b * u1) := by
    have h1 : (M.apply r₀ r₁).1 = b₀ := congrArg Prod.fst happly
    rw [← h1]
    simp only [PolyMat2.apply]
    rw [hr0, hr1]
    ring
  have hb2_eq : b₁ = (M.apply a0 a1).2 * X ^ m + (M.c * u0 + M.d * u1) := by
    have h2 : (M.apply r₀ r₁).2 = b₁ := congrArg Prod.snd happly
    rw [← h2]
    simp only [PolyMat2.apply]
    rw [hr0, hr1]
    ring
  have hlead_deg : ((M.apply a0 a1).1 * X ^ m).natDegree = (M.apply a0 a1).1.natDegree + m :=
    Polynomial.natDegree_mul_X_pow m ha'ne
  have hb1_err := herr_lt M.a M.b hMdeg.1 hMdeg.2.1
  have hb1_deg : b₀.natDegree = (M.apply a0 a1).1.natDegree + m := by
    have hlt : (M.a * u0 + M.b * u1).natDegree < ((M.apply a0 a1).1 * X ^ m).natDegree := by omega
    rw [hb1_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hlead_deg]
  have hb1_ne : b₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hb1_deg
    omega
  have hMdeg' : M.EntryDegLe (r₀.natDegree - b₀.natDegree) := by
    have : k = r₀.natDegree - b₀.natDegree := by omega
    rwa [← this]
  refine ⟨hMdet, hb1_ne, by omega, by omega, Or.inr ?_, hMdeg'⟩
  have := hMdeg.2.2.1
  have := hMdeg.2.2.2
  rw [hb2_eq]
  rcases ha''lt with h0 | hlt
  · rw [h0, zero_mul, zero_add]
    nat_degree
  · nat_degree

private theorem euclidStep_step_props {F : Type*} [Field F] {R : PolyMat2 F} {r₀ r₁ b₀ b₁ : F[X]}
    (hRdet : R.det = 1 ∨ R.det = -1) (happly : R.apply r₀ r₁ = (b₀, b₁)) :
    let R₁ := (PolyMat2.euclidStep (b₀ / b₁)).mul R
    R₁.apply r₀ r₁ = (b₁, b₀ % b₁) ∧ (R₁.det = 1 ∨ R₁.det = -1) :=
  ⟨by rw [PolyMat2.apply_mul, happly]; exact PolyMat2.apply_euclidStep _ _,
   det_mul_eq_pm_one (Or.inr (PolyMat2.det_euclidStep _)) hRdet⟩

private theorem euclidStep_entryDegLe {F : Type*} [Field F] {R : PolyMat2 F} {r₀ b₀ b₁ : F[X]}
    (hb₀_ne : b₀ ≠ 0) (hb₁_ne : b₁ ≠ 0)
    (hdeg_lt : b₁.natDegree < b₀.natDegree) (hb₀_le : b₀.natDegree ≤ r₀.natDegree)
    (hRdeg : R.EntryDegLe (r₀.natDegree - b₀.natDegree)) :
    ((PolyMat2.euclidStep (b₀ / b₁)).mul R).EntryDegLe (r₀.natDegree - b₁.natDegree) := by
  have hq_deg : (b₀ / b₁).natDegree ≤ b₀.natDegree - b₁.natDegree := by
    have hdegree := Polynomial.degree_lt_degree hdeg_lt
    have hq_ne : b₀ / b₁ ≠ 0 := fun hq0 ↦
      hdegree.not_ge ((Polynomial.div_eq_zero_iff hb₁_ne).mp hq0).le
    have hdiv := Polynomial.degree_add_div hb₁_ne hdegree.le
    rw [Polynomial.degree_eq_natDegree hb₁_ne, Polynomial.degree_eq_natDegree hq_ne,
      Polynomial.degree_eq_natDegree hb₀_ne, ← Nat.cast_add, Nat.cast_inj] at hdiv
    omega
  exact PolyMat2.entryDegLe_mono (PolyMat2.entryDegLe_euclidStep_mul hRdeg hq_deg) (by omega)

/-! ### Knuth–Schönhage Half-GCD (`hgcd`) and Fast Extended GCD (`fastExtGCD`) -/

/-- Recursive Knuth–Schönhage Half-GCD over `ZMod p` (with prime `p`). Given `r₀, r₁` with
`r₁.natDegree < r₀.natDegree` (and `r₀ ≠ 0`), computes a unimodular transition matrix `R` reducing
`(r₀, r₁)` to `(b₀, b₁)` with `b₀.natDegree ≥ (r₀.natDegree + 1) / 2` and
`b₁ = 0 ∨ b₁.natDegree < (r₀.natDegree + 1) / 2`. -/
noncomputable def hgcd {p : ℕ} [Fact p.Prime] (r₀ r₁ : (ZMod p)[X]) : PolyMat2 (ZMod p) :=
  let d := r₀.natDegree
  let m := (d + 1) / 2
  if hbase : d ≤ 1 ∨ r₁ = 0 ∨ r₁.natDegree < m then
    PolyMat2.one
  else
    let a₀ : (ZMod p)[X] := r₀ / X ^ m
    let a₁ : (ZMod p)[X] := r₁ / X ^ m
    have hwf1 : a₀.natDegree < d := by
      have hm_pos : 0 < m := by omega
      have ha₀_le : a₀.natDegree ≤ d - m := (natDegree_div_X_pow r₀ m).le
      omega
    let R := hgcd a₀ a₁
    let (b₀, b₁) := R.apply r₀ r₁
    if b₁ = 0 ∨ b₁.natDegree < m then
      R
    else
      let q := b₀ / b₁
      let b₂ := b₀ % b₁
      let R₁ := (PolyMat2.euclidStep q).mul R
      if b₂ = 0 ∨ b₂.natDegree < m then
        R₁
      else if hguard : b₁.natDegree < m + (d - m + 1) / 2 then
        let l := 2 * m - b₁.natDegree
        let c₀ : (ZMod p)[X] := b₁ / X ^ l
        let c₁' : (ZMod p)[X] := b₂ / X ^ l
        have hwf2 : c₀.natDegree < d := by
          have hc₀_le : c₀.natDegree ≤ b₁.natDegree - l := (natDegree_div_X_pow b₁ l).le
          omega
        let S := hgcd c₀ c₁'
        S.mul R₁
      else
        R₁
termination_by r₀.natDegree

/-- Algebraic correctness and entry-degree bound for `hgcd`. -/
theorem hgcd_spec {p : ℕ} [Fact p.Prime] :
    ∀ (r₀ r₁ : (ZMod p)[X]),
      r₀ ≠ 0 → (r₁ = 0 ∨ r₁.natDegree < r₀.natDegree) →
      let R := hgcd r₀ r₁
      let (b₀, b₁) := R.apply r₀ r₁
      let m := (r₀.natDegree + 1) / 2
      (R.det = 1 ∨ R.det = -1) ∧
      b₀ ≠ 0 ∧
      m ≤ b₀.natDegree ∧
      b₀.natDegree ≤ r₀.natDegree ∧
      (b₁ = 0 ∨ b₁.natDegree < m) ∧
      R.EntryDegLe (r₀.natDegree - b₀.natDegree) := by
  intro r₀ r₁ hr₀ hr₁
  fun_induction hgcd r₀ r₁ with
  | case1 r₀ r₁ d m hbase =>
    simp only [PolyMat2.apply_one]
    refine ⟨Or.inl PolyMat2.det_one, hr₀, by omega, le_rfl, ?_, PolyMat2.entryDegLe_one _⟩
    rcases hbase with hd1 | rfl | hlt
    · exact hr₁.imp_right fun h ↦ by omega
    · exact Or.inl rfl
    · exact Or.inr hlt
  | case2 r₀ r₁ d m hbase a₀ a₁ hwf1 R b₀ b₁ happly hb₁ ih1 =>
    push Not at hbase
    obtain ⟨hd2, hr₁0, hr₁_ge⟩ := hbase
    obtain ⟨hRdet, hb₀_ne, hb₀_ge, hb₀_le, _, hRdeg⟩ :=
      apply_shift_deg (by omega) hr₀ (by omega) (hr₁.resolve_left hr₁0) hr₁_ge happly ih1
    dsimp only
    rw [happly]
    dsimp only [d, m] at hb₀_ge ⊢
    exact ⟨hRdet, hb₀_ne, by omega, hb₀_le, hb₁, hRdeg⟩
  | case3 r₀ r₁ d m hbase a₀ a₁ hwf1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂ ih1 =>
    push Not at hbase hb₁
    obtain ⟨hd2, hr₁0, hr₁_ge⟩ := hbase
    obtain ⟨hb₁_ne, hb₁_ge⟩ := hb₁
    obtain ⟨hRdet, hb₀_ne, hb₀_ge, hb₀_le, hb₁_lt, hRdeg⟩ :=
      apply_shift_deg (by omega) hr₀ (by omega) (hr₁.resolve_left hr₁0) hr₁_ge happly ih1
    have hb₁_lt_b₀ : b₁.natDegree < b₀.natDegree := by
      have := hb₁_lt.resolve_left hb₁_ne; omega
    obtain ⟨hR₁_apply, hR₁_det⟩ := euclidStep_step_props hRdet happly
    have hR₁_deg := euclidStep_entryDegLe hb₀_ne hb₁_ne hb₁_lt_b₀ hb₀_le hRdeg
    dsimp only
    rw [hR₁_apply]
    dsimp only [d, m] at hb₁_ge ⊢
    exact ⟨hR₁_det, hb₁_ne, hb₁_ge, by omega, hb₂, hR₁_deg⟩
  | case4 r₀ r₁ d m hbase a₀ a₁ hwf1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂
      hguard l c₀ c₁' hwf2 S ih1 ih2 =>
    push Not at hbase hb₁ hb₂
    obtain ⟨hd2, hr₁0, hr₁_ge⟩ := hbase
    obtain ⟨hb₁_ne, hb₁_ge⟩ := hb₁
    obtain ⟨hb₂_ne, hb₂_ge⟩ := hb₂
    obtain ⟨hRdet, hb₀_ne, hb₀_ge, hb₀_le, hb₁_lt, hRdeg⟩ :=
      apply_shift_deg (by omega) hr₀ (by omega) (hr₁.resolve_left hr₁0) hr₁_ge happly ih1
    have hb₁_lt_b₀ : b₁.natDegree < b₀.natDegree := by
      have := hb₁_lt.resolve_left hb₁_ne; omega
    obtain ⟨hR₁_apply, hR₁_det⟩ := euclidStep_step_props hRdet happly
    have hR₁_deg := euclidStep_entryDegLe hb₀_ne hb₁_ne hb₁_lt_b₀ hb₀_le hRdeg
    have hb₂_lt : b₂.natDegree < b₁.natDegree :=
      Polynomial.natDegree_lt_natDegree hb₂_ne (Polynomial.degree_mod_lt b₀ hb₁_ne)
    rcases hS : S.apply b₁ b₂ with ⟨d₀, d₁⟩
    obtain ⟨hSdet, hd₀_ne, hd₀_ge, hd₀_le, hd₁_lt, hSdeg⟩ :=
      apply_shift_deg (by omega) hb₁_ne (by omega) hb₂_lt (by omega) hS ih2
    have hfinal_apply : (S.mul R₁).apply r₀ r₁ = (d₀, d₁) := by
      rw [PolyMat2.apply_mul, hR₁_apply, hS]
    dsimp only
    rw [hfinal_apply]
    dsimp only [d, m, l] at hd₀_ge hd₁_lt hb₁_ge hb₂_ge hguard ⊢
    exact ⟨det_mul_eq_pm_one hSdet hR₁_det, hd₀_ne, by omega, by omega,
      hd₁_lt.imp_right fun h ↦ by omega,
      PolyMat2.entryDegLe_mono (PolyMat2.entryDegLe_mul hSdeg hR₁_deg) (by omega)⟩
  | case5 r₀ r₁ d m hbase a₀ a₁ hwf1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂ hguard ih1 =>
    push Not at hbase hb₁
    obtain ⟨hd2, hr₁0, hr₁_ge⟩ := hbase
    obtain ⟨hb₁_ne, _⟩ := hb₁
    obtain ⟨_, _, _, _, hb₁_lt, _⟩ :=
      apply_shift_deg (by omega) hr₀ (by omega) (hr₁.resolve_left hr₁0) hr₁_ge happly ih1
    have := hb₁_lt.resolve_left hb₁_ne
    omega

/-- Core of the extended Euclidean algorithm using `hgcd`.
When `r₀ ≠ 0` and `r₁` is zero or has smaller natural degree than `r₀`, returns
`(g, u, v)`, where `g` is a nonzero greatest common divisor and `u * r₀ + v * r₁ = g`. -/
noncomputable def fastExtGCDCore {p : ℕ} [Fact p.Prime] (r₀ r₁ : (ZMod p)[X]) :
    (ZMod p)[X] × (ZMod p)[X] × (ZMod p)[X] :=
  if r₁ = 0 then
    (r₀, 1, 0)
  else if r₀.natDegree ≤ r₁.natDegree then
    (r₀, 1, 0)
  else if r₀.natDegree ≤ 1 then
    (r₁, 0, 1)
  else
    let R := hgcd r₀ r₁
    let (b₀, b₁) := R.apply r₀ r₁
    if b₁ = 0 then
      (b₀, R.a, R.b)
    else
      let q := b₀ / b₁
      let b₂ := b₀ % b₁
      let R₁ := (PolyMat2.euclidStep q).mul R
      if b₂ = 0 then
        (b₁, R₁.a, R₁.b)
      else if b₁.natDegree < r₀.natDegree then
        let (g, u', v') := fastExtGCDCore b₁ b₂
        (g, u' * R₁.a + v' * R₁.c, u' * R₁.b + v' * R₁.d)
      else
        (b₁, R₁.a, R₁.b)
termination_by r₀.natDegree

/-- Correctness of `fastExtGCDCore` for a nonzero first input and a second input that is
zero or has smaller natural degree. -/
theorem fastExtGCDCore_spec {p : ℕ} [Fact p.Prime] :
    ∀ (r₀ r₁ : (ZMod p)[X]),
      r₀ ≠ 0 → (r₁ = 0 ∨ r₁.natDegree < r₀.natDegree) →
      let (g, u, v) := fastExtGCDCore r₀ r₁
      u * r₀ + v * r₁ = g ∧
      g ≠ 0 ∧
      g ∣ r₀ ∧
      g ∣ r₁ ∧
      (∀ d : (ZMod p)[X], d ∣ r₀ → d ∣ r₁ → d ∣ g) := by
  intro r₀ r₁ hr₀ hr₁
  fun_induction fastExtGCDCore r₀ r₁ with
  | case1 r₀ =>
    exact ⟨by ring, hr₀, dvd_refl r₀, dvd_zero r₀, fun _ h _ ↦ h⟩
  | case2 r₀ r₁ h1 hle =>
    have := hr₁.resolve_left h1; omega
  | case3 r₀ r₁ h1 hle hdeg1 =>
    have hr₁_lt := hr₁.resolve_left h1
    have hr₁_unit : IsUnit r₁ := Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree h1, show r₁.natDegree = 0 by omega, Nat.cast_zero])
    exact ⟨by ring, h1, hr₁_unit.dvd, dvd_refl r₁, fun _ _ h ↦ h⟩
  | case4 r₀ r₁ h1 hle hdeg1 R b₀ happly =>
    obtain ⟨hRdet, hb₀_ne, _, _, _, _⟩ := hgcd_spec r₀ r₁ hr₀ hr₁
    have hR : R.apply r₀ r₁ = (b₀, 0) := happly
    have hb₀_ne' : b₀ ≠ 0 := by
      rwa [show R.a * r₀ + R.b * r₁ = b₀ from congrArg Prod.fst hR] at hb₀_ne
    have hdvd := (PolyMat2.dvd_iff_of_det_eq_pm_one hRdet r₀ r₁ b₀).mpr
      (by rw [hR]; exact ⟨dvd_refl b₀, dvd_zero b₀⟩)
    refine ⟨congrArg Prod.fst hR, hb₀_ne', hdvd.1, hdvd.2, fun g hg0 hg1 ↦ ?_⟩
    have := ((PolyMat2.dvd_iff_of_det_eq_pm_one hRdet r₀ r₁ g).mp ⟨hg0, hg1⟩).1
    rwa [hR] at this
  | case5 r₀ r₁ h1 hle hdeg1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂ =>
    obtain ⟨hRdet, _, _, _, _, _⟩ := hgcd_spec r₀ r₁ hr₀ hr₁
    obtain ⟨hR₁_apply, hR₁_det⟩ := euclidStep_step_props hRdet happly
    have hdvd := (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ b₁).mpr
      (by rw [hR₁_apply]
          exact ⟨dvd_refl b₁, by rw [show b₀ % b₁ = b₂ from rfl, hb₂]; exact dvd_zero b₁⟩)
    refine ⟨congrArg Prod.fst hR₁_apply, hb₁, hdvd.1, hdvd.2, fun g hg0 hg1 ↦ ?_⟩
    have := ((PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ g).mp ⟨hg0, hg1⟩).1
    rwa [hR₁_apply] at this
  | case6 r₀ r₁ h1 hle hdeg1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂ hdrop g u' v' hrec ih =>
    obtain ⟨hRdet, _, _, _, _, _⟩ := hgcd_spec r₀ r₁ hr₀ hr₁
    obtain ⟨hR₁_apply, hR₁_det⟩ := euclidStep_step_props hRdet happly
    have hb₂_lt : b₂.natDegree < b₁.natDegree :=
      Polynomial.natDegree_lt_natDegree hb₂ (Polynomial.degree_mod_lt b₀ hb₁)
    rw [hrec] at ih
    obtain ⟨hbez', hg_ne, hg_b1, hg_b2, hg_univ⟩ := ih hb₁ (Or.inr hb₂_lt)
    have hbez : (u' * R₁.a + v' * R₁.c) * r₀ + (u' * R₁.b + v' * R₁.d) * r₁ = g := by
      have ha : R₁.a * r₀ + R₁.b * r₁ = b₁ := congrArg Prod.fst hR₁_apply
      have hc : R₁.c * r₀ + R₁.d * r₁ = b₂ := congrArg Prod.snd hR₁_apply
      linear_combination u' * ha + v' * hc + hbez'
    have hdvd := (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ g).mpr
      (by rw [hR₁_apply]; exact ⟨hg_b1, hg_b2⟩)
    refine ⟨hbez, hg_ne, hdvd.1, hdvd.2, fun k hk0 hk1 ↦ ?_⟩
    have hkb := (PolyMat2.dvd_iff_of_det_eq_pm_one hR₁_det r₀ r₁ k).mp ⟨hk0, hk1⟩
    rw [hR₁_apply] at hkb
    exact hg_univ k hkb.1 hkb.2
  | case7 r₀ r₁ h1 hle hdeg1 R b₀ b₁ happly hb₁ q b₂ R₁ hb₂ hdrop =>
    obtain ⟨_, _, _, _, hb₁_lt, _⟩ := hgcd_spec r₀ r₁ hr₀ hr₁
    have hR2 : R.c * r₀ + R.d * r₁ = b₁ := congrArg Prod.snd happly
    rw [hR2] at hb₁_lt
    have := hb₁_lt.resolve_left hb₁; omega

/-- Modular polynomial inverse in `(ZMod p)[X]` modulo `M` via `fastExtGCDCore`.
When `M ≠ 0` and `gcd(G, M)` is a nonzero constant, returns `some U` with
`(U * G) % M = 1 % M`. A zero modulus or a GCD of positive degree gives `none`. -/
noncomputable def fastInvMod {p : ℕ} [Fact p.Prime] (G M : (ZMod p)[X]) : Option (ZMod p)[X] :=
  if M = 0 then
    none
  else
    let G' := G % M
    let (g, _, v) := fastExtGCDCore M G'
    if g.natDegree = 0 ∧ g ≠ 0 then
      some ((C g.leadingCoeff⁻¹ * v) % M)
    else
      none

/-- Specification of `fastInvMod`: whenever `M ≠ 0` and `IsCoprime G M`, `fastInvMod G M`
returns `some U` satisfying `(U * G) % M = 1 % M`, and any returned `some U` satisfies
`(U * G) % M = 1 % M`. -/
theorem fastInvMod_spec {p : ℕ} [Fact p.Prime] {G M : (ZMod p)[X]}
    (hM : M ≠ 0) :
    let res := fastInvMod G M
    (IsCoprime G M → ∃ U : (ZMod p)[X], res = some U ∧ (U * G) % M = 1 % M) ∧
    (∀ U : (ZMod p)[X], res = some U → (U * G) % M = 1 % M) := by
  dsimp only
  unfold fastInvMod
  simp only [hM, ↓reduceIte]
  set G' := G % M
  have hG'_lt : G' = 0 ∨ G'.natDegree < M.natDegree := by
    by_cases h0 : G' = 0
    · exact Or.inl h0
    · exact Or.inr (Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_mod_lt G hM))
  have hspec := fastExtGCDCore_spec M G' hM hG'_lt
  rcases hgcd_eq : fastExtGCDCore M G' with ⟨g, u, v⟩
  rw [hgcd_eq] at hspec
  dsimp only at hspec ⊢
  obtain ⟨hbez, hg_ne, hg_M, hg_G', _⟩ := hspec
  have hinv_eq : g.natDegree = 0 → g ≠ 0 →
      (((C g.leadingCoeff⁻¹ * v) % M) * G) % M = 1 % M := by
    intro hg0 hgn
    have hg_eq : g = C g.leadingCoeff := by
      simpa [Polynomial.leadingCoeff, hg0] using Polynomial.eq_C_of_natDegree_eq_zero hg0
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgn
    have h1 : C g.leadingCoeff⁻¹ * g = 1 := by
      conv_lhs =>
        rhs
        rw [hg_eq]
      rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    have hG_eq : G = M * (G / M) + G' := (EuclideanDomain.div_add_mod G M).symm
    have hv_mod : C g.leadingCoeff⁻¹ * v = M * (C g.leadingCoeff⁻¹ * v / M) +
        (C g.leadingCoeff⁻¹ * v) % M := (EuclideanDomain.div_add_mod _ M).symm
    have hbez_scaled : C g.leadingCoeff⁻¹ * u * M + C g.leadingCoeff⁻¹ * v * G' = 1 := by
      linear_combination C g.leadingCoeff⁻¹ * hbez + h1
    apply Polynomial.mod_eq_of_dvd_sub
    refine ⟨((C g.leadingCoeff⁻¹ * v) % M) * (G / M) -
      (C g.leadingCoeff⁻¹ * v / M) * G' - C g.leadingCoeff⁻¹ * u, ?_⟩
    linear_combination ((C g.leadingCoeff⁻¹ * v) % M) * hG_eq - G' * hv_mod + hbez_scaled
  by_cases hg : g.natDegree = 0 ∧ g ≠ 0
  · have hcond : (g.natDegree = 0 ∧ g ≠ 0) = True := eq_true hg
    simp only [hcond, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨_, rfl, hinv_eq hg.1 hg.2⟩,
      fun U hU ↦ by cases hU; exact hinv_eq hg.1 hg.2⟩
  · have hcond : (g.natDegree = 0 ∧ g ≠ 0) = False := eq_false hg
    simp only [hcond, ↓reduceIte]
    refine ⟨fun hcop ↦ ?_, fun _ h ↦ by simp at h⟩
    exfalso
    have hg_G : g ∣ G := (EuclideanDomain.dvd_mod_iff hg_M).mp hg_G'
    have hg_unit : IsUnit g := hcop.isUnit_of_dvd' hg_G hg_M
    exact hg ⟨Polynomial.natDegree_eq_zero_of_isUnit hg_unit, hg_ne⟩

end Cslib.Algorithms.PolynomialArithmetic

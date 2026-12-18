/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Uniform
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.SumRing

/-!
# Trace character sums and Walsh–Hadamard duality over binary finite fields

For a finite field `F` of order `2 ^ ℓ`, the explicit Frobenius trace polynomial
`z ↦ ∑ i : Fin ℓ, z ^ (2 ^ i.val)` takes values in the prime subfield `ZMod 2`
(`Cslib.FieldTheory.binaryTraceFn`). We prove its `ZMod 2`-linearity, Frobenius invariance
(`binaryTraceFn (z ^ 2) = binaryTraceFn z`), surjectivity (via polynomial root counting on degree
`2 ^ (ℓ - 1) < 2 ^ ℓ`), character orthogonality, Parseval's identity for the Walsh–Hadamard
transform on `ι → F`, non-degeneracy of the trace pairing (`traceOrth`), and the Vazirani
`L₂`-to-`L₁` Fourier bound against the uniform distribution on `ι → ZMod 2`.

## Main definitions

* `Cslib.FieldTheory.zmod2Sign`: multiplicative sign `(-1) ^ b` on `ZMod 2` (`0 ↦ 1`, `1 ↦ -1`).
* `Cslib.FieldTheory.frobTrace`: Frobenius trace sum `∑ i : Fin ℓ, z ^ (2 ^ i.val)` inside `F`.
* `Cslib.FieldTheory.binaryTraceFn`: the trace map `F → ZMod 2`.
* `Cslib.FieldTheory.binaryTrace`: the bundled `ZMod 2`-linear map `F →ₗ[ZMod 2] ZMod 2`.
* `Cslib.FieldTheory.traceInner`: symmetric pairing `∑ i, binaryTraceFn ℓ (u i * x i)`.
* `Cslib.FieldTheory.traceOrth`: trace-orthogonal complement of a `ZMod 2`-subspace of `F`.

## Main results

* `Cslib.FieldTheory.frobTrace_sq`: `frobTrace ℓ z ^ 2 = frobTrace ℓ z`.
* `Cslib.FieldTheory.exists_binaryTraceFn_eq_one`: the binary trace is surjective.
* `Cslib.FieldTheory.sum_zmod2Sign_binaryTraceFn_mul`: character orthogonality on `F`.
* `Cslib.FieldTheory.sum_zmod2Sign_traceInner`: character orthogonality on `ι → F`.
* `Cslib.FieldTheory.parseval_traceInner`: Parseval identity for real functions on `ι → F`.
* `Cslib.FieldTheory.finrank_traceOrth`: exact dimension `ℓ - finrank V` of `traceOrth V`.
* `Cslib.FieldTheory.dist_uniformOfFintype_zmod2_le`: `L₂`-to-`L₁` Fourier uniformity bound.
-/

@[expose] public section

namespace Cslib.FieldTheory

open Finset Polynomial

/-! ### Multiplicative sign on `ZMod 2` -/

/-- Multiplicative character `(-1)^b` on `ZMod 2`: sends `0 ↦ 1` and `1 ↦ -1`. -/
def zmod2Sign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

@[simp]
theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

@[simp]
theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

private theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact this b

theorem zmod2Sign_eq_neg_one_pow (b : ZMod 2) : zmod2Sign b = (-1 : ℝ) ^ b.val := by
  rcases zmod2_cases b with rfl | rfl
  · simp [zmod2Sign]
  · simp [zmod2Sign, ZMod.val_one]

theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [zmod2Sign]
  · simp [zmod2Sign]
  · simp [zmod2Sign]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem zmod2Sign_sq (b : ZMod 2) : zmod2Sign b ^ 2 = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [zmod2Sign]

theorem abs_zmod2Sign (b : ZMod 2) : |zmod2Sign b| = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [zmod2Sign]

theorem zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

theorem sum_zmod2Sign_univ : ∑ b : ZMod 2, zmod2Sign b = 0 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), zmod2Sign_zero, zmod2Sign_one]
  norm_num

theorem zmod2Sign_indicator_zero (b : ZMod 2) :
    (if b = 0 then (1 : ℝ) else 0) = (1 + zmod2Sign b) / 2 := by
  rcases zmod2_cases b with rfl | rfl <;> norm_num [zmod2Sign]

/-! ### Character orthogonality and Parseval on `ι → ZMod 2` -/

/-- Sum of additive characters `(-1) ^ (∑ i, u i * x i)` over `x : ι → ZMod 2`. -/
theorem sum_zmod2Sign_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    ∑ x : ι → ZMod 2, zmod2Sign (∑ i : ι, u i * x i) =
      if u = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have hfac : ∑ x : ι → ZMod 2, zmod2Sign (∑ i : ι, u i * x i) =
      ∏ i : ι, ∑ b : ZMod 2, zmod2Sign (u i * b) := by
    simp_rw [zmod2Sign_sum]
    exact (Fintype.prod_sum (fun i b => zmod2Sign (u i * b))).symm
  rw [hfac]
  by_cases hu : u = 0
  · subst hu
    simp [zmod2Sign, Finset.prod_const]
  · simp only [hu, ite_false]
    have hex : ∃ i : ι, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hi1 : u i₀ = 1 := by
      have h01 : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact h01 (u i₀) hi₀
    rw [hi1]
    simp only [one_mul]
    exact sum_zmod2Sign_univ

/-- Exact Fourier-inversion / Parseval identity on `ι → ZMod 2`:
`∑ λ, (∑ x, f x * (-1)^(λ·x)) ^ 2 = 2 ^ |ι| * ∑ x, f x ^ 2`. -/
theorem sum_sq_walsh_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ℝ) :
    ∑ u : ι → ZMod 2, (∑ x : ι → ZMod 2, f x * zmod2Sign (∑ i : ι, u i * x i)) ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ x : ι → ZMod 2, f x ^ 2 := by
  classical
  have hsq (u : ι → ZMod 2) :
      (∑ x : ι → ZMod 2, f x * zmod2Sign (∑ i : ι, u i * x i)) ^ 2 =
        ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
          f x * f y * zmod2Sign (∑ i : ι, (x i + y i) * u i) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hdot : (∑ i : ι, u i * x i) + (∑ i : ι, u i * y i) =
        ∑ i : ι, (x i + y i) * u i := by
      sum_ring
    have hmul : f x * zmod2Sign (∑ i : ι, u i * x i) * (f y * zmod2Sign (∑ i : ι, u i * y i)) =
        f x * f y * (zmod2Sign (∑ i : ι, u i * x i) * zmod2Sign (∑ i : ι, u i * y i)) := by ring
    rw [hmul, ← zmod2Sign_add, hdot]
  simp_rw [hsq]
  have hzero (x y : ι → ZMod 2) : (x + y = 0) ↔ y = x := by
    constructor
    · intro h; funext i; exact (CharTwo.add_eq_zero.mp (congrFun h i)).symm
    · intro h; rw [h]; funext i; exact CharTwo.add_self_eq_zero (x i)
  calc
    ∑ u : ι → ZMod 2, ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
        f x * f y * zmod2Sign (∑ i : ι, (x i + y i) * u i)
      = ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
          f x * f y * ∑ u : ι → ZMod 2, zmod2Sign (∑ i : ι, (x i + y i) * u i) := by
          rw [Finset.sum_comm]
          sum_ring
    _ = ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
          f x * f y * if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hxy : ∑ u : ι → ZMod 2, zmod2Sign (∑ i : ι, (x i + y i) * u i) =
              if x + y = 0 then (2 : ℝ) ^ Fintype.card ι else 0 :=
            sum_zmod2Sign_dotProduct (x + y)
          rw [hxy]
          simp only [hzero x y]
    _ = (2 : ℝ) ^ Fintype.card ι * ∑ x : ι → ZMod 2, f x ^ 2 := by
          sum_ring [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Rearrangement of `sum_sq_walsh_zmod2` applied to `p - U`: the `u = 0` term vanishes. -/
theorem sum_sq_sub_uniform_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : PMF (ι → ZMod 2)) :
    (2 : ℝ) ^ Fintype.card ι *
        ∑ z : ι → ZMod 2, ((p z).toReal - (1 : ℝ) / (2 : ℝ) ^ Fintype.card ι) ^ 2 =
      ∑ u ∈ (Finset.univ : Finset (ι → ZMod 2)).erase 0,
        (∑ z : ι → ZMod 2, (p z).toReal * zmod2Sign (∑ i : ι, u i * z i)) ^ 2 := by
  let n : ℕ := Fintype.card ι
  let f : (ι → ZMod 2) → ℝ := fun z => (p z).toReal - (1 : ℝ) / (2 : ℝ) ^ n
  have hP := (sum_sq_walsh_zmod2 f).symm
  have hsum_p : ∑ z : ι → ZMod 2, (p z).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
  have hcard : (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have hhat0 : ∑ z : ι → ZMod 2, f z * zmod2Sign (∑ i : ι, (0 : ι → ZMod 2) i * z i) = 0 := by
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zmod2Sign_zero, mul_one, f,
      Finset.sum_sub_distrib, hsum_p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
    ring
  have hhat (u : ι → ZMod 2) (hu : u ≠ 0) :
      ∑ z : ι → ZMod 2, f z * zmod2Sign (∑ i : ι, u i * z i) =
        ∑ z : ι → ZMod 2, (p z).toReal * zmod2Sign (∑ i : ι, u i * z i) := by
    simp only [f, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_zmod2Sign_dotProduct u]
    simp only [hu, ite_false, mul_zero, sub_zero]
  rw [hP, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ι → ZMod 2)),
    hhat0, zero_pow two_ne_zero, zero_add]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hhat u (Finset.ne_of_mem_erase hu)]

section UniformDist

open Cslib.Probability.PMF

/-- **Vazirani XOR / `L₂`-to-`L₁` Fourier bound**: the statistical distance of `p` from uniform on
`ι → ZMod 2` is at most half the Euclidean norm of its nonzero Walsh–Hadamard coefficients. -/
theorem dist_uniformOfFintype_zmod2_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : _root_.PMF (ι → ZMod 2)) :
    (2 * dist p (uniformOfFintype (ι → ZMod 2))) ^ 2 ≤
      ∑ u ∈ (Finset.univ : Finset (ι → ZMod 2)).erase 0,
        (∑ z : ι → ZMod 2, (p z).toReal * zmod2Sign (∑ i : ι, u i * z i)) ^ 2 := by
  have hcard : (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  have hdist : 2 * dist p (uniformOfFintype (ι → ZMod 2)) =
      ∑ z : ι → ZMod 2, |(p z).toReal - (1 : ℝ) / (2 : ℝ) ^ Fintype.card ι| := by
    rw [Cslib.Probability.PMF.dist_eq, mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [uniformOfFintype_apply, ENNReal.toReal_inv]
  rw [hdist, ← sum_sq_sub_uniform_zmod2 p]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → ZMod 2))
    (fun _ => (1 : ℝ)) (fun z => |(p z).toReal - (1 : ℝ) / (2 : ℝ) ^ Fintype.card ι|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hcard] at hcs
  exact hcs

/-- Square-root form of the Vazirani Fourier bound against the uniform distribution on
`ι → ZMod 2`. -/
theorem dist_uniformOfFintype_zmod2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : _root_.PMF (ι → ZMod 2)) :
    dist p (uniformOfFintype (ι → ZMod 2)) ≤
      Real.sqrt (∑ u ∈ (Finset.univ : Finset (ι → ZMod 2)).erase 0,
        (∑ z : ι → ZMod 2, (p z).toReal * zmod2Sign (∑ i : ι, u i * z i)) ^ 2) / 2 := by
  have h := Real.le_sqrt_of_sq_le (dist_uniformOfFintype_zmod2_sq_le p)
  linarith

end UniformDist

/-! ### Explicit Frobenius trace on finite fields of order `2 ^ ℓ` -/

section Trace

/-- Frobenius trace sum inside a field `F` of characteristic `2`:
`∑ i : Fin ℓ, z ^ (2 ^ i.val)`. -/
def frobTrace {F : Type*} [Semiring F] (ℓ : ℕ) (z : F) : F :=
  ∑ i : Fin ℓ, z ^ (2 ^ i.val)

theorem frobTrace_zero {F : Type*} [Semiring F] (ℓ : ℕ) : (frobTrace ℓ (0 : F)) = 0 := by
  refine Finset.sum_eq_zero fun i _ => zero_pow (Nat.pow_pos (by decide)).ne'

private theorem add_sq_char_two {F : Type*} [CommSemiring F] [CharP F 2] (a b : F) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private theorem add_pow_two_pow {F : Type*} [CommSemiring F] [CharP F 2]
    (k : ℕ) (x y : F) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq_char_two]

private theorem sum_sq_char_two {F ι : Type*} [CommSemiring F] [CharP F 2]
    (s : Finset ι) (g : ι → F) : (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_char_two, ih]

theorem frobTrace_add {F : Type*} [CommSemiring F] [CharP F 2] (ℓ : ℕ) (x y : F) :
    frobTrace ℓ (x + y) = frobTrace ℓ x + frobTrace ℓ y := by
  simp only [frobTrace, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_pow_two_pow i.val x y

theorem frobTrace_sq_eq_frobTrace {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    frobTrace ℓ (z ^ 2) = frobTrace ℓ z := by
  have hpow : z ^ (2 ^ ℓ) = z := by
    simpa only [hcard] using FiniteField.pow_card z
  have hL : ∑ i ∈ Finset.range ℓ, (z ^ 2) ^ (2 ^ i) =
      ∑ i ∈ Finset.range ℓ, z ^ (2 ^ (i + 1)) :=
    Finset.sum_congr rfl fun i _ => by rw [← pow_mul, pow_succ, mul_comm 2]
  have hstepL : ∑ i ∈ Finset.range ℓ, z ^ (2 ^ (i + 1)) + z ^ (2 ^ 0) =
      ∑ i ∈ Finset.range (ℓ + 1), z ^ (2 ^ i) :=
    (Finset.sum_range_succ' (fun k => z ^ (2 ^ k)) ℓ).symm
  have hstepR : ∑ i ∈ Finset.range ℓ, z ^ (2 ^ i) + z ^ (2 ^ ℓ) =
      ∑ i ∈ Finset.range (ℓ + 1), z ^ (2 ^ i) :=
    (Finset.sum_range_succ (fun k => z ^ (2 ^ k)) ℓ).symm
  have hbase : z ^ (2 ^ 0) = z ^ (2 ^ ℓ) := by rw [pow_zero, pow_one, hpow]
  have heq : ∑ i ∈ Finset.range ℓ, z ^ (2 ^ (i + 1)) = ∑ i ∈ Finset.range ℓ, z ^ (2 ^ i) :=
    add_right_cancel (by rw [hstepL, ← hstepR, hbase])
  simp only [frobTrace, Fin.sum_univ_eq_sum_range (fun k => (z ^ 2) ^ (2 ^ k)),
    Fin.sum_univ_eq_sum_range (fun k => z ^ (2 ^ k))]
  exact hL.trans heq

theorem frobTrace_sq {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    frobTrace ℓ z ^ 2 = frobTrace ℓ z := by
  have hsq : frobTrace ℓ z ^ 2 = frobTrace ℓ (z ^ 2) := by
    simp only [frobTrace, sum_sq_char_two]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm (2 ^ i.val) 2]
  rw [hsq, frobTrace_sq_eq_frobTrace hcard z]

theorem frobTrace_eq_zero_or_one {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    frobTrace ℓ z = 0 ∨ frobTrace ℓ z = 1 := by
  have h : frobTrace ℓ z * (frobTrace ℓ z - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, frobTrace_sq hcard z, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The trace polynomial `∑ i : Fin ℓ, X ^ (2 ^ i.val)` over `F` is nonzero of degree `2^(ℓ-1)`. -/
theorem frobTracePoly_ne_zero {F : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)) ≠ 0 := by
  intro h
  have htop : (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)).coeff (2 ^ (ℓ - 1)) = 1 := by
    change (Polynomial.lcoeff F (2 ^ (ℓ - 1))) (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)) = 1
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hmem : (⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ : Fin ℓ) ∈
        (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩]
    · simp [coeff_X_pow]
    · intro b _ hb
      have hne : b.val ≠ ℓ - 1 := fun hval => hb (Fin.ext hval)
      have hne2 : 2 ^ b.val ≠ 2 ^ (ℓ - 1) :=
        fun he => hne (Nat.pow_right_injective (by decide : 1 < 2) he)
      rw [coeff_X_pow]
      simp only [hne2.symm, ite_false]
    · intro habs; exact absurd hmem habs
  have hzero : (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)).coeff (2 ^ (ℓ - 1)) = 0 := by
    rw [h, coeff_zero]
  exact one_ne_zero (htop.symm.trans hzero)

theorem frobTracePoly_natDegree_lt {F : Type*} [Field F] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)).natDegree < 2 ^ ℓ := by
  have hle : (∑ i : Fin ℓ, (X : F[X]) ^ (2 ^ i.val)).natDegree ≤ 2 ^ (ℓ - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt i.isLt)
  have hlt : 2 ^ (ℓ - 1) < 2 ^ ℓ :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.sub_lt hℓ Nat.zero_lt_one)
  exact lt_of_le_of_lt hle hlt

/-- Every binary finite field `F` of order `2 ^ ℓ` (`ℓ ≥ 1`) has an element with
`frobTrace ℓ z = 1`. -/
theorem exists_frobTrace_eq_one {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) : ∃ z : F, frobTrace ℓ z = 1 := by
  classical
  let P : F[X] := ∑ i : Fin ℓ, X ^ (2 ^ i.val)
  have hP0 : P ≠ 0 := frobTracePoly_ne_zero hℓ
  have hdeg : P.natDegree < Fintype.card F := hcard ▸ frobTracePoly_natDegree_lt hℓ
  have hroots : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' P)
  have hlt : P.roots.toFinset.card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]; exact lt_of_le_of_lt hroots hdeg
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have heval : P.eval z ≠ 0 := fun he =>
    hz (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr he))
  have hP_eval : P.eval z = frobTrace ℓ z := by
    have h := map_sum (Polynomial.evalRingHom z) (fun i : Fin ℓ => (X : F[X]) ^ (2 ^ i.val))
      Finset.univ
    simpa only [P, coe_evalRingHom, map_pow, eval_X, frobTrace] using h
  have hfz : frobTrace ℓ z ≠ 0 := hP_eval ▸ heval
  exact ⟨z, (frobTrace_eq_zero_or_one hcard z).resolve_left hfz⟩

/-- The `ZMod 2`-valued trace `binaryTraceFn ℓ z` sends `z` to `0` if `frobTrace ℓ z = 0` and
`1` otherwise. -/
noncomputable def binaryTraceFn {F : Type*} [Semiring F] (ℓ : ℕ) (z : F) : ZMod 2 := by
  classical
  exact if frobTrace ℓ z = 0 then 0 else 1

@[simp]
theorem binaryTraceFn_eq_zero_iff {F : Type*} [Semiring F] (ℓ : ℕ) (z : F) :
    binaryTraceFn ℓ z = 0 ↔ frobTrace ℓ z = 0 := by
  classical
  by_cases h : frobTrace ℓ z = 0 <;> simp [binaryTraceFn, h]

theorem binaryTraceFn_eq_one_iff {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    binaryTraceFn ℓ z = 1 ↔ frobTrace ℓ z = 1 := by
  classical
  rcases frobTrace_eq_zero_or_one hcard z with h | h <;> simp [binaryTraceFn, h]

theorem binaryTraceFn_zero {F : Type*} [Semiring F] (ℓ : ℕ) : binaryTraceFn ℓ (0 : F) = 0 := by
  classical
  simp [binaryTraceFn, frobTrace_zero]

theorem binaryTraceFn_add {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (x y : F) :
    binaryTraceFn ℓ (x + y) = binaryTraceFn ℓ x + binaryTraceFn ℓ y := by
  classical
  have hf := frobTrace_add ℓ x y
  rcases frobTrace_eq_zero_or_one hcard x with hx | hx <;>
    rcases frobTrace_eq_zero_or_one hcard y with hy | hy
  · simp [binaryTraceFn, hf, hx, hy]
  · simp [binaryTraceFn, hf, hx, hy]
  · simp [binaryTraceFn, hf, hx, hy]
  · simp [binaryTraceFn, hf, hx, hy, CharTwo.add_self_eq_zero]

theorem binaryTraceFn_sq {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    binaryTraceFn ℓ (z ^ 2) = binaryTraceFn ℓ z := by
  classical
  simp only [binaryTraceFn, frobTrace_sq_eq_frobTrace hcard z]

/-- Bundled `ZMod 2`-linear trace map `F →ₗ[ZMod 2] ZMod 2`. -/
noncomputable def binaryTrace {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) :
    F →ₗ[ZMod 2] ZMod 2 where
  toFun := binaryTraceFn ℓ
  map_add' := binaryTraceFn_add hcard
  map_smul' c x := by
    fin_cases c
    · change binaryTraceFn ℓ ((0 : ZMod 2) • x) = (0 : ZMod 2) • binaryTraceFn ℓ x
      rw [zero_smul, zero_smul, binaryTraceFn_zero]
    · change binaryTraceFn ℓ ((1 : ZMod 2) • x) = (1 : ZMod 2) • binaryTraceFn ℓ x
      rw [one_smul, one_smul]

theorem binaryTrace_apply {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (z : F) :
    binaryTrace hcard z = binaryTraceFn ℓ z := rfl

theorem exists_binaryTraceFn_eq_one {F : Type*} [Field F] [Fintype F] [CharP F 2] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) : ∃ z : F, binaryTraceFn ℓ z = 1 := by
  obtain ⟨z, hz⟩ := exists_frobTrace_eq_one hcard hℓ
  exact ⟨z, (binaryTraceFn_eq_one_iff hcard z).mpr hz⟩

/-- Single-variable trace character orthogonality on `F`:
`∑ β : F, (-1) ^ Tr(γ * β) = |F|` if `γ = 0`, else `0`. -/
theorem sum_zmod2Sign_binaryTraceFn_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (γ : F) :
    ∑ β : F, zmod2Sign (binaryTraceFn ℓ (γ * β)) =
      if γ = 0 then (Fintype.card F : ℝ) else 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    simp [binaryTraceFn_zero]
  · simp only [hγ, ite_false]
    obtain ⟨z₀, hz₀⟩ := exists_binaryTraceFn_eq_one hcard hℓ
    let δ : F := γ⁻¹ * z₀
    have hshift : ∑ β : F, zmod2Sign (binaryTraceFn ℓ (γ * (β + δ))) =
        ∑ β : F, zmod2Sign (binaryTraceFn ℓ (γ * β)) :=
      Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl
    have hneg : ∑ β : F, zmod2Sign (binaryTraceFn ℓ (γ * (β + δ))) =
        - ∑ β : F, zmod2Sign (binaryTraceFn ℓ (γ * β)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_add, show γ * δ = z₀ by simp [δ, hγ], binaryTraceFn_add hcard, hz₀,
        zmod2Sign_add, zmod2Sign_one, mul_neg_one]
    linarith

/-- Symmetrized trace inner product `∑ i, Tr(u i * x i)` on `ι → F`. -/
noncomputable def traceInner {F ι : Type*} [Semiring F] [Fintype ι] (ℓ : ℕ)
    (u x : ι → F) : ZMod 2 :=
  ∑ i : ι, binaryTraceFn ℓ (u i * x i)

theorem traceInner_comm {F ι : Type*} [CommSemiring F] [Fintype ι] (ℓ : ℕ) (u x : ι → F) :
    traceInner ℓ u x = traceInner ℓ x u :=
  Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem traceInner_add_left {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [Fintype ι] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (u v x : ι → F) :
    traceInner ℓ (u + v) x = traceInner ℓ u x + traceInner ℓ v x := by
  simp only [traceInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    rw [Pi.add_apply, add_mul, binaryTraceFn_add hcard]

theorem traceInner_add_right {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [Fintype ι] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (u x y : ι → F) :
    traceInner ℓ u (x + y) = traceInner ℓ u x + traceInner ℓ u y := by
  rw [traceInner_comm, traceInner_add_left hcard, traceInner_comm ℓ x u, traceInner_comm ℓ y u]

/-- Multi-coordinate trace character orthogonality on `ι → F`. -/
theorem sum_zmod2Sign_traceInner {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Fintype ι] [DecidableEq ι] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ)
    (hℓ : 0 < ℓ) (u : ι → F) :
    ∑ x : ι → F, zmod2Sign (traceInner ℓ u x) =
      if u = 0 then (Fintype.card F : ℝ) ^ Fintype.card ι else 0 := by
  have hfac : ∑ x : ι → F, zmod2Sign (traceInner ℓ u x) =
      ∏ i : ι, ∑ β : F, zmod2Sign (binaryTraceFn ℓ (u i * β)) := by
    simp only [traceInner, zmod2Sign_sum]
    exact (Fintype.prod_sum (fun i β => zmod2Sign (binaryTraceFn ℓ (u i * β)))).symm
  rw [hfac]
  by_cases hu : u = 0
  · subst hu
    have hterm (i : ι) :
        ∑ β : F, zmod2Sign (binaryTraceFn ℓ ((0 : ι → F) i * β)) = (Fintype.card F : ℝ) := by
      simp only [Pi.zero_apply, zero_mul, binaryTraceFn_zero, zmod2Sign_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [hterm, Finset.prod_const, Finset.card_univ, ite_true]
  · simp only [hu, ite_false]
    have hex : ∃ i : ι, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_zmod2Sign_binaryTraceFn_mul hcard hℓ (u i₀)]
    simp only [hi₀, ite_false]

/-- **Parseval's identity** for the trace Walsh–Hadamard transform on `ι → F`:
`∑ u, (∑ x, f x * (-1) ^ ⟨u, x⟩) ^ 2 = |F| ^ |ι| * ∑ x, f x ^ 2`. -/
theorem parseval_traceInner {F ι : Type*} [Field F] [Fintype F] [CharP F 2] [Fintype ι]
    [DecidableEq ι] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (f : (ι → F) → ℝ) :
    ∑ u : ι → F, (∑ x : ι → F, f x * zmod2Sign (traceInner ℓ u x)) ^ 2 =
      (Fintype.card F : ℝ) ^ Fintype.card ι * ∑ x : ι → F, f x ^ 2 := by
  classical
  have hsq (u : ι → F) :
      (∑ x : ι → F, f x * zmod2Sign (traceInner ℓ u x)) ^ 2 =
        ∑ x : ι → F, ∑ y : ι → F, f x * f y * zmod2Sign (traceInner ℓ (x + y) u) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hmul : f x * zmod2Sign (traceInner ℓ u x) * (f y * zmod2Sign (traceInner ℓ u y)) =
        f x * f y * (zmod2Sign (traceInner ℓ u x) * zmod2Sign (traceInner ℓ u y)) := by ring
    rw [hmul, ← zmod2Sign_add, ← traceInner_add_right hcard, traceInner_comm]
  simp_rw [hsq]
  have hzero (x y : ι → F) : (x + y = 0) ↔ y = x := by
    constructor
    · intro h; funext i; exact (CharTwo.add_eq_zero.mp (congrFun h i)).symm
    · intro h; rw [h]; funext i; exact CharTwo.add_self_eq_zero (x i)
  calc
    ∑ u : ι → F, ∑ x : ι → F, ∑ y : ι → F, f x * f y * zmod2Sign (traceInner ℓ (x + y) u)
      = ∑ x : ι → F, ∑ y : ι → F, f x * f y * ∑ u : ι → F, zmod2Sign (traceInner ℓ (x + y) u) := by
          rw [Finset.sum_comm]
          sum_ring
    _ = ∑ x : ι → F, ∑ y : ι → F,
          f x * f y * if y = x then (Fintype.card F : ℝ) ^ Fintype.card ι else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [sum_zmod2Sign_traceInner hcard hℓ (x + y)]
          simp only [hzero x y]
    _ = (Fintype.card F : ℝ) ^ Fintype.card ι * ∑ x : ι → F, f x ^ 2 := by
          sum_ring [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every `F` of size `2 ^ ℓ` has `ZMod 2`-module `finrank` equal to `ℓ`. -/
theorem finrank_zmod2_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) :
    Module.finrank (ZMod 2) F = ℓ := by
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [hcard, ZMod.card] at hc
  exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm

/-- Existence of a `ZMod 2`-subspace of `F` of any dimension `d ≤ ℓ`. -/
theorem exists_submodule_finrank_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) {d : ℕ} (hd : d ≤ ℓ) :
    ∃ V : Submodule (ZMod 2) F, Module.finrank (ZMod 2) V = d := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) F (finrank_zmod2_eq hcard)
  let s : Set (Fin ℓ) := {i : Fin ℓ | i.val < d}
  have hcard_s : Fintype.card s = d := by
    classical
    have hfin : (Finset.univ.filter fun i : Fin ℓ => i.val < d).card = d := by
      have heq : (Finset.univ.filter fun i : Fin ℓ => i.val < d) =
          Finset.univ.map (Fin.castLEEmb hd) := by
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb,
          Finset.mem_filter]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simpa [s, Fintype.card_subtype] using hfin
  refine ⟨Submodule.span (ZMod 2) (b '' s), ?_⟩
  have hind := b.linearIndependent.comp (Subtype.val : s → Fin ℓ) Subtype.val_injective
  rw [show b '' s = Set.range (b ∘ (Subtype.val : s → Fin ℓ)) by ext x; simp [Set.mem_image]]
  rw [finrank_span_eq_card hind, hcard_s]

/-- Cardinality of a `ZMod 2`-subspace of `F` is `2 ^ finrank V`. -/
theorem card_submodule_zmod2 {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (V : Submodule (ZMod 2) F) [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rwa [ZMod.card] at hc

/-- Trace-orthogonal dual pairing map `F →ₗ[ZMod 2] (F →ₗ[ZMod 2] ZMod 2)`. -/
noncomputable def tracePairing {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) :
    F →ₗ[ZMod 2] (F →ₗ[ZMod 2] ZMod 2) where
  toFun c := (binaryTrace hcard).comp (LinearMap.mulLeft (ZMod 2) c)
  map_add' c₁ c₂ := by
    ext x
    simp [add_mul, map_add]
  map_smul' a c := by
    ext x
    fin_cases a
    · change binaryTrace hcard ((0 : ZMod 2) • c * x) = 0 * binaryTrace hcard (c * x)
      rw [zero_smul, zero_mul, map_zero, zero_mul]
    · change binaryTrace hcard ((1 : ZMod 2) • c * x) = 1 * binaryTrace hcard (c * x)
      rw [one_smul, one_mul]

theorem tracePairing_injective {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) :
    Function.Injective (tracePairing hcard) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  by_contra hc0
  obtain ⟨z, hz⟩ := exists_binaryTraceFn_eq_one hcard hℓ
  have h0 : binaryTraceFn ℓ (c * (c⁻¹ * z)) = 0 := by
    simpa only [tracePairing, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, binaryTrace_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hc (c⁻¹ * z)
  have h1 : c * (c⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [h1, hz] at h0
  exact one_ne_zero h0

/-- The linear restriction map `c ↦ (v ↦ Tr(c * v))` from `F` to `Module.Dual (ZMod 2) V`. -/
noncomputable def traceRestrict {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (V : Submodule (ZMod 2) F) :
    F →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun c := (tracePairing hcard c).comp V.subtype
  map_add' c₁ c₂ := by ext ⟨v, _⟩; simp [map_add]
  map_smul' a c := by
    ext ⟨v, hv⟩
    fin_cases a
    · change tracePairing hcard ((0 : ZMod 2) • c) v = 0 * tracePairing hcard c v
      rw [zero_smul, map_zero, LinearMap.zero_apply, zero_mul]
    · change tracePairing hcard ((1 : ZMod 2) • c) v = 1 * tracePairing hcard c v
      rw [one_smul, one_mul]

/-- Trace-orthogonal complement of `V` in `F`: `{c ∈ F | ∀ v ∈ V, Tr(c * v) = 0}`. -/
noncomputable def traceOrth {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ)
    (V : Submodule (ZMod 2) F) : Submodule (ZMod 2) F :=
  LinearMap.ker (traceRestrict hcard V)

theorem mem_traceOrth_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ)
    (V : Submodule (ZMod 2) F) (c : F) :
    c ∈ traceOrth hcard V ↔ ∀ v ∈ V, binaryTraceFn ℓ (c * v) = 0 := by
  simp only [traceOrth, LinearMap.mem_ker, LinearMap.ext_iff, traceRestrict, tracePairing,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.mulLeft_apply, LinearMap.zero_apply, binaryTrace_apply, Subtype.forall]

/-- Dimension of the trace-orthogonal complement: `finrank (traceOrth V) = ℓ - finrank V`. -/
theorem finrank_traceOrth {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ)
    (V : Submodule (ZMod 2) F) :
    Module.finrank (ZMod 2) (traceOrth hcard V) = ℓ - Module.finrank (ZMod 2) V := by
  have hsurj : Function.Surjective (traceRestrict hcard V) := by
    intro φ
    obtain ⟨π, hπ⟩ := Submodule.exists_isCompl V
    let ψ : F →ₗ[ZMod 2] ZMod 2 := φ.comp (V.projectionOnto π hπ)
    have hψ : ψ.comp V.subtype = φ := by
      ext v
      simp [ψ, Submodule.projectionOnto_apply_left]
    have hsurj_pair : Function.Surjective (tracePairing hcard) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq])).mp (tracePairing_injective hcard hℓ)
    obtain ⟨c, hc⟩ := hsurj_pair ψ
    refine ⟨c, ?_⟩
    change (tracePairing hcard c).comp V.subtype = φ
    rw [hc, hψ]
  have hrn := LinearMap.finrank_range_add_finrank_ker (traceRestrict hcard V)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    finrank_zmod2_eq hcard] at hrn
  change Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (traceOrth hcard V) = ℓ at hrn
  omega

/-- Scaled orthogonal complement: for `e ≠ 0`, `{c ∈ F | ∀ v ∈ V, Tr(e * v * c) = 0}`
has `finrank` equal to `ℓ - finrank V`. -/
theorem exists_finrank_scaled_traceOrth {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ)
    (V : Submodule (ZMod 2) F) {e : F} (he : e ≠ 0) :
    ∃ W : Submodule (ZMod 2) F,
      Module.finrank (ZMod 2) W = ℓ - Module.finrank (ZMod 2) V ∧
      ∀ v ∈ V, ∀ c ∈ W, binaryTraceFn ℓ (e * v * c) = 0 := by
  let V' : Submodule (ZMod 2) F := V.map (LinearMap.mulLeft (ZMod 2) e)
  have hinj : Function.Injective (LinearMap.mulLeft (ZMod 2) e) :=
    fun x y h => mul_left_cancel₀ he h
  refine ⟨traceOrth hcard V', ?_, ?_⟩
  · rw [finrank_traceOrth hcard hℓ V']
    have hfr : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) V :=
      (Submodule.equivMapOfInjective _ hinj V).symm.finrank_eq
    rw [hfr]
  · intro v hv c hc
    have hmem : e * v ∈ V' := ⟨v, hv, rfl⟩
    have h0 := (mem_traceOrth_iff hcard V' c).mp hc (e * v) hmem
    rwa [mul_comm c (e * v)] at h0

end Trace

end Cslib.FieldTheory

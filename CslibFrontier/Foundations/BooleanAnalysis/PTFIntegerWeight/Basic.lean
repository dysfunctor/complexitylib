/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer weights of polynomial threshold functions: foundations and basis conversions

This module provides shared definitions, basis conversions, dummy-variable padding invariance,
and bidiagonal matrix inverses supporting tight integer-weight lower bounds for linear and
polynomial threshold functions [ODonnell2014] [Muroga1971] [Hastad1994] (reusing Mathlib's
`Matrix.IsHadamard` and `Matrix.sylvesterHadamard` for Hadamard matrices).

We treat both standard Boolean cube representations of a Boolean function
`f : (ι → Bool) → Bool` (read as `signVal (f x) ∈ {-1, +1}` with `false ↦ +1`, `true ↦ -1`):

1. **Sign-basis (`{-1, +1}ⁿ`)**: a real degree-`d` polynomial `q` with unit margin
   `1 ≤ signVal (f x) * q x` everywhere (`Cslib.BitString.IsUnitMarginPTF`), and integer
   representations with `fourierCoeff q S ∈ ℤ` bounded by `W` (`Cslib.BitString.HasIntPTFWeight`,
   and `Cslib.BitString.HasIntLTFLinearWeight` for non-constant `d = 1` weights).
2. **Bit-basis (`{0, 1}ⁿ`)**: integer monomial representations `(a, θ)` separating
   `f x = false` (`θ ≤ ∑ S, a S * monomial ℤ S x`) from `f x = true` (`≤ θ - 1`)
   (`Cslib.BitString.IsBitPTFRep`, `Cslib.BitString.HasBitPTFWeight`), and real unit-margin LTF
   representations (`Cslib.BitString.IsBitLTFUnitMarginRep`).

## Main definitions

* `Cslib.BitString.IsUnitMarginPTF`: real degree-`d` PTF representation with unit margin `≥ 1`.
* `Cslib.BitString.HasIntPTFWeight`, `Cslib.BitString.HasIntLTFLinearWeight`: sign-basis integer
  PTF / LTF weight bounds.
* `Cslib.BitString.IsBitPTFRep`, `Cslib.BitString.HasBitPTFWeight`,
  `Cslib.BitString.IsBitLTFUnitMarginRep`: bit-basis `{0, 1}ⁿ` PTF / LTF representations.
* `Cslib.BitString.padDummy`: pad a Boolean function on `Fin n` to `Fin N` (`n ≤ N`) with dummy
  coordinates.
* `Cslib.BitString.upperShiftMatrix`, `Cslib.BitString.bidiagInv`: the strict upper-shift matrix
  `N_m` and the explicit inverse of `I_m + ρ N_m`.

## Main results

* `Cslib.BitString.HasIntPTFWeight.exists_isUnitMarginPTF`: integer Fourier representations with
  strict sign agreement automatically achieve unit margin `≥ 1`.
* `Cslib.BitString.IsBitPTFRep.exists_isUnitMarginPTF`: top-degree conversion between `{0, 1}ⁿ`
  and `{-1, +1}ⁿ` bases (`fourierCoeff q S = (-1)^d / 2^(d - 1) * a S` for `#S = d`).
* `Cslib.BitString.hasIntLTFLinearWeight_iff_hasBitPTFWeight_one`: for `d = 1`, the minimum
  maximum non-constant linear weight is identical in both bases.
* `Cslib.BitString.exists_isUnitMarginPTF_of_padDummy`: dummy-variable padding preserves unit-margin
  PTF Fourier-coefficient lower bounds.
* `Cslib.BitString.one_add_smul_upperShiftMatrix_mul_bidiagInv`: `(I + ρ N) * bidiagInv = I`.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real function `q` is a unit-margin degree-`d` PTF representation of `f` if its Fourier
coefficients vanish above degree `d` and `1 ≤ signVal (f x) * q x` for every `x`. -/
@[expose] def IsUnitMarginPTF (d : ℕ) (f : (ι → Bool) → Bool) (q : (ι → Bool) → ℝ) : Prop :=
  (∀ S : Finset ι, d < #S → fourierCoeff q S = 0) ∧ ∀ x, 1 ≤ signVal (f x) * q x

/-- Every unit-margin degree-`d` PTF representation witnesses `IsPTF d f`. -/
theorem IsUnitMarginPTF.isPTF {d : ℕ} {f : (ι → Bool) → Bool} {q : (ι → Bool) → ℝ}
    (hq : IsUnitMarginPTF d f q) : IsPTF d f :=
  isPTF_iff.2 ⟨q, hq.1, fun x => lt_of_lt_of_le zero_lt_one (hq.2 x)⟩

/-- `f` admits an integer degree-`d` PTF representation in the `{-1, +1}ⁿ` Fourier basis whose
coefficients all have absolute value at most `W`. -/
@[expose] def HasIntPTFWeight (d W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ q : (ι → Bool) → ℝ,
    (∀ S : Finset ι, d < #S → fourierCoeff q S = 0) ∧
    (∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z ∧ |z| ≤ W) ∧
    ∀ x, 0 < signVal (f x) * q x

/-- `f` admits an integer degree-`1` LTF representation in the `{-1, +1}ⁿ` Fourier basis whose
non-constant linear coefficients have absolute value at most `W`. -/
@[expose] def HasIntLTFLinearWeight (W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ q : (ι → Bool) → ℝ,
    (∀ S : Finset ι, 1 < #S → fourierCoeff q S = 0) ∧
    (∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z) ∧
    (∀ i : ι, |fourierCoeff q {i}| ≤ W) ∧
    ∀ x, 0 < signVal (f x) * q x

/-- A `{0, 1}ⁿ`-basis integer degree-`d` PTF representation `(a, θ)` of `f`: non-constant integer
monomial weights `a S` supported on `1 ≤ #S ≤ d` and threshold `θ : ℤ` such that the evaluation
is `≥ θ` whenever `f x = false` (`signVal = +1`) and `≤ θ - 1` whenever `f x = true`
(`signVal = -1`). -/
@[expose] def IsBitPTFRep (d : ℕ) (f : (ι → Bool) → Bool)
    (a : Finset ι → ℤ) (θ : ℤ) : Prop :=
  (∀ S : Finset ι, S = ∅ ∨ d < #S → a S = 0) ∧
  ∀ x : ι → Bool,
    (f x = false → θ ≤ ∑ S, a S * monomial ℤ S x) ∧
    (f x = true → ∑ S, a S * monomial ℤ S x ≤ θ - 1)

/-- `f` admits a `{0, 1}ⁿ`-basis integer degree-`d` PTF representation whose non-constant monomial
coefficients have absolute value at most `W`. -/
@[expose] def HasBitPTFWeight (d W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ (a : Finset ι → ℤ) (θ : ℤ), IsBitPTFRep d f a θ ∧ ∀ S : Finset ι, |a S| ≤ W

/-- A real unit-margin `{0, 1}ⁿ`-basis LTF representation `(u, θ)` of `f`: `∑ i, u i * bitVal (x i)`
is `≥ θ` when `f x = false` (`signVal = +1`) and `≤ θ - 1` when `f x = true` (`signVal = -1`). -/
@[expose] def IsBitLTFUnitMarginRep (f : (ι → Bool) → Bool) (u : ι → ℝ) (θ : ℝ) : Prop :=
  ∀ x : ι → Bool,
    (f x = false → θ ≤ ∑ i, u i * bitVal ℝ (x i)) ∧
    (f x = true → ∑ i, u i * bitVal ℝ (x i) ≤ θ - 1)

/-- An integer-valued Fourier polynomial with strict sign agreement automatically has unit margin
`1 ≤ signVal (f x) * q x` everywhere. -/
theorem one_le_signVal_mul_of_int_fourierCoeff {f : (ι → Bool) → Bool} {q : (ι → Bool) → ℝ}
    (hint : ∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z)
    (hpos : ∀ x, 0 < signVal (f x) * q x) (x : ι → Bool) :
    1 ≤ signVal (f x) * q x := by
  choose z hz using hint
  have hqx : q x = ((∑ S : Finset ι, z S * chi ℤ S x : ℤ) : ℝ) := by
    rw [← sum_fourierCoeff_mul_chi q x]
    push_cast
    refine sum_congr rfl fun S _ => ?_
    rw [hz S]
    congr 1
    simp only [chi, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsx : signVal (f x) = ((if f x then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
    cases f x <;> simp only [signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte,
      Int.cast_one, Int.cast_neg]
  set m : ℤ := (if f x then (-1 : ℤ) else 1) * ∑ S : Finset ι, z S * chi ℤ S x
  have hprod : signVal (f x) * q x = (m : ℝ) := by
    rw [hsx, hqx, ← Int.cast_mul]
  have hm_pos : (0 : ℤ) < m := by
    exact_mod_cast (hprod ▸ hpos x)
  have hm_ge : (1 : ℤ) ≤ m := hm_pos
  rw [hprod]
  exact_mod_cast hm_ge

/-- Every sign-basis integer PTF representation of weight at most `W` is a unit-margin real
representation whose Fourier coefficients have absolute value at most `W`. -/
theorem HasIntPTFWeight.exists_isUnitMarginPTF {d W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntPTFWeight d W f) :
    ∃ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q ∧ ∀ S : Finset ι, |fourierCoeff q S| ≤ W := by
  obtain ⟨q, hdeg, hint, hpos⟩ := hf
  refine ⟨q, ⟨hdeg, one_le_signVal_mul_of_int_fourierCoeff
    (fun S => let ⟨z, hz, _⟩ := hint S; ⟨z, hz⟩) hpos⟩, fun S => ?_⟩
  obtain ⟨z, hz, hzW⟩ := hint S
  rw [hz]
  exact_mod_cast hzW

/-- A sign-basis integer degree-1 weight bound implies the linear weight bound. -/
theorem HasIntPTFWeight.hasIntLTFLinearWeight {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntPTFWeight 1 W f) : HasIntLTFLinearWeight W f := by
  obtain ⟨q, hdeg, hint, hpos⟩ := hf
  refine ⟨q, hdeg, fun S => let ⟨z, hz, _⟩ := hint S; ⟨z, hz⟩, fun i => ?_, hpos⟩
  obtain ⟨z, hz, hzW⟩ := hint {i}
  rw [hz]
  exact_mod_cast hzW

/-! ### Basis conversions between `{0, 1}ⁿ` and `{-1, +1}ⁿ` -/

/-- **Lemma 0.2 (Top-degree basis conversion)**: every `{0, 1}ⁿ`-basis integer degree-`d` PTF
representation `(a, θ)` (`d ≥ 1`) induces a real unit-margin degree-`d` PTF representation `q`
whose top-degree Fourier coefficients satisfy `fourierCoeff q S = (-1)^d / 2^(d - 1) * a S`. -/
theorem IsBitPTFRep.exists_isUnitMarginPTF {d : ℕ} (hd : 1 ≤ d) {f : (ι → Bool) → Bool}
    {a : Finset ι → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) :
    ∃ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q ∧
      ∀ S : Finset ι, #S = d →
        fourierCoeff q S = (-1 : ℝ) ^ d / 2 ^ (d - 1) * (a S : ℝ) := by
  let q : (ι → Bool) → ℝ := fun x =>
    2 * (∑ T : Finset ι, (a T : ℝ) * monomial ℝ T x) - (2 * (θ : ℝ) - 1)
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    have hS_ne : S ≠ ∅ := by
      intro h0
      subst h0
      simp only [card_empty] at hS
      omega
    have hq_eq : q = fun x =>
        (∑ T : Finset ι, (2 * (a T : ℝ)) * monomial ℝ T x) - (2 * (θ : ℝ) - 1) := by
      funext x
      simp only [q, mul_sum, mul_assoc]
    rw [hq_eq, fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const]
    simp only [hS_ne, ↓reduceIte, sub_zero]
    refine sum_eq_zero fun T _ => ?_
    rw [fourierCoeff_monomial]
    by_cases hST : S ⊆ T
    · have hTd : d < #T := lt_of_lt_of_le hS (card_le_card hST)
      simp only [hrep.1 T (Or.inr hTd), Int.cast_zero, mul_zero, zero_mul]
    · simp only [hST, ↓reduceIte, mul_zero]
  · intro x
    have hcast : ∑ T : Finset ι, (a T : ℝ) * monomial ℝ T x =
        ((∑ T : Finset ι, a T * monomial ℤ T x : ℤ) : ℝ) := by
      push_cast
      refine sum_congr rfl fun T _ => ?_
      congr 1
      simp only [monomial, Int.cast_prod]
      exact prod_congr rfl fun i _ => by cases x i <;> simp only [bitVal_true, bitVal_false,
        Int.cast_one, Int.cast_zero]
    cases hfx : f x
    · have hle : (θ : ℝ) ≤ ∑ T : Finset ι, (a T : ℝ) * monomial ℝ T x := by
        rw [hcast]
        exact_mod_cast (hrep.2 x).1 hfx
      simp only [q, signVal_false, one_mul]
      linarith
    · have hle : ∑ T : Finset ι, (a T : ℝ) * monomial ℝ T x ≤ (θ : ℝ) - 1 := by
        rw [hcast]
        exact_mod_cast (hrep.2 x).2 hfx
      simp only [q, signVal_true, neg_one_mul]
      linarith
  · intro S hSd
    have hS_ne : S ≠ ∅ := by
      intro h0
      subst h0
      simp only [card_empty] at hSd
      omega
    have hq_eq : q = fun x =>
        (∑ T : Finset ι, (2 * (a T : ℝ)) * monomial ℝ T x) - (2 * (θ : ℝ) - 1) := by
      funext x
      simp only [q, mul_sum, mul_assoc]
    rw [hq_eq, fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const]
    simp only [hS_ne, ↓reduceIte, sub_zero]
    rw [sum_eq_single S]
    · rw [fourierCoeff_monomial]
      simp only [subset_refl, ↓reduceIte, hSd]
      have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
      rw [hpow]
      field_simp
    · intro T _ hTS
      rw [fourierCoeff_monomial]
      split_ifs with hST
      · have hlt : d < #T := by
          rw [← hSd]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, hTS.symm⟩)
        simp only [hrep.1 T (Or.inr hlt), Int.cast_zero, mul_zero, zero_mul]
      · simp only [mul_zero]
    · intro hmem
      exact absurd (mem_univ S) hmem

/-- Corollary of Lemma 0.2: any lower bound `L` on top-degree Fourier coefficients of unit-margin
representations lifts to a `2 ^ (d - 1) * L` lower bound on `{0, 1}ⁿ`-basis integer weights. -/
theorem IsBitPTFRep.exists_top_coeff_ge_of_unitMargin {d : ℕ} (hd : 1 ≤ d)
    {f : (ι → Bool) → Bool} {a : Finset ι → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) {L : ℝ}
    (hLB : ∀ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q →
      ∃ S : Finset ι, #S = d ∧ L ≤ |fourierCoeff q S|) :
    ∃ S : Finset ι, #S = d ∧ (2 : ℝ) ^ (d - 1) * L ≤ |(a S : ℝ)| := by
  obtain ⟨q, hq, htop⟩ := hrep.exists_isUnitMarginPTF hd
  obtain ⟨S, hSd, hL⟩ := hLB q hq
  refine ⟨S, hSd, ?_⟩
  have hcoeff := htop S hSd
  have habs : |fourierCoeff q S| = |(a S : ℝ)| / (2 : ℝ) ^ (d - 1) := by
    rw [hcoeff, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    ring
  rw [habs, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1))] at hL
  linarith

omit [DecidableEq ι] in
private theorem sum_monomial_eq_sum_singletons {a : Finset ι → ℤ}
    (hzero : ∀ S : Finset ι, S = ∅ ∨ 1 < #S → a S = 0) (x : ι → Bool) :
    ∑ S : Finset ι, a S * monomial ℤ S x = ∑ i : ι, a {i} * bitVal ℤ (x i) := by
  classical
  have hsub : ∑ S : Finset ι, a S * monomial ℤ S x =
      ∑ S ∈ (univ : Finset ι).image (fun i => ({i} : Finset ι)), a S * monomial ℤ S x := by
    symm
    refine sum_subset (subset_univ _) fun S _ hS => ?_
    have hcard : S = ∅ ∨ 1 < #S := by
      by_contra h
      push Not at h
      have hpos : 0 < #S := card_pos.2 h.1
      have h1 : #S = 1 := by omega
      obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      exact hS (mem_image.2 ⟨i, mem_univ i, rfl⟩)
    rw [hzero S hcard, zero_mul]
  rw [hsub, sum_image (fun i _ j _ hij => singleton_injective hij)]
  exact sum_congr rfl fun i _ => by rw [monomial_singleton]

omit [DecidableEq ι] in
/-- Every `{0, 1}`-basis integer degree-1 representation induces a real unit-margin bit-basis
LTF representation with the same weights. -/
theorem IsBitPTFRep.to_bitLTFUnitMarginRep {f : (ι → Bool) → Bool} {a : Finset ι → ℤ} {θ : ℤ}
    (hrep : IsBitPTFRep 1 f a θ) :
    IsBitLTFUnitMarginRep f (fun i => (a {i} : ℝ)) (θ : ℝ) := by
  classical
  intro x
  have hsum := sum_monomial_eq_sum_singletons hrep.1 x
  have hcast : ((∑ i : ι, a {i} * bitVal ℤ (x i) : ℤ) : ℝ) =
      ∑ i : ι, (a {i} : ℝ) * bitVal ℝ (x i) := by
    push_cast
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp only [bitVal_true, bitVal_false, Int.cast_one, Int.cast_zero]
  constructor
  · intro hfx
    have h1 := (hrep.2 x).1 hfx
    rw [hsum] at h1
    rw [← hcast]
    exact_mod_cast h1
  · intro hfx
    have h1 := (hrep.2 x).2 hfx
    rw [hsum] at h1
    rw [← hcast]
    exact_mod_cast h1

/-- **Lemma 0.1 (`d = 1` exact identity, sign-to-bit direction)**: every integer sign-basis LTF
representation induces a `{0, 1}ⁿ`-basis integer LTF representation with negated linear weights
`a {i} = -q̂({i})`. -/
theorem hasBitPTFWeight_one_of_hasIntLTFLinearWeight {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntLTFLinearWeight W f) : HasBitPTFWeight 1 W f := by
  obtain ⟨q, hdeg, hint, hW, hpos⟩ := hf
  choose z hz using hint
  let s : ℤ := z ∅ + ∑ i : ι, z {i}
  let c : ℤ := s / 2
  let θ : ℤ := if s % 2 = 0 then 1 - c else -c
  let a : Finset ι → ℤ := fun S => if h : #S = 1 then -z S else 0
  have ha_zero : ∀ S : Finset ι, S = ∅ ∨ 1 < #S → a S = 0 := by
    intro S hS
    rcases hS with rfl | hgt
    · simp only [a, card_empty, zero_ne_one, ↓reduceDIte]
    · simp only [a, ne_of_gt hgt, ↓reduceDIte]
  have ha_sum (x : ι → Bool) :
      ∑ S : Finset ι, a S * monomial ℤ S x = ∑ i : ι, (-z {i}) * bitVal ℤ (x i) := by
    simpa only [a, card_singleton, ↓reduceDIte] using sum_monomial_eq_sum_singletons ha_zero x
  have hqx (x : ι → Bool) :
      q x = ((s + 2 * ∑ i : ι, (-z {i}) * bitVal ℤ (x i) : ℤ) : ℝ) := by
    rw [← sum_fourierCoeff_mul_chi q x]
    have hsub : ∑ S : Finset ι, fourierCoeff q S * chi ℝ S x =
        ∑ S ∈ insert (∅ : Finset ι) ((univ : Finset ι).image (fun i => ({i} : Finset ι))),
          fourierCoeff q S * chi ℝ S x := by
      symm
      refine sum_subset (subset_univ _) fun S _ hS => ?_
      have hgt : 1 < #S := by
        by_contra hle
        rcases Nat.eq_zero_or_pos #S with h0 | hpos'
        · exact hS (by rw [card_eq_zero.1 h0]; exact mem_insert_self _ _)
        · have h1 : #S = 1 := by omega
          obtain ⟨i, rfl⟩ := card_eq_one.1 h1
          exact hS (mem_insert_of_mem (mem_image.2 ⟨i, mem_univ i, rfl⟩))
      rw [hdeg S hgt, zero_mul]
    rw [hsub, sum_insert (by simp), sum_image (fun i _ j _ hij => singleton_injective hij),
      chi_empty, mul_one, hz ∅]
    have hlin : ∑ i : ι, fourierCoeff q {i} * chi ℝ {i} x =
        ∑ i : ι, (z {i} : ℝ) * (1 - 2 * bitVal ℝ (x i)) :=
      sum_congr rfl fun i _ => by rw [hz {i}, chi_singleton, signVal_eq_one_sub_two_mul_bitVal]
    have hbit (i : ι) : (bitVal ℤ (x i) : ℝ) = bitVal ℝ (x i) := by cases x i <;> simp
    rw [hlin]
    dsimp only [s]
    push_cast
    sum_ring [hbit]
  refine ⟨a, θ, ⟨ha_zero, fun x => ?_⟩, fun S => ?_⟩
  · set L : ℤ := ∑ i : ι, (-z {i}) * bitVal ℤ (x i)
    rw [ha_sum x]
    have hrem : s % 2 = 0 ∨ s % 2 = 1 := by omega
    constructor
    · intro hfx
      have hgtZ : (0 : ℤ) < s + 2 * L := by
        exact_mod_cast (by simpa only [hfx, signVal_false, one_mul, hqx x] using hpos x :
          (0 : ℝ) < ((s + 2 * L : ℤ) : ℝ))
      simp only [θ]
      rcases hrem with h0 | h1
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h1, one_ne_zero, ↓reduceIte]; omega
    · intro hfx
      have hltZ : (0 : ℤ) < -(s + 2 * L) := by
        exact_mod_cast (by simpa only [hfx, signVal_true, neg_one_mul, hqx x] using hpos x :
          (0 : ℝ) < -((s + 2 * L : ℤ) : ℝ))
      simp only [θ]
      rcases hrem with h0 | h1
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h1, one_ne_zero, ↓reduceIte]; omega
  · by_cases h1 : #S = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      simp only [a, card_singleton, ↓reduceDIte, abs_neg]
      have hi := hW i
      rw [hz {i}] at hi
      exact_mod_cast hi
    · simp only [a, h1, ↓reduceDIte, abs_zero, Nat.cast_nonneg]

/-- **Lemma 0.1 (`d = 1` exact identity, bit-to-sign direction)**: every `{0, 1}ⁿ`-basis integer
LTF representation of non-constant weight at most `W` induces an integer sign-basis LTF
representation with the exact same linear weight bound `W`. -/
theorem hasIntLTFLinearWeight_of_hasBitPTFWeight_one {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasBitPTFWeight 1 W f) : HasIntLTFLinearWeight W f := by
  obtain ⟨a, θ, hrep, hW⟩ := hf
  let z0 : ℤ := (∑ i : ι, a {i}) - (2 * θ - 1)
  let q : (ι → Bool) → ℝ := fun x =>
    (z0 : ℝ) + ∑ i : ι, (-(a {i} : ℝ)) * chi ℝ {i} x
  have hfc (S : Finset ι) :
      fourierCoeff q S =
        if S = ∅ then (z0 : ℝ)
        else if #S = 1 then -(a S : ℝ)
        else 0 := by
    have hq' : q = fun x =>
        (z0 : ℝ) + ∑ i : ι, (-(a {i} : ℝ)) * chi ℝ {i} x := rfl
    rw [hq', fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul]
    by_cases h0 : S = ∅
    · subst h0
      simp only [↓reduceIte, fourierCoeff_chi]
      have hzero : ∑ i : ι, -(a {i} : ℝ) * (if ({i} : Finset ι) = ∅ then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun i _ => by simp only [(singleton_nonempty i).ne_empty, ↓reduceIte, mul_zero]
      rw [hzero, add_zero]
    · simp only [h0, ↓reduceIte, zero_add]
      by_cases h1 : #S = 1
      · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
        simp only [card_singleton, ↓reduceIte, fourierCoeff_chi]
        rw [sum_eq_single i]
        · simp only [↓reduceIte, mul_one]
        · intro j _ hji
          have hne : ({j} : Finset ι) ≠ {i} := fun h => hji (singleton_injective h)
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hmem
          exact absurd (mem_univ i) hmem
      · simp only [h1, ↓reduceIte]
        refine sum_eq_zero fun i _ => ?_
        rw [fourierCoeff_chi]
        have hne : ({i} : Finset ι) ≠ S := by
          intro heq
          exact h1 (heq ▸ card_singleton i)
        simp only [hne, ↓reduceIte, mul_zero]
  refine ⟨q, fun S hS => ?_, fun S => ?_, fun i => ?_, fun x => ?_⟩
  · rw [hfc S]
    have h0 : S ≠ ∅ := by intro h; subst h; simp only [card_empty] at hS; omega
    have h1 : #S ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]
  · rw [hfc S]
    split_ifs
    · exact ⟨z0, rfl⟩
    · exact ⟨-a S, by push_cast; rfl⟩
    · exact ⟨0, by simp only [Int.cast_zero]⟩
  · rw [hfc {i}]
    simp only [(singleton_nonempty i).ne_empty, card_singleton, ↓reduceIte, abs_neg]
    exact_mod_cast hW {i}
  · have hltf := hrep.to_bitLTFUnitMarginRep x
    have hqx : q x = 2 * (∑ i : ι, (a {i} : ℝ) * bitVal ℝ (x i)) - (2 * (θ : ℝ) - 1) := by
      simp only [q, z0]
      push_cast
      sum_ring [chi_singleton, signVal_eq_one_sub_two_mul_bitVal]
    cases hfx : f x
    · have hle := hltf.1 hfx
      rw [signVal_false, one_mul, hqx]
      linarith
    · have hle := hltf.2 hfx
      rw [signVal_true, neg_one_mul, hqx]
      linarith

/-- **Lemma 0.1 (`d = 1` exact identity)**: for every Boolean function `f`, the minimum maximum
non-constant linear integer weight is identical in the `{-1, +1}ⁿ` and `{0, 1}ⁿ` bases. -/
theorem hasIntLTFLinearWeight_iff_hasBitPTFWeight_one {W : ℕ} {f : (ι → Bool) → Bool} :
    HasIntLTFLinearWeight W f ↔ HasBitPTFWeight 1 W f :=
  ⟨hasBitPTFWeight_one_of_hasIntLTFLinearWeight, hasIntLTFLinearWeight_of_hasBitPTFWeight_one⟩

/-! ### Coordinate relabeling and dummy-variable padding -/

/-- Relabeling coordinates by an equivalence preserves `IsPTF`. -/
theorem IsPTF.comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {f : (ι → Bool) → Bool} (e : ι ≃ κ) (hf : IsPTF d f) :
    IsPTF d fun y : κ → Bool => f fun i => y (e i) := by
  simpa only [Pi.zero_apply, Bool.zero_eq_false, Bool.false_xor, zero_add] using
    hf.comp_add_comp (0 : ι → Bool) e

/-- Relabeling coordinates by an equivalence transfers `IsUnitMarginPTF` lower bounds. -/
theorem IsUnitMarginPTF.comp_equiv_symm {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {f : (ι → Bool) → Bool} (e : ι ≃ κ) {q : (κ → Bool) → ℝ}
    (hq : IsUnitMarginPTF d (fun y : κ → Bool => f fun i => y (e i)) q) :
    IsUnitMarginPTF d f (fun x : ι → Bool => q fun j => x (e.symm j)) := by
  refine ⟨fun S hS => ?_, fun x => ?_⟩
  · rw [fourierCoeff_comp_arrowCongr e q S]
    exact hq.1 _ (by simpa only [card_map] using hS)
  · have hx : (fun i : ι => (fun j : κ => x (e.symm j)) (e i)) = x := by
      funext i
      simp only [Equiv.symm_apply_apply]
    simpa only [hx] using hq.2 (fun j => x (e.symm j))

/-- Pad a Boolean function on `Fin n` to `Fin N` (`n ≤ N`) by ignoring the last `N - n` dummy
coordinates. -/
@[expose] def padDummy {n N : ℕ} (h : n ≤ N) (f : (Fin n → Bool) → Bool) :
    (Fin N → Bool) → Bool :=
  fun x => f (fun i => x (Fin.castLE h i))

/-- Dummy-variable padding preserves `IsPTF d`. -/
theorem IsPTF.padDummy {n N d : ℕ} (h : n ≤ N) {f : (Fin n → Bool) → Bool} (hf : IsPTF d f) :
    IsPTF d (BitString.padDummy h f) := by
  have hfun : BitString.padDummy h f =
      fun w : Fin N → Bool => f ((0 : Fin n → Bool) + fun i => w (Fin.castLE h i)) := by
    funext w
    simp only [BitString.padDummy, zero_add]
  rw [hfun]
  exact hf.comp_add_comp (0 : Fin n → Bool) (Fin.castLE h)

/-- **Dummy-variable padding invariance**: averaging a unit-margin degree-`d` representation of
`padDummy h f` over the `N - n` dummy coordinates yields a unit-margin degree-`d` representation
of `f` whose Fourier coefficients agree with those of `q` on `Fin n` (embedded via `Fin.castLE`). -/
theorem exists_isUnitMarginPTF_of_padDummy {n N d : ℕ} (h : n ≤ N)
    {f : (Fin n → Bool) → Bool} {q : (Fin N → Bool) → ℝ}
    (hq : IsUnitMarginPTF d (padDummy h f) q) :
    ∃ q' : (Fin n → Bool) → ℝ, IsUnitMarginPTF d f q' ∧
      ∀ S : Finset (Fin n), fourierCoeff q' S = fourierCoeff q (S.map (Fin.castLEEmb h)) := by
  let split : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have hsplit_inl (i : Fin n) : split (Sum.inl i) = Fin.castLE h i := by
    ext
    simp only [split, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd, Fin.val_castLE]
  let merge : (Fin n → Bool) × (Fin (N - n) → Bool) ≃ (Fin N → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin (N - n)) Bool).symm.trans
      (split.arrowCongr (Equiv.refl Bool))
  have hmerge_castLE (x : Fin n → Bool) (y : Fin (N - n) → Bool) (i : Fin n) :
      merge (x, y) (Fin.castLE h i) = x i := by
    have hinv : split.symm (Fin.castLE h i) = Sum.inl i := by
      rw [← hsplit_inl i, Equiv.symm_apply_apply]
    simp only [merge, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.refl_apply, hinv, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  let q' : (Fin n → Bool) → ℝ := fun x => 𝔼 y : Fin (N - n) → Bool, q (merge (x, y))
  have hfc (S : Finset (Fin n)) :
      fourierCoeff q' S = fourierCoeff q (S.map (Fin.castLEEmb h)) := by
    rw [fourierCoeff, fourierCoeff]
    have h1 : 𝔼 x : Fin n → Bool, q' x * chi ℝ S x =
        𝔼 p : (Fin n → Bool) × (Fin (N - n) → Bool),
          q (merge p) * chi ℝ (S.map (Fin.castLEEmb h)) (merge p) := by
      have hexp :
          𝔼 x : Fin n → Bool, (𝔼 y : Fin (N - n) → Bool,
              q (merge (x, y)) * chi ℝ (S.map (Fin.castLEEmb h)) (merge (x, y))) =
            𝔼 p : (Fin n → Bool) × (Fin (N - n) → Bool),
              q (merge p) * chi ℝ (S.map (Fin.castLEEmb h)) (merge p) := by
        simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
          ← sum_div, div_div, Fintype.sum_prod_type]
        rw [mul_comm]
      rw [← hexp]
      refine expect_congr rfl fun x _ => ?_
      simp only [q', expect_mul]
      refine expect_congr rfl fun y _ => ?_
      congr 1
      simp only [chi, prod_map, Fin.castLEEmb_apply, hmerge_castLE]
    rw [h1]
    exact Fintype.expect_equiv merge _ _ fun _ => rfl
  refine ⟨q', ⟨fun S hS => ?_, fun x => ?_⟩, hfc⟩
  · rw [hfc S]
    exact hq.1 _ (by simpa only [card_map] using hS)
  · simp only [q', mul_expect]
    have hpt (y : Fin (N - n) → Bool) : (1 : ℝ) ≤ signVal (f x) * q (merge (x, y)) := by
      have hpad : padDummy h f (merge (x, y)) = f x := by
        simp only [padDummy, hmerge_castLE]
      rw [← hpad]
      exact hq.2 (merge (x, y))
    exact (expect_const univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun y _ => hpt y)

end Weights

/-! ### Shared PTF construction and averaging helpers -/

section Helpers

/-- A nowhere-vanishing degree-`d` real polynomial `P` defines a degree-`d` PTF
`fun x => decide (P x < 0)`. -/
theorem isPTF_decide_lt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {P : (ι → Bool) → ℝ} (hdeg : P ∈ lowDegree ℝ ι d) (hne : ∀ x, P x ≠ 0) :
    IsPTF d (fun x => decide (P x < 0)) := by
  refine isPTF_iff.2 ⟨P, fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree hdeg hS, fun x => ?_⟩
  by_cases hlt : P x < 0
  · simp only [hlt, decide_true, signVal_true, neg_one_mul]; linarith
  · have hgt : 0 < P x := lt_of_le_of_ne (not_lt.1 hlt) (hne x).symm
    simp only [hlt, decide_false, signVal_false, one_mul]; exact hgt

/-- Clearing denominators of a finite family of rationals by a positive common natural multiple. -/
theorem exists_pos_nat_mul_rat_eq_int {α : Type*} [Finite α] (w : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : α → ℤ, ∀ i : α, (c i : ℚ) = (D : ℚ) * w i := by
  have : Fintype α := Fintype.ofFinite α
  let D : ℕ := ∏ i : α, (w i).den
  refine ⟨D, prod_pos fun i _ => (w i).pos, fun i => (w i).num * ((D / (w i).den : ℕ) : ℤ),
    fun i => ?_⟩
  have hdiv : ((D / (w i).den : ℕ) : ℚ) * ((w i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  calc (((w i).num * ((D / (w i).den : ℕ) : ℤ) : ℤ) : ℚ)
      = ((w i).num : ℚ) * ((D / (w i).den : ℕ) : ℚ) := by push_cast; rfl
    _ = (w i * ((w i).den : ℚ)) * ((D / (w i).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (((D / (w i).den : ℕ) : ℚ) * ((w i).den : ℚ)) * w i := by ring
    _ = (D : ℚ) * w i := by rw [hdiv]

/-- Every integer cast to `ℝ` equals its absolute value times its `±1` sign. -/
theorem int_cast_eq_abs_mul_sign_ite (c : ℤ) :
    (c : ℝ) = |(c : ℝ)| * ((if 0 ≤ c then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h), Int.cast_one, mul_one]
  · rw [abs_of_neg (by exact_mod_cast (not_le.1 h)), Int.cast_neg, Int.cast_one, mul_neg_one,
      neg_neg]

/-- Every rational cast to `ℝ` equals its absolute value times its `±1` sign. -/
theorem rat_cast_eq_abs_mul_sign_ite (c : ℚ) :
    (c : ℝ) = |(c : ℝ)| * ((if 0 ≤ c then (1 : ℚ) else -1 : ℚ) : ℝ) := by
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h), Rat.cast_one, mul_one]
  · rw [abs_of_neg (by exact_mod_cast (not_le.1 h)), Rat.cast_neg, Rat.cast_one, mul_neg_one,
      neg_neg]

/-- Expectation of a product over `Fin d → α` factors into a product of expectations. -/
theorem expect_pi_prod {d : ℕ} {α : Type*} [Fintype α] (g : Fin d → α → ℝ) :
    𝔼 f : Fin d → α, (∏ s : Fin d, g s (f s)) = ∏ s : Fin d, 𝔼 a : α, g s a := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, prod_div_distrib, prod_const, ← Fintype.prod_sum]

end Helpers

/-! ### Strict upper-shift matrix and bidiagonal inverse -/

section UpperShift

/-- The `m × m` strict upper-shift matrix `N_m` with `(N_m)_{i, j} = 1` iff `i + 1 = j`. -/
@[expose] def upperShiftMatrix (R : Type*) [Zero R] [One R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- The explicit inverse of `I_m + ρ • N_m`: entry `(i, j)` is `(-ρ) ^ (j - i)` if `i ≤ j` and
`0` otherwise. -/
@[expose] def bidiagInv (R : Type*) [CommRing R] (m : ℕ) (ρ : R) :
    Matrix (Fin m) (Fin m) R :=
  fun i j => if i.val ≤ j.val then (-ρ) ^ (j.val - i.val) else 0

/-- Multiplication by `upperShiftMatrix` shifts a vector up by one index (zero at the last). -/
theorem upperShiftMatrix_mulVec {R : Type*} [Semiring R] {m : ℕ} (v : Fin m → R) (i : Fin m) :
    (upperShiftMatrix R m).mulVec v i =
      if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, upperShiftMatrix, ite_mul, one_mul, zero_mul]
  by_cases h : i.val + 1 < m
  · simp only [h, ↓reduceDIte]
    rw [sum_eq_single ⟨i.val + 1, h⟩]
    · simp only [↓reduceIte]
    · intro j _ hne
      have hval : i.val + 1 ≠ j.val := fun heq => hne (Fin.ext heq.symm)
      simp only [hval, ↓reduceIte]
    · intro hmem
      exact absurd (mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine sum_eq_zero fun j _ => ?_
    have hval : i.val + 1 ≠ j.val := by omega
    simp only [hval, ↓reduceIte]

/-- Left multiplication of `bidiagInv` by `I_m + ρ • N_m` equals `I_m`. -/
theorem one_add_smul_upperShiftMatrix_mul_bidiagInv {R : Type*} [CommRing R] (m : ℕ) (ρ : R) :
    (1 + ρ • upperShiftMatrix R m) * bidiagInv R m ρ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow :
      ∑ k : Fin m, (1 + ρ • upperShiftMatrix R m) i k * bidiagInv R m ρ k j =
        bidiagInv R m ρ i j +
          ρ * (upperShiftMatrix R m).mulVec (fun k => bidiagInv R m ρ k j) i := by
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
      Matrix.mulVec, dotProduct, mul_assoc, ← mul_sum]
  rw [hrow, upperShiftMatrix_mulVec]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, bidiagInv, le_refl, Nat.sub_self, pow_zero]
    split_ifs with h1 h2
    · omega
    · simp only [mul_zero, add_zero]
    · simp only [mul_zero, add_zero]
  · simp only [hij, ↓reduceIte, bidiagInv]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : i.val + 1 < m := by omega
      have h2 : i.val ≤ j.val := le_of_lt hlt
      have h3 : i.val + 1 ≤ j.val := hlt
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hsub : j.val - i.val = (j.val - (i.val + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · have h2 : ¬ i.val ≤ j.val := by omega
      simp only [h2, ↓reduceIte, zero_add]
      split_ifs with h1 h3
      · omega
      · simp only [mul_zero]
      · simp only [mul_zero]

/-- Right multiplication of a matrix by `upperShiftMatrix` shifts columns right by `1`. -/
theorem mul_upperShiftMatrix_apply {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (M * upperShiftMatrix R m) i j =
      if h : 0 < j.val then M i ⟨j.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  simp only [upperShiftMatrix, mul_ite, mul_one, mul_zero]
  by_cases hj : 0 < j.val
  · simp only [hj, ↓reduceDIte]
    rw [sum_eq_single ⟨j.val - 1, by omega⟩]
    · have hval : j.val - 1 + 1 = j.val := by omega
      simp only [hval, ↓reduceIte]
    · intro k _ hne
      have hval : k.val + 1 ≠ j.val := by
        intro heq
        apply hne
        exact Fin.ext (show k.val = j.val - 1 by omega)
      simp only [hval, ↓reduceIte]
    · intro hmem
      exact absurd (mem_univ _) hmem
  · simp only [hj, ↓reduceDIte]
    refine sum_eq_zero fun k _ => ?_
    have hval : k.val + 1 ≠ j.val := by omega
    simp only [hval, ↓reduceIte]

/-- Right multiplication of `bidiagInv` by `I_m + ρ • N_m` equals `I_m`. -/
theorem bidiagInv_mul_one_add_smul_upperShiftMatrix {R : Type*} [CommRing R] (m : ℕ) (ρ : R) :
    bidiagInv R m ρ * (1 + ρ • upperShiftMatrix R m) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol :
      ∑ k : Fin m, bidiagInv R m ρ i k * (1 + ρ • upperShiftMatrix R m) k j =
        bidiagInv R m ρ i j +
          if h : 0 < j.val then ρ * bidiagInv R m ρ i ⟨j.val - 1, by omega⟩ else 0 := by
    rw [← Matrix.mul_apply, mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, mul_upperShiftMatrix_apply]
    split_ifs <;> simp only [mul_zero]
  rw [hcol]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, bidiagInv, le_refl, Nat.sub_self, pow_zero]
    split_ifs with h1 h2
    · omega
    · simp only [mul_zero, add_zero]
    · simp only [add_zero]
  · simp only [hij, ↓reduceIte, bidiagInv]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 : 0 < j.val := by omega
      have h2 : i.val ≤ j.val := le_of_lt hlt
      have h3 : i.val ≤ j.val - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hsub : j.val - i.val = (j.val - 1 - i.val) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · have h2 : ¬ i.val ≤ j.val := by omega
      simp only [h2, ↓reduceIte, zero_add]
      split_ifs with h1 h3
      · omega
      · simp only [mul_zero]
      · rfl

end UpperShift

end Cslib.BitString

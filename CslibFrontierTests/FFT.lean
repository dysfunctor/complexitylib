/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import Mathlib.RingTheory.RootsOfUnity.Complex
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.BoolConvolution
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Toeplitz
import CslibFrontier.Algorithms.Lean.Query.Arith.PowerSeriesDiv
import CslibFrontier.Algorithms.PolynomialArithmetic.FastHalfGCD

/-!
# Polynomial arithmetic, FFT, and fast half-GCD tests

Consolidated tests for FFT evaluation/interpolation, FFT clients, and
fast half-GCD modular inversion.
-/

set_option linter.privateModule false

/-! ## The fast Fourier transform -/
namespace Section_FFT
namespace CslibFrontierTests.FFT

open Cslib Cslib.Query Cslib.Query.FFT ArithQuery Polynomial

/-! ### Number-theoretic transforms over `ZMod 17` -/

/-- `4` has order `4` modulo `17`: `4 ^ 2 = 16 = -1`. -/
example : (4 : ZMod 17) ^ 2 ^ 1 = -1 := by decide

/-- `4` is a principal fourth root of unity modulo `17`. -/
example : IsPrincipalRoot (4 : ZMod 17) (2 ^ (1 + 1)) :=
  IsPrincipalRoot.of_pow_two_pow_eq_neg_one (by decide)

/-- The transform of `1 + 2X` at `1, 4, 16, 13`: `3, 9, 16, 10` modulo `17`. -/
example : (fft 2 (fun j => (4 : ZMod 17) ^ j) ![1, 2, 0, 0]).eval honest = ![3, 9, 16, 10] := by
  decide +kernel

/-- The same values from the definition of the DFT. -/
example : dft (4 : ZMod 17) ![1, 2, 0, 0] = ![3, 9, 16, 10] := by decide +kernel

/-- `eval_fft` applies: its hypotheses hold for `ω = 4` modulo `17`. -/
example (a : Fin (2 ^ (1 + 1)) → ZMod 17) :
    (fft (1 + 1) (fun j => (4 : ZMod 17) ^ j) a).eval honest = dft 4 a :=
  eval_fft (fun _ _ => rfl) (by decide) a

/-- `13 = 4⁻¹` modulo `17`: the inverse transform of `3, 9, 16, 10` recovers `1 + 2X`. -/
example : (ifft 2 (fun j => (4 : ZMod 17) ^ j) 13 ![3, 9, 16, 10]).eval honest = ![1, 2, 0, 0] := by
  decide +kernel

/-- `(1 + 2X)(3 + X) = 3 + 7X + 2X²` by FFT multiplication of length `4`. -/
example : (fftMul 1 (4 : ZMod 17) 13 ![1, 2, 0, 0] ![3, 1, 0, 0]).eval honest = ![3, 7, 2, 0] := by
  decide +kernel

/-- Length `8` with `ω = 2` (`2 ^ 4 = -1`) and `15 = 8⁻¹` modulo `17`:
`(1 + X + X² + X³)² = 1 + 2X + 3X² + 4X³ + 3X⁴ + 2X⁵ + X⁶`. -/
example : (fftMul 2 (2 : ZMod 17) 15 ![1, 1, 1, 1, 0, 0, 0, 0] ![1, 1, 1, 1, 0, 0, 0, 0]).eval
    honest = ![1, 2, 3, 4, 3, 2, 1, 0] := by
  decide +kernel

/-- Cyclic wrap-around: with degree sum `4 ≥ 4`, length-`4` FFT multiplication of
`X²` by `X²` returns `X⁴ mod (X⁴ - 1) = 1`, not the coefficients of `X⁴`. -/
example : (fftMul 1 (4 : ZMod 17) 13 ![0, 0, 1, 0] ![0, 0, 1, 0]).eval honest = ![1, 0, 0, 0] := by
  decide +kernel

/-- `eval_fftMul_coeff` applies to polynomials of degree `1` modulo `17`. -/
example (p q : (ZMod 17)[X]) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (fftMul 1 (4 : ZMod 17) 13 (fun i : Fin (2 ^ (1 + 1)) => p.coeff i)
      (fun i : Fin (2 ^ (1 + 1)) => q.coeff i)).eval honest =
      fun i : Fin (2 ^ (1 + 1)) => (p * q).coeff i :=
  eval_fftMul_coeff (by decide) (by decide) (by norm_num; omega)

/-! ### The hypothesis `ω ^ (2 ^ k) = -1` is needed -/

/-- In `ZMod 15`, `4 ^ 2 = 1`, so `4 ^ 2 ≠ -1`. -/
example : (4 : ZMod 15) ^ 2 ^ 1 ≠ -1 := by decide

/-- With `ω = 4` in `ZMod 15` the transform of length `4` does not compute the DFT. -/
example : (fft 2 (fun j => (4 : ZMod 15) ^ j) ![0, 1, 0, 0]).eval honest ≠
    dft (4 : ZMod 15) ![0, 1, 0, 0] := by
  decide +kernel

/-- `4` is a fourth root of unity in `ZMod 15` that is not principal: `1 + 4 ^ 2 + 4 ^ 4 + 4 ^ 6
= 4 ≠ 0`. -/
example : (4 : ZMod 15) ^ 4 = 1 ∧ ¬IsPrincipalRoot (4 : ZMod 15) 4 := by
  refine ⟨by decide, fun h => ?_⟩
  have := h.geom_sum_eq_zero 2 (by norm_num) (by norm_num)
  revert this
  decide

/-! ### Principal versus primitive -/

/-- `4` is a primitive fourth root of unity modulo `17`, since it is principal and `4 ≠ 0`. -/
example : IsPrimitiveRoot (4 : ZMod 17) (2 ^ (1 + 1)) :=
  (IsPrincipalRoot.of_pow_two_pow_eq_neg_one (k := 1) (by decide)).isPrimitiveRoot (by decide)

/-- In `ZMod 2`, `1` is a principal square root of unity (`1 = -1`) that is not primitive: the
hypothesis `(n : R) ≠ 0` of `IsPrincipalRoot.isPrimitiveRoot` is needed. -/
example :
    IsPrincipalRoot (1 : ZMod 2) (2 ^ (0 + 1)) ∧ ¬IsPrimitiveRoot (1 : ZMod 2) (2 ^ (0 + 1)) :=
  ⟨IsPrincipalRoot.of_pow_two_pow_eq_neg_one (by decide), fun h => by
    have := h.eq_orderOf
    rw [orderOf_one] at this
    norm_num at this⟩

/-! ### Complex numbers -/

/-- Over `ℂ`, `Complex.I` is a primitive fourth root of unity, so the transform of length `4`
with the table `I ^ j` computes the DFT. -/
example (a : Fin (2 ^ (1 + 1)) → ℂ) :
    (fft (1 + 1) (fun j => Complex.I ^ j) a).eval honest = dft Complex.I a :=
  eval_fft_of_isPrimitiveRoot (fun _ _ => rfl) Complex.isPrimitiveRoot_I a

/-! ### Cost -/

/-- An oracle answering every query with `0`. -/
private def zeroOracle : {ι : Type} → ArithQuery (ZMod 17) ι → ι
  | _, .add _ _ => 0
  | _, .sub _ _ => 0
  | _, .mul _ _ => 0

/-- The transform of length `8` makes `4 · 3 = 12` multiplications and `8 · 3 = 24` additive
operations, so `12 + 24 = 36` queries. -/
example : (fft 3 (fun j => (2 : ZMod 17) ^ j) ![1, 2, 3, 4, 5, 6, 7, 8]).countQueries honest =
    36 := by
  decide +kernel

/-- The dishonest oracle sees the same `36` queries. -/
example : (fft 3 (fun j => (2 : ZMod 17) ^ j) ![1, 2, 3, 4, 5, 6, 7, 8]).countQueries zeroOracle =
    36 := by
  decide +kernel

/-- The general formula at length `8`, weighting multiplications `5` and additions `1`. -/
example (w : ℕ → ZMod 17) (a : Fin (2 ^ 3) → ZMod 17) :
    (fft 3 w a).cost honest (weight 1 5) = 5 * 12 + 24 := by
  rw [cost_fft]
  norm_num

/-- FFT multiplication of length `4`: three transforms (`12` multiplications, `24` additive
operations), `4 + 4` pointwise and scaling multiplications and `1` table multiplication, so
`21 + 24 = 45` queries. -/
example : (fftMul 1 (4 : ZMod 17) 13 ![1, 2, 0, 0] ![3, 1, 0, 0]).countQueries zeroOracle = 45 := by
  decide +kernel

example (o : {ι : Type} → ArithQuery (ZMod 17) ι → ι) (a b : Fin (2 ^ (1 + 1)) → ZMod 17) :
    (fftMul 1 (4 : ZMod 17) 13 a b).countQueries o = 45 := by
  rw [countQueries_fftMul]
  norm_num

/-- The `7 N log₂ N` bound at `N = 8`: at most `168` queries, under every oracle. -/
example (o : {ι : Type} → ArithQuery (ZMod 17) ι → ι) (a b : Fin (2 ^ (2 + 1)) → ZMod 17) :
    (fftMul 2 (2 : ZMod 17) 15 a b).countQueries o ≤ 168 := by
  have h := fftMul_upperBound 2 (2 : ZMod 17) 15 o _ (a, b) le_rfl
  simp only [Nat.log_pow one_lt_two] at h
  exact h.trans (by norm_num)

end CslibFrontierTests.FFT
end Section_FFT

/-! ## Ordinary-import tests for FFT clients (`BoolConvolution`, `Toeplitz`) -/
namespace Section_FFTClients
namespace CslibFrontierTests.FFTClients

open Cslib Cslib.Query

def asymKernel {α : Type*} [OfNat α 0] [OfNat α 2] [OfNat α 3] [OfNat α 5] : ℤ → α
  | 0 => 2
  | 1 => 3
  | -1 => 5
  | _ => 0

/-- Concrete NTT execution of `toeplitzMulVec` over `ZMod 17` (`fftLog 2 = 2`, so `N = 8`,
`ω = 2` with `2 ^ 4 = -1`, `nInv = 15 = 8⁻¹`): `[[2, 5], [3, 2]] * [1, 10] = [52, 23] = [1, 6]`
modulo `17`, making `127` arithmetic queries. -/
example :
    (toeplitzMulVec 2 (2 : ZMod 17) 15 asymKernel ![1, 10]).eval ArithQuery.honest = ![1, 6] ∧
      (toeplitzMulVec 2 (2 : ZMod 17) 15 asymKernel ![1, 10]).countQueries ArithQuery.honest =
        127 := by
  decide +kernel

/-- Asymmetric `2 × 2` complex Toeplitz product `[[2, 5], [3, 2]] * [1, 10] = [52, 23]` via
`eval_toeplitzMulVec_complex`. -/
example :
    (toeplitzMulVec 2 (complexRootPowTwo (fftLog 2)) ((2 : ℂ) ^ (fftLog 2 + 1))⁻¹
      asymKernel ![1, 10]).eval ArithQuery.honest = ![52, 23] := by
  rw [eval_toeplitzMulVec_complex]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.toeplitz_apply, asymKernel] <;>
    norm_num

/-- Concrete NTT execution of `arithConvViaFFT` over `ZMod 17` (`fftConvExp 2 = 1`, `N = 4`,
`ω = 4`, `nInv = 13`): `(1 + X) * (1 + X) = 1 + 2X + X²`, using `45` arithmetic queries. -/
example :
    (arithConvViaFFT 2 (4 : ZMod 17) 13 ![1, 1] ![1, 1]).eval ArithQuery.honest = ![1, 2, 1] ∧
      (arithConvViaFFT 2 (4 : ZMod 17) 13 ![1, 1] ![1, 1]).countQueries ArithQuery.honest = 45 := by
  decide +kernel

/-- Boolean convolution at coordinate `1` has two contributing pairs (`(0, 1)` and `(1, 0)`),
giving integer linear convolution `2` and Boolean OR `true` (not parity `false`). -/
example :
    arithConv (n := 2) (![1, 1] : Fin 2 → ℤ) ![1, 1] ⟨1, by omega⟩ = 2 := by
  decide

example :
    boolConv ![true, true] ![true, true] ⟨1, by omega⟩ = true ∧
      decide (arithConv (fun l => if (![true, true] : Fin 2 → Bool) l then (1 : ℤ) else 0)
        (fun l => if (![true, true] : Fin 2 → Bool) l then (1 : ℤ) else 0)
        ⟨1, by omega⟩ ≠ 0) = true := by
  rw [boolConv_eq_decide_arithConv_ne_zero]
  decide

/-- Complex FFT evaluation of `{0, 1}` indicators characterizes `boolConv` via
`eval_arithConvViaFFT_complex` and `arithConv_bool_ne_zero_iff`. -/
example {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    (arithConvViaFFT n (complexRootPowTwo (fftConvExp n))
      ((2 : ℂ) ^ (fftConvExp n + 1))⁻¹
      (fun l => if a l then 1 else 0)
      (fun l => if b l then 1 else 0)).eval ArithQuery.honest k ≠ 0 ↔
      boolConv a b k = true := by
  rw [eval_arithConvViaFFT_complex, arithConv_bool_ne_zero_iff]

end CslibFrontierTests.FFTClients
end Section_FFTClients

/-! ## Ordinary-import client for `FastHalfGCD` -/
namespace Section_FastHalfGCD
namespace CslibFrontierTests.FastHalfGCD

open Polynomial Cslib.Algorithms.PolynomialArithmetic

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem zmod3_inv_example :
    ∃ U : (ZMod 3)[X],
      fastInvMod (X : (ZMod 3)[X]) (X ^ 2 + 1) = some U ∧
      (U * X) % (X ^ 2 + 1) = 1 % (X ^ 2 + 1) := by
  have hM : (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) h
    simp at h0
  have hcop : IsCoprime (X : (ZMod 3)[X]) (X ^ 2 + 1) :=
    ⟨-X, 1, by ring⟩
  exact (fastInvMod_spec hM).1 hcop

end CslibFrontierTests.FastHalfGCD
end Section_FastHalfGCD

/-! ## Ordinary-module tests and concrete witnesses for `PowerSeriesDiv` -/
namespace Section_PowerSeriesDiv
namespace CslibFrontierTests.PowerSeriesDiv

open Cslib Cslib.Query

/-- Principal `2 ^ (k + 1)`-th roots of unity in `ZMod 17` for `k ≤ 3`, obtained by repeatedly
squaring the primitive 16th root `3` (`3 ^ 8 = -1`). -/
private def nttOmega17 (k : ℕ) : ZMod 17 :=
  (3 : ZMod 17) ^ (2 ^ (3 - k))

/-- Multiplicative inverse of `2 ^ (k + 1)` in `ZMod 17` (`9 * 2 = 1`). -/
private def nttNInv17 (k : ℕ) : ZMod 17 :=
  (9 : ZMod 17) ^ (k + 1)

private theorem nttOmega17_pow {k : ℕ} (hk : k ≤ 3) :
    (nttOmega17 k) ^ 2 ^ k = -1 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem nttNInv17_mul (k : ℕ) :
    nttNInv17 k * 2 ^ (k + 1) = 1 := by
  rw [nttNInv17, ← mul_pow, show (9 : ZMod 17) * 2 = 1 by decide, one_pow]

-- Extensional correctness does not certify that arithmetic goes through the oracle.
private def pureTruncMul (k : ℕ) (a b : Fin (2 ^ k) → ℤ) :
    Cslib.FreeM (Cslib.Query.ArithQuery ℤ) (Fin (2 ^ k) → ℤ) :=
  pure fun i => ∑ j : Fin (i.val + 1),
    a ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩ *
      b ⟨i.val - j.val, by have := i.isLt; omega⟩

example (K : ℕ) : TruncMulCorrect K pureTruncMul ∧
    ∀ k a b, (pureTruncMul k a b).countQueries ArithQuery.honest = 0 := by
  constructor
  · intro k hk a b i
    simp only [pureTruncMul, Cslib.FreeM.eval_pure]
  · intro k a b
    simp only [pureTruncMul, Cslib.FreeM.countQueries_pure]

/-- Over `ZMod 17`, no element satisfies `ω ^ 2 ^ 4 = -1`, so `TruncMulCorrect` must be bounded to
a finite precision `K` (at most `K = 3` over `ZMod 17`). -/
example : ¬ ∃ ω : ZMod 17, ω ^ 2 ^ 4 = -1 := by
  decide

/-- External `module` clients can unfold `fftTruncMul` and `karatsubaTruncMul`, discharge
`TruncMulCorrect K` via `truncMulCorrect_karatsubaTruncMul`, and instantiate
`eval_divSeriesProg_eq` and `eval_newtonInvProg_eq` under the honest oracle. -/
example {α : Type} [CommRing α] (ω nInv : ℕ → α) (K : ℕ) (a b : Fin (2 ^ K) → α)
    {ψSeries φSeries : _root_.PowerSeries α} (hφ₀ : _root_.PowerSeries.constantCoeff φSeries = 1)
    (i : Fin (2 ^ K)) :
    TruncMulCorrect K (karatsubaTruncMul (α := α)) ∧
      ((divSeriesProg karatsubaTruncMul K
          (fun j => _root_.PowerSeries.coeff j.val ψSeries)
          (fun j => _root_.PowerSeries.coeff j.val φSeries)).eval
            Cslib.Query.ArithQuery.honest) i =
        _root_.PowerSeries.coeff i.val (ψSeries * _root_.PowerSeries.invOfUnit φSeries 1) ∧
      fftTruncMul ω nInv K a b =
        (do
          let aPad : Fin (2 ^ (K + 1)) → α :=
            fun j => if h : j.val < 2 ^ K then a ⟨j.val, h⟩ else 0
          let bPad : Fin (2 ^ (K + 1)) → α :=
            fun j => if h : j.val < 2 ^ K then b ⟨j.val, h⟩ else 0
          let prod ← Cslib.Query.fftMul K (ω K) (nInv K) aPad bPad
          return fun j : Fin (2 ^ K) =>
            prod ⟨j.val,
              lt_trans j.isLt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self K))⟩) ∧
      karatsubaTruncMul K a b =
        (do
          let prod ← Cslib.Query.Karatsuba.mulFit (2 ^ K) (List.ofFn a) (List.ofFn b)
          return fun j : Fin (2 ^ K) => prod.getD j.val 0) :=
  ⟨truncMulCorrect_karatsubaTruncMul K,
    eval_divSeriesProg_eq (truncMulCorrect_karatsubaTruncMul K) hφ₀ _ _
      (fun _ => rfl) (fun _ => rfl) i,
    rfl, rfl⟩

/-- Concrete Karatsuba power series division `(1 + 2X) / (1 - X) = 1 + 3X + 3X² + 3X³` over `ℤ`
at `K = 2`, together with a strictly positive `ArithQuery` count satisfying
`countQueries_divSeriesKaratsuba_le`. -/
example :
    ((divSeriesProg karatsubaTruncMul 2 (![1, 2, 0, 0] : Fin 4 → ℤ) ![1, -1, 0, 0]).eval
        ArithQuery.honest) = ![1, 3, 3, 3] ∧
      0 < (divSeriesProg karatsubaTruncMul 2 (![1, 2, 0, 0] : Fin 4 → ℤ)
        ![1, -1, 0, 0]).countQueries ArithQuery.honest ∧
      (divSeriesProg karatsubaTruncMul 2 (![1, 2, 0, 0] : Fin 4 → ℤ)
        ![1, -1, 0, 0]).countQueries ArithQuery.honest ≤ 36 * 3 ^ 2 + 2 ^ 2 :=
  ⟨by decide +kernel, by decide +kernel,
    countQueries_divSeriesKaratsuba_le ArithQuery.honest 2 _ _⟩

/-- Over the finite NTT field `ZMod 17`, `fftTruncMul nttOmega17 nttNInv17` satisfies
`TruncMulCorrect 3` and instantiates both `eval_divSeriesFFT_eq` and `countQueries_divSeriesFFT_le`
at precision `2 ^ 3 = 8`. -/
example {ψSeries φSeries : _root_.PowerSeries (ZMod 17)}
    (hφ₀ : _root_.PowerSeries.constantCoeff φSeries = 1) (i : Fin (2 ^ 3)) :
    TruncMulCorrect 3 (fftTruncMul nttOmega17 nttNInv17) ∧
      ((divSeriesProg (fftTruncMul nttOmega17 nttNInv17) 3
          (fun j => _root_.PowerSeries.coeff j.val ψSeries)
          (fun j => _root_.PowerSeries.coeff j.val φSeries)).eval ArithQuery.honest) i =
        _root_.PowerSeries.coeff i.val (ψSeries * _root_.PowerSeries.invOfUnit φSeries 1) ∧
      (divSeriesProg (fftTruncMul nttOmega17 nttNInv17) 3
          (fun j => _root_.PowerSeries.coeff j.val ψSeries)
          (fun j => _root_.PowerSeries.coeff j.val φSeries)).countQueries ArithQuery.honest ≤
        56 * 2 ^ 3 * (3 + 1) + 2 ^ 3 :=
  ⟨truncMulCorrect_fftTruncMul (fun _ hk => nttOmega17_pow hk) (fun k _ => nttNInv17_mul k),
    eval_divSeriesFFT_eq hφ₀ 3 (fun _ hk => nttOmega17_pow hk) (fun k _ => nttNInv17_mul k)
      _ _ (fun _ => rfl) (fun _ => rfl) i,
    countQueries_divSeriesFFT_le ArithQuery.honest nttOmega17 nttNInv17 3 _ _⟩

/-- Concrete NTT execution of `divSeriesProg (fftTruncMul nttOmega17 nttNInv17)` over `ZMod 17`
at `K = 2` (`(1 + 2X) / (1 - X) = 1 + 3X + 3X² + 3X³`), with strictly positive `ArithQuery`
count satisfying `countQueries_divSeriesFFT_le`. -/
example :
    ((divSeriesProg (fftTruncMul nttOmega17 nttNInv17) 2
        (![1, 2, 0, 0] : Fin 4 → ZMod 17) ![1, 16, 0, 0]).eval ArithQuery.honest) = ![1, 3, 3, 3] ∧
      0 < (divSeriesProg (fftTruncMul nttOmega17 nttNInv17) 2
        (![1, 2, 0, 0] : Fin 4 → ZMod 17) ![1, 16, 0, 0]).countQueries ArithQuery.honest ∧
      (divSeriesProg (fftTruncMul nttOmega17 nttNInv17) 2
        (![1, 2, 0, 0] : Fin 4 → ZMod 17) ![1, 16, 0, 0]).countQueries ArithQuery.honest ≤
        56 * 2 ^ 2 * (2 + 1) + 2 ^ 2 :=
  ⟨by decide +kernel, by decide +kernel,
    countQueries_divSeriesFFT_le ArithQuery.honest nttOmega17 nttNInv17 2 _ _⟩

/-- Over `ℂ`, `complexRootPowTwo` supplies roots of unity for every precision `K : ℕ`,
instantiating `eval_divSeriesFFT_eq` at arbitrary `K`. -/
example {ψSeries φSeries : _root_.PowerSeries ℂ}
    (hφ₀ : _root_.PowerSeries.constantCoeff φSeries = 1) (K : ℕ) (i : Fin (2 ^ K)) :
    ((divSeriesProg (fftTruncMul complexRootPowTwo (fun k => ((2 : ℂ) ^ (k + 1))⁻¹)) K
        (fun j => _root_.PowerSeries.coeff j.val ψSeries)
        (fun j => _root_.PowerSeries.coeff j.val φSeries)).eval ArithQuery.honest) i =
      _root_.PowerSeries.coeff i.val (ψSeries * _root_.PowerSeries.invOfUnit φSeries 1) :=
  eval_divSeriesFFT_eq hφ₀ K (fun k _ => complexRootPowTwo_pow_eq_neg_one k)
    (fun _ _ => inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero))
    _ _ (fun _ => rfl) (fun _ => rfl) i

end CslibFrontierTests.PowerSeriesDiv
end Section_PowerSeriesDiv

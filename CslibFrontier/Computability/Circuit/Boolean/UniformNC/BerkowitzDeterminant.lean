/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.STCON
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Circuit.Boolean.Modular.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Complexity.Problems.STCON.Layered
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz (1984) division-free integer determinant decision languages in `L`-uniform `NC²`

This module formalizes Stuart Berkowitz's division-free parallel algorithm for the characteristic
polynomial and determinant of an integer matrix [Berkowitz1984], proves that the integer
determinant **decision languages** (`det = 0`, `det ≥ 0`, and parity for `0/1` matrices) lie in
`L`-uniform `NC²` (`Cslib.Circuits.Boolean.LogspaceUniformNC 2`) and hence in
`DSPACE((log₂ n)²)`, and establishes that every language in `NL` reduces in deterministic
logarithmic space (`LogSpaceReducible`) to integer determinant singularity (`intMatDetZero`).

Scope note: `LogspaceUniformNC 2` membership (polynomial size, `O((log₂ n)²)` depth, and logspace
uniformity) is proved for the six single-output decision languages `boolMatDetZero`,
`boolMatDetOdd`, `signedMatDetZero b`, `signedMatDetNonneg b`, `intMatDetZero`, and
`intMatDetNonneg`. The multi-output exact two's-complement circuit `berkowitzDetCircuit n b` (all
`detWordWidth n b` output bits) has proved exact evaluation (`eval_berkowitzDetCircuit_eq`) and
`O((log₂ (n + b + 2))²)` depth (`depth_berkowitzDetCircuit_le`), with no separate polynomial-size
or `L`-uniformity theorem proved for `berkowitzDetCircuit` itself.

## Architecture

1. **Algebraic Berkowitz / Samuelson Toeplitz Theorem (`[CommRing K]`):**
   For any `n × n` matrix `A` over an arbitrary commutative ring `K`, we define the
   `(n + 1) × (n + 1)` padded lower-triangular Toeplitz matrices `berkowitzMatrix A k` (`k : Fin n`)
   whose entries are `1`, `-A k k`, and `-R_k M_k^m S_k`. Using Samuelson's block
   characteristic-polynomial recurrence via `Matrix.adjugate` and Cayley–Hamilton
   (`Matrix.aeval_self_charpoly`), we prove
   `((List.ofFn (berkowitzMatrix A)).prod) ⟨n, _⟩ 0 = (-1 : K) ^ n * A.det`.
2. **Exact Two's-Complement `ZMod (2 ^ W)` Arithmetic (Zero Primes, Zero Division):**
   For `b`-bit signed integer matrices (`|A i j| ≤ 2 ^ b`), Leibniz's expansion yields
   `|A.det| ≤ (n * 2 ^ b) ^ n < 2 ^ (W - 1)` for
   `W = detWordWidth n b = n * (b + (n + 1).size) + 2`.
   Because `ℤ →+* ZMod (2 ^ W)` is a ring homomorphism, running Berkowitz's matrix-powering and
   balanced binary-tree Toeplitz product entirely in `W`-bit two's-complement arithmetic via
   `Cslib.Circuits.Boolean.Modular` recovers the exact integer determinant `A.det ∈ ℤ` without
   division, prime moduli, or Chinese remaindering.
3. **Circuit Compiler and `L`-Uniform `NC²` Decision Languages:**
   Composing the typed modular combinators (`Modular.negWord`, `Modular.dotProduct`,
   `Modular.vecMatMul`, `Modular.matMul`) with `Circuit.appendFamily`, `Circuit.stepChain`,
   `Circuit.balanced`, and `Circuit.LinearSpaceCode`, we construct the multi-output exact
   two's-complement circuit `berkowitzDetCircuit n b` (proved exact with depth
   `O((log₂ (n + b + 2))²)`, without a separate size or uniformity theorem) together with
   `L`-uniform `NC²` single-output decision circuits (polynomial size, `O((log₂ n)²)` depth, and
   logspace uniformity via `LinearSpaceCode.computableInLogSpace`) for `boolMatDetZero`,
   `boolMatDetOdd`, `signedMatDetZero b`, `signedMatDetNonneg b`, `intMatDetZero`, and
   `intMatDetNonneg`.
4. **Mainline Spine Closure (`NL`-Hardness of Integer Matrix Singularity):**
   Layering an `STCONInstance` `I` into its strictly upper-triangular DAG adjacency matrix `B` on
   `N = I.n ^ 2` vertices, the rank-1 row replacement
   `stconToDetMatrix I = Matrix.updateRow (1 - B) tgt (Pi.single src 1)` has entries in
   `{-1, 0, 1}` and determinant equal to the number of directed paths from `(0, s)` to `(n - 1, t)`,
   hence `det = 0 ↔ I ∉ STCON`. Emitting its two's-complement encoding via a logarithmic-space
   `CounterProgram` yields `STCONᶜ ≤_L intMatDetZero` and `A ∈ NL enc → A ≤_L intMatDetZero`.

## Main definitions

* `Cslib.Circuits.Boolean.Berkowitz.berkowitzCoeff`, `berkowitzMatrix`: Berkowitz Toeplitz
  coefficients and uniform `(n + 1) × (n + 1)` Toeplitz matrices over any commutative ring.
* `Cslib.Circuits.Boolean.Berkowitz.detWordWidth`, `twoComplementVal`, `decodeBoolMat`,
  `decodeSignedMat`: exact two's-complement word width and matrix decoders.
* `Cslib.Circuits.Boolean.Berkowitz.berkowitzDetCircuit`: division-free De Morgan circuit computing
  all `detWordWidth n b` two's-complement bits of the integer determinant.
* `Cslib.Circuits.Boolean.Berkowitz.boolMatDetZero`, `boolMatDetOdd`, `signedMatDetZero`,
  `signedMatDetNonneg`, `intMatDetZero`, `intMatDetNonneg`: Boolean and signed integer determinant
  decision languages on canonical fixed-slice bitstring encodings.
* `Cslib.Circuits.Boolean.Berkowitz.layeredAdjMat`, `stconToDetMatrix`, `stconToDetBits`: layered
  DAG rank-1 cofactor matrix and its row-major two's-complement bitstring encoding.

## Main results

* `Cslib.Circuits.Boolean.Berkowitz.berkowitz_prod_apply_zero`,
  `Cslib.Circuits.Boolean.Berkowitz.berkowitz_prod_eq_charpoly`: Berkowitz's Toeplitz characteristic
  polynomial and determinant theorems over an arbitrary commutative ring.
* `Cslib.Circuits.Boolean.Berkowitz.abs_det_le_pow_of_entries_le`,
  `Cslib.Circuits.Boolean.Berkowitz.abs_det_lt_two_pow_detWordWidth`: Leibniz determinant magnitude
  and exact two's-complement word-width bounds over `ℤ`.
* `Cslib.Circuits.Boolean.Berkowitz.depth_berkowitzDetCircuit_le`,
  `Cslib.Circuits.Boolean.Berkowitz.eval_berkowitzDetCircuit_eq`: `O((log (n + b + 2))²)` depth
  and exact evaluation of `berkowitzDetCircuit` (no size or `L`-uniformity theorem is proved for
  this multi-output circuit).
* `Cslib.Circuits.Boolean.Berkowitz.boolMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.boolMatDetOdd_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.signedMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.signedMatDetNonneg_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_LogspaceUniformNC_two`,
  `Cslib.Circuits.Boolean.Berkowitz.intMatDetNonneg_mem_LogspaceUniformNC_two`:
  all six determinant languages lie in `LogspaceUniformNC 2`.
* `Cslib.Circuits.Boolean.Berkowitz.intMatDetZero_mem_DSPACE_log2_sq`:
  deterministic `O((log₂ n)²)` space upper bound via Borodin's simulation.
* `Cslib.Circuits.Boolean.Berkowitz.det_stconToDetMatrix_eq`,
  `Cslib.Circuits.Boolean.Berkowitz.det_stconToDetMatrix_eq_zero_iff`,
  `Cslib.Circuits.Boolean.Berkowitz.STCON_compl_logSpaceReducible_intMatDetZero`,
  `Cslib.Circuits.Boolean.Berkowitz.logSpaceReducible_intMatDetZero_of_mem_NL`: every language in
  `NL` reduces in deterministic logarithmic space to `intMatDetZero`.

## References

* [S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*][Berkowitz1984]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Circuit
open Cslib.Complexity
open Polynomial Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Algebraic Berkowitz / Samuelson Toeplitz Theorem -/

section Algebra

variable {K : Type*} [CommRing K]

/-- Trailing principal submatrix of `A : Matrix (Fin n) (Fin n) K` after row/column `k`. -/
@[expose] def trailingSubMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n - 1 - k.val)) (Fin (n - 1 - k.val)) K :=
  Matrix.of fun i j => A ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩

/-- The `d`-th Berkowitz Toeplitz coefficient of `A` at stage `k : Fin n`:
`c_0 = 1`, `c_1 = -A k k`, and `c_{m+2} = -R_k M_k^m S_k`. -/
@[expose] def berkowitzCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : ℕ → K
  | 0 => 1
  | 1 => -A k k
  | m + 2 =>
    - ∑ i : Fin (n - 1 - k.val), ∑ j : Fin (n - 1 - k.val),
        A k ⟨k.val + 1 + i.val, by omega⟩ *
          ((trailingSubMat A k) ^ m) i j *
          A ⟨k.val + 1 + j.val, by omega⟩ k

/-- Uniform `(n + 1) × (n + 1)` padded lower-triangular Berkowitz Toeplitz matrix at stage `k`,
nonzero only on rows `i ≤ n - k` and columns `j < n - k` with `j ≤ i`. -/
@[expose] def berkowitzMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val then
      berkowitzCoeff A k (i.val - j.val)
    else 0

/-- Cancellation of a monic polynomial factor on matrix entries over `K[X]`. -/
private theorem eq_of_monic_smul_eq {m : ℕ} {p : K[X]} (hp : p.Monic)
    {U V : Matrix (Fin m) (Fin m) K[X]} (h : p • U = p • V) : U = V :=
  Matrix.ext fun i j => hp.isRegular.left (congrFun (congrFun h i) j)

/-- Explicit Cayley–Hamilton power series candidate for `adjugate (charmatrix M)`. -/
private noncomputable def charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K[X] :=
  Matrix.of fun i j =>
    ∑ d ∈ Finset.range m,
      C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d)

private theorem map_mul_charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (i j : Fin m) :
    ((M.map C) * charmatrixAdjugateSeries M) i j =
      ∑ d ∈ Finset.range m,
        C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d + 1 - r)) i j) *
          X ^ (m - 1 - d) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, charmatrixAdjugateSeries, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : M ^ (d + 1 - r) = M * M ^ (d - r) := by
    rw [show d + 1 - r = (d - r) + 1 by omega, pow_succ']
  rw [hpow, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul]
  ring

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  rfl

private theorem coeff_zero_charmatrix_mul_adjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (i j : Fin m) :
    -∑ r ∈ Finset.range m, M.charpoly.coeff (m - r) * (M ^ (m - r)) i j =
      M.charpoly.coeff 0 * (1 : Matrix (Fin m) (Fin m) K) i j := by
  nontriviality K
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
    have hdeg : M.charpoly.natDegree = m' + 1 := by
      simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
    have hCH : ∑ t ∈ Finset.range (m' + 2), M.charpoly.coeff t * (M ^ t) i j = 0 := by
      have hae := M.aeval_self_charpoly
      rw [Polynomial.aeval_eq_sum_range' (n := m' + 2) (by omega)] at hae
      have hij := congrFun (congrFun hae i) j
      simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] using hij
    rw [Finset.sum_range_succ'] at hCH
    have hrev : ∑ r ∈ Finset.range (m' + 1),
        M.charpoly.coeff (m' + 1 - r) * (M ^ (m' + 1 - r)) i j =
        ∑ k ∈ Finset.range (m' + 1), M.charpoly.coeff (k + 1) * (M ^ (k + 1)) i j := by
      refine Finset.sum_bij (fun r _ => m' - r) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro r₁ hr₁ r₂ hr₂ h
        have := Finset.mem_range.mp hr₁
        have := Finset.mem_range.mp hr₂
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨m' - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        rw [show m' + 1 - r = (m' - r) + 1 by omega]
    rw [hrev, neg_eq_iff_add_eq_zero]
    simpa only [pow_zero] using hCH

private theorem sum_range_ite_eq_sub {α : Type*} [AddCommMonoid α]
    {m a t : ℕ} (f : ℕ → α) (h1 : t ≤ a) (h2 : a - t < m) (huniq : 0 < t ∨ a + 1 = m) :
    (∑ d ∈ Finset.range m, if t = a - d then f d else 0) = f (a - t) := by
  rw [Finset.sum_eq_single (a - t)]
  · exact ite_eq_left (by omega)
  · intro d hd hne
    have := Finset.mem_range.mp hd
    exact ite_eq_right (by omega)
  · intro h
    exact absurd (Finset.mem_range.mpr h2) h

private theorem charmatrix_mul_charmatrixAdjugateSeries {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    M.charmatrix * charmatrixAdjugateSeries M = M.charpoly • (1 : Matrix (Fin m) (Fin m) K[X]) := by
  nontriviality K
  set q := fun r : ℕ => M.charpoly.coeff (m - r)
  have hdeg : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  refine Matrix.ext fun i j => ?_
  have hLHS : (M.charmatrix * charmatrixAdjugateSeries M) i j =
      X * charmatrixAdjugateSeries M i j - ((M.map C) * charmatrixAdjugateSeries M) i j := by
    have hch : M.charmatrix = scalar (Fin m) X - M.map C := rfl
    rw [hch, Matrix.sub_mul, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
  rw [hLHS, map_mul_charmatrixAdjugateSeries, Matrix.smul_apply, smul_eq_mul]
  ext t
  rw [Polynomial.coeff_sub]
  dsimp only [charmatrixAdjugateSeries, Matrix.of_apply]
  rw [Finset.mul_sum, coeff_finset_sum, coeff_finset_sum]
  have hXB : ∑ d ∈ Finset.range m,
      (X * (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d))).coeff t =
      ∑ d ∈ Finset.range m,
        if t = m - d then ∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < m := Finset.mem_range.mp hd
    have hterm : X * (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) *
        X ^ (m - 1 - d)) =
        C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d - r)) i j) * X ^ (m - d) := by
      rw [show m - d = (m - 1 - d) + 1 by omega, pow_succ']
      ring
    rw [hterm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hMBc : ∑ d ∈ Finset.range m,
      (C (∑ r ∈ Finset.range (d + 1), q r * (M ^ (d + 1 - r)) i j) *
        X ^ (m - 1 - d)).coeff t =
      ∑ d ∈ Finset.range m,
        if t = m - 1 - d then ∑ r ∈ Finset.range (d + 1), q r * (M ^ (d + 1 - r)) i j else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hone_rhs : (M.charpoly * (1 : Matrix (Fin m) (Fin m) K[X]) i j).coeff t =
      M.charpoly.coeff t * (1 : Matrix (Fin m) (Fin m) K) i j := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [hXB, hMBc, hone_rhs]
  by_cases ht_gt : m < t
  · rw [Finset.sum_eq_zero fun d _ => ite_eq_right (by omega),
      Finset.sum_eq_zero fun d _ => ite_eq_right (by omega), sub_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · by_cases ht_eq : t = m
    · subst ht_eq
      cases t with
      | zero => exact Fin.elim0 i
      | succ m' =>
        rw [sum_range_ite_eq_sub _ le_rfl (by omega) (.inl (Nat.succ_pos _)),
          Finset.sum_eq_zero fun d _ => ite_eq_right (by omega), sub_zero]
        simp only [Nat.sub_self, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, pow_zero, q]
    · by_cases ht0 : t = 0
      · subst ht0
        cases m with
        | zero => exact Fin.elim0 i
        | succ m' =>
          rw [Finset.sum_eq_zero fun d hd => by
                have := Finset.mem_range.mp hd
                exact ite_eq_right (by omega),
            Nat.add_sub_cancel,
            sum_range_ite_eq_sub (a := m') _ (Nat.zero_le _) (by omega) (.inr rfl),
            zero_sub]
          simpa only [Nat.sub_zero] using coeff_zero_charmatrix_mul_adjugateSeries M i j
      · rw [sum_range_ite_eq_sub _ (by omega) (by omega) (.inl (by omega)),
          sum_range_ite_eq_sub (a := m - 1) _ (by omega) (by omega) (.inl (by omega)),
          show m - 1 - t + 1 = m - t by omega, Finset.sum_range_succ, add_sub_cancel_left,
          Nat.sub_self, pow_zero]
        simp only [q, show m - (m - t) = t by omega]

/-- Explicit power-series expansion of `adjugate (charmatrix M)` via Cayley–Hamilton:
`adj(X·I - M) = ∑_{d < m} (∑_{r ≤ d} q_r M^{d - r}) X^{m - 1 - d}`, where `q_r = coeff (m - r)`. -/
private theorem adjugate_charmatrix_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    M.charmatrix.adjugate = charmatrixAdjugateSeries M := by
  have hsmul : M.charpoly • charmatrixAdjugateSeries M = M.charpoly • M.charmatrix.adjugate := by
    calc M.charpoly • charmatrixAdjugateSeries M
        = (M.charpoly • (1 : Matrix (Fin m) (Fin m) K[X])) * charmatrixAdjugateSeries M := by
          rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (M.charmatrix.adjugate * M.charmatrix) * charmatrixAdjugateSeries M := by
          rw [Matrix.adjugate_mul]
          rfl
      _ = M.charmatrix.adjugate * (M.charmatrix * charmatrixAdjugateSeries M) := Matrix.mul_assoc ..
      _ = M.charmatrix.adjugate * (M.charpoly • 1) := by
          rw [charmatrix_mul_charmatrixAdjugateSeries]
      _ = M.charpoly • M.charmatrix.adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  exact (eq_of_monic_smul_eq M.charpoly_monic hsmul).symm

/-- **Samuelson block characteristic-polynomial identity** over any commutative ring `K`:
for `A : Matrix (Fin (m + 1)) (Fin (m + 1)) K` with `M = A.submatrix Fin.succ Fin.succ`,
`A.charpoly = (X - C (A 0 0)) * M.charpoly` minus the `R · adj(X·I - M) · S` bilinear sum. -/
private theorem charpoly_block_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly = (X - C (A 0 0)) * M.charpoly -
      ∑ k : Fin m, ∑ j : Fin m,
        C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
  intro M
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have he0 : e (Sum.inl 0) = 0 := by
    ext
    simp [e]
  have hes : ∀ j : Fin m, e (Sum.inr j) = j.succ := fun j => by
    ext
    simp [e]
  let A' : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K := A.submatrix e e
  have hchar_eq : A'.charpoly = A.charpoly := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hch : A'.charmatrix = A.charmatrix.submatrix e e := by
      refine Matrix.ext fun a b => ?_
      rcases a with a | a <;> rcases b with b | b
      · fin_cases a
        fin_cases b
        simp [A', Matrix.charmatrix]
      · fin_cases a
        simp [A', Matrix.charmatrix, he0, hes, Matrix.diagonal, (Fin.succ_ne_zero _).symm]
      · fin_cases b
        simp [A', Matrix.charmatrix, he0, hes, Matrix.diagonal, Fin.succ_ne_zero]
      · simp [A', Matrix.charmatrix, hes, Matrix.diagonal]
    rw [hch]
    exact Matrix.det_reindex_self e.symm A.charmatrix
  rw [← hchar_eq]
  let R : Matrix (Fin 1) (Fin m) K[X] := Matrix.of fun _ j => C (A 0 j.succ)
  let S : Matrix (Fin m) (Fin 1) K[X] := Matrix.of fun i _ => C (A i.succ 0)
  let D₁₁ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.of fun _ _ => X - C (A 0 0)
  have hA'ch : A'.charmatrix = Matrix.fromBlocks D₁₁ (-R) (-S) M.charmatrix := by
    refine Matrix.ext fun a b => ?_
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a
      fin_cases b
      simp [A', D₁₁, Matrix.charmatrix, he0]
    · fin_cases a
      simp [A', R, Matrix.charmatrix, he0, hes]
    · fin_cases b
      simp [A', S, Matrix.charmatrix, he0, hes]
    · simp [A', M, Matrix.charmatrix, hes, Matrix.diagonal]
  let L₁₁ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.of fun _ _ => M.charpoly
  let L₁₂ : Matrix (Fin 1) (Fin m) K[X] := R * M.charmatrix.adjugate
  let L : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) K[X] := Matrix.fromBlocks L₁₁ L₁₂ 0 1
  have hdetL : L.det = M.charpoly := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_one]
    rfl
  have h12_zero : L₁₁ * (-R) + L₁₂ * M.charmatrix = 0 := by
    rw [Matrix.mul_neg]
    have h1 : L₁₁ * R = M.charpoly • R := by
      ext i j
      fin_cases i
      simp [L₁₁, Matrix.mul_apply]
    have h2 : L₁₂ * M.charmatrix = M.charpoly • R := by
      dsimp only [L₁₂]
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      rfl
    rw [h1, h2, neg_add_cancel]
  have hprod : L * A'.charmatrix =
      Matrix.fromBlocks (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 (-S) M.charmatrix := by
    rw [hA'ch, Matrix.fromBlocks_multiply, h12_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.zero_mul, Matrix.one_mul, zero_add, zero_add]
  have hdet_prod : (L * A'.charmatrix).det = (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 * M.charpoly := by
    rw [hprod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
    rfl
  rw [Matrix.det_mul, hdetL] at hdet_prod
  have h11_val : (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 =
      (X - C (A 0 0)) * M.charpoly -
        ∑ k : Fin m, ∑ j : Fin m,
          C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      L₁₁, L₁₂, D₁₁, R, S, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, sub_eq_add_neg, Finset.sum_mul]
    rw [mul_comm M.charpoly, Finset.sum_comm]
  rw [h11_val, mul_comm _ M.charpoly] at hdet_prod
  exact M.charpoly_monic.isRegular.left hdet_prod

private theorem coeff_X_sub_C_mul_of_natDegree {m : ℕ} (a : K) {p : K[X]}
    (hp : p.natDegree = m) {i : ℕ} (hi : i ≤ m + 1) :
    ((X - C a) * p).coeff (m + 1 - i) =
      (if i ≤ m then p.coeff (m - i) else 0) +
      (if 1 ≤ i then (-a) * p.coeff (m - (i - 1)) else 0) := by
  have hcoeff_X_mul (k : ℕ) : (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
    cases k <;> simp
  rw [sub_mul, Polynomial.coeff_sub, hcoeff_X_mul, Polynomial.coeff_C_mul]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.zero_le, show ¬ (1 : ℕ) ≤ 0 by decide, add_zero]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 1 by omega),
      mul_zero, sub_zero]
  · by_cases him : i ≤ m
    · rw [ite_eq_right (by omega : m + 1 - i ≠ 0), show m + 1 - i - 1 = m - i by omega,
        show m + 1 - i = m - (i - 1) by omega, ite_eq_left him, ite_eq_left (by omega : 1 ≤ i)]
      ring
    · have hieq : i = m + 1 := by omega
      subst hieq
      simp only [Nat.sub_self, ↓reduceIte, show ¬ m + 1 ≤ m by omega,
        show 1 ≤ m + 1 by omega, Nat.add_sub_cancel, zero_add]
      ring

private theorem coeff_bilinear_adjugateSeries {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : ℕ) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    (∑ k : Fin m, ∑ j : Fin m,
        C (A 0 k.succ) * charmatrixAdjugateSeries M k j * C (A j.succ 0)).coeff (m + 1 - i) =
      ∑ d ∈ Finset.range m,
        if m + 1 - i = m - 1 - d then
          ∑ r ∈ Finset.range (d + 1),
            (∑ k : Fin m, ∑ j : Fin m, A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0) *
              M.charpoly.coeff (m - r)
        else 0 := by
  intro M
  simp only [coeff_finset_sum, charmatrixAdjugateSeries, Matrix.of_apply]
  have hterm (k j : Fin m) :
      (C (A 0 k.succ) *
          (∑ d ∈ Finset.range m,
            C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
              X ^ (m - 1 - d)) *
          C (A j.succ 0)).coeff (m + 1 - i) =
        ∑ d ∈ Finset.range m,
          if m + 1 - i = m - 1 - d then
            ∑ r ∈ Finset.range (d + 1),
              A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0 * M.charpoly.coeff (m - r)
          else 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hre : C (A 0 k.succ) *
        (C (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
          X ^ (m - 1 - d)) * C (A j.succ 0) =
        C (A 0 k.succ *
          (∑ r ∈ Finset.range (d + 1), M.charpoly.coeff (m - r) * (M ^ (d - r)) k j) *
          A j.succ 0) * X ^ (m - 1 - d) := by
      simp only [map_mul]
      ring
    rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdeq : m + 1 - i = m - 1 - d
  · simp only [hdeq, ↓reduceIte]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm
  · simp only [hdeq, ↓reduceIte, Finset.sum_const_zero]

/-- **Samuelson's recurrence on characteristic polynomial coefficients**: for
`A : Matrix (Fin (m + 1)) (Fin (m + 1)) K` with trailing submatrix
`M = A.submatrix Fin.succ Fin.succ`, every coefficient `A.charpoly.coeff (m + 1 - i)` (`i ≤ m + 1`)
is the convolution of `berkowitzCoeff A 0` with the coefficients of `M.charpoly`. -/
private theorem samuelson_charpoly_coeff {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {i : ℕ} (hi : i ≤ m + 1) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly.coeff (m + 1 - i) =
      ∑ j ∈ Finset.range (min (i + 1) (m + 1)),
        berkowitzCoeff A 0 (i - j) * M.charpoly.coeff (m - j) := by
  nontriviality K
  intro M
  have hdegM : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  have hsub_eq : trailingSubMat A 0 = M := by
    refine Matrix.ext fun a b => ?_
    simp only [trailingSubMat, Matrix.of_apply, M]
    congr 1 <;> ext <;> simp [Fin.succ, Nat.add_comm]
  have hblock := charpoly_block_eq A
  dsimp only at hblock
  rw [hblock, adjugate_charmatrix_eq M, Polynomial.coeff_sub,
    coeff_X_sub_C_mul_of_natDegree (A 0 0) hdegM hi, coeff_bilinear_adjugateSeries A i]
  have hsecond : (∑ d ∈ Finset.range m,
      if m + 1 - i = m - 1 - d then
        ∑ r ∈ Finset.range (d + 1),
          (∑ k : Fin m, ∑ j : Fin m, A 0 k.succ * (M ^ (d - r)) k j * A j.succ 0) *
            M.charpoly.coeff (m - r)
      else 0) =
      if 2 ≤ i then
        -∑ r ∈ Finset.range (i - 1), berkowitzCoeff A 0 (i - r) * M.charpoly.coeff (m - r)
      else 0 := by
    by_cases hi2 : 2 ≤ i
    · rw [ite_eq_left hi2, Finset.sum_eq_single (i - 2)]
      · rw [ite_eq_left (by omega : m + 1 - i = m - 1 - (i - 2)),
          show i - 2 + 1 = i - 1 by omega, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : r < i - 1 := Finset.mem_range.mp hr
        rw [show i - r = (i - 2 - r) + 2 by omega, berkowitzCoeff, neg_mul, neg_neg]
        congr 1
        simp only [hsub_eq]
        have hfi (x : Fin m) :
            (⟨(0 : Fin (m + 1)).val + 1 + x.val, by simp only [Fin.val_zero]; omega⟩ :
              Fin (m + 1)) = x.succ := by
          ext
          simp [Fin.succ, Nat.add_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hfi a, hfi b]
        rfl
      · intro d hd hne
        exact ite_eq_right (by have := Finset.mem_range.mp hd; omega)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right hi2]
      exact Finset.sum_eq_zero fun d hd =>
        ite_eq_right (by have := Finset.mem_range.mp hd; omega)
  rw [hsecond]
  by_cases hi0 : i = 0
  · subst hi0
    simp [berkowitzCoeff]
  · by_cases hi1 : i = 1
    · subst hi1
      cases m with
      | zero => simp [berkowitzCoeff]
      | succ m' =>
        rw [show min (1 + 1) (m' + 1 + 1) = 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [show 1 ≤ m' + 1 by omega, le_rfl, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte,
          Nat.sub_self, Nat.sub_zero, berkowitzCoeff, one_mul, sub_zero, add_comm]
    · have hi2 : 2 ≤ i := by omega
      simp only [hi2, show 1 ≤ i by omega, ↓reduceIte, sub_neg_eq_add]
      by_cases him : i ≤ m
      · rw [ite_eq_left him, Nat.min_eq_left (by omega : i + 1 ≤ m + 1),
          show i + 1 = (i - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show i - 1 + 1 = i by omega, Nat.sub_self, show i - (i - 1) = 1 by omega,
          berkowitzCoeff, one_mul]
        ring
      · have hieq : i = m + 1 := by omega
        subst hieq
        rw [ite_eq_right (by omega : ¬ m + 1 ≤ m),
          Nat.min_eq_right (by omega : m + 1 ≤ m + 1 + 1)]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, show m + 1 - m = 1 by omega, berkowitzCoeff, zero_add]
        ring

private theorem berkowitzCoeff_succ_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (k : Fin m) (d : ℕ) :
    berkowitzCoeff A k.succ d = berkowitzCoeff (A.submatrix Fin.succ Fin.succ) k d := by
  let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
  match d with
  | 0 => rfl
  | 1 => rfl
  | r + 2 =>
    dsimp only [berkowitzCoeff]
    have hdim : m + 1 - 1 - k.succ.val = m - 1 - k.val := by
      simp only [Fin.val_succ]
      omega
    have hsub : trailingSubMat A k.succ =
        (trailingSubMat M k).submatrix (finCongr hdim) (finCongr hdim) := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubMat, Matrix.of_apply, Matrix.submatrix_apply, finCongr_apply, M]
      congr 1 <;> ext <;> simp [Fin.succ] <;> omega
    have hpow : (trailingSubMat A k.succ) ^ r =
        ((trailingSubMat M k) ^ r).submatrix (finCongr hdim) (finCongr hdim) := by
      rw [hsub]
      clear hsub
      induction r with
      | zero =>
        refine Matrix.ext fun a b => ?_
        simp [Matrix.one_apply]
      | succ r ihr =>
        rw [pow_succ, pow_succ, ihr]
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl
    congr 1
    have hidx (x : Fin (m + 1 - 1 - k.succ.val)) :
        (⟨k.succ.val + 1 + x.val, by omega⟩ : Fin (m + 1)) =
          (⟨k.val + 1 + (finCongr hdim x).val, by omega⟩ : Fin m).succ := by
      ext
      simp [Fin.succ]
      omega
    refine Fintype.sum_equiv (finCongr hdim) _ _ fun a =>
      Fintype.sum_equiv (finCongr hdim) _ _ fun b => ?_
    rw [hpow]
    simp only [Matrix.submatrix_apply, M, hidx a, hidx b]

private def padZeroMat {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  Matrix.of fun r c =>
    if hr : r.val < m + 1 then
      if hc : c.val < m + 1 then X ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else 0

private theorem padZeroMat_mul {m : ℕ} (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    padZeroMat (X * Y) = padZeroMat X * padZeroMat Y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r.val < m + 1
  · by_cases hc : c.val < m + 1
    · simp only [padZeroMat, Matrix.of_apply, hr, hc, ↓reduceDIte, Matrix.mul_apply]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl (m + 1)), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.val_castSucc, dite_eq_left k.isLt, dite_eq_left k.isLt]
    · simp only [padZeroMat, Matrix.of_apply, hr, hc, ↓reduceDIte, Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      split_ifs <;> simp
  · simp only [padZeroMat, Matrix.of_apply, hr, ↓reduceDIte, Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm

private theorem padZeroMat_prod {m : ℕ} (L : List (Matrix (Fin (m + 1)) (Fin (m + 1)) K))
    (hL : L ≠ []) :
    (L.map padZeroMat).prod = padZeroMat L.prod := by
  induction L with
  | nil => exact absurd rfl hL
  | cons X xs ihL =>
    cases xs with
    | nil => simp
    | cons Y ys =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ihL (List.cons_ne_nil _ _),
        ← padZeroMat_mul]

private theorem berkowitzMatrix_succ_eq_padZeroMat {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin m) :
    berkowitzMatrix A k.succ = padZeroMat (berkowitzMatrix (A.submatrix Fin.succ Fin.succ) k) := by
  refine Matrix.ext fun r c => ?_
  simp only [berkowitzMatrix, padZeroMat, Matrix.of_apply]
  by_cases hr : r.val < m + 1
  · by_cases hc : c.val < m + 1
    · simp only [hr, hc, ↓reduceDIte]
      rw [show m + 1 - k.succ.val = m - k.val by simp [Fin.val_succ]]
      split_ifs with h
      · exact berkowitzCoeff_succ_eq A k (r.val - c.val)
      · rfl
    · simp only [hr, hc, ↓reduceDIte]
      rw [ite_eq_right (by simp [Fin.val_succ]; omega)]
  · simp only [hr, ↓reduceDIte]
    rw [ite_eq_right (by simp [Fin.val_succ]; omega)]

/-- **Full Berkowitz Toeplitz product theorem**: for every `n × n` matrix `A` over a commutative
ring `K`, column `0` of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` holds the coefficients of
`A.charpoly` in descending degree order (`i ↦ A.charpoly.coeff (n - i)`). -/
theorem berkowitz_prod_apply_zero {n : ℕ} :
    ∀ (A : Matrix (Fin n) (Fin n) K) (i : Fin (n + 1)),
      ((List.ofFn (berkowitzMatrix A)).prod) i 0 = (Matrix.charpoly A).coeff (n - i.val) := by
  induction n with
  | zero =>
    intro A i
    fin_cases i
    simp
  | succ m ih =>
    intro A i
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    rw [List.ofFn_succ, List.prod_cons]
    have hmap : List.ofFn (fun k : Fin m => berkowitzMatrix A k.succ) =
        (List.ofFn (berkowitzMatrix M)).map padZeroMat := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun k => berkowitzMatrix_succ_eq_padZeroMat A k)
    rw [hmap]
    cases m with
    | zero =>
      simp only [List.ofFn_zero, List.map_nil, List.prod_nil, Matrix.mul_one]
      have hsam := samuelson_charpoly_coeff A (i := i.val) (by omega)
      have hM1 : (A.submatrix Fin.succ Fin.succ).charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      simp only [Nat.min_eq_right (by omega : 1 ≤ i.val + 1), Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero, hM1, AddMonoidAlgebra.coeff_one_zero, mul_one] at hsam
      rw [hsam]
      simp only [berkowitzMatrix, Matrix.of_apply, Fin.val_zero, Nat.sub_zero, Nat.zero_le,
        show 0 < 1 by decide, and_true, show i.val ≤ 1 by omega, ↓reduceIte]
    | succ m' =>
      rw [padZeroMat_prod _ (by simp [List.ofFn_succ]), Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [padZeroMat, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero,
        add_zero, Fin.val_castSucc, Fin.is_lt, Fin.val_zero, Nat.zero_lt_succ]
      let term (j : ℕ) : K :=
        if h : j < m' + 2 then
          berkowitzMatrix A 0 i ⟨j, by omega⟩ *
            ((List.ofFn (berkowitzMatrix M)).prod) ⟨j, h⟩ 0
        else 0
      have hrange : ∑ j : Fin (m' + 2),
          berkowitzMatrix A 0 i j.castSucc * ((List.ofFn (berkowitzMatrix M)).prod) j 0 =
          ∑ j ∈ Finset.range (m' + 2), term j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [term, j.isLt, ↓reduceDIte]; rfl
      have hsplit : ∑ j ∈ Finset.range (m' + 2), term j =
          ∑ j ∈ Finset.range (min (i.val + 1) (m' + 2)), term j +
            ∑ k ∈ Finset.range (m' + 2 - min (i.val + 1) (m' + 2)),
              term (min (i.val + 1) (m' + 2) + k) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le (Nat.min_le_right _ _)]
      have htail : ∑ k ∈ Finset.range (m' + 2 - min (i.val + 1) (m' + 2)),
          term (min (i.val + 1) (m' + 2) + k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [term]
        split_ifs with h
        · rw [berkowitzMatrix, Matrix.of_apply,
            ite_eq_right (by simp only [Fin.val_zero]; omega), zero_mul]
        · rfl
      have hsum : ∑ j : Fin (m' + 2),
          berkowitzMatrix A 0 i j.castSucc * ((List.ofFn (berkowitzMatrix M)).prod) j 0 =
          ∑ j ∈ Finset.range (min (i.val + 1) (m' + 2)),
            berkowitzCoeff A 0 (i.val - j) * M.charpoly.coeff (m' + 1 - j) := by
        rw [hrange, hsplit, htail, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hjm : j < m' + 2 := by omega
        have hji : j ≤ i.val := by omega
        dsimp only [term]
        rw [dite_eq_left hjm, ih M ⟨j, hjm⟩]
        simp only [berkowitzMatrix, Matrix.of_apply, Fin.val_zero, Nat.sub_zero,
          hji, hjm, show i.val ≤ m' + 2 by omega, and_self, ↓reduceIte]
      exact hsum.trans (samuelson_charpoly_coeff A (i := i.val) (by omega)).symm

/-- **Berkowitz (1984) Toeplitz Determinant Theorem** [Berkowitz1984]: over any commutative ring
`K`, the `(n, 0)` entry of `∏_{k = 0}^{n - 1} berkowitzMatrix A k` equals `(-1) ^ n * A.det`. -/
theorem berkowitz_prod_eq_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ((List.ofFn (berkowitzMatrix A)).prod) ⟨n, Nat.lt_succ_self n⟩ 0 = (-1 : K) ^ n * A.det := by
  rw [berkowitz_prod_apply_zero, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    ← mul_assoc, ← mul_pow]
  simp

end Algebra

/-! ### Part 2: Hadamard/Leibniz Bounds & Exact Two's-Complement `ZMod (2 ^ W)` Arithmetic -/

section BoundsAndTwoComplement

/-- **Leibniz entry bound on integer determinants**: if `|A i j| ≤ M` for all `i, j`, then
`|A.det| ≤ (n * M) ^ n`. -/
theorem abs_det_le_pow_of_entries_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {M : ℕ}
    (hA : ∀ i j, |A i j| ≤ M) : |A.det| ≤ (n * M : ℤ) ^ n := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (M : ℤ) ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hprod_le : ∀ s : Finset (Fin n), ∏ i ∈ s, |A (σ i) i| ≤ (M : ℤ) ^ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
              (Nat.cast_nonneg M)
        simpa only [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
    _ = (n.factorial : ℤ) * (M : ℤ) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (n : ℤ) ^ n * (M : ℤ) ^ n := by
        have hfac : (n.factorial : ℤ) ≤ (n : ℤ) ^ n := by
          exact_mod_cast Nat.factorial_le_pow n
        exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (Nat.cast_nonneg M) n)
    _ = (n * M : ℤ) ^ n := (mul_pow (n : ℤ) (M : ℤ) n).symm

/-- Exact two's-complement bit-width sufficient to hold `A.det` for every `n × n` matrix with
`b`-bit signed entries (`|A i j| ≤ 2 ^ b`): `W = n * (b + Nat.size (n + 1)) + 2`. -/
@[expose] def detWordWidth (n b : ℕ) : ℕ :=
  n * (b + Nat.size (n + 1)) + 2

/-- `detWordWidth n b ≥ 2` for all `n, b`. -/
theorem two_le_detWordWidth (n b : ℕ) : 2 ≤ detWordWidth n b := by
  dsimp only [detWordWidth]; omega

/-- For `1 ≤ n`, `b + 1 ≤ detWordWidth n b`. -/
theorem succ_le_detWordWidth {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : b + 1 ≤ detWordWidth n b := by
  dsimp only [detWordWidth]
  have hsz : 1 ≤ Nat.size (n + 1) := Nat.size_pos.mpr (Nat.succ_pos n)
  nlinarith

/-- For every `n × n` integer matrix with `|A i j| ≤ 2 ^ b`,
`|A.det| < 2 ^ (detWordWidth n b - 1)`. -/
theorem abs_det_lt_two_pow_detWordWidth {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ (2 ^ b : ℕ)) :
    |A.det| < (2 : ℤ) ^ (detWordWidth n b - 1) := by
  have hle := abs_det_le_pow_of_entries_le hA
  have hnat : (n * 2 ^ b) ^ n < 2 ^ (detWordWidth n b - 1) := by
    have : n ≤ n + 1 := Nat.le_succ n
    have : ((n + 1).size + b) * n = n * (b + (n + 1).size) := by ring
    dsimp only [detWordWidth]
    nat_log
  exact hle.trans_lt (by exact_mod_cast hnat)

/-- Signed two's-complement integer value of a `W`-bit little-endian function `f : ℕ → Bool`
(bit `W - 1` has weight `-2 ^ (W - 1)`). -/
@[expose] def signedVal (f : ℕ → Bool) (W : ℕ) : ℤ :=
  if W = 0 then 0
  else if f (W - 1) then ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ) - (2 : ℤ) ^ W
  else ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ)

private def wordSum (f : ℕ → Bool) (W : ℕ) : ℕ :=
  ∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l

private theorem wordSum_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    wordSum f W = wordSum g W :=
  Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.mp hl)]

private theorem wordSum_false (W : ℕ) : wordSum (fun _ => false) W = 0 := by
  simp [wordSum]

private theorem wordSum_one_at_zero {W : ℕ} (hW : 1 ≤ W) :
    wordSum (fun l => decide (l = 0)) W = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [show 1 + m = m + 1 by omega, wordSum, Finset.sum_range_succ']
  simp

private theorem wordSum_lt (f : ℕ → Bool) (W : ℕ) : wordSum f W < 2 ^ W := by
  induction W with
  | zero => simp [wordSum]
  | succ W ih =>
    rw [wordSum, Finset.sum_range_succ, pow_succ']
    change wordSum f W + (f W).toNat * 2 ^ W < 2 * 2 ^ W
    cases f W <;> simp <;> omega

private theorem wordSum_eq_equivFin {W : ℕ} (v : BitString W) :
    wordSum (fun l => if hl : l < W then v ⟨l, hl⟩ else false) W =
      (BitString.equivFin W v : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, wordSum,
    ← Fin.sum_univ_eq_sum_range (fun l => (if hl : l < W then v ⟨l, hl⟩ else false).toNat * 2 ^ l)]
  exact Finset.sum_congr rfl fun i _ => by simp

private theorem signedVal_eq_wordSum (f : ℕ → Bool) (W : ℕ) :
    signedVal f W =
      if W = 0 then 0
      else if f (W - 1) then (wordSum f W : ℤ) - (2 : ℤ) ^ W
      else (wordSum f W : ℤ) := rfl

/-- Signed two's-complement integer value of a `BitString W`. -/
@[expose] def twoComplementVal {W : ℕ} (v : BitString W) : ℤ :=
  signedVal (fun l => if hl : l < W then v ⟨l, hl⟩ else false) W

private theorem signedVal_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    signedVal f W = signedVal g W := by
  rw [signedVal_eq_wordSum, signedVal_eq_wordSum]
  by_cases hW : W = 0
  · rw [ite_eq_left hW, ite_eq_left hW]
  · rw [ite_eq_right hW, ite_eq_right hW, h (W - 1) (by omega), wordSum_congr h]

private theorem signedVal_bounds (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    -((2 : ℤ) ^ (W - 1)) ≤ signedVal f W ∧ signedVal f W < (2 : ℤ) ^ (W - 1) := by
  have hsplit : wordSum f W = wordSum f (W - 1) + (f (W - 1)).toNat * 2 ^ (W - 1) := by
    conv_lhs => rw [wordSum, show W = (W - 1) + 1 by omega, Finset.sum_range_succ]
    rfl
  have hlt : wordSum f (W - 1) < 2 ^ (W - 1) := wordSum_lt f (W - 1)
  have hltZ : (wordSum f (W - 1) : ℤ) < (2 : ℤ) ^ (W - 1) := by exact_mod_cast hlt
  have hpow : (2 : ℤ) ^ W = 2 * (2 : ℤ) ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  cases hf : f (W - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, hsplit, hf, Bool.toNat_false, zero_mul, Nat.add_zero]
    omega
  · simp only [↓reduceIte, hsplit, hf, Bool.toNat_true, one_mul, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, hpow]
    omega

private theorem signedVal_zmod_eq (f : ℕ → Bool) (W : ℕ) :
    (signedVal f W : ZMod (2 ^ W)) = (wordSum f W : ZMod (2 ^ W)) := by
  rw [signedVal_eq_wordSum]
  by_cases hW : W = 0
  · subst hW; simp [wordSum]
  · rw [ite_eq_right hW]
    split_ifs
    · push_cast
      have h0 : ((2 : ZMod (2 ^ W)) ^ W) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ W)
      rw [h0, sub_zero]
    · simp

/-- **Exact two's-complement recovery from `ZMod (2 ^ W)`**: if `|z| < 2 ^ (W - 1)` and
`wordSum f W ≡ z (mod 2 ^ W)`, then `signedVal f W = z`. -/
private theorem signedVal_eq_of_zmod_eq {f : ℕ → Bool} {W : ℕ} {z : ℤ} (hW : 1 ≤ W)
    (hz : |z| < (2 : ℤ) ^ (W - 1))
    (hmod : (wordSum f W : ZMod (2 ^ W)) = (z : ZMod (2 ^ W))) :
    signedVal f W = z := by
  have heq : (signedVal f W : ZMod (2 ^ W)) = (z : ZMod (2 ^ W)) :=
    (signedVal_zmod_eq f W).trans hmod
  have hdvd : ((2 ^ W : ℕ) : ℤ) ∣ (z - signedVal f W) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (signedVal f W) z (2 ^ W)).mp heq
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨hlo, hhi⟩ := signedVal_bounds f hW
  have hzlo : -(2 : ℤ) ^ (W - 1) < z := (abs_lt.mp hz).1
  have hzhi : z < (2 : ℤ) ^ (W - 1) := (abs_lt.mp hz).2
  have hpow : ((2 ^ W : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (W - 1) := by
    push_cast
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
  rw [hpow] at hk
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (W - 1) := by positivity
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

/-- Sign-extending a `(b + 1)`-bit two's-complement word `x` to `W ≥ b + 1` bits preserves its value
in `ZMod (2 ^ W)`. -/
private theorem wordSum_signExt_zmod (x : ℕ → Bool) {b W : ℕ} (hbW : b + 1 ≤ W) :
    (wordSum (fun l => x (min l b)) W : ZMod (2 ^ W)) =
      (signedVal x (b + 1) : ZMod (2 ^ W)) := by
  have hsplit : wordSum (fun l => x (min l b)) W =
      wordSum x b + (x b).toNat * (2 ^ W - 2 ^ b) := by
    have h1 : wordSum (fun l => x (min l b)) W =
        wordSum (fun l => x (min l b)) b +
          ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k) := by
      conv_lhs => rw [wordSum, show W = b + (W - b) by omega, Finset.sum_range_add]
      rfl
    have hlo : wordSum (fun l => x (min l b)) b = wordSum x b :=
      wordSum_congr fun l hl => by rw [Nat.min_eq_left hl.le]
    have hhi : ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k) =
        (x b).toNat * (2 ^ W - 2 ^ b) := by
      have hpow_sum : ∀ m, ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ']
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
      calc ∑ k ∈ Finset.range (W - b), (x (min (b + k) b)).toNat * 2 ^ (b + k)
          = ∑ k ∈ Finset.range (W - b), ((x b).toNat * 2 ^ b) * 2 ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.min_eq_right (Nat.le_add_right b k), pow_add]
            ring
        _ = ((x b).toNat * 2 ^ b) * ∑ k ∈ Finset.range (W - b), 2 ^ k := (Finset.mul_sum ..).symm
        _ = (x b).toNat * (2 ^ b * (2 ^ (W - b) - 1)) := by rw [hpow_sum]; ring
        _ = (x b).toNat * (2 ^ W - 2 ^ b) := by
            congr 1
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show b + (W - b) = W by omega]
    rw [h1, hlo, hhi]
  have hval_b1 : wordSum x (b + 1) = wordSum x b + (x b).toNat * 2 ^ b := by
    rw [wordSum, Finset.sum_range_succ]; rfl
  have hpow_le : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  rw [signedVal_eq_wordSum, ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel, hsplit]
  cases hx : x b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, Nat.add_zero, hval_b1,
      hx, Int.cast_natCast]
  · simp only [↓reduceIte, Bool.toNat_true, one_mul, hval_b1, hx]
    have heqZ : ((wordSum x b + (2 ^ W - 2 ^ b) : ℕ) : ℤ) =
        ((wordSum x b + 2 ^ b : ℕ) : ℤ) - (2 : ℤ) ^ (b + 1) + (2 : ℤ) ^ W := by
      have hsub : ((2 ^ W - 2 ^ b : ℕ) : ℤ) = (2 : ℤ) ^ W - (2 : ℤ) ^ b := by
        rw [Nat.cast_sub hpow_le]; push_cast; rfl
      rw [Nat.cast_add, hsub, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℤ) ^ (b + 1) = 2 * (2 : ℤ) ^ b := by rw [pow_succ']
      linarith
    have h0 : ((2 : ZMod (2 ^ W)) ^ W) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ W)
    have hcast := congrArg (Int.cast (R := ZMod (2 ^ W))) heqZ
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      h0, add_zero] using hcast

/-- Signed `W`-bit zero test: `signedVal f W = 0 ↔ ∀ l < W, f l = false` when `1 ≤ W`. -/
private theorem signedVal_eq_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W = 0 ↔ ∀ l < W, f l = false := by
  have hlt : wordSum f W < 2 ^ W := wordSum_lt f W
  have hltZ : (wordSum f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
  have hw0 : wordSum f W = 0 ↔ ∀ l < W, f l = false := by
    rw [wordSum, Finset.sum_eq_zero_iff]
    constructor
    · intro h l hl
      have := h l (Finset.mem_range.mpr hl)
      have hpow : 2 ^ l ≠ 0 := pow_ne_zero l two_ne_zero
      have hb : (f l).toNat = 0 := (Nat.mul_eq_zero.mp this).resolve_right hpow
      cases hf : f l <;> simp [hf] at hb ⊢
    · intro h l hl
      rw [h l (Finset.mem_range.mp hl), Bool.toNat_false, zero_mul]
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  constructor
  · intro hs
    by_cases htop : f (W - 1) = true
    · rw [ite_eq_left htop] at hs
      omega
    · have htopf : f (W - 1) = false := Bool.eq_false_iff.mpr htop
      rw [ite_eq_right (by simp [htopf])] at hs
      exact hw0.mp (by omega)
  · intro hall
    have htop : f (W - 1) = false := hall (W - 1) (by omega)
    rw [ite_eq_right (by simp [htop]), hw0.mpr hall]
    rfl

/-- Signed `W`-bit parity test: `signedVal f W % 2 ≠ 0 ↔ f 0 = true` when `1 ≤ W`. -/
private theorem signedVal_mod_two_ne_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W % 2 ≠ 0 ↔ f 0 = true := by
  have heven_pow : (2 : ℤ) ∣ (2 : ℤ) ^ W := dvd_pow_self 2 (by omega)
  have hword_mod : wordSum f W % 2 = (f 0).toNat := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
    rw [show 1 + m = m + 1 by omega, wordSum, Finset.sum_range_succ']
    have h2 : 2 ∣ ∑ k ∈ Finset.range m, (f (k + 1)).toNat * 2 ^ (k + 1) := by
      refine Finset.dvd_sum fun k _ => ?_
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    obtain ⟨q, hq⟩ := h2
    rw [hq, pow_zero, mul_one, Nat.mul_add_mod]
    cases f 0 <;> decide
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  obtain ⟨q, hq⟩ := heven_pow
  split_ifs
  · rw [hq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]
    have : (wordSum f W : ℤ) % 2 = ((wordSum f W % 2 : ℕ) : ℤ) := (Int.natCast_emod ..).symm
    rw [this, hword_mod]
    cases f 0 <;> decide
  · have : (wordSum f W : ℤ) % 2 = ((wordSum f W % 2 : ℕ) : ℤ) := (Int.natCast_emod ..).symm
    rw [this, hword_mod]
    cases f 0 <;> decide

/-- Signed `W`-bit nonnegativity test: `0 ≤ signedVal f W ↔ f (W - 1) = false` when `1 ≤ W`. -/
private theorem signedVal_nonneg_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    0 ≤ signedVal f W ↔ f (W - 1) = false := by
  have hlt : wordSum f W < 2 ^ W := wordSum_lt f W
  have hltZ : (wordSum f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  cases hf : f (W - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]; exact Nat.cast_nonneg _
  · simp only [↓reduceIte, Bool.true_eq_false, iff_false]; omega

/-! ### Matrix decoders and canonical Boolean / signed integer determinant languages -/

/-- Decode an `n × n` `{0, 1}` matrix over `ℤ` from a row-major bitstring `w` (defaulting
out-of-range bits to `false`). -/
@[expose] def decodeBoolMat (n : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if w.getD (i.val * n + j.val) false then 1 else 0

/-- Decode an `n × n` signed integer matrix with `(b + 1)`-bit two's-complement entries
(`[-2^b, 2^b - 1]`) from a row-major bitstring `w` of length `n * n * (b + 1)`. -/
@[expose] def decodeSignedMat (n b : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    signedVal (fun l => w.getD ((i.val * n + j.val) * (b + 1) + l) false) (b + 1)

/-- Dimension extractor for `n * n * (n + 1)`-bit integer matrices: returns the largest `n` with
`n * n * (n + 1) ≤ L`. -/
@[expose] def intMatDim (L : ℕ) : ℕ :=
  (List.range L).countP fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)

/-- **Boolean `{0, 1}` matrix singularity language** (`L = n * n` slices): accepts a length-`L`
bitstring iff `L = n * n` and the decoded `{0, 1}` integer matrix has determinant `0`. -/
@[expose] def boolMatDetZero : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det = 0}

/-- **Boolean `{0, 1}` matrix determinant parity language** (`L = n * n` slices): accepts iff
`L = n * n` and `(decodeBoolMat n w).det` is odd. -/
@[expose] def boolMatDetOdd : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det % 2 ≠ 0}

/-- **Fixed-width `b`-bit signed integer matrix singularity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `(decodeSignedMat n b w).det = 0`. -/
@[expose] def signedMatDetZero (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ (decodeSignedMat n b w).det = 0}

/-- **Fixed-width `b`-bit signed integer matrix nonnegativity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `0 ≤ (decodeSignedMat n b w).det`. -/
@[expose] def signedMatDetNonneg (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ 0 ≤ (decodeSignedMat n b w).det}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`(decodeSignedMat n n w).det = 0`. -/
@[expose] def intMatDetZero : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ (decodeSignedMat n n w).det = 0}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`0 ≤ (decodeSignedMat n n w).det`. -/
@[expose] def intMatDetNonneg : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ 0 ≤ (decodeSignedMat n n w).det}

end BoundsAndTwoComplement

/-! ### Part 3: Division-Free `O((log (n + W))²)`-Depth Berkowitz Circuit Compiler -/

section CircuitCompiler

/-! #### 3.1 Constant pairs, modular matrix decoders, and bit extraction -/

private def decodeZModVec (m W : ℕ) (v : BitString (m * W)) : Fin m → ZMod (2 ^ W) :=
  fun c => ((BitString.equivFin W (BitString.block v c) : ℕ) : ZMod (2 ^ W))

private def decodeZModMat (m W : ℕ) (x : BitString (m * m * W)) :
    Matrix (Fin m) (Fin m) (ZMod (2 ^ W)) :=
  Matrix.of fun r c =>
    ((BitString.equivFin W (BitString.block x (finProdFinEquiv (r, c))) : ℕ) : ZMod (2 ^ W))

private theorem eval_balanced_hom {n r : ℕ} {β : Type*}
    (op : Circuit signature (r + r) r) (unit : Circuit signature n r)
    (x : BitString n) (f : BitString r → β) (g : List (Circuit signature n r) → β)
    (hnil : f (unit.eval interpretation x) = g [])
    (hsing : ∀ C, f (C.eval interpretation x) = g [C])
    (happend : ∀ l₁ l₂ u v, l₁ ≠ [] → l₂ ≠ [] → f u = g l₁ → f v = g l₂ →
      f (op.eval interpretation (Fin.append u v)) = g (l₁ ++ l₂))
    (l : List (Circuit signature n r)) :
    f ((Circuit.balanced op unit l).eval interpretation x) = g l := by
  rw [Circuit.eval_balanced]
  exact List.balancedFold_induction (p := fun cs v => f v = g cs) hnil hsing happend l

private theorem decodeZModMat_eval_matMul {m W : ℕ} (a b : BitString (m * m * W)) :
    decodeZModMat m W ((Modular.matMul m W).eval interpretation (Fin.append a b)) =
      decodeZModMat m W a * decodeZModMat m W b :=
  Matrix.ext fun r c => by
    simp only [decodeZModMat, Matrix.of_apply, Matrix.mul_apply, Modular.val_block_eval_matMul,
      ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

private theorem decodeZModVec_eval_vecMatMul {m W : ℕ} (v : BitString (m * W))
    (M : BitString (m * m * W)) (c : Fin m) :
    decodeZModVec m W ((Modular.vecMatMul m W).eval interpretation (Fin.append v M)) c =
      ∑ k : Fin m, decodeZModVec m W v k * decodeZModMat m W M k c := by
  simp only [decodeZModVec, decodeZModMat, Matrix.of_apply, Modular.val_block_eval_vecMatMul,
    ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

private theorem zmod_eval_dotProduct {m W : ℕ} (a b : BitString (m * W)) :
    ((BitString.equivFin W ((Modular.dotProduct m W).eval interpretation (Fin.append a b)) : ℕ) :
        ZMod (2 ^ W)) =
      ∑ k : Fin m, decodeZModVec m W a k * decodeZModVec m W b k := by
  simp only [decodeZModVec, Modular.val_eval_dotProduct, ZMod.natCast_mod, Nat.cast_sum,
    Nat.cast_mul]

private theorem zmod_eval_negWord {W : ℕ} (a : BitString W) :
    ((BitString.equivFin W ((Modular.negWord W).eval interpretation a) : ℕ) : ZMod (2 ^ W)) =
      -((BitString.equivFin W a : ℕ) : ZMod (2 ^ W)) := by
  rw [Modular.val_eval_negWord, ZMod.natCast_mod,
    Nat.cast_sub (BitString.equivFin W a).isLt.le, ZMod.natCast_self, zero_sub]

private def idMatCircuit (m W inLen : ℕ) : Circuit signature inLen (m * m * W) :=
  (Circuit.wiring signature (Modular.idMatSel m W)).comp (zeroOne inLen)

private theorem decodeZModMat_idMat {m W : ℕ} (hW : 1 ≤ W) :
    decodeZModMat m W (![false, true] ∘ Modular.idMatSel m W) = 1 :=
  Matrix.ext fun r c => by
    simp only [decodeZModMat, Matrix.of_apply, Modular.val_block_idMat hW, Matrix.one_apply]
    split_ifs <;> simp

/-! #### 3.2 Padded trailing submatrix algebra -/

private def subMatPad {K : Type*} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v => if k.val < u.val ∧ k.val < v.val then A u v else 0

private theorem sum_fin_gt_eq {K : Type*} [AddCommMonoid K] {n : ℕ} (k : Fin n)
    (f : Fin n → K) (hf0 : ∀ x : Fin n, ¬ k.val < x.val → f x = 0) :
    ∑ x : Fin n, f x = ∑ b : Fin (n - 1 - k.val), f ⟨k.val + 1 + b.val, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => k.val < x.val),
    Finset.sum_eq_zero (fun x hx => hf0 x (Finset.mem_filter.mp hx).2), add_zero]
  refine Finset.sum_bij (fun x hx => ⟨x.val - (k.val + 1), by
      have := (Finset.mem_filter.mp hx).2; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro b _
    exact ⟨⟨k.val + 1 + b.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩
  · intro x hx
    have hkx := (Finset.mem_filter.mp hx).2
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem subMatPad_pow_mul {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) (m : ℕ) :
    ∑ j : Fin n,
      ((Matrix.of fun (_ : Fin 1) (p : Fin n) => if k.val < p.val then A k p else 0) *
        (subMatPad A k) ^ m) 0 j * (if k.val < j.val then -A j k else 0) =
      berkowitzCoeff A k (m + 2) := by
  have hvec : ∀ t (j : Fin n),
      ((Matrix.of fun (_ : Fin 1) (p : Fin n) => if k.val < p.val then A k p else 0) *
        (subMatPad A k) ^ t) 0 j =
      if hj : k.val < j.val then
        ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
          ((trailingSubMat A k) ^ t) a ⟨j.val - (k.val + 1), by omega⟩
      else 0 := by
    intro t
    induction t with
    | zero =>
      intro j
      simp only [pow_zero, Matrix.mul_one, Matrix.of_apply]
      by_cases hj : k.val < j.val
      · rw [ite_eq_left hj, dite_eq_left hj,
          Finset.sum_eq_single ⟨j.val - (k.val + 1), by omega⟩]
        · simp only [Matrix.one_apply_eq, mul_one]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · intro a _ hne
          rw [Matrix.one_apply_ne hne, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hj, dite_eq_right hj]
    | succ t ih =>
      intro j
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [ih]
      by_cases hj : k.val < j.val
      · rw [dite_eq_left hj,
          sum_fin_gt_eq k _ (fun x hx => by simp only [dite_eq_right hx, zero_mul])]
        have hsum : ∑ b : Fin (n - 1 - k.val),
            (if hx : k.val < k.val + 1 + b.val then
              ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ t) a ⟨k.val + 1 + b.val - (k.val + 1), by omega⟩
            else 0) * subMatPad A k ⟨k.val + 1 + b.val, by omega⟩ j =
            ∑ b : Fin (n - 1 - k.val),
              (∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
                ((trailingSubMat A k) ^ t) a b) *
                trailingSubMat A k b ⟨j.val - (k.val + 1), by omega⟩ :=
          Finset.sum_congr rfl fun b _ => by
            simp only [show k.val < k.val + 1 + b.val by omega, ↓reduceDIte, subMatPad,
              trailingSubMat, Matrix.of_apply, hj, and_self, ↓reduceIte,
              show (⟨k.val + 1 + b.val - (k.val + 1), by omega⟩ : Fin (n - 1 - k.val)) = b from
                Fin.ext (Nat.add_sub_cancel_left _ _)]
            congr 1
            congr 1
            exact Fin.ext (by dsimp only; omega)
        rw [hsum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      · rw [dite_eq_right hj]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [subMatPad, Matrix.of_apply, hj, and_false, ↓reduceIte, mul_zero]
  simp_rw [hvec m]
  rw [berkowitzCoeff, sum_fin_gt_eq k _ (fun j hj => by simp only [dite_eq_right hj, zero_mul])]
  have hbij : ∑ b : Fin (n - 1 - k.val),
      (if hj : k.val < k.val + 1 + b.val then
        ∑ a : Fin (n - 1 - k.val), A k ⟨k.val + 1 + a.val, by omega⟩ *
          ((trailingSubMat A k) ^ m) a ⟨k.val + 1 + b.val - (k.val + 1), by omega⟩
      else 0) * (if k.val < k.val + 1 + b.val then -A ⟨k.val + 1 + b.val, by omega⟩ k else 0) =
      ∑ b : Fin (n - 1 - k.val),
        -(∑ a : Fin (n - 1 - k.val),
          A k ⟨k.val + 1 + a.val, by omega⟩ * ((trailingSubMat A k) ^ m) a b *
            A ⟨k.val + 1 + b.val, by omega⟩ k) :=
    Finset.sum_congr rfl fun b _ => by
      simp only [show k.val < k.val + 1 + b.val by omega, ↓reduceDIte, ↓reduceIte, mul_neg,
        Finset.sum_mul,
        show (⟨k.val + 1 + b.val - (k.val + 1), by omega⟩ : Fin (n - 1 - k.val)) = b from
          Fin.ext (Nat.add_sub_cancel_left _ _)]
  rw [hbij, Finset.sum_neg_distrib, Finset.sum_comm]

/-! #### 3.3 Typed Berkowitz circuit: binary exponentiation, Toeplitz matrices, balanced product -/

private abbrev berkBinPowStep (n W m s : ℕ) :
    Circuit signature (2 + (n * W + n * n * W)) (2 + (n * W + n * n * W)) :=
  Modular.binPowStep n W (n * W) (Modular.vecMatMul n W) m s

private theorem eval_stepChain_berkBinPowStep {n W m : ℕ} (hW : 1 ≤ W)
    (v₀ : BitString (n * W)) (P₀ : BitString (n * n * W)) :
    ∀ s, ∃ v P,
      (Circuit.stepChain (berkBinPowStep n W m) s).eval interpretation
          (Fin.append ![false, true] (Fin.append v₀ P₀)) =
        Fin.append ![false, true] (Fin.append v P) ∧
      (∀ c : Fin n, decodeZModVec n W v c =
        ∑ i : Fin n, decodeZModVec n W v₀ i * ((decodeZModMat n W P₀) ^ (m % 2 ^ s)) i c) ∧
      decodeZModMat n W P = (decodeZModMat n W P₀) ^ (2 ^ s) := fun s => by
  induction s with
  | zero =>
    refine ⟨v₀, P₀, by simp, fun c => ?_, by simp⟩
    simp only [pow_zero, Nat.mod_one]
    rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hne; simp [Matrix.one_apply_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ s ih =>
    obtain ⟨v, P, heq, hv, hP⟩ := ih
    rw [eval_stepChain_succ, heq, Modular.eval_binPowStep]
    have hM : decodeZModMat n W
        (if m / 2 ^ s % 2 = 1 then P else ![false, true] ∘ Modular.idMatSel n W) =
        (decodeZModMat n W P₀) ^ ((m / 2 ^ s % 2) * 2 ^ s) := by
      have hlt2 := Nat.mod_lt (m / 2 ^ s) two_pos
      by_cases h1 : m / 2 ^ s % 2 = 1
      · simp [h1, hP]
      · simp [show m / 2 ^ s % 2 = 0 by omega, decodeZModMat_idMat hW]
    refine ⟨_, _, rfl, fun c => ?_, by
      rw [decodeZModMat_eval_matMul, hP, ← pow_add, pow_succ, Nat.mul_two]⟩
    rw [decodeZModVec_eval_vecMatMul]; simp_rw [hv, hM, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ s), pow_add, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

private def berkBinPowInitSel (n W : ℕ) (k : Fin n) :
    Fin (2 + (n * W + n * n * W)) → Fin (2 + (n * n * W + n * W)) :=
  Fin.addCases (fun b => Fin.castAdd (n * n * W + n * W) b)
    (Fin.addCases
      (fun t =>
        let jl := finProdFinEquiv.symm t
        if k.val < jl.1.val then
          Fin.natAdd 2 (Fin.castAdd (n * W) (finProdFinEquiv (finProdFinEquiv (k, jl.1), jl.2)))
        else Fin.castAdd (n * n * W + n * W) (0 : Fin 2))
      (fun t =>
        let uvl := finProdFinEquiv.symm t
        let uv := finProdFinEquiv.symm uvl.1
        if k.val < uv.1.val ∧ k.val < uv.2.val then Fin.natAdd 2 (Fin.castAdd (n * W) t)
        else Fin.castAdd (n * n * W + n * W) (0 : Fin 2)))

private def berkNegColSel (n W : ℕ) (k : Fin n) :
    Fin (n * W) → Fin (2 + (n * n * W + n * W)) := fun t =>
  let jl := finProdFinEquiv.symm t
  if k.val < jl.1.val then Fin.natAdd 2 (Fin.natAdd (n * n * W) t)
  else Fin.castAdd (n * n * W + n * W) (0 : Fin 2)

private def berkCoeffCircuit (n W : ℕ) (k m : Fin n) :
    Circuit signature (2 + (n * n * W + n * W)) W :=
  (Modular.dotProduct n W).comp
    (((Circuit.wiring signature fun t : Fin (n * W) =>
          Fin.natAdd 2 (Fin.castAdd (n * n * W) t)).comp
        ((Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).comp
          (Circuit.wiring signature (berkBinPowInitSel n W k)))).append
      (Circuit.wiring signature (berkNegColSel n W k)))

private theorem size_berkCoeffCircuit (n W : ℕ) (k m : Fin n) :
    (berkCoeffCircuit n W k m).size =
      Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
        (Modular.dotProduct n W).size := by
  simp only [berkCoeffCircuit, size_comp, size_append, size_wiring, Nat.zero_add,
    size_stepChain _ (fun s _ => Modular.size_binPowStep ..), Nat.add_comm]

private theorem depth_berkCoeffCircuit_le (n W : ℕ) (k m : Fin n) :
    (berkCoeffCircuit n W k m).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) := by
  set D := 12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8
  have hchain : (Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).depth ≤
      Nat.size n * D :=
    depth_stepChain_le _ fun s _ =>
      Modular.depth_binPowStep_le _ m.val s (Modular.depth_vecMatMul_le n W)
        (Modular.depth_matMul_le n W) (by omega)
  have hdot : (Modular.dotProduct n W).depth ≤ D := Modular.depth_dotProduct_le n W
  refine (depth_comp_le _ _).trans ?_
  have h1 : (((Circuit.wiring signature fun t : Fin (n * W) =>
      Fin.natAdd 2 (Fin.castAdd (n * n * W) t)).comp
      ((Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).comp
        (Circuit.wiring signature (berkBinPowInitSel n W k)))).append
      (Circuit.wiring signature (berkNegColSel n W k))).depth ≤ Nat.size n * D := by
    refine (depth_append_le _ _).trans (max_le ?_ (by rw [depth_wiring]; omega))
    refine (depth_comp_le _ _).trans ?_
    rw [depth_wiring, Nat.zero_add]
    exact (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero]; exact hchain)
  rw [Nat.succ_mul]; omega

private theorem eval_berkCoeffCircuit {n W : ℕ} (hW : 1 ≤ W) (k m : Fin n)
    (x : BitString (n * n * W)) (negCol : BitString (n * W))
    (hnegCol : ∀ j : Fin n, decodeZModVec n W negCol j = -decodeZModMat n W x j k) :
    ((BitString.equivFin W ((berkCoeffCircuit n W k m).eval interpretation
        (Fin.append ![false, true] (Fin.append x negCol))) : ℕ) : ZMod (2 ^ W)) =
      berkowitzCoeff (decodeZModMat n W x) k (m.val + 2) := by
  set A := decodeZModMat n W x
  let prep : BitString (2 + (n * n * W + n * W)) := Fin.append ![false, true] (Fin.append x negCol)
  let v₀ : BitString (n * W) := fun t =>
    let jl := finProdFinEquiv.symm t
    if k.val < jl.1.val then x (finProdFinEquiv (finProdFinEquiv (k, jl.1), jl.2)) else false
  let P₀ : BitString (n * n * W) := fun t =>
    let uvl := finProdFinEquiv.symm t
    let uv := finProdFinEquiv.symm uvl.1
    if k.val < uv.1.val ∧ k.val < uv.2.val then x t else false
  have hinit : prep ∘ berkBinPowInitSel n W k = Fin.append ![false, true] (Fin.append v₀ P₀) := by
    funext t
    refine Fin.addCases (fun b => ?_) (Fin.addCases (fun a => ?_) (fun b => ?_)) t
    · simp [berkBinPowInitSel, prep]
    · simp only [Function.comp_apply, berkBinPowInitSel, Fin.addCases_right, Fin.addCases_left,
        Fin.append_right, Fin.append_left, v₀, prep]
      split_ifs <;> simp [-Fin.natAdd_eq_addNat]
    · simp only [Function.comp_apply, berkBinPowInitSel, Fin.addCases_right, Fin.append_right,
        P₀, prep]
      split_ifs <;> simp [-Fin.natAdd_eq_addNat]
  obtain ⟨v, P, hstep, hv, _⟩ := eval_stepChain_berkBinPowStep (m := m.val) hW v₀ P₀ (Nat.size n)
  have hmod : m.val % 2 ^ Nat.size n = m.val :=
    Nat.mod_eq_of_lt (m.isLt.trans (Nat.lt_size_self n))
  have hv₀ (i : Fin n) : decodeZModVec n W v₀ i = if k.val < i.val then A k i else 0 := by
    dsimp only [decodeZModVec, A, decodeZModMat, Matrix.of_apply]
    by_cases hi : k.val < i.val
    · rw [ite_eq_left hi]
      have : BitString.block v₀ i = BitString.block x (finProdFinEquiv (k, i)) := by
        funext l; simp only [BitString.block_apply, v₀, Equiv.symm_apply_apply, hi, ↓reduceIte]
      rw [this]
    · rw [ite_eq_right hi]
      have : BitString.block v₀ i = fun _ => false := by
        funext l; simp only [BitString.block_apply, v₀, Equiv.symm_apply_apply, hi, ↓reduceIte]
      rw [this, BitString.val_equivFin_false, Nat.cast_zero]
  have hP₀ : decodeZModMat n W P₀ = subMatPad A k := by
    refine Matrix.ext fun u r => ?_
    dsimp only [decodeZModMat, subMatPad, A, Matrix.of_apply]
    by_cases hur : k.val < u.val ∧ k.val < r.val
    · rw [ite_eq_left hur]
      have : BitString.block P₀ (finProdFinEquiv (u, r)) =
          BitString.block x (finProdFinEquiv (u, r)) := by
        funext l
        simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, hur, and_self, ↓reduceIte]
      rw [this]
    · rw [ite_eq_right hur]
      have : BitString.block P₀ (finProdFinEquiv (u, r)) = fun _ => false := by
        funext l; simp only [BitString.block_apply, P₀, Equiv.symm_apply_apply, hur, ↓reduceIte]
      rw [this, BitString.val_equivFin_false, Nat.cast_zero]
  have hvec_out : (fun t : Fin (n * W) =>
      ((Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).eval interpretation
        (prep ∘ berkBinPowInitSel n W k)) (Fin.natAdd 2 (Fin.castAdd (n * n * W) t))) = v := by
    funext t; rw [hinit, hstep]; simp [-Fin.natAdd_eq_addNat]
  have hnc (j : Fin n) :
      decodeZModVec n W (prep ∘ berkNegColSel n W k) j = if k.val < j.val then -A j k else 0 := by
    by_cases hj : k.val < j.val
    · rw [ite_eq_left hj, ← hnegCol j]
      have : BitString.block (prep ∘ berkNegColSel n W k) j = BitString.block negCol j := by
        funext l; simp [BitString.block_apply, berkNegColSel, prep, hj, -Fin.natAdd_eq_addNat]
      simp [decodeZModVec, this]
    · rw [ite_eq_right hj]
      have : BitString.block (prep ∘ berkNegColSel n W k) j = fun _ => false := by
        funext l; simp [BitString.block_apply, berkNegColSel, prep, hj]
      simp [decodeZModVec, this]
  simp only [berkCoeffCircuit, Circuit.eval_comp, eval_append, eval_wiring]
  change ((BitString.equivFin W ((Modular.dotProduct n W).eval interpretation
    (Fin.append (fun t => ((Circuit.stepChain (berkBinPowStep n W m.val) (Nat.size n)).eval
      interpretation (prep ∘ berkBinPowInitSel n W k)) (Fin.natAdd 2 (Fin.castAdd (n * n * W) t)))
      (prep ∘ berkNegColSel n W k))) : ℕ) : ZMod (2 ^ W)) = _
  rw [hvec_out, zmod_eval_dotProduct]
  simp_rw [hv, hmod, hv₀, hP₀, hnc]
  simpa only [Matrix.mul_apply, Matrix.of_apply] using subMatPad_pow_mul A k m.val

private def berkPrep (n W : ℕ) (k : Fin n) :
    Circuit signature (n * n * W) (2 + (n * n * W + n * W)) :=
  (zeroOne _).append
    ((Circuit.id signature (n * n * W)).append
      (Circuit.appendFamily fun j : Fin n =>
        (Modular.negWord W).comp
          (Circuit.wiring signature fun l : Fin W =>
            finProdFinEquiv (finProdFinEquiv (j, k), l))))

private def berkToeplitzSel (n W : ℕ) (k : Fin n) :
    Fin ((n + 1) * (n + 1) * W) → Fin ((2 + (n * n * W + n * W)) + n * W) := fun idx =>
  let ijl := finProdFinEquiv.symm idx
  let ij := finProdFinEquiv.symm ijl.1
  let i := ij.1.val
  let j := ij.2.val
  let l := ijl.2
  if h : j ≤ i ∧ i ≤ n - k.val ∧ j < n - k.val then
    if i = j then
      Fin.castAdd (n * W) (Fin.castAdd (n * n * W + n * W) (if l.val = 0 then (1 : Fin 2) else 0))
    else if i - j = 1 then
      Fin.castAdd (n * W) (Fin.natAdd 2 (Fin.natAdd (n * n * W) (finProdFinEquiv (k, l))))
    else
      Fin.natAdd (2 + (n * n * W + n * W)) (finProdFinEquiv (⟨i - j - 2, by omega⟩, l))
  else Fin.castAdd (n * W) (Fin.castAdd (n * n * W + n * W) (0 : Fin 2))

private def berkMatCircuit (n W : ℕ) (k : Fin n) :
    Circuit signature (n * n * W) ((n + 1) * (n + 1) * W) :=
  ((Circuit.wiring signature (berkToeplitzSel n W k)).comp
    ((Circuit.id signature (2 + (n * n * W + n * W))).append
      (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m))).comp
    (berkPrep n W k)

private def berkMatSize (n W : ℕ) : ℕ :=
  2 + n * (Modular.negWord W).size +
    n * (Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
      (Modular.dotProduct n W).size)

private theorem size_berkMatCircuit (n W : ℕ) (k : Fin n) :
    (berkMatCircuit n W k).size = berkMatSize n W := by
  have hneg : (Circuit.appendFamily fun j : Fin n =>
      (Modular.negWord W).comp
        (Circuit.wiring signature fun l : Fin W =>
          finProdFinEquiv (finProdFinEquiv (j, k), l))).size =
      n * (Modular.negWord W).size :=
    size_appendFamily_uniform _ fun _ => by simp
  have hcoeff : (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m).size =
      n * (Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) +
        (Modular.dotProduct n W).size) :=
    size_appendFamily_uniform _ fun m => size_berkCoeffCircuit n W k m
  simp only [berkMatCircuit, berkPrep, berkMatSize, size_comp, size_append, size_wiring,
    Circuit.id, size_zeroOne, hneg, hcoeff]
  omega

private theorem depth_berkMatCircuit_le (n W : ℕ) (k : Fin n) :
    (berkMatCircuit n W k).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) +
        2 * Nat.size W + 10 := by
  have hprep : (berkPrep n W k).depth ≤ 2 * Nat.size W + 10 := by
    have hzo := depth_zeroOne_le (n * n * W)
    have hneg : (Circuit.appendFamily fun j : Fin n =>
        (Modular.negWord W).comp
          (Circuit.wiring signature fun l : Fin W =>
            finProdFinEquiv (finProdFinEquiv (j, k), l))).depth ≤ 2 * Nat.size W + 9 := by
      refine depth_appendFamily_le _ fun _ => (depth_comp_le _ _).trans ?_
      rw [depth_wiring, Nat.add_zero]
      have := Modular.depth_negWord_le W
      rw [Nat.clog_two_eq_size_pred (W + 1), Nat.add_sub_cancel] at this
      omega
    exact (depth_append_le _ _).trans
      (max_le (by omega) ((depth_append_le _ _).trans (max_le (by simp [Circuit.id]) (by omega))))
  have hmid : ((Circuit.wiring signature (berkToeplitzSel n W k)).comp
      ((Circuit.id signature (2 + (n * n * W + n * W))).append
        (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m))).depth ≤
      (Nat.size n + 1) * (12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8) := by
    refine (depth_comp_le _ _).trans ?_
    rw [depth_wiring, Nat.zero_add]
    exact (depth_append_le _ _).trans
      (max_le (by simp [Circuit.id])
        (depth_appendFamily_le _ fun m => depth_berkCoeffCircuit_le n W k m))
  exact (depth_comp_le _ _).trans (by omega)

private theorem eval_berkMatCircuit {n W : ℕ} (hW : 1 ≤ W) (k : Fin n) (x : BitString (n * n * W)) :
    decodeZModMat (n + 1) W ((berkMatCircuit n W k).eval interpretation x) =
      berkowitzMatrix (decodeZModMat n W x) k := by
  set A := decodeZModMat n W x
  let negCol : BitString (n * W) :=
    (Circuit.appendFamily fun j : Fin n =>
      (Modular.negWord W).comp
        (Circuit.wiring signature fun l : Fin W =>
          finProdFinEquiv (finProdFinEquiv (j, k), l))).eval interpretation x
  have hnegCol (j : Fin n) : decodeZModVec n W negCol j = -A j k := by
    simp only [decodeZModVec, negCol, block_eval_appendFamily, Circuit.eval_comp, eval_wiring,
      zmod_eval_negWord, A, decodeZModMat, Matrix.of_apply]
    rfl
  let prep : BitString (2 + (n * n * W + n * W)) := Fin.append ![false, true] (Fin.append x negCol)
  have hprep : (berkPrep n W k).eval interpretation x = prep := by
    simp only [berkPrep, eval_append, eval_zeroOne, Circuit.id, eval_wiring, prep, negCol]
    rfl
  let coeffs : BitString (n * W) :=
    (Circuit.appendFamily fun m : Fin n => berkCoeffCircuit n W k m).eval interpretation prep
  have heval_mat : (berkMatCircuit n W k).eval interpretation x =
      Fin.append prep coeffs ∘ berkToeplitzSel n W k := by
    simp only [berkMatCircuit, Circuit.eval_comp, eval_wiring, eval_append, Circuit.id, hprep,
      coeffs]
    rfl
  refine Matrix.ext fun i j => ?_
  rw [heval_mat]
  simp only [decodeZModMat, berkowitzMatrix, Matrix.of_apply]
  by_cases hcond : j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val
  · rw [ite_eq_left hcond]
    by_cases hij : i.val = j.val
    · have hsub : i.val - j.val = 0 := by omega
      rw [hsub, berkowitzCoeff]
      have hword : BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
          (finProdFinEquiv (i, j)) = fun l : Fin W => decide (l.val = 0) := by
        funext l
        simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
          Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_left hij, Fin.append_left, prep]
        by_cases hl : l.val = 0 <;> simp [hl]
      rw [hword, ← wordSum_eq_equivFin, wordSum_congr (g := fun l => decide (l = 0))
        (fun l hl => by simp [hl]), wordSum_one_at_zero hW, Nat.cast_one]
    · by_cases h1 : i.val - j.val = 1
      · rw [h1, berkowitzCoeff, ← hnegCol k]
        have hword : BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
            (finProdFinEquiv (i, j)) = BitString.block negCol k := by
          funext l
          simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
            Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_right hij, ite_eq_left h1,
            Fin.append_left, Fin.append_right, prep]
        simp [decodeZModVec, hword]
      · have h2 : i.val - j.val = (i.val - j.val - 2) + 2 := by omega
        have hlt : i.val - j.val - 2 < n := by omega
        rw [h2, ← eval_berkCoeffCircuit hW k ⟨i.val - j.val - 2, hlt⟩ x negCol hnegCol]
        have hword : BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
            (finProdFinEquiv (i, j)) =
            (berkCoeffCircuit n W k ⟨i.val - j.val - 2, hlt⟩).eval interpretation prep := by
          funext l
          simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
            Equiv.symm_apply_apply, dite_eq_left hcond, ite_eq_right hij, ite_eq_right h1,
            Fin.append_right, coeffs]
          exact congrFun (block_eval_appendFamily interpretation
            (fun m : Fin n => berkCoeffCircuit n W k m) prep ⟨i.val - j.val - 2, hlt⟩) l
        rw [hword]
  · rw [ite_eq_right hcond]
    have hword : BitString.block (Fin.append prep coeffs ∘ berkToeplitzSel n W k)
        (finProdFinEquiv (i, j)) = fun _ : Fin W => false := by
      funext l
      simp only [BitString.block_apply, Function.comp_apply, berkToeplitzSel,
        Equiv.symm_apply_apply, dite_eq_right hcond, Fin.append_left, prep, Matrix.cons_val_zero]
    rw [hword, BitString.val_equivFin_false, Nat.cast_zero]

/-- Core Berkowitz determinant circuit taking an `n × n` matrix of `W`-bit unsigned words and
outputting the `W`-bit two's-complement word equal to `A.det` in `ZMod (2 ^ W)`. -/
private def berkCore (n W : ℕ) : Circuit signature (n * n * W) W :=
  let prod := Circuit.balanced (Modular.matMul (n + 1) W)
    (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))
  let entry := (Circuit.wiring signature fun l : Fin W =>
    finProdFinEquiv (finProdFinEquiv (⟨n, Nat.lt_succ_self n⟩, (0 : Fin (n + 1))), l)).comp prod
  if n % 2 = 1 then (Modular.negWord W).comp entry else entry

private theorem eval_berkCore {n W : ℕ} (hW : 1 ≤ W) (x : BitString (n * n * W)) :
    ((BitString.equivFin W ((berkCore n W).eval interpretation x) : ℕ) : ZMod (2 ^ W)) =
      (decodeZModMat n W x).det := by
  set prod := Circuit.balanced (Modular.matMul (n + 1) W)
    (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))
  have hprod : decodeZModMat (n + 1) W (prod.eval interpretation x) =
      (List.ofFn (berkowitzMatrix (decodeZModMat n W x))).prod := by
    have hbal := eval_balanced_hom (Modular.matMul (n + 1) W)
      (idMatCircuit (n + 1) W (n * n * W)) x (decodeZModMat (n + 1) W)
      (fun l => (l.map fun C => decodeZModMat (n + 1) W (C.eval interpretation x)).prod)
      (by
        simp only [List.map_nil, List.prod_nil, idMatCircuit, Circuit.eval_comp, eval_wiring,
          eval_zeroOne]
        exact decodeZModMat_idMat hW)
      (fun C => by simp)
      (fun l₁ l₂ u v _ _ hu hv => by
        rw [decodeZModMat_eval_matMul, hu, hv, List.map_append, List.prod_append])
      (List.ofFn (berkMatCircuit n W))
    rw [hbal, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun k => eval_berkMatCircuit hW k x))
  have hentry : ((BitString.equivFin W
      (((Circuit.wiring signature fun l : Fin W =>
        finProdFinEquiv (finProdFinEquiv (⟨n, Nat.lt_succ_self n⟩, (0 : Fin (n + 1))), l)).comp
          prod).eval interpretation x) : ℕ) : ZMod (2 ^ W)) =
      (-1 : ZMod (2 ^ W)) ^ n * (decodeZModMat n W x).det := by
    have h1 := congrFun (congrFun hprod ⟨n, Nat.lt_succ_self n⟩) 0
    rw [berkowitz_prod_eq_charpoly] at h1
    rw [Circuit.eval_comp, eval_wiring]
    exact h1
  dsimp only [berkCore]
  by_cases hodd : n % 2 = 1
  · rw [ite_eq_left hodd, Circuit.eval_comp, zmod_eval_negWord, hentry]
    have hpow : (-1 : ZMod (2 ^ W)) ^ n = -1 := by
      rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  · rw [ite_eq_right hodd, hentry]
    have hpow : (-1 : ZMod (2 ^ W)) ^ n = 1 := by
      rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num
    rw [hpow, one_mul]

private theorem depth_berkCore_le (n W : ℕ) :
    (berkCore n W).depth ≤
      (Nat.size n + Nat.clog 2 n + 1) *
        (12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8) + 4 * Nat.size W + 20 := by
  set D := 12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8
  have hclog_le : Nat.clog 2 (n * W) ≤ Nat.clog 2 ((n + 1) * W) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_right W (Nat.le_succ n))
  have hunit : (idMatCircuit (n + 1) W (n * n * W)).depth ≤ 1 :=
    (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.zero_add]; exact depth_zeroOne_le _)
  have hleaf : ∀ C ∈ List.ofFn (berkMatCircuit n W),
      C.depth ≤ (Nat.size n + 1) * D + 2 * Nat.size W + 10 := by
    intro C hC
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hC
    have hstep_le : 12 * Nat.clog 2 (n * W) + 2 * Nat.size W + 8 ≤ D := by dsimp only [D]; omega
    have hmul_le := Nat.mul_le_mul_left (Nat.size n + 1) hstep_le
    exact (depth_berkMatCircuit_le n W k).trans (by omega)
  have hprod : (Circuit.balanced (Modular.matMul (n + 1) W)
      (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))).depth ≤
      (Nat.size n + Nat.clog 2 n + 1) * D + 2 * Nat.size W + 10 := by
    have h := depth_balanced_le (Modular.matMul (n + 1) W) (idMatCircuit (n + 1) W (n * n * W))
      hleaf (fun _ => by omega)
    have hmul := Modular.depth_matMul_le (n + 1) W
    simp only [List.length_ofFn] at h
    have hle : (Modular.matMul (n + 1) W).depth * Nat.clog 2 n ≤ D * Nat.clog 2 n :=
      Nat.mul_le_mul_right _ hmul
    nlinarith
  have hneg : (Modular.negWord W).depth ≤ 2 * Nat.size W + 9 := by
    have := Modular.depth_negWord_le W
    rw [Nat.clog_two_eq_size_pred (W + 1), Nat.add_sub_cancel] at this
    omega
  dsimp only [berkCore]
  split_ifs
  · refine (depth_comp_le _ _).trans ?_
    have he : ((Circuit.wiring signature fun l : Fin W =>
        finProdFinEquiv (finProdFinEquiv (⟨n, Nat.lt_succ_self n⟩, (0 : Fin (n + 1))), l)).comp
        _).depth ≤ (Nat.size n + Nat.clog 2 n + 1) * D + 2 * Nat.size W + 10 :=
      (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.zero_add]; exact hprod)
    omega
  · exact (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.zero_add]; omega)

private theorem size_berkCore_le {n W : ℕ} (hn : 1 ≤ n) (hW : 1 ≤ W) :
    (berkCore n W).size ≤ 500 * (n + 1) ^ 6 * W ^ 2 := by
  have hdp := Modular.size_dotProduct_le hn hW
  have hdp1 := Modular.size_dotProduct_le (Nat.succ_pos n) hW
  have h1W : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW
  have hnw : (Modular.negWord W).size ≤ 90 * W ^ 2 := by
    have := Modular.size_subtract_le W
    have : (W + 1) ^ 2 ≤ 4 * W ^ 2 := by nlinarith
    rw [Modular.size_negWord]
    nlinarith
  have hvm : (Modular.vecMatMul n W).size ≤ 72 * n ^ 2 * W ^ 2 := by
    rw [Modular.size_vecMatMul]
    nlinarith
  have hmm : (Modular.matMul n W).size ≤ 72 * n ^ 3 * W ^ 2 := by
    rw [Modular.size_matMul]
    nlinarith
  have hmm1 : (Modular.matMul (n + 1) W).size ≤ 72 * (n + 1) ^ 3 * W ^ 2 := by
    rw [Modular.size_matMul]
    nlinarith
  have hnpow {k : ℕ} : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  have hstep : 2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size ≤
      150 * n ^ 3 * W ^ 2 := by
    have : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    nlinarith
  have hns : Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size) ≤
      150 * n ^ 4 * W ^ 2 := by
    have := Nat.mul_le_mul (Nat.size_le_self n) hstep
    linarith
  have hbm : berkMatSize n W ≤ 320 * (n + 1) ^ 5 * W ^ 2 := by
    have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 _ (Nat.succ_pos n)
    have : n ≤ (n + 1) ^ 5 := (Nat.le_succ n).trans (Nat.le_self_pow (by decide) _)
    have : n ^ 2 ≤ (n + 1) ^ 5 := (Nat.pow_le_pow_right hn (by decide : 2 ≤ 5)).trans hnpow
    have : n ^ 5 ≤ (n + 1) ^ 5 := hnpow
    have : n * (Nat.size n * (2 + (Modular.vecMatMul n W).size + (Modular.matMul n W).size)) ≤
        n * (150 * n ^ 4 * W ^ 2) := Nat.mul_le_mul_left n hns
    have : n * (Modular.dotProduct n W).size ≤ n * (72 * n * W ^ 2) := Nat.mul_le_mul_left n hdp
    dsimp only [berkMatSize]
    nlinarith
  have hprod : (Circuit.balanced (Modular.matMul (n + 1) W)
      (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))).size ≤
      400 * (n + 1) ^ 6 * W ^ 2 := by
    have hbal := size_balanced_le (Modular.matMul (n + 1) W)
      (idMatCircuit (n + 1) W (n * n * W)) (List.ofFn (berkMatCircuit n W))
    have hsum : ((List.ofFn (berkMatCircuit n W)).map Circuit.size).sum = n * berkMatSize n W := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp [size_berkMatCircuit]
    have hunit_sz : (idMatCircuit (n + 1) W (n * n * W)).size = 2 := by simp [idMatCircuit]
    simp only [List.length_ofFn, hsum, hunit_sz] at hbal
    have : n * berkMatSize n W ≤ 320 * (n + 1) ^ 6 * W ^ 2 := by
      have := Nat.mul_le_mul (Nat.le_succ n) hbm
      linarith
    have : n * (Modular.matMul (n + 1) W).size ≤ 72 * (n + 1) ^ 4 * W ^ 2 := by
      have := Nat.mul_le_mul (Nat.le_succ n) hmm1
      linarith
    have : (n + 1) ^ 4 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos n)
    nlinarith
  have : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos n)
  dsimp only [berkCore]
  split_ifs <;> simp only [size_comp, size_wiring] <;> nlinarith

/-! #### 3.4 Multi-output exact determinant circuit `berkowitzDetCircuit` -/

private def signedExtendSel (L n b W : ℕ) (hL : n * n * (b + 1) ≤ L) :
    Fin (n * n * W) → Fin L := fun idx =>
  let uvl := finProdFinEquiv.symm idx
  let uv := finProdFinEquiv.symm uvl.1
  ⟨(uv.1.val * n + uv.2.val) * (b + 1) + min uvl.2.val b,
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt uv.1.isLt uv.2.isLt)
      ((Nat.min_le_right uvl.2.val b).trans_lt (Nat.lt_succ_self b))).trans_le hL⟩

/-- **Multi-output division-free Berkowitz determinant circuit** [Berkowitz1984]: given `n × n`
`(b + 1)`-bit signed two's-complement inputs (`inLen = n * n * (b + 1)`), computes the exact
`detWordWidth n b`-bit two's-complement value of `A.det` in depth `O((log (n + b + 2))²)`.
(Exact evaluation and depth are proved below; no polynomial-size or `L`-uniformity theorem is
proved for `berkowitzDetCircuit` itself — `LogspaceUniformNC 2` uniformity is proved only for the
single-output decision languages `det = 0`, `det ≥ 0`, and `0/1` parity.) -/
def berkowitzDetCircuit (n b : ℕ) :
    Circuit signature (n * n * (b + 1)) (detWordWidth n b) :=
  (berkCore n (detWordWidth n b)).comp
    (Circuit.wiring signature (signedExtendSel (n * n * (b + 1)) n b (detWordWidth n b) le_rfl))

/-- **Quadratic-logarithmic depth bound for `berkowitzDetCircuit`** [Berkowitz1984]:
there is an absolute constant `C` such that for all `n, b : ℕ`,
`(berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2`. -/
theorem depth_berkowitzDetCircuit_le :
    ∃ C : ℕ, ∀ n b : ℕ,
      (berkowitzDetCircuit n b).depth ≤ C * (Nat.log 2 (n + b + 2) + 1) ^ 2 := by
  refine ⟨1000, fun n b => ?_⟩
  set W := detWordWidth n b
  set L := Nat.log 2 (n + b + 2) + 1
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLsq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hsz_nb : Nat.size (n + b + 2) ≤ L :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self one_lt_two _)
  have hsz_n : Nat.size n ≤ L := (Nat.size_le_size (by omega)).trans hsz_nb
  have hclog_n : Nat.clog 2 n ≤ L := by
    rw [Nat.clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le n 1)).trans hsz_n
  have hW_le : (n + 1) * W ≤ (n + b + 2) ^ 3 := by
    have hsz_le : Nat.size (n + 1) ≤ n + 1 := Nat.size_le_self (n + 1)
    have h1' : W ≤ (n + b + 2) ^ 2 := by
      dsimp only [W, detWordWidth]
      nlinarith
    calc (n + 1) * W ≤ (n + b + 2) * (n + b + 2) ^ 2 := Nat.mul_le_mul (by omega) h1'
      _ = (n + b + 2) ^ 3 := by ring
  have hsz_nW : Nat.size ((n + 1) * W) ≤ 3 * L := Nat.size_le.mpr <|
    calc (n + 1) * W ≤ (n + b + 2) ^ 3 := hW_le
      _ < (2 ^ L) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) (by decide)
      _ = 2 ^ (3 * L) := by rw [← pow_mul, mul_comm]
  have hclog_nW : Nat.clog 2 ((n + 1) * W) ≤ 3 * L := by
    rw [Nat.clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le _ 1)).trans hsz_nW
  have hsz_W : Nat.size W ≤ 3 * L :=
    (Nat.size_le_size (Nat.le_mul_of_pos_left W (Nat.succ_pos n))).trans hsz_nW
  have hstep : 12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8 ≤ 50 * L := by omega
  have hmul : (Nat.size n + Nat.clog 2 n + 1) *
      (12 * Nat.clog 2 ((n + 1) * W) + 2 * Nat.size W + 8) ≤ (3 * L) * (50 * L) :=
    Nat.mul_le_mul (by omega) hstep
  have hd : (berkowitzDetCircuit n b).depth ≤ (berkCore n W).depth :=
    (depth_comp_le _ _).trans (by rw [depth_wiring, Nat.add_zero])
  have hc := depth_berkCore_le n W
  nlinarith

private theorem decodeZModMat_signedExtend {L n b W : ℕ} (hL : n * n * (b + 1) ≤ L)
    (hbW : n = 0 ∨ b + 1 ≤ W) (x : BitString L) :
    decodeZModMat n W (x ∘ signedExtendSel L n b W hL) =
      (decodeSignedMat n b (List.ofFn x)).map (Int.castRingHom (ZMod (2 ^ W))) := by
  refine Matrix.ext fun u v => ?_
  rcases hbW with rfl | hbW
  · exact u.elim0
  · simp only [decodeZModMat, decodeSignedMat, Matrix.of_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    rw [← wordSum_eq_equivFin]
    have hcongr : ∀ l < W,
        (if hl : l < W then
          BitString.block (x ∘ signedExtendSel L n b W hL) (finProdFinEquiv (u, v)) ⟨l, hl⟩
        else false) =
        (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + min l b) false := by
      intro l hl
      have hlt : (u.val * n + v.val) * (b + 1) + min l b < L :=
        (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
          (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt)
          ((Nat.min_le_right l b).trans_lt (Nat.lt_succ_self b))).trans_le hL
      simp only [hl, ↓reduceDIte, BitString.block_apply, Function.comp_apply, signedExtendSel,
        Equiv.symm_apply_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
        Option.getD_some]
    rw [wordSum_congr hcongr]
    exact wordSum_signExt_zmod
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false) hbW

private theorem twoComplementVal_eval_berkCore {n b : ℕ} {A_int : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ u v : Fin n, |A_int u v| ≤ (2 ^ b : ℕ))
    {v : BitString (n * n * detWordWidth n b)}
    (hv : decodeZModMat n (detWordWidth n b) v =
      A_int.map (Int.castRingHom (ZMod (2 ^ detWordWidth n b)))) :
    twoComplementVal ((berkCore n (detWordWidth n b)).eval interpretation v) = A_int.det := by
  have hW : 1 ≤ detWordWidth n b := Nat.le_of_succ_le (two_le_detWordWidth n b)
  have hdet := eval_berkCore (n := n) hW v
  rw [hv, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  refine signedVal_eq_of_zmod_eq hW (abs_det_lt_two_pow_detWordWidth hA) ?_
  rw [wordSum_eq_equivFin]
  simpa only [Int.coe_castRingHom] using hdet

private theorem eval_berkCore_signedMat {L n b : ℕ} (hL : n * n * (b + 1) ≤ L)
    (x : BitString L) :
    let W := detWordWidth n b
    twoComplementVal (((berkCore n W).comp
        (Circuit.wiring signature (signedExtendSel L n b W hL))).eval interpretation x) =
      (decodeSignedMat n b (List.ofFn x)).det := by
  intro W
  have hbW : n = 0 ∨ b + 1 ≤ W := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · exact Or.inr (succ_le_detWordWidth hn b)
  set A_int := decodeSignedMat n b (List.ofFn x)
  have hA_bound : ∀ u v : Fin n, |A_int u v| ≤ (2 ^ b : ℕ) := by
    intro u v
    have ⟨hlo, hhi⟩ := signedVal_bounds
      (fun l => (List.ofFn x).getD ((u.val * n + v.val) * (b + 1) + l) false)
      (Nat.succ_pos b)
    dsimp only [A_int, decodeSignedMat, Matrix.of_apply]
    rw [abs_le]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hlo hhi ⊢
    exact ⟨hlo, hhi.le⟩
  rw [Circuit.eval_comp, eval_wiring]
  exact twoComplementVal_eval_berkCore hA_bound (decodeZModMat_signedExtend hL hbW x)

/-- **Exact evaluation of `berkowitzDetCircuit`** [Berkowitz1984]: on every input bitstring
`x : BitString (n * n * (b + 1))`, the signed two's-complement value of the circuit output equals
`(decodeSignedMat n b (List.ofFn x)).det` over `ℤ`. -/
theorem eval_berkowitzDetCircuit_eq (n b : ℕ) (x : BitString (n * n * (b + 1))) :
    twoComplementVal ((berkowitzDetCircuit n b).eval interpretation x) =
      (decodeSignedMat n b (List.ofFn x)).det :=
  eval_berkCore_signedMat le_rfl x

/-! #### 3.5 Linear-space code certificates for `berkCore` and output predicates -/

private theorem linearSpaceCode_berkCoeffCircuit :
    LinearSpaceCodeOn
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
      (fun r h => berkCoeffCircuit r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩ ⟨r.2, h.2⟩)
      (encProd (encProd (encProd encNat encNat) encNat) encNat) encOp := by
  let encKM := encProd (encProd (encProd encNat encNat) encNat) encNat
  have hchain := Modular.linearSpaceCodeOn_binPowChain (P := fun _ : (ℕ × ℕ) × ℕ => True)
    (enc := encProd (encProd encNat encNat) encNat)
    (m := fun q => q.1.1) (W := fun q => q.1.2) (L := fun q => q.1.1 * q.1.2)
    (exp := fun q => q.2) (steps := fun q => Nat.size q.1.1)
    (by space) (by space) (by space) (by space)
    (Modular.linearSpaceCode_vecMatMul.comp_param (fst _ _) (fun _ _ => trivial))
    (fun q _ => Modular.gateOutputs_vecMatMul q.1.1 q.1.2)
  have hinit := LinearSpaceCodeOn.wiring (σ := signature) (enc := encKM) (encOp := encOp)
    (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
    (fun r h => berkBinPowInitSel r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩) (by space) (by space)
    (fun q =>
      let n := q.1.1.1.1
      let W := q.1.1.1.2
      let k := q.1.1.2
      if q.2 < 2 then q.2
      else if q.2 < 2 + n * W then
        let t := q.2 - 2
        if k < t / W then 2 + (k * n + t / W) * W + t % W else 0
      else
        let t := q.2 - 2 - n * W
        let uv := t / W
        if k < uv / n ∧ k < uv % n then 2 + t else 0)
    (by space)
    (fun r h i => by
      refine Fin.addCases (fun b => by simp [berkBinPowInitSel]; omega)
        (Fin.addCases (fun a => ?_) (fun b => ?_)) i
      · simp only [berkBinPowInitSel, Fin.addCases_right, Fin.addCases_left, Fin.val_natAdd,
          Fin.val_castAdd, ite_eq_right (show ¬ 2 + a.val < 2 by omega),
          ite_eq_left (show 2 + a.val < 2 + r.1.1.1 * r.1.1.2 by omega), Nat.add_sub_cancel_left]
        by_cases hc : r.1.2 < a.val / r.1.1.2
        · rw [ite_eq_left hc, ite_eq_left (show (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm a).1.val from hc)]
          simp only [Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv_apply_val,
            finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
          ring
        · rw [ite_eq_right hc, ite_eq_right (show ¬ (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm a).1.val from hc)]
          rfl
      · simp only [berkBinPowInitSel, Fin.addCases_right, Fin.val_natAdd,
          ite_eq_right (show ¬ 2 + (r.1.1.1 * r.1.1.2 + b.val) < 2 by omega),
          ite_eq_right (show ¬ 2 + (r.1.1.1 * r.1.1.2 + b.val) < 2 + r.1.1.1 * r.1.1.2 by omega),
          show 2 + (r.1.1.1 * r.1.1.2 + b.val) - 2 - r.1.1.1 * r.1.1.2 = b.val by omega]
        by_cases hc : r.1.2 < b.val / r.1.1.2 / r.1.1.1 ∧ r.1.2 < b.val / r.1.1.2 % r.1.1.1
        · rw [ite_eq_left hc, ite_eq_left (show (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).1.val ∧
              (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).2.val from hc)]
          rfl
        · rw [ite_eq_right hc, ite_eq_right (show ¬ ((⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).1.val ∧
              (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
              (finProdFinEquiv.symm (finProdFinEquiv.symm b).1).2.val) from hc)]
          rfl)
  have htake := LinearSpaceCodeOn.wiring (σ := signature) (enc := encKM) (encOp := encOp)
    (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
    (fun r _ t => Fin.natAdd 2 (Fin.castAdd (r.1.1.1 * r.1.1.1 * r.1.1.2) t))
    (by space) (by space) (fun q => 2 + q.2) (by space) (fun _ _ _ => rfl)
  have hnc := LinearSpaceCodeOn.wiring (σ := signature) (enc := encKM) (encOp := encOp)
    (P := fun r => (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
    (fun r h => berkNegColSel r.1.1.1 r.1.1.2 ⟨r.1.2, h.1.2⟩) (by space) (by space)
    (fun q => if q.1.1.2 < q.2 / q.1.1.1.2 then 2 + q.1.1.1.1 * q.1.1.1.1 * q.1.1.1.2 + q.2 else 0)
    (by space)
    (fun r h i => by
      dsimp only [berkNegColSel]
      by_cases hc : r.1.2 < i.val / r.1.1.2
      · rw [ite_eq_left hc, ite_eq_left (show (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
            (finProdFinEquiv.symm i).1.val from hc)]
        simp only [Fin.val_natAdd]
        omega
      · rw [ite_eq_right hc, ite_eq_right (show ¬ (⟨r.1.2, h.1.2⟩ : Fin r.1.1.1).val <
            (finProdFinEquiv.symm i).1.val from hc)]
        rfl)
  exact LinearSpaceCodeOn.comp arity_le_two
    (Modular.linearSpaceCode_dotProduct.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1)
      (by space) (fun _ _ => trivial))
    (LinearSpaceCodeOn.append arity_le_two
      (LinearSpaceCodeOn.comp arity_le_two htake
        (LinearSpaceCodeOn.comp arity_le_two
          (hchain.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => (r.1.1, r.2))
            (by space) (fun _ _ => trivial)) hinit))
      hnc)

private theorem linearSpaceCode_berkMatCircuit :
    LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => berkMatCircuit q.1.1 q.1.2 ⟨q.2, h.2⟩)
      (encProd (encProd encNat encNat) encNat) encOp := by
  let encK := encProd (encProd encNat encNat) encNat
  let encKM := encProd encK encNat
  have hneg_elem : LinearSpaceCodeOn (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
      (True ∧ r.1.2 < r.1.1.1) ∧ r.2 < r.1.1.1)
      (fun r h => (Modular.negWord r.1.1.2).comp
        (Circuit.wiring signature fun l : Fin r.1.1.2 =>
          finProdFinEquiv (finProdFinEquiv (⟨r.2, h.2⟩, ⟨r.1.2, h.1.2⟩), l)))
      encKM encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (Modular.linearSpaceCode_negWord.comp_param (f := fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.2)
        (by space) (fun _ _ => trivial))
      (LinearSpaceCodeOn.wiring (σ := signature) (enc := encKM) (encOp := encOp)
        (fun r h l => finProdFinEquiv (finProdFinEquiv (⟨r.2, h.2⟩, ⟨r.1.2, h.1.2⟩), l))
        (by space) (by space) (fun q => (q.1.2 * q.1.1.1.1 + q.1.1.2) * q.1.1.1.2 + q.2)
        (by space) (fun _ _ _ => by simp only [finProdFinEquiv_apply_val]; ring))
  have hprep : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => berkPrep q.1.1 q.1.2 ⟨q.2, h.2⟩) encK encOp :=
    LinearSpaceCodeOn.append arity_le_two
      (linearSpaceCodeOn_zeroOne (by space))
      (LinearSpaceCodeOn.append arity_le_two (LinearSpaceCodeOn.id (by space))
        (LinearSpaceCodeOn.appendFamily arity_le_two (by space) hneg_elem
          (fun _ _ _ _ => by simp)))
  have htoe := LinearSpaceCodeOn.wiring (σ := signature) (enc := encK) (encOp := encOp)
    (P := fun q => True ∧ q.2 < q.1.1)
    (fun q h => berkToeplitzSel q.1.1 q.1.2 ⟨q.2, h.2⟩) (by space) (by space)
    (fun r =>
      let n := r.1.1.1
      let W := r.1.1.2
      let k := r.1.2
      let ij := r.2 / W
      let l := r.2 % W
      let i := ij / (n + 1)
      let j := ij % (n + 1)
      if j ≤ i ∧ i ≤ n - k ∧ j < n - k then
        if i = j then if l = 0 then 1 else 0
        else if i - j = 1 then 2 + n * n * W + (k * W + l)
        else 2 + n * n * W + n * W + ((i - j - 2) * W + l)
      else 0)
    (by space)
    (fun q h idx => by
      dsimp only [berkToeplitzSel]
      let r1 := (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).1.val
      let r2 := (finProdFinEquiv.symm (finProdFinEquiv.symm idx).1).2.val
      let r3 := (finProdFinEquiv.symm idx).2.val
      change (if r2 ≤ r1 ∧ r1 ≤ q.1.1 - q.2 ∧ r2 < q.1.1 - q.2 then
        if r1 = r2 then if r3 = 0 then 1 else 0
        else if r1 - r2 = 1 then 2 + q.1.1 * q.1.1 * q.1.2 + (q.2 * q.1.2 + r3)
        else 2 + q.1.1 * q.1.1 * q.1.2 + q.1.1 * q.1.2 + ((r1 - r2 - 2) * q.1.2 + r3) else 0) = _
      by_cases h1 : r2 ≤ r1 ∧ r1 ≤ q.1.1 - q.2 ∧ r2 < q.1.1 - q.2
      · rw [ite_eq_left h1, dite_eq_left h1]
        by_cases h2 : r1 = r2
        · rw [ite_eq_left h2, ite_eq_left h2]
          by_cases h3 : r3 = 0
          · rw [ite_eq_left h3, ite_eq_left h3]
            rfl
          · rw [ite_eq_right h3, ite_eq_right h3]
            rfl
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : r1 - r2 = 1
          · rw [ite_eq_left h3, ite_eq_left h3]
            simp only [Fin.val_castAdd, Fin.val_natAdd, finProdFinEquiv_apply_val]
            ring
          · rw [ite_eq_right h3, ite_eq_right h3]
            simp only [Fin.val_natAdd, finProdFinEquiv_apply_val]
            ring
      · rw [ite_eq_right h1, dite_eq_right h1]
        rfl)
  have hcoeffs : LinearSpaceCodeOn (fun q : (ℕ × ℕ) × ℕ => True ∧ q.2 < q.1.1)
      (fun q h => Circuit.appendFamily fun m : Fin q.1.1 =>
        berkCoeffCircuit q.1.1 q.1.2 ⟨q.2, h.2⟩ m)
      encK encOp :=
    LinearSpaceCodeOn.appendFamily arity_le_two (by space) linearSpaceCode_berkCoeffCircuit
      (fun _ _ _ _ => by simp only [size_berkCoeffCircuit])
  exact LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.comp arity_le_two htoe
      (LinearSpaceCodeOn.append arity_le_two (LinearSpaceCodeOn.id (by space)) hcoeffs))
    hprep

private theorem linearSpaceCode_berkCore :
    LinearSpaceCode (fun p : ℕ × ℕ => berkCore p.1 p.2) (encProd encNat encNat) encOp := by
  have hidMat : LinearSpaceCode (fun p : ℕ × ℕ => idMatCircuit (p.1 + 1) p.2 (p.1 * p.1 * p.2))
      (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd encNat encNat) (encOp := encOp)
        (fun p _ => Modular.idMatSel (p.1 + 1) p.2) (budget_const 2) (by space)
        (fun q =>
          let m := q.1.1 + 1
          let uc := q.2 / q.1.2
          if uc / m = uc % m ∧ q.2 % q.1.2 = 0 then 1 else 0)
        (by space)
        (fun p _ idx => by
          simp only [Modular.idMatSel, Fin.ext_iff, finProdFinEquiv_symm_apply,
            Fin.coe_divNat, Fin.coe_modNat]
          split_ifs <;> rfl))
      (linearSpaceCodeOn_zeroOne (by space))
  have hprod : LinearSpaceCode (fun p : ℕ × ℕ =>
      Circuit.balanced (Modular.matMul (p.1 + 1) p.2)
        (idMatCircuit (p.1 + 1) p.2 (p.1 * p.1 * p.2)) (List.ofFn (berkMatCircuit p.1 p.2)))
      (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.balanced arity_le_two (fst _ _)
      (Modular.linearSpaceCode_matMul.comp_param (f := fun p : ℕ × ℕ => (p.1 + 1, p.2))
        (by space) (fun _ _ => trivial))
      hidMat linearSpaceCode_berkMatCircuit
      (fun _ _ _ _ => by simp only [size_berkMatCircuit])
      (fun p _ => Modular.gateOutputs_matMul (p.1 + 1) p.2)
  have hentry : LinearSpaceCode (fun p : ℕ × ℕ =>
      (Circuit.wiring signature fun l : Fin p.2 =>
        finProdFinEquiv
          (finProdFinEquiv (⟨p.1, Nat.lt_succ_self p.1⟩, (0 : Fin (p.1 + 1))), l)).comp
        (Circuit.balanced (Modular.matMul (p.1 + 1) p.2)
          (idMatCircuit (p.1 + 1) p.2 (p.1 * p.1 * p.2)) (List.ofFn (berkMatCircuit p.1 p.2))))
      (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      (LinearSpaceCodeOn.wiring (σ := signature) (enc := encProd encNat encNat) (encOp := encOp)
        (fun p _ l =>
          finProdFinEquiv
            (finProdFinEquiv (⟨p.1, Nat.lt_succ_self p.1⟩, (0 : Fin (p.1 + 1))), l))
        (by space) (snd _ _) (fun q => q.1.1 * (q.1.1 + 1) * q.1.2 + q.2) (by space)
        (fun _ _ _ => by
          simp only [finProdFinEquiv_apply_val, Fin.val_zero]
          ring))
      hprod
  refine (LinearSpaceCodeOn.dite (P := fun _ : ℕ × ℕ => True)
    (by space : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => decide (p.1 % 2 = 1))
      (encProd encNat encNat) encBool fun p => (encProd encNat encNat p).length)
    (LinearSpaceCodeOn.comp arity_le_two
      (Modular.linearSpaceCode_negWord.comp_param (snd encNat encNat) (fun _ _ => trivial))
      (hentry.mono fun _ _ => trivial))
    (hentry.mono fun _ _ => trivial)).of_code_eq fun p _ => by
      dsimp only [berkCore]
      by_cases h : p.1 % 2 = 1 <;> simp [h]

private def isZeroCircuit (W : ℕ) : Circuit signature W 1 :=
  (Circuit.oneGate Op.not ![0]).comp
    (Circuit.balanced (Circuit.oneGate Op.or ![0, 1])
      (Circuit.oneGate (Op.const false) Fin.elim0)
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i))

private theorem eval_isZeroCircuit {W : ℕ} (v : BitString W) :
    (isZeroCircuit W).eval interpretation v 0 = true ↔ ∀ i : Fin W, v i = false := by
  have hor : ((Circuit.balanced (Circuit.oneGate Op.or ![0, 1])
      (Circuit.oneGate (Op.const false) Fin.elim0)
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i)).eval
        interpretation v 0) =
      ((List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i).any
        fun C => C.eval interpretation v 0) :=
    eval_balanced_hom (Circuit.oneGate Op.or ![0, 1]) (Circuit.oneGate (Op.const false) Fin.elim0)
      v (fun u => u 0) (fun l => l.any fun C => C.eval interpretation v 0)
      (by simp [interpretation]) (fun C => by simp)
      (fun l₁ l₂ u v' _ _ hu hv => by
        simp [interpretation, Fin.append, Fin.addCases, hu, hv, List.any_append])
      (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i)
  simp only [isZeroCircuit, Circuit.eval_comp, eval_oneGate, interpretation, Matrix.cons_val_zero,
    hor, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_ofFn,
    not_exists, not_and]
  constructor
  · intro h i hi
    exact h _ ⟨i, rfl⟩ (by simpa [eval_wiring] using hi)
  · rintro h _ ⟨i, rfl⟩ hi
    have := h i
    simp [eval_wiring, this] at hi

private theorem depth_isZeroCircuit_le (W : ℕ) : (isZeroCircuit W).depth ≤ Nat.clog 2 W + 2 := by
  have hbal := depth_balanced_le (Circuit.oneGate Op.or ![0, 1])
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (l := List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i) (D := 1)
    (fun C hC => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hC; simp) (fun _ => by rw [depth_oneGate])
  simp only [List.length_ofFn, depth_oneGate, one_mul] at hbal
  exact (depth_comp_le _ _).trans (by rw [depth_oneGate]; omega)

private theorem size_isZeroCircuit_le (W : ℕ) : (isZeroCircuit W).size ≤ W + 2 := by
  have hbal := size_balanced_le (Circuit.oneGate Op.or ![0, 1])
    (Circuit.oneGate (Op.const false) Fin.elim0)
    (List.ofFn fun i : Fin W => Circuit.wiring signature fun _ : Fin 1 => i)
  simp only [List.map_ofFn, Function.comp_def, size_wiring, List.sum_ofFn, Finset.sum_const_zero,
    List.length_ofFn, size_oneGate, mul_one] at hbal
  simp only [isZeroCircuit, size_comp, size_oneGate]; omega

private theorem linearSpaceCode_isZeroCircuit : LinearSpaceCode isZeroCircuit encNat encOp := by
  have hleaf : LinearSpaceCodeOn (fun p : ℕ × ℕ => True ∧ p.2 < p.1)
      (fun p h => Circuit.wiring signature fun _ : Fin 1 => (⟨p.2, h.2⟩ : Fin p.1))
      (encProd encNat encNat) encOp :=
    LinearSpaceCodeOn.wiring (fun p h _ => ⟨p.2, h.2⟩) (fst _ _) (budget_const 1)
      (fun q => q.1.2) (by space) (fun _ _ _ => rfl)
  exact LinearSpaceCodeOn.comp arity_le_two
    (LinearSpaceCodeOn.oneGate (σ := signature) Op.not (fun _ _ => ![0]) (budget_const 1)
      ![fun _ => 0] (fun j => by fin_cases j; exact budget_const 0)
      (fun _ _ j => by fin_cases j; rfl))
    (LinearSpaceCodeOn.balanced arity_le_two (of_inO ComputableInDegree.id'.inO_one)
      (LinearSpaceCodeOn.oneGate (σ := signature) Op.or (fun _ _ => ![0, 1]) (budget_const 2)
        ![fun _ => 0, fun _ => 1]
        (fun j => by
          fin_cases j
          · exact budget_const 0
          · exact budget_const 1)
        (fun _ _ j => by fin_cases j <;> rfl))
      (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
        (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0)
        (fun _ _ j => j.elim0))
      hleaf (fun _ _ _ _ => rfl) (fun _ _ => GateOutputs.oneGate _ _))

private def predCircuit (mode W : ℕ) (hW : 1 ≤ W) : Circuit signature W 1 :=
  if mode = 0 then isZeroCircuit W
  else if mode = 1 then Circuit.oneGate Op.not ![⟨W - 1, by omega⟩]
  else Circuit.wiring signature fun _ : Fin 1 => ⟨0, by omega⟩

private theorem linearSpaceCodeOn_predCircuit (mode : ℕ) :
    LinearSpaceCodeOn (fun W : ℕ => 1 ≤ W) (fun W hW => predCircuit mode W hW) encNat encOp := by
  dsimp only [predCircuit]
  split_ifs
  · exact linearSpaceCode_isZeroCircuit.mono fun _ _ => trivial
  · exact LinearSpaceCodeOn.oneGate (σ := signature) Op.not (fun W hW => ![⟨W - 1, by omega⟩])
      (of_inO ComputableInDegree.id'.inO_one) ![fun W => W - 1]
      (fun j => by fin_cases j; simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; space)
      (fun _ _ j => by fin_cases j; rfl)
  · exact LinearSpaceCodeOn.wiring (fun W hW _ => ⟨0, by omega⟩)
      (of_inO ComputableInDegree.id'.inO_one) (budget_const 1) (fun _ => 0) (budget_const 0)
      (fun _ _ _ => rfl)

private def boolExtendCircuit (L n W : ℕ) (hL : n * n ≤ L) :
    Circuit signature L (n * n * W) :=
  (Circuit.wiring signature fun idx : Fin (n * n * W) =>
    let uvl := finProdFinEquiv.symm idx
    let uv := finProdFinEquiv.symm uvl.1
    if uvl.2.val = 0 then
      Fin.castAdd 1 ⟨uv.1.val * n + uv.2.val,
        (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt uv.1.isLt uv.2.isLt).trans_le hL⟩
    else Fin.last L).comp
    ((Circuit.id signature L).append (Circuit.oneGate (Op.const false) Fin.elim0))

private theorem decodeZModMat_boolExtend {L n W : ℕ} (hL : n * n ≤ L) (hW : 1 ≤ W)
    (x : BitString L) :
    decodeZModMat n W ((boolExtendCircuit L n W hL).eval interpretation x) =
      (decodeBoolMat n (List.ofFn x)).map (Int.castRingHom (ZMod (2 ^ W))) := by
  refine Matrix.ext fun u v => ?_
  simp only [decodeZModMat, decodeBoolMat, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom]
  have hlt : u.val * n + v.val < L :=
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt v.isLt).trans_le hL
  have hbit : (List.ofFn x).getD (u.val * n + v.val) false = x ⟨u.val * n + v.val, hlt⟩ := by
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [hbit]
  cases hx : x ⟨u.val * n + v.val, hlt⟩
  · have hword : BitString.block ((boolExtendCircuit L n W hL).eval interpretation x)
        (finProdFinEquiv (u, v)) = fun _ : Fin W => false := by
      funext l
      simp only [BitString.block_apply, boolExtendCircuit, Circuit.eval_comp, eval_wiring,
        Function.comp_apply, eval_append, Circuit.id, Equiv.symm_apply_apply]
      by_cases hl : l.val = 0
      · simp only [hl, ↓reduceIte, Fin.append_left, Function.comp_apply, id_eq, hx]
      · simp only [hl, ↓reduceIte, show Fin.last L = Fin.natAdd L (0 : Fin 1) from rfl,
          Fin.append_right, eval_oneGate, interpretation]
    rw [hword, BitString.val_equivFin_false, Nat.cast_zero]
    simp
  · have hword : BitString.block ((boolExtendCircuit L n W hL).eval interpretation x)
        (finProdFinEquiv (u, v)) = fun l : Fin W => decide (l.val = 0) := by
      funext l
      simp only [BitString.block_apply, boolExtendCircuit, Circuit.eval_comp, eval_wiring,
        Function.comp_apply, eval_append, Circuit.id, Equiv.symm_apply_apply]
      by_cases hl : l.val = 0
      · simp only [hl, ↓reduceIte, Fin.append_left, Function.comp_apply, id_eq, hx, decide_true]
      · simp only [hl, ↓reduceIte, show Fin.last L = Fin.natAdd L (0 : Fin 1) from rfl,
          Fin.append_right, eval_oneGate, interpretation, decide_false]
    rw [hword, ← wordSum_eq_equivFin, wordSum_congr (g := fun l => decide (l = 0))
      (fun l hl => by simp [hl]), wordSum_one_at_zero hW, Nat.cast_one]
    simp

/-- `intMatDim L` is computable in linear space `O((encNat L).length)` via `StoredCount.countWith`,
matching `InSpace.natSqrt`. -/
private theorem intMatDim_inSpace :
    ComputableInSpaceWithOutput intMatDim encNat encNat (fun L => (encNat L).length) := by
  let test : ℕ × ℕ → Bool := fun p => decide ((p.1 + 1) * (p.1 + 1) * (p.1 + 2) ≤ p.2)
  have hid : ComputableInSpaceWithOutput _root_.id encNat encNat (fun L => (encNat L).length) :=
    of_inO (ComputableInOWithOutput.of_eq (f := _root_.id) fun _ => rfl)
  have htest : ComputableInSpaceWithOutput test (encProd encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length) :=
    (by space : ComputableInSpaceWithOutput test (encProd encNat encNat) encBool
      fun p => (encProd encNat encNat p).length).weaken (.of_le_linear 2 2 fun p => by enc_len)
  have hcount : ComputableInSpaceWithOutput (fun L => (List.range L).countP fun i => test (i, L))
      encNat encNat (fun L => (encNat L).length) :=
    (countWith hid htest).weaken (.of_le_linear 2 0 fun L => by
      have := Nat.log2_le_self (encNat L).length; omega)
  exact hcount.of_enc_eq fun _ => rfl

end CircuitCompiler

/-! ### Part 4: `L`-Uniform `NC²` Membership & `DSPACE((log₂ n)²)` Corollaries -/

section LogspaceUniformNC

private theorem pos_of_sq_mul_eq {d s L : ℕ} (hL : 0 < L) (heq : d * d * s = L) : 1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  simp [hd0] at heq
  omega

private theorem berkDepth_le_log_sq {L d W Kw : ℕ}
    (hd : d ≤ L + 1) (hW : W ≤ Kw * (L + 1) ^ 2 + Kw) :
    (Nat.size d + Nat.clog 2 d + 1) *
      (12 * Nat.clog 2 ((d + 1) * W) + 2 * Nat.size W + 8) +
      4 * Nat.size W + Nat.clog 2 W + 25 ≤
    1000 * (Nat.size (2 * Kw + 4) + 4) * (Nat.log 2 L + 1) ^ 2 := by
  set lg := Nat.log 2 L + 1
  have hL_lt : L + 1 ≤ 2 ^ lg := by
    by_cases hL0 : L = 0
    · subst hL0; decide
    · exact Nat.lt_pow_succ_log_self one_lt_two L
  have hsz_dim : Nat.size d ≤ lg + 2 := Nat.size_le.mpr <|
    (hd.trans hL_lt).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  have hclog_dim : Nat.clog 2 d ≤ lg + 2 := by
    rw [Nat.clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le d 1)).trans hsz_dim
  have hsz_nW : Nat.size ((d + 1) * W) ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L)
    have h2' : 2 * (2 * Kw + 2) < 2 ^ (Nat.size (2 * Kw + 4) + 2) := by
      have := Nat.lt_size_self (2 * Kw + 4)
      rw [pow_add]
      nlinarith
    have h3' : (L + 1) ^ 3 ≤ 2 ^ (3 * lg) :=
      (Nat.pow_le_pow_left hL_lt 3).trans_eq (by rw [← pow_mul, mul_comm])
    refine Nat.size_le.mpr <|
      calc (d + 1) * W ≤ (2 * (L + 1)) * ((2 * Kw + 2) * (L + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) (by nlinarith)
        _ = 2 * (2 * Kw + 2) * (L + 1) ^ 3 := by ring
        _ < 2 ^ (Nat.size (2 * Kw + 4) + 2) * 2 ^ (3 * lg) :=
            Nat.mul_lt_mul_of_lt_of_le' h2' h3' (Nat.pow_pos (Nat.succ_pos L))
        _ ≤ 2 ^ (Nat.size (2 * Kw + 4) + 3 * lg + 4) := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right two_pos (by omega)
  have hclog_nW : Nat.clog 2 ((d + 1) * W) ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 := by
    rw [Nat.clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le _ 1)).trans hsz_nW
  have hsz_W : Nat.size W ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 :=
    (Nat.size_le_size (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hsz_nW
  have hclog_W : Nat.clog 2 W ≤ Nat.size (2 * Kw + 4) + 3 * lg + 4 := by
    rw [Nat.clog_two_eq_size_pred]
    exact (Nat.size_le_size (Nat.sub_le _ 1)).trans hsz_W
  set K := Nat.size (2 * Kw + 4) + 4
  have : 1 ≤ lg := Nat.succ_pos _
  have : 4 ≤ K := by dsimp only [K]; omega
  have : K ≤ K * lg := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have : lg ≤ K * lg := Nat.le_mul_of_pos_left lg (by omega)
  have : K * lg ≤ K * lg ^ 2 := Nat.mul_le_mul_left K (Nat.le_self_pow (by decide) lg)
  have hmul : (Nat.size d + Nat.clog 2 d + 1) *
      (12 * Nat.clog 2 ((d + 1) * W) + 2 * Nat.size W + 8) ≤ 600 * K * lg ^ 2 :=
    calc _ ≤ (10 * lg) * (60 * K * lg) := Nat.mul_le_mul (by omega) (by dsimp only [K]; nlinarith)
      _ = 600 * K * lg ^ 2 := by ring
  have htail : 4 * Nat.size W + Nat.clog 2 W + 25 ≤ 50 * K * lg ^ 2 := by
    have : 4 * Nat.size W + Nat.clog 2 W + 25 ≤ 5 * K + 15 * lg + 25 := by dsimp only [K]; omega
    nlinarith
  nlinarith

private def berkSliceInput (isBool : Bool) (L n b W : ℕ)
    (hL : n * n * (if isBool then 1 else b + 1) = L) : Circuit signature L (n * n * W) :=
  match isBool, hL with
  | true, hL => boolExtendCircuit L n W (by simp only [↓reduceIte, Nat.mul_one] at hL; omega)
  | false, hL => Circuit.wiring signature
      (signedExtendSel L n b W (by simp only [Bool.false_eq_true, ↓reduceIte] at hL; omega))

private def berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : ℕ) (emptyVal : Bool)
    (L : ℕ) : Circuit signature L 1 :=
  let s := if isBool then 1 else bitW L + 1
  if hv : 0 < L ∧ dim L * dim L * s = L then
    let W := detWordWidth (dim L) (bitW L)
    have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth _ _)
    (predCircuit mode W hW).comp
      ((berkCore (dim L) W).comp (berkSliceInput isBool L (dim L) (bitW L) W hv.2))
  else
    Circuit.oneGate (Op.const (if L = 0 then emptyVal else false)) Fin.elim0

private theorem linearSpaceCode_berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : ℕ)
    (emptyVal : Bool)
    (hdim_sp : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hbitW_sp : ComputableInSpaceWithOutput bitW encNat encNat fun L => (encNat L).length) :
    LinearSpaceCode (berkSliceCircuit dim bitW isBool mode emptyVal) encNat encOp := by
  let stride (L : ℕ) : ℕ := if isBool then 1 else bitW L + 1
  let width (L : ℕ) : ℕ := detWordWidth (dim L) (bitW L)
  let valid (L : ℕ) : Bool := decide (0 < L ∧ dim L * dim L * stride L = L)
  have hW_sp : ComputableInSpaceWithOutput width encNat encNat fun L => (encNat L).length := by
    space [width, detWordWidth]
  have hval_sp : ComputableInSpaceWithOutput valid encNat encBool fun L => (encNat L).length := by
    cases isBool <;> space [valid, stride]
  have hinp : LinearSpaceCodeOn (fun L => True ∧ valid L = true)
      (fun L h => berkSliceInput isBool L (dim L) (bitW L) (width L) (of_decide_eq_true h.2).2)
      encNat encOp := by
    cases isBool
    · exact LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
        (fun L h => signedExtendSel L (dim L) (bitW L) (width L) (by
          have := (of_decide_eq_true h.2).2
          simp only [stride, Bool.false_eq_true, ↓reduceIte] at this; omega))
        (of_inO ComputableInDegree.id'.inO_one) (by space)
        (fun q =>
          let L := q.1; let n := dim L; let b := bitW L; let W := width L
          let uv := q.2 / W; let l := q.2 % W
          (uv / n * n + uv % n) * (b + 1) + min l b)
        (by space)
        (fun L h idx => by
          simp only [signedExtendSel, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat])
    · exact LinearSpaceCodeOn.comp arity_le_two
        (LinearSpaceCodeOn.wiring (σ := signature) (enc := encNat) (encOp := encOp)
          (P := fun L => True ∧ valid L = true)
          (fun L h (idx : Fin (dim L * dim L * width L)) =>
            let uvl := finProdFinEquiv.symm idx
            let uv := finProdFinEquiv.symm uvl.1
            if uvl.2.val = 0 then
              Fin.castAdd 1 ⟨uv.1.val * dim L + uv.2.val,
                (Nat.mul_comm _ _ ▸
                  Nat.mul_add_lt_mul_of_lt_of_lt uv.1.isLt uv.2.isLt).trans_le (by
                  have := (of_decide_eq_true h.2).2
                  simp only [stride, ↓reduceIte, Nat.mul_one] at this; omega)⟩
            else Fin.last L)
          (by space) (by space)
          (fun q =>
            let L := q.1; let n := dim L; let W := width L
            let uv := q.2 / W; let l := q.2 % W
            if l = 0 then uv / n * n + uv % n else L)
          (by space)
          (fun L h idx => by
            simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
            by_cases h0 : idx.val % width L = 0
            · simp only [h0, ↓reduceIte, Fin.val_castAdd]
            · simp only [h0, ↓reduceIte, Fin.val_last]))
        (LinearSpaceCodeOn.append arity_le_two
          (LinearSpaceCodeOn.id (of_inO ComputableInDegree.id'.inO_one))
          (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
            (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0)
            (fun _ _ j => j.elim0)))
  have hpos : LinearSpaceCodeOn (fun L => True ∧ valid L = true)
      (fun L h =>
        have hW : 1 ≤ width L := Nat.le_of_succ_le (two_le_detWordWidth _ _)
        (predCircuit mode (width L) hW).comp
          ((berkCore (dim L) (width L)).comp
            (berkSliceInput isBool L (dim L) (bitW L) (width L) (of_decide_eq_true h.2).2)))
      encNat encOp :=
    LinearSpaceCodeOn.comp arity_le_two
      ((linearSpaceCodeOn_predCircuit mode).comp_param hW_sp fun L _ =>
        Nat.le_of_succ_le (two_le_detWordWidth _ _))
      (LinearSpaceCodeOn.comp arity_le_two
        (linearSpaceCode_berkCore.comp_param (budget_prod hdim_sp hW_sp) (fun _ _ => trivial))
        hinp)
  have hneg : LinearSpaceCodeOn (σ := signature) (n := fun L => L)
      (fun L => True ∧ valid L = false)
      (fun L _ => Circuit.oneGate (Op.const (if L = 0 then emptyVal else false)) Fin.elim0)
      encNat encOp := by
    have hz : ComputableInSpaceWithOutput (fun L : ℕ => decide (L = 0)) encNat encBool
        fun L => (encNat L).length := by space
    refine (LinearSpaceCodeOn.dite (P := fun L => True ∧ valid L = false) hz
      (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const emptyVal) (fun _ _ => Fin.elim0)
        (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0)
        (fun _ _ j => j.elim0))
      (LinearSpaceCodeOn.oneGate (σ := signature) (Op.const false) (fun _ _ => Fin.elim0)
        (of_inO ComputableInDegree.id'.inO_one) Fin.elim0 (fun j => j.elim0)
        (fun _ _ j => j.elim0))).of_code_eq fun L _ => ?_
    by_cases h0 : L = 0
    · rw [ite_eq_left h0, dite_eq_left (decide_eq_true h0)]
    · rw [ite_eq_right h0, dite_eq_right (by simp [h0])]
  refine (LinearSpaceCodeOn.dite hval_sp hpos hneg).of_code_eq fun L _ => ?_
  dsimp only [berkSliceCircuit, valid, stride, width]
  by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L <;>
    simp [hv]

private theorem polySize_berkSliceCircuit (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : ℕ)
    (emptyVal : Bool) {Kw : ℕ}
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hKw : ∀ L, detWordWidth (dim L) (bitW L) ≤ Kw * (L + 1) ^ 2 + Kw) :
    PolynomiallyBounded fun L => (berkSliceCircuit dim bitW isBool mode emptyVal L).size := by
  have hdom : PolynomiallyBounded fun L => (510 * 64 * (2 * Kw + 2) ^ 2 + 10) * (L + 1) ^ 10 := by
    fun_prop
  refine hdom.mono_of_le fun L => ?_
  dsimp only [berkSliceCircuit]
  by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
  · rw [dite_eq_left hv]
    set W := detWordWidth (dim L) (bitW L)
    have hd1 : 1 ≤ dim L := pos_of_sq_mul_eq hv.1 hv.2
    have hW1 : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth _ _)
    have hcore := size_berkCore_le hd1 hW1
    have hpred : (predCircuit mode W hW1).size ≤ W + 2 := by
      dsimp only [predCircuit]
      split_ifs
      · exact size_isZeroCircuit_le _
      · simp
      · simp
    have hinp_sz : (berkSliceInput isBool L (dim L) (bitW L) W hv.2).size ≤ 1 := by
      cases isBool <;> simp [berkSliceInput, boolExtendCircuit, Circuit.id]
    have hd_le : dim L + 1 ≤ 2 * (L + 1) := by have := hdim_le L; omega
    have hW_le : W ≤ (2 * Kw + 2) * (L + 1) ^ 2 := by
      have := hKw L; have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L); nlinarith
    have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) _
    have h1_le : 1 ≤ (dim L + 1) ^ 6 * W ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hW1)
    have hW2_le : W ^ 2 ≤ (dim L + 1) ^ 6 * W ^ 2 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
    have htot : ((predCircuit mode W hW1).comp
        ((berkCore (dim L) W).comp (berkSliceInput isBool L (dim L) (bitW L) W hv.2))).size ≤
        510 * (dim L + 1) ^ 6 * W ^ 2 := by
      simp only [size_comp]; linarith
    calc _ ≤ 510 * (dim L + 1) ^ 6 * W ^ 2 := htot
      _ ≤ 510 * (2 * (L + 1)) ^ 6 * ((2 * Kw + 2) * (L + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 510 (Nat.pow_le_pow_left hd_le 6))
            (Nat.pow_le_pow_left hW_le 2)
      _ = 510 * 64 * (2 * Kw + 2) ^ 2 * (L + 1) ^ 10 := by ring
      _ ≤ (510 * 64 * (2 * Kw + 2) ^ 2 + 10) * (L + 1) ^ 10 :=
          Nat.mul_le_mul_right _ (by omega)
  · rw [dite_eq_right hv, size_oneGate]
    exact (Nat.one_le_pow 10 _ (Nat.succ_pos L)).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Unified `LogspaceUniformNC 2` builder for all six Berkowitz determinant decision languages.
`isBool = true` uses `{0, 1}` matrix decoding (`stride = 1`, `bitW = 1`); `isBool = false` uses
`(bitW L + 1)`-bit signed two's-complement decoding (`stride = bitW L + 1`). `mode`: `0` = zero,
`1` = nonneg, `2` = odd. -/
private theorem berkLang_mem_LogspaceUniformNC_two
    (Lang : Language Bool) (dim bitW : ℕ → ℕ) (isBool : Bool) (mode : ℕ)
    (P : ℤ → Prop) (emptyVal : Bool)
    (hLang : ∀ w : List Bool, w ∈ Lang ↔
      let n := dim w.length
      let s := if isBool then 1 else bitW w.length + 1
      n * n * s = w.length ∧
      P (if isBool then (decodeBoolMat n w).det else (decodeSignedMat n (bitW w.length) w).det))
    (hP_one : P 1 ↔ emptyVal = true)
    (hP_mode : ∀ {W : ℕ} (hW : 1 ≤ W) (v : BitString W),
      (predCircuit mode W hW).eval interpretation v 0 = true ↔ P (twoComplementVal v))
    (hdim0 : dim 0 = 0)
    (hdim_le : ∀ L, dim L ≤ L + 1)
    (hbitW_le : ∃ B : ℕ, ∀ L, bitW L ≤ L + B)
    (hdim_sp : ComputableInSpaceWithOutput dim encNat encNat fun L => (encNat L).length)
    (hbitW_sp : ComputableInSpaceWithOutput bitW encNat encNat fun L => (encNat L).length)
    (hbool_b : isBool = true → ∀ L, bitW L = 1) :
    Lang ∈ LogspaceUniformNC 2 := by
  obtain ⟨Bw, hBw⟩ := hbitW_le
  have hKw : ∀ L, detWordWidth (dim L) (bitW L) ≤ (Bw + 4) * (L + 1) ^ 2 + (Bw + 4) := fun L => by
    have h1 := hdim_le L
    have h2 := hBw L
    have h3 : Nat.size (dim L + 1) ≤ L + 2 := (Nat.size_le_self _).trans (by omega)
    have hsq : L + 1 ≤ (L + 1) ^ 2 := Nat.le_self_pow (by decide) _
    dsimp only [detWordWidth]
    nlinarith
  let C := berkSliceCircuit dim bitW isBool mode emptyVal
  have hgen := LinearSpaceCode.computableInLogSpace
    (linearSpaceCode_berkSliceCircuit dim bitW isBool mode emptyVal hdim_sp hbitW_sp)
    (polySize_berkSliceCircuit dim bitW isBool mode emptyVal hdim_le hKw)
  set C_dep := 1000 * (Nat.size (2 * (Bw + 4) + 4) + 4)
  refine ⟨C, hgen, C_dep, fun L => ⟨fun x => ?_, ?_⟩⟩
  · funext j
    fin_cases j
    change (C L).eval interpretation x 0 = Lang.slice L x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have hmem : List.ofFn x ∈ Lang ↔
        dim L * dim L * (if isBool then 1 else bitW L + 1) = L ∧
        P (if isBool then (decodeBoolMat (dim L) (List.ofFn x)).det
           else (decodeSignedMat (dim L) (bitW L) (List.ofFn x)).det) := by
      generalize hw : List.ofFn x = w
      exact (hw ▸ List.length_ofFn : w.length = L) ▸ hLang w
    dsimp only [C, berkSliceCircuit]
    by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
    · rw [dite_eq_left hv]
      set W := detWordWidth (dim L) (bitW L)
      have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth _ _)
      rw [Circuit.eval_comp, hP_mode hW, hmem]
      simp only [hv.2, true_and]
      have hdet : twoComplementVal (((berkCore (dim L) W).comp
          (berkSliceInput isBool L (dim L) (bitW L) W hv.2)).eval interpretation x) =
          if isBool then (decodeBoolMat (dim L) (List.ofFn x)).det
          else (decodeSignedMat (dim L) (bitW L) (List.ofFn x)).det := by
        cases isBool with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, berkSliceInput]
          exact eval_berkCore_signedMat _ x
        | true =>
          simp only [↓reduceIte, berkSliceInput, Circuit.eval_comp]
          have h1 := hbool_b rfl L
          have hle : dim L * dim L ≤ L := le_of_eq (by simpa using hv.2)
          exact twoComplementVal_eval_berkCore
            (fun u v => by
              dsimp only [decodeBoolMat, Matrix.of_apply]
              rw [h1]
              split_ifs <;> norm_num)
            (decodeZModMat_boolExtend hle hW x)
      rw [hdet]
    · rw [dite_eq_right hv, eval_oneGate]
      simp only [not_and_or, not_lt, Nat.le_zero] at hv
      rcases hv with rfl | hne
      · have : IsEmpty (Fin (dim 0)) := hdim0.symm ▸ (inferInstance : IsEmpty (Fin 0))
        simp only [↓reduceIte, interpretation, hmem, hdim0, Nat.zero_mul, true_and,
          Matrix.det_isEmpty, ite_self, hP_one]
      · have hL0 : L ≠ 0 := fun h => hne (by simp [h, hdim0])
        simp only [hL0, ↓reduceIte, interpretation, Bool.false_eq_true, false_iff, hmem]
        exact fun hm => hne hm.1
  · dsimp only [C, berkSliceCircuit]
    by_cases hv : 0 < L ∧ dim L * dim L * (if isBool then 1 else bitW L + 1) = L
    · rw [dite_eq_left hv]
      set W := detWordWidth (dim L) (bitW L)
      have hW : 1 ≤ W := Nat.le_of_succ_le (two_le_detWordWidth _ _)
      have hpred : (predCircuit mode W hW).depth ≤ Nat.clog 2 W + 2 := by
        dsimp only [predCircuit]
        split_ifs
        · exact depth_isZeroCircuit_le _
        · rw [depth_oneGate]
          omega
        · rw [depth_wiring]
          omega
      have hinp : (berkSliceInput isBool L (dim L) (bitW L) W hv.2).depth ≤ 1 := by
        cases isBool
        · simp [berkSliceInput]
        · dsimp only [berkSliceInput, boolExtendCircuit]
          exact (depth_comp_le _ _).trans (by
            rw [depth_wiring, Nat.zero_add]
            exact (depth_append_le _ _).trans
              (max_le (by simp [Circuit.id]) (by rw [depth_oneGate])))
      have hcore := depth_berkCore_le (dim L) W
      have h1 := depth_comp_le (predCircuit mode W hW)
        ((berkCore (dim L) W).comp (berkSliceInput isBool L (dim L) (bitW L) W hv.2))
      have h2 := depth_comp_le (berkCore (dim L) W)
        (berkSliceInput isBool L (dim L) (bitW L) W hv.2)
      change ((predCircuit mode W hW).comp
        ((berkCore (dim L) W).comp (berkSliceInput isBool L (dim L) (bitW L) W hv.2))).depth ≤ _
      refine le_trans ?_ (berkDepth_le_log_sq (W := W) (hdim_le L) (hKw L))
      omega
    · rw [dite_eq_right hv, depth_oneGate]
      have hCpos : 1 ≤ C_dep := Nat.mul_pos (by decide) (Nat.succ_pos _)
      exact (Nat.one_le_pow 2 _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ hCpos)

private theorem predMode_zero {W : ℕ} (hW : 1 ≤ W) (v : BitString W) :
    (predCircuit 0 W hW).eval interpretation v 0 = true ↔ twoComplementVal v = 0 := by
  simp only [predCircuit, ↓reduceIte, eval_isZeroCircuit, twoComplementVal,
    signedVal_eq_zero_iff _ hW]
  exact ⟨fun h l hl => by simp [hl, h ⟨l, hl⟩], fun h i => by simpa [i.isLt] using h i.val i.isLt⟩

private theorem predMode_nonneg {W : ℕ} (hW : 1 ≤ W) (v : BitString W) :
    (predCircuit 1 W hW).eval interpretation v 0 = true ↔ 0 ≤ twoComplementVal v := by
  simp only [predCircuit, one_ne_zero, ↓reduceIte, eval_oneGate, interpretation,
    Matrix.cons_val_zero, Bool.not_eq_true', twoComplementVal, signedVal_nonneg_iff _ hW,
    show W - 1 < W by omega, ↓reduceDIte]

private theorem predMode_odd {W : ℕ} (hW : 1 ≤ W) (v : BitString W) :
    (predCircuit 2 W hW).eval interpretation v 0 = true ↔ twoComplementVal v % 2 ≠ 0 := by
  simp only [predCircuit, OfNat.ofNat_ne_zero, (by decide : 2 ≠ 1), ↓reduceIte, eval_wiring,
    twoComplementVal, signedVal_mod_two_ne_zero_iff _ hW, show 0 < W by omega, ↓reduceDIte]
  rfl

/-- **Boolean `{0, 1}` matrix singularity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetZero_mem_LogspaceUniformNC_two : boolMatDetZero ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two boolMatDetZero Nat.sqrt (fun _ => 1) true 0 (· = 0) false
    (fun _ => by
      simp only [↓reduceIte, Nat.mul_one]
      exact Iff.rfl)
    (by decide) predMode_zero Nat.sqrt_zero (fun L => (Nat.sqrt_le_self L).trans (Nat.le_succ L))
    ⟨1, fun _ => Nat.le_add_left 1 _⟩ natSqrt (budget_const 1) (fun _ _ => rfl)

/-- **Boolean `{0, 1}` matrix determinant parity lies in `L`-uniform `NC²`** [Berkowitz1984]. -/
theorem boolMatDetOdd_mem_LogspaceUniformNC_two : boolMatDetOdd ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two boolMatDetOdd Nat.sqrt (fun _ => 1) true 2 (· % 2 ≠ 0) true
    (fun _ => by
      simp only [↓reduceIte, Nat.mul_one]
      exact Iff.rfl)
    (by decide) predMode_odd Nat.sqrt_zero (fun L => (Nat.sqrt_le_self L).trans (Nat.le_succ L))
    ⟨1, fun _ => Nat.le_add_left 1 _⟩ natSqrt (budget_const 1) (fun _ _ => rfl)

/-- **Fixed-width `b`-bit signed integer matrix singularity lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetZero_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetZero b ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two (signedMatDetZero b) (fun L => Nat.sqrt (L / (b + 1)))
    (fun _ => b) false 0 (· = 0) false (fun _ => Iff.rfl) (by decide) predMode_zero (by simp)
    (fun _ => ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans (Nat.le_succ _))
    ⟨b, fun _ => Nat.le_add_left b _⟩
    (budget_comp_linear natSqrt (budget_natDiv (of_inO ComputableInDegree.id'.inO_one)
      (budget_const (b + 1))))
    (budget_const b) (fun h => by cases h)

/-- **Fixed-width `b`-bit signed integer matrix determinant sign lies in `L`-uniform `NC²`**
[Berkowitz1984]. -/
theorem signedMatDetNonneg_mem_LogspaceUniformNC_two (b : ℕ) :
    signedMatDetNonneg b ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two (signedMatDetNonneg b) (fun L => Nat.sqrt (L / (b + 1)))
    (fun _ => b) false 1 (0 ≤ ·) true (fun _ => Iff.rfl) (by decide) predMode_nonneg (by simp)
    (fun _ => ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans (Nat.le_succ _))
    ⟨b, fun _ => Nat.le_add_left b _⟩
    (budget_comp_linear natSqrt (budget_natDiv (of_inO ComputableInDegree.id'.inO_one)
      (budget_const (b + 1))))
    (budget_const b) (fun h => by cases h)

private theorem intMatDim_le_succ (L : ℕ) : intMatDim L ≤ L + 1 := by
  have : intMatDim L ≤ (List.range L).length := List.countP_le_length
  rw [List.length_range] at this; omega

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetZero_mem_LogspaceUniformNC_two : intMatDetZero ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two intMatDetZero intMatDim intMatDim false 0 (· = 0) false
    (fun _ => Iff.rfl) (by decide) predMode_zero rfl intMatDim_le_succ ⟨1, intMatDim_le_succ⟩
    intMatDim_inSpace intMatDim_inSpace (fun h => by cases h)

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign lies in
`L`-uniform `NC²`** [Berkowitz1984]. -/
theorem intMatDetNonneg_mem_LogspaceUniformNC_two : intMatDetNonneg ∈ LogspaceUniformNC 2 :=
  berkLang_mem_LogspaceUniformNC_two intMatDetNonneg intMatDim intMatDim false 1 (0 ≤ ·) true
    (fun _ => Iff.rfl) (by decide) predMode_nonneg rfl intMatDim_le_succ ⟨1, intMatDim_le_succ⟩
    intMatDim_inSpace intMatDim_inSpace (fun h => by cases h)

/-- **Signed integer matrix singularity lies in `DSPACE((log₂ n)²)`** (Borodin simulation). -/
theorem intMatDetZero_mem_DSPACE_log2_sq :
    (intMatDetZero : Set (List Bool)) ∈ DSPACE encBits (fun n => Nat.log2 n ^ 2) :=
  LogspaceUniformNC_subset_DSPACE_log2_pow (by decide : 1 ≤ 2)
    intMatDetZero_mem_LogspaceUniformNC_two

end LogspaceUniformNC

/-! ### Part 5: `NL`-Hardness of Integer Matrix Singularity via Layered Adjugate Cofactor -/

section NLHardness

open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Instr
  _root_.Turing.CounterProgram.Expr

/-- Adjacency matrix of the `I.n`-layer DAG of an `STCONInstance` `I` on `I.n * I.n` vertices,
indexed by `r = ℓ * I.n + u` (`0 ≤ ℓ < I.n`, `0 ≤ u < I.n`). Edges advance one layer and either
wait (`u = v`) or follow a directed arc `I.adj u v = true`. -/
@[expose] def layeredAdjMat (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.of fun r c =>
    if c.val / I.n = r.val / I.n + 1 ∧
      (r.val % I.n = c.val % I.n ∨
        I.adj ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true)
    then 1 else 0

/-- Source index `(0, I.s)` lies within `I.n * I.n`. -/
theorem layeredSrc_lt (I : STCONInstance) : I.s.val < I.n * I.n := by
  have := I.s.isLt
  have := I.n_pos
  nlinarith

/-- Target index `(I.n - 1, I.t)` lies within `I.n * I.n`. -/
theorem layeredTgt_lt (I : STCONInstance) : (I.n - 1) * I.n + I.t.val < I.n * I.n := by
  have := I.t.isLt
  have hn := I.n_pos
  have h1 : (I.n - 1) * I.n + I.n = I.n * I.n := by
    rw [show (I.n - 1) * I.n + I.n = (I.n - 1 + 1) * I.n by rw [Nat.add_mul, Nat.one_mul],
      Nat.sub_add_cancel hn]
  omega

/-- **Rank-1 cofactor matrix for `STCON`**: replaces the target row `(I.n - 1, I.t)` of
`1 - layeredAdjMat I` with the source unit row `Pi.single (0, I.s) 1`. Its entries lie in
`{-1, 0, 1}` and its determinant equals the number of directed walks from `(0, I.s)` to
`(I.n - 1, I.t)` in the layered DAG, hence `det = 0 ↔ I ∉ STCON`. -/
@[expose] def stconToDetMatrix (I : STCONInstance) :
    Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ :=
  Matrix.updateRow (1 - layeredAdjMat I)
    ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
    (Pi.single ⟨I.s.val, layeredSrc_lt I⟩ 1)

private theorem layeredAdjMat_nonneg (I : STCONInstance) (r c : Fin (I.n * I.n)) :
    0 ≤ layeredAdjMat I r c := by
  dsimp only [layeredAdjMat, Matrix.of_apply]
  split_ifs <;> norm_num

private theorem layeredAdjMat_pow_nonneg (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)), 0 ≤ (layeredAdjMat I ^ d) r c := by
  intro d
  induction d with
  | zero =>
    intro r c
    by_cases h : r = c
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ d ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih r k) (layeredAdjMat_nonneg I k c)

private theorem layeredAdjMat_pow_layer (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)),
      (layeredAdjMat I ^ d) r c ≠ 0 → c.val / I.n = r.val / I.n + d := by
  intro d
  induction d with
  | zero =>
    intro r c hne
    by_cases h : r = c
    · subst h; omega
    · simp [Matrix.one_apply_ne h] at hne
  | succ d ih =>
    intro r c hne
    rw [pow_succ, Matrix.mul_apply] at hne
    have hex : ∃ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero fun k _ => hall k)
    obtain ⟨k, hk⟩ := hex
    have h1 : (layeredAdjMat I ^ d) r k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : layeredAdjMat I k c ≠ 0 := right_ne_zero_of_mul hk
    have hl1 := ih r k h1
    dsimp only [layeredAdjMat, Matrix.of_apply] at h2
    have hl2 : c.val / I.n = k.val / I.n + 1 := by
      by_contra hne'
      simp [hne'] at h2
    omega

private theorem layeredAdjMat_pow_n_eq_zero (I : STCONInstance) :
    layeredAdjMat I ^ I.n = 0 := by
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.zero_apply]
  by_contra hne
  have hl := layeredAdjMat_pow_layer I I.n r c hne
  have hc : c.val / I.n < I.n := Nat.div_lt_of_lt_mul c.isLt
  exact (Nat.le_add_left I.n (r.val / I.n)).not_gt (hl ▸ hc)

private theorem layeredAdjMat_pow_pos_iff (I : STCONInstance) :
    ∀ d (r c : Fin (I.n * I.n)),
      0 < (layeredAdjMat I ^ d) r c ↔
        c.val / I.n = r.val / I.n + d ∧
        Relation.RelatesInSteps (Relation.ReflGen I.Adj)
          ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ d := by
  intro d
  induction d with
  | zero =>
    intro r c
    simp only [pow_zero, Nat.add_zero]
    constructor
    · intro hpos
      by_cases hrc : r = c
      · exact hrc ▸ ⟨rfl, .refl _⟩
      · simp [Matrix.one_apply_ne hrc] at hpos
    · rintro ⟨hdiv, hrel⟩
      have hmod_fin : (⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) =
          ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ := by
        generalize (⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = a at hrel
        generalize (⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = b at hrel
        cases hrel
        rfl
      have hrc : r = c := Fin.ext <| by
        have hm : r.val % I.n = c.val % I.n := congrArg Fin.val hmod_fin
        rw [← Nat.div_add_mod r.val I.n, ← Nat.div_add_mod c.val I.n, hdiv, hm]
      subst hrc
      simp
  | succ d ih =>
    intro r c
    rw [pow_succ, Matrix.mul_apply, Relation.RelatesInSteps.succ_iff]
    have hsum_pos :
        0 < ∑ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ↔
          ∃ k : Fin (I.n * I.n), 0 < (layeredAdjMat I ^ d) r k ∧ 0 < layeredAdjMat I k c := by
      constructor
      · intro hpos
        by_contra hall
        push Not at hall
        have hle : ∑ k : Fin (I.n * I.n), (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≤ 0 := by
          refine Finset.sum_nonpos fun k _ => ?_
          have h1 := layeredAdjMat_pow_nonneg I d r k
          have h2 := layeredAdjMat_nonneg I k c
          by_cases hp : 0 < (layeredAdjMat I ^ d) r k
          · exact mul_nonpos_of_nonneg_of_nonpos h1 (hall k hp)
          · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) h2
        omega
      · rintro ⟨k, h1, h2⟩
        have hsingle : (layeredAdjMat I ^ d) r k * layeredAdjMat I k c ≤
            ∑ j : Fin (I.n * I.n), (layeredAdjMat I ^ d) r j * layeredAdjMat I j c :=
          Finset.single_le_sum (fun j _ =>
            mul_nonneg (layeredAdjMat_pow_nonneg I d r j) (layeredAdjMat_nonneg I j c))
            (Finset.mem_univ k)
        exact (mul_pos h1 h2).trans_le hsingle
    rw [hsum_pos]
    constructor
    · rintro ⟨k, h1, h2⟩
      obtain ⟨hdiv1, hrel1⟩ := (ih r k).mp h1
      dsimp only [layeredAdjMat, Matrix.of_apply] at h2
      have hcond : c.val / I.n = k.val / I.n + 1 ∧
          (k.val % I.n = c.val % I.n ∨
            I.adj ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩
              ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true) := by
        by_contra hc
        simp [hc] at h2
      refine ⟨by omega, ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩, hrel1, ?_⟩
      rcases hcond.2 with heq | hadj
      · rw [show (⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) =
            ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ from Fin.ext heq]
      · exact .single hadj
    · rintro ⟨hdiv, b, hrel1, hstep⟩
      have hc_div : c.val / I.n < I.n := Nat.div_lt_of_lt_mul c.isLt
      have hk_lt : (r.val / I.n + d) * I.n + b.val < I.n * I.n := by
        have hb := b.isLt
        have h1 : (r.val / I.n + d + 1) * I.n ≤ I.n * I.n :=
          Nat.mul_le_mul_right I.n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      let k : Fin (I.n * I.n) := ⟨(r.val / I.n + d) * I.n + b.val, hk_lt⟩
      have hk_div : k.val / I.n = r.val / I.n + d := Nat.mul_add_div_of_lt _ b.isLt
      have hk_mod : k.val % I.n = b.val := Nat.mul_add_mod_of_lt b.isLt
      have hkb : (⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = b := Fin.ext hk_mod
      refine ⟨k, (ih r k).mpr ⟨hk_div, hkb.symm ▸ hrel1⟩, ?_⟩
      dsimp only [layeredAdjMat, Matrix.of_apply]
      have hcond : c.val / I.n = k.val / I.n + 1 ∧
          (k.val % I.n = c.val % I.n ∨
            I.adj ⟨k.val % I.n, Nat.mod_lt _ I.n_pos⟩
              ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true) := by
        refine ⟨by omega, ?_⟩
        cases hstep with
        | refl => exact Or.inl hk_mod
        | single hadj => exact Or.inr (hkb.symm ▸ hadj)
      simp [hcond]

private theorem det_one_sub_layeredAdjMat (I : STCONInstance) :
    (1 - layeredAdjMat I).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin (I.n * I.n)))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, layeredAdjMat, Matrix.of_apply]
    rw [ite_eq_right (by omega), sub_zero]
  · intro σ _ hne
    have hex : ∃ i : Fin (I.n * I.n), i.val < (σ i).val := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin (I.n * I.n), (σ i).val = ∑ i : Fin (I.n * I.n), i.val :=
        Equiv.sum_comp σ Fin.val
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin (I.n * I.n))), (σ i).val = i.val :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp hsum
      exact hne (Equiv.ext fun i => Fin.ext (heq i (Finset.mem_univ i)))
    obtain ⟨i, hi⟩ := hex
    have hzero : (1 - layeredAdjMat I) (σ i) i = 0 := by
      have hne_i : σ i ≠ i := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      have hdiv_le : i.val / I.n ≤ (σ i).val / I.n := Nat.div_le_div_right hi.le
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hne_i, layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero]
    have hprod : ∏ j : Fin (I.n * I.n), (1 - layeredAdjMat I) (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact layered path-count determinant identity**: `(stconToDetMatrix I).det` equals the
`(0, I.s) → (I.n - 1, I.t)` entry of `(layeredAdjMat I) ^ (I.n - 1)`. -/
theorem det_stconToDetMatrix_eq (I : STCONInstance) :
    (stconToDetMatrix I).det =
      ((layeredAdjMat I) ^ (I.n - 1))
        ⟨I.s.val, layeredSrc_lt I⟩ ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩ := by
  let B := layeredAdjMat I
  let S : Matrix (Fin (I.n * I.n)) (Fin (I.n * I.n)) ℤ := ∑ d ∈ Finset.range I.n, B ^ d
  have hS_mul : S * (1 - B) = 1 := by
    dsimp only [S]
    rw [mul_sub, mul_one, Finset.sum_mul]
    have hshift : ∑ d ∈ Finset.range I.n, B ^ d * B = ∑ d ∈ Finset.range I.n, B ^ (d + 1) :=
      Finset.sum_congr rfl fun d _ => (pow_succ B d).symm
    rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun d => B ^ d) I.n,
      pow_zero, layeredAdjMat_pow_n_eq_zero I, sub_zero]
  have hadj : Matrix.adjugate (1 - B) = S := by
    calc Matrix.adjugate (1 - B)
        = 1 * Matrix.adjugate (1 - B) := (Matrix.one_mul _).symm
      _ = (S * (1 - B)) * Matrix.adjugate (1 - B) := by rw [hS_mul]
      _ = S * ((1 - B) * Matrix.adjugate (1 - B)) := Matrix.mul_assoc ..
      _ = S * ((1 - B).det • (1 : Matrix _ _ ℤ)) := by rw [Matrix.mul_adjugate]
      _ = S := by rw [det_one_sub_layeredAdjMat I, one_smul, Matrix.mul_one]
  let src : Fin (I.n * I.n) := ⟨I.s.val, layeredSrc_lt I⟩
  let tgt : Fin (I.n * I.n) := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  have hdet : (stconToDetMatrix I).det = S src tgt := by
    rw [← hadj, Matrix.adjugate_apply]; rfl
  rw [hdet]
  dsimp only [S]
  rw [Matrix.sum_apply, Finset.sum_eq_single (I.n - 1)]
  · intro d hd hne
    by_contra h0
    have hl := layeredAdjMat_pow_layer I d src tgt h0
    have hsrc_div : src.val / I.n = 0 := Nat.div_eq_of_lt I.s.isLt
    have htgt_div : tgt.val / I.n = I.n - 1 := Nat.mul_add_div_of_lt _ I.t.isLt
    omega
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by have := I.n_pos; omega)) hmem

/-- **Exact singularity equivalence for `stconToDetMatrix`**: `(stconToDetMatrix I).det = 0` iff
`I ∉ STCON` (equivalently, `I ∈ STCONᶜ`). -/
theorem det_stconToDetMatrix_eq_zero_iff (I : STCONInstance) :
    (stconToDetMatrix I).det = 0 ↔ I ∉ STCON := by
  let src : Fin (I.n * I.n) := ⟨I.s.val, layeredSrc_lt I⟩
  let tgt : Fin (I.n * I.n) := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  rw [det_stconToDetMatrix_eq I]
  have hnn := layeredAdjMat_pow_nonneg I (I.n - 1) src tgt
  have hzero_iff : ((layeredAdjMat I) ^ (I.n - 1)) src tgt = 0 ↔
      ¬ 0 < ((layeredAdjMat I) ^ (I.n - 1)) src tgt := by omega
  rw [hzero_iff, layeredAdjMat_pow_pos_iff]
  have hsrc_div : src.val / I.n = 0 := Nat.div_eq_of_lt I.s.isLt
  have hsrc_mod : (⟨src.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = I.s :=
    Fin.ext (Nat.mod_eq_of_lt I.s.isLt)
  have htgt_div : tgt.val / I.n = I.n - 1 := Nat.mul_add_div_of_lt _ I.t.isLt
  have htgt_mod : (⟨tgt.val % I.n, Nat.mod_lt _ I.n_pos⟩ : Fin I.n) = I.t :=
    Fin.ext (Nat.mul_add_mod_of_lt I.t.isLt)
  rw [hsrc_div, htgt_div, hsrc_mod, htgt_mod, zero_add]
  have hreach : Relation.RelatesInSteps (Relation.ReflGen I.Adj) I.s I.t (I.n - 1) ↔
      I ∈ STCON := by
    rw [← Relation.relatesWithinSteps_iff_relatesInSteps_reflGen,
      ← Relation.LayeredVertex.reachable_iff (T := I.n - 1)]
    change Relation.ReflTransGen (Relation.LayeredVertex.Step I.Adj (I.n - 1))
      (STCON.layeredStart I).val (STCON.layeredTarget I).val ↔ I ∈ STCON
    rw [← Relation.LayeredVertex.bounded_reachable_iff (a := STCON.layeredStart I)
      (b := STCON.layeredTarget I)]
    exact STCON.layered_reachable_iff I
  simp only [true_and, hreach]

/-! #### 5.1 Two's-complement bitstring encoding of `stconToDetMatrix` & logspace emitter -/

/-- Bit `l` of the `(N + 1)`-bit two's-complement entry `(r, c)` of `stconToDetMatrix I`
(`0` → all `false`, `+1` → `decide (l = 0)`, `-1` → all `true`). -/
@[expose] def stconDetBit (I : STCONInstance) (r c l : ℕ) : Bool :=
  if r = (I.n - 1) * I.n + I.t.val then
    if c = I.s.val then decide (l = 0) else false
  else if r = c then
    decide (l = 0)
  else if c / I.n = r / I.n + 1 ∧
      (r % I.n = c % I.n ∨
        I.adj ⟨r % I.n, Nat.mod_lt _ I.n_pos⟩ ⟨c % I.n, Nat.mod_lt _ I.n_pos⟩ = true) then
    true
  else false

/-- Row-major `(N + 1)`-bit two's-complement bitstring encoding of `stconToDetMatrix I`
(`N = I.n * I.n`, total length `N * N * (N + 1)`). -/
@[expose] def stconToDetBits (I : STCONInstance) : List Bool :=
  let N := I.n * I.n
  (List.range N).flatMap fun r =>
    (List.range N).flatMap fun c =>
      (List.range (N + 1)).map (stconDetBit I r c)

private theorem getElem?_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (m q rem : ℕ)
    (h : ∀ x ∈ L, (f x).length = m) (hrem : rem < m) :
    (L.flatMap f)[q * m + rem]? = (L[q]?).bind fun x => (f x)[rem]? := by
  induction L generalizing q with
  | nil => simp
  | cons a xs ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem?_cons_zero,
        Option.bind_some]
      rw [List.getElem?_append_left (by rw [h a List.mem_cons_self]; exact hrem)]
    | succ q =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      have hlen : (f a).length = m := h a List.mem_cons_self
      rw [List.getElem?_append_right (by rw [hlen]; rw [Nat.add_mul, Nat.one_mul]; omega)]
      rw [hlen, show (q + 1) * m + rem - m = q * m + rem by rw [Nat.add_mul, Nat.one_mul]; omega]
      exact ih q (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem length_stconToDetBits (I : STCONInstance) :
    (stconToDetBits I).length = (I.n * I.n) * (I.n * I.n) * (I.n * I.n + 1) := by
  dsimp only [stconToDetBits]
  rw [List.length_flatMap_of_forall_length_eq (k := (I.n * I.n) * (I.n * I.n + 1)) (fun _ _ => by
    rw [List.length_flatMap_of_forall_length_eq (k := I.n * I.n + 1) (fun _ _ => by simp),
      List.length_range]),
    List.length_range]
  ring

private theorem getD_stconToDetBits (I : STCONInstance) {r c l : ℕ}
    (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    (stconToDetBits I).getD ((r * (I.n * I.n) + c) * (I.n * I.n + 1) + l) false =
      stconDetBit I r c l := by
  let N := I.n * I.n
  have h1 : (r * N + c) * (N + 1) + l = r * (N * (N + 1)) + (c * (N + 1) + l) := by ring
  have hrem1 : c * (N + 1) + l < N * (N + 1) :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hc hl
  rw [List.getD_eq_getElem?_getD, h1]
  dsimp only [stconToDetBits]
  rw [getElem?_flatMap_const _ _ (N * (N + 1)) r (c * (N + 1) + l) (fun _ _ => by
      rw [List.length_flatMap_of_forall_length_eq (k := N + 1) (fun _ _ => by simp [N]),
        List.length_range]) hrem1,
    List.getElem?_range hr, Option.bind_some,
    getElem?_flatMap_const _ _ (N + 1) c l (fun _ _ => by simp [N]) hl,
    List.getElem?_range hc, Option.bind_some, List.getElem?_map, List.getElem?_range hl]
  rfl

private theorem wordSum_true (W : ℕ) : wordSum (fun _ => true) W = 2 ^ W - 1 := by
  induction W with
  | zero => simp [wordSum]
  | succ W ih =>
    rw [wordSum, Finset.sum_range_succ]
    change wordSum (fun _ => true) W + (true).toNat * 2 ^ W = 2 ^ (W + 1) - 1
    rw [ih, Bool.toNat_true, one_mul, pow_succ']
    have : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 two_pos
    omega

private theorem decodeSignedMat_stconToDetBits (I : STCONInstance) :
    decodeSignedMat (I.n * I.n) (I.n * I.n) (stconToDetBits I) = stconToDetMatrix I := by
  let N := I.n * I.n
  have hN1 : 1 ≤ N := Nat.mul_pos I.n_pos I.n_pos
  refine Matrix.ext fun r c => ?_
  dsimp only [decodeSignedMat, Matrix.of_apply]
  rw [signedVal_congr fun l hl => getD_stconToDetBits I r.isLt c.isLt hl]
  dsimp only [stconDetBit, stconToDetMatrix]
  have hS0 : signedVal (fun _ => false) (N + 1) = 0 := by
    rw [signedVal_eq_wordSum, ite_eq_right (by omega), ite_eq_right (by decide), wordSum_false]
    rfl
  have hS1 : signedVal (fun l => decide (l = 0)) (N + 1) = 1 := by
    rw [signedVal_eq_wordSum]
    rw [ite_eq_right (by omega),
      ite_eq_right (by simp only [Nat.add_sub_cancel, decide_eq_true_eq]; omega),
      wordSum_one_at_zero (by omega)]
    rfl
  have hSm1 : signedVal (fun _ => true) (N + 1) = -1 := by
    rw [signedVal_eq_wordSum]
    rw [ite_eq_right (by omega), ite_eq_left rfl, wordSum_true]
    have h1 : (1 : ℕ) ≤ 2 ^ (N + 1) := Nat.one_le_pow _ 2 two_pos
    have hcast : ((2 ^ (N + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (N + 1) - 1 := by
      have := Nat.cast_sub (R := ℤ) h1
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
      exact this
    rw [hcast]
    ring
  let tgt : Fin N := ⟨(I.n - 1) * I.n + I.t.val, layeredTgt_lt I⟩
  let src : Fin N := ⟨I.s.val, layeredSrc_lt I⟩
  by_cases hrt : r.val = (I.n - 1) * I.n + I.t.val
  · have hrt' : r = tgt := Fin.ext hrt
    simp only [hrt, ↓reduceIte]
    rw [hrt', Matrix.updateRow_self]
    by_cases hcs : c.val = I.s.val
    · have hcs' : c = src := Fin.ext hcs
      simp only [hcs, ↓reduceIte]
      rw [hcs', Pi.single_eq_same]
      exact hS1
    · have hcs' : c ≠ src := fun h => hcs (congrArg Fin.val h)
      simp only [hcs, ↓reduceIte]
      rw [Pi.single_eq_of_ne hcs']
      exact hS0
  · have hrt' : r ≠ tgt := fun h => hrt (congrArg Fin.val h)
    simp only [hrt, ↓reduceIte]
    rw [Matrix.updateRow_ne hrt', Matrix.sub_apply]
    by_cases hrc : r.val = c.val
    · have hrc' : r = c := Fin.ext hrc
      simp only [hrc, ↓reduceIte]
      rw [hrc', Matrix.one_apply_eq]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      rw [ite_eq_right (by omega), sub_zero]
      exact hS1
    · have hrc' : r ≠ c := fun h => hrc (congrArg Fin.val h)
      simp only [hrc, ↓reduceIte]
      rw [Matrix.one_apply_ne hrc', zero_sub]
      dsimp only [layeredAdjMat, Matrix.of_apply]
      by_cases hcond : c.val / I.n = r.val / I.n + 1 ∧
          (r.val % I.n = c.val % I.n ∨
            I.adj ⟨r.val % I.n, Nat.mod_lt _ I.n_pos⟩
              ⟨c.val % I.n, Nat.mod_lt _ I.n_pos⟩ = true)
      · simp only [hcond, and_self, ↓reduceIte]
        exact hSm1
      · simp only [hcond, ↓reduceIte, neg_zero]
        exact hS0

private theorem intMatDim_exact (N : ℕ) : intMatDim (N * N * (N + 1)) = N := by
  set L := N * N * (N + 1)
  have hNL : N ≤ L := by
    cases N with
    | zero => exact le_rfl
    | succ m =>
      have : 1 ≤ (m + 1) * (m + 2) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos (m + 1))
      dsimp only [L]
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right (m + 1) this
  dsimp only [intMatDim]
  have hsplit : List.range L = List.range N ++ (List.range (L - N)).map (N + ·) := by
    conv_lhs => rw [show L = N + (L - N) by omega]
    exact List.range_add
  rw [hsplit, List.countP_append]
  have h1 : (List.range N).countP (fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)) = N := by
    rw [List.countP_eq_length.mpr, List.length_range]
    intro i hi
    rw [List.mem_range] at hi
    rw [decide_eq_true_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : ((List.range (L - N)).map (N + ·)).countP
      (fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)) = 0 := by
    rw [List.countP_eq_zero]
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [decide_eq_true_eq]
    have h1' : N * N ≤ (N + j + 1) * (N + j + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2' : N * N * (N + 1) < (N + j + 1) * (N + j + 1) * (N + j + 2) := by
      calc N * N * (N + 1) ≤ (N + j + 1) * (N + j + 1) * (N + 1) :=
              Nat.mul_le_mul_right (N + 1) h1'
        _ < (N + j + 1) * (N + j + 1) * (N + j + 2) :=
              Nat.mul_lt_mul_of_pos_left (by omega)
                (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    omega
  rw [h1, h2, Nat.add_zero]

private theorem stconToDetBits_mem_iff (I : STCONInstance) :
    stconToDetBits I ∈ intMatDetZero ↔ I ∈ STCONᶜ := by
  have hlen := length_stconToDetBits I
  have hdim : intMatDim (stconToDetBits I).length = I.n * I.n := by
    rw [hlen]; exact intMatDim_exact (I.n * I.n)
  have hmem (w : List Bool) (M : ℕ) (hM : intMatDim w.length = M) :
      w ∈ intMatDetZero ↔ M * M * (M + 1) = w.length ∧ (decodeSignedMat M M w).det = 0 := by
    subst hM; exact Iff.rfl
  rw [hmem (stconToDetBits I) (I.n * I.n) hdim, hlen, decodeSignedMat_stconToDetBits I]
  simp only [true_and, det_stconToDetMatrix_eq_zero_iff I, Set.mem_compl_iff]

/-! #### 5.2 Deterministic logarithmic-space `CounterProgram` emitter for `stconToDetBits` -/

private def stconDetTgtExpr : Expr :=
  add (mul (sub (reg 0) (const 1)) (reg 0)) (reg 2)

private def stconDetAdjPos : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3))
    (add (mul (mod (reg 3) (reg 0)) (reg 0)) (mod (reg 4) (reg 0)))

/-- Six-register `CounterProgram` emitting `stconToDetBits I` directly from `encSTCON I`.
Registers `[n, s, t, r, c, l]` stay at most `I.encode.length`. -/
private def stconToDetProgram : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    forCode 6 3 (mul (reg 0) (reg 0)) 9 24,
    forCode 9 4 (mul (reg 0) (reg 0)) 12 8,
    forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11,
    [lt (const 0) (eqB (reg 3) stconDetTgtExpr) 16 18,
     lt (const 0) (eqB (reg 4) (reg 1)) 17 22,
     lt (const 0) (eqB (reg 5) (const 0)) 23 22,
     lt (const 0) (eqB (reg 3) (reg 4)) 17 19,
     lt (const 0) (eqB (div (reg 4) (reg 0)) (add (div (reg 3) (reg 0)) (const 1))) 20 22,
     lt (const 0) (eqB (mod (reg 3) (reg 0)) (mod (reg 4) (reg 0))) 23 21,
     read stconDetAdjPos 23 22 22,
     emit false 14,
     emit true 14,
     halt []]]
  registers := 6

private theorem stconDetRegs_le (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r ≤ I.n * I.n) (hc : c ≤ I.n * I.n) (hl : l ≤ I.n * I.n + 1) :
    ∀ x ∈ [I.n, (I.s : ℕ), (I.t : ℕ), r, c, l], x ≤ B := by
  have hs := I.s.isLt
  have ht := I.t.isLt
  have hn := I.n_pos
  have hnN : I.n ≤ I.n * I.n := Nat.le_mul_of_pos_right I.n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem reachesOut_eqB_branch {P : CounterProgram} {w : List Bool} {B pc lT lF pc' : ℕ}
    {rs rs' : List ℕ} {e₁ e₂ : Expr} {out : List Bool} {p : Prop}
    (hinstr : P.instr pc = lt (Expr.const 0) (eqB e₁ e₂) lT lF)
    (hb : ∀ x ∈ rs, x ≤ B) (hp : e₁.eval rs = e₂.eval rs ↔ p)
    (hT : p → P.ReachesOut w (P.Active B) ⟨lT, rs⟩ ⟨pc', rs'⟩ out)
    (hF : ¬ p → P.ReachesOut w (P.Active B) ⟨lF, rs⟩ ⟨pc', rs'⟩ out) :
    P.ReachesOut w (P.Active B) ⟨pc, rs⟩ ⟨pc', rs'⟩ out := by
  apply ReachesOut.lt hinstr hb
  have hiff : (Expr.const 0).eval rs < (eqB e₁ e₂).eval rs ↔ p := by
    rw [← hp]; simp only [eval_const, eval_eqB]
    by_cases h : e₁.eval rs = e₂.eval rs <;> simp [h]
  by_cases h : p
  · rw [ite_eq_left (hiff.mpr h)]; exact hT h
  · rw [ite_eq_right (mt hiff.mp h)]; exact hF h

private theorem stconToDetProgram_bit (I : STCONInstance) {B r c l : ℕ}
    (hB : I.n * I.n + 1 ≤ B) (hr : r < I.n * I.n) (hc : c < I.n * I.n) (hl : l < I.n * I.n + 1) :
    stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨15, [I.n, I.s, I.t, r, c, l]⟩ ⟨14, [I.n, I.s, I.t, r, c, l]⟩ [stconDetBit I r c l] := by
  let rs : List ℕ := [I.n, I.s, I.t, r, c, l]
  have hb : ∀ x ∈ rs, x ≤ B := stconDetRegs_le I hB hr.le hc.le hl.le
  have hfalse : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨22, rs⟩ ⟨14, rs⟩ [false] :=
    ReachesOut.emit (show stconToDetProgram.instr 22 = _ from rfl) hb (ReachesOut.refl _)
  have htrue : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨23, rs⟩ ⟨14, rs⟩ [true] :=
    ReachesOut.emit (show stconToDetProgram.instr 23 = _ from rfl) hb (ReachesOut.refl _)
  have hl0 : stconToDetProgram.ReachesOut I.encode (stconToDetProgram.Active B)
      ⟨17, rs⟩ ⟨14, rs⟩ [decide (l = 0)] :=
    reachesOut_eqB_branch (p := l = 0) (show stconToDetProgram.instr 17 = _ from rfl) hb Iff.rfl
      (fun h => by
        rw [decide_eq_true h]
        exact htrue)
      (fun h => by
        rw [decide_eq_false h]
        exact hfalse)
  refine reachesOut_eqB_branch (p := r = (I.n - 1) * I.n + I.t.val)
    (show stconToDetProgram.instr 15 = _ from rfl) hb Iff.rfl (fun hrt => ?_) (fun hrt => ?_)
  · rw [stconDetBit, ite_eq_left hrt]
    exact reachesOut_eqB_branch (p := c = I.s.val)
      (show stconToDetProgram.instr 16 = _ from rfl) hb Iff.rfl
      (fun hcs => by
        rw [ite_eq_left hcs]
        exact hl0)
      (fun hcs => by
        rw [ite_eq_right hcs]
        exact hfalse)
  · rw [stconDetBit, ite_eq_right hrt]
    refine reachesOut_eqB_branch (p := r = c)
      (show stconToDetProgram.instr 18 = _ from rfl) hb Iff.rfl
      (fun hrc => by
        rw [ite_eq_left hrc]
        exact hl0)
      (fun hrc => ?_)
    rw [ite_eq_right hrc]
    refine reachesOut_eqB_branch (p := c / I.n = r / I.n + 1)
      (show stconToDetProgram.instr 19 = _ from rfl) hb Iff.rfl
      (fun hlay => ?_)
      (fun hlay => by
        rw [ite_eq_right (fun h => hlay h.1)]
        exact hfalse)
    refine reachesOut_eqB_branch (p := r % I.n = c % I.n)
      (show stconToDetProgram.instr 20 = _ from rfl) hb Iff.rfl
      (fun hmod => by
        rw [ite_eq_left ⟨hlay, Or.inl hmod⟩]
        exact htrue)
      (fun hmod => ?_)
    apply ReachesOut.read (show stconToDetProgram.instr 21 = _ from rfl) hb
    have hpos : stconDetAdjPos.eval rs =
        I.n + I.s.val + I.t.val + 3 + (r % I.n * I.n + c % I.n) := by
      simp only [stconDetAdjPos, Expr.eval_add, Expr.eval_mul, eval_mod, eval_reg,
        eval_const, rs, List.getD_cons_succ, List.getD_cons_zero]
    have hr_mod : r % I.n < I.n := Nat.mod_lt r I.n_pos
    have hc_mod : c % I.n < I.n := Nat.mod_lt c I.n_pos
    rw [hpos, I.getElem?_encode_matrix hr_mod hc_mod]
    cases hadj : I.adj ⟨r % I.n, hr_mod⟩ ⟨c % I.n, hc_mod⟩
    · rw [readLabel, ite_eq_right (by simp [hmod])]
      exact hfalse
    · rw [readLabel, ite_eq_left ⟨hlay, Or.inr rfl⟩]
      exact htrue

/-- **Logarithmic-space computability of `stconToDetBits`**: `stconToDetProgram` emits the
exact two's-complement matrix string in deterministic logarithmic space. -/
theorem computableInLogSpace_stconToDetBits :
    ComputableInLogSpace stconToDetBits encSTCON encBits := by
  refine stconToDetProgram.computableInLogSpace_of_reachesOut 1 fun I => ?_
  let N := I.n * I.n
  set B := (I.encode.length + 1) ^ 1
  have hlen_enc := I.length_encode
  have hB : N + 1 ≤ B := by dsimp only [B, N]; rw [pow_one]; omega
  have hNB : N ≤ B := by omega
  have hnB : I.n ≤ B := (Nat.le_mul_of_pos_right I.n I.n_pos).trans hNB
  have hhdr : stconToDetProgram.CodeAt 0 (STCONInstance.headerCode 0) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_r : stconToDetProgram.CodeAt 6 (forCode 6 3 (mul (reg 0) (reg 0)) 9 24) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_c : stconToDetProgram.CodeAt 9 (forCode 9 4 (mul (reg 0) (reg 0)) 12 8) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc_l : stconToDetProgram.CodeAt 12
      (forCode 12 5 (add (mul (reg 0) (reg 0)) (const 1)) 15 11) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have h1 := I.reachesOut_headerCode (P := stconToDetProgram) (B := B) hhdr hnB (rest := [0, 0, 0])
    (by simp)
  obtain ⟨rs, hloop, c_end, l_end, rfl, _, hc_end, hl_end⟩ := reachesOut_forCode (w := I.encode)
    (B := B) (N := N)
    (o := fun r => (List.range N).flatMap fun c => (List.range (N + 1)).map (stconDetBit I r c))
    hc_r (fun r rs => ∃ c l, rs = [I.n, I.s, I.t, r, c, l] ∧ r ≤ N ∧ c ≤ N ∧ l ≤ N + 1) hNB
    (by
      rintro r rs ⟨c, l, rfl, hr, hc, hl⟩
      exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr hc hl⟩)
    (by
      rintro r hr rs ⟨c, l, rfl, _, hc, hl⟩
      obtain ⟨rs₁, hmid, l₁, rfl, _, hl₁⟩ := reachesOut_forCode (w := I.encode) (B := B) (N := N)
        (o := fun c => (List.range (N + 1)).map (stconDetBit I r c))
        hc_c (fun c rs => ∃ l, rs = [I.n, I.s, I.t, r, c, l] ∧ c ≤ N ∧ l ≤ N + 1) hNB
        (by
          rintro c rs ⟨l, rfl, hc', hl'⟩
          exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr.le hc' hl'⟩)
        (by
          rintro c hc' rs ⟨l, rfl, _, hl'⟩
          obtain ⟨rs₂, hinner, rfl, _⟩ := reachesOut_forCode (w := I.encode) (B := B)
            (N := N + 1) (o := fun l => [stconDetBit I r c l])
            hc_l (fun l rs => rs = [I.n, I.s, I.t, r, c, l] ∧ l ≤ N + 1) hB
            (by
              rintro l rs ⟨rfl, hl''⟩
              exact ⟨rfl, rfl, by simp, stconDetRegs_le I hB hr.le hc'.le hl''⟩)
            (by
              rintro l hl'' rs ⟨rfl, _⟩
              exact ⟨_, stconToDetProgram_bit I hB hr hc' hl'', rfl,
                stconDetRegs_le I hB hr.le hc'.le hl''.le, by simp, by omega⟩)
            [I.n, I.s, I.t, r, c, l] (stconDetRegs_le I hB hr.le hc'.le hl')
            ⟨by simp, Nat.zero_le _⟩
          exact ⟨_, by simpa only [← List.map_eq_flatMap] using hinner, rfl,
            stconDetRegs_le I hB hr.le hc'.le le_rfl, N + 1, by simp [N], by omega, le_rfl⟩)
        [I.n, I.s, I.t, r, c, l] (stconDetRegs_le I hB hr.le hc hl)
        ⟨l, by simp, Nat.zero_le _, hl⟩
      exact ⟨_, hmid, rfl, stconDetRegs_le I hB hr.le le_rfl hl₁, N, l₁, by simp, by omega,
        le_rfl, hl₁⟩)
    [I.n, I.s, I.t, 0, 0, 0] (stconDetRegs_le I hB (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    ⟨0, 0, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  refine ⟨⟨24, [I.n, I.s, I.t, N, c_end, l_end]⟩, _, [], (h1.trans hloop).of_eq rfl, rfl, ?_,
    stconDetRegs_le I hB le_rfl hc_end hl_end⟩
  simp [encBits_apply, stconToDetBits, N]

/-- **Directed `s`–`t` non-connectivity reduces in deterministic logarithmic space to integer
matrix singularity**: `STCONᶜ ≤_L intMatDetZero`. -/
theorem STCON_compl_logSpaceReducible_intMatDetZero :
    LogSpaceReducible encSTCON encBits STCONᶜ intMatDetZero :=
  ⟨stconToDetBits, computableInLogSpace_stconToDetBits, fun I => (stconToDetBits_mem_iff I).symm⟩

/-- **Integer matrix singularity is `NL`-hard under deterministic logspace many-one reductions**:
every problem in `NL` reduces in logarithmic space to `intMatDetZero`. Combined with
`intMatDetZero_mem_LogspaceUniformNC_two` and `intMatDetZero_mem_DSPACE_log2_sq`, `intMatDetZero` is
`NL`-hard under `LogSpaceReducible` and lies in `LogspaceUniformNC 2 ⊆ DSPACE((log₂ n)²)`. -/
theorem logSpaceReducible_intMatDetZero_of_mem_NL {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ NL enc) :
    LogSpaceReducible enc encBits A intMatDetZero :=
  (STCON.compl_logSpaceComplete.2 enc A hA).trans STCON_compl_logSpaceReducible_intMatDetZero

end NLHardness

end Cslib.Circuits.Boolean.Berkowitz


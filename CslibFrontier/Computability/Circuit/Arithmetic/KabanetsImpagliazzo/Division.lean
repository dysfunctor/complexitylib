/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.DivisionElimination
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.LaplaceCheck
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Time.Subexp
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Complexity.Reduction.BitHard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Line
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod

/-!
# Encoded-bit-size rational-division steps toward Kabanets–Impagliazzo

This module provides intermediate steps, after [KabanetsImpagliazzo2004], [Strassen1973b], and the
2007-01-08 web draft [AroraBarak07], and not the full cited Kabanets–Impagliazzo theorem (the full
objective remains open under #16470 and #891). It extends
`CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo` from division-free integer
circuits to division-valid **rational arithmetic circuits with division** of polynomial or
subexponential encoded bit size (`PolynomialFamily.HasPolyBitSizeRatDivCircuits`,
`PolynomialFamily.HasSubexpBitSizeRatDivCircuits`).

## Avoiding exponential constant-bit-length blowup

Applying division elimination directly over `ℚ` introduces the scalar `D(a)⁻¹`, whose
bit length can be exponential in the circuit size `s` (since `D` may have degree `2 ^ s`). We avoid
that blowup via **cleared-denominator Laplace verification with affine-line recovery** (directly
from `IntPIT`, without needing modular PIT):

* Convert each rational division circuit `c k` (`k ≤ m`) of encoded length `≤ L` into a pair of
  division-free integer circuits `(N k, D k)` of encoded code length `≤ 512 * (L + 1) ^ 2` with
  `D k ≠ 0` and `N k = D k * perm_k` in `MvPolynomial (Fin (k * k)) ℤ`.
* Certify `D k ∉ IntPIT` for all `k ≤ m` using an `NP` witness from
  `RP_subset_NP IntPIT_mem_coRP` (so no `coNP` assumption on `IntPIT` is needed).
* Certify `N 0 - D 0 ∈ IntPIT` and the cleared-denominator Laplace step
  `N (k + 1) * ∏ j, D k (M_j) - D (k + 1) * ∑ j, X_{0,j} * N k (M_j) * ∏_{l ≠ j} D k (M_l) ∈
  IntPIT` via a conjunctive truth-table reduction to `IntPIT`. Since `minorIndex k j` is
  injective, `∏ j, D k (M_j) ≠ 0` in the integral domain `MvPolynomial _ ℤ`, so cancelling gives
  `N k = D k * perm_k` for all `k ≤ m`.
* Because `D m` may vanish at the target 0/1 matrix `A`, recover `ZeroOnePermanent A` along an
  affine line `t ↦ A + t • R` modulo a `poly(m, L)`-bit prime `p ≥ 2 ^ (m * m + 1)` (verified by
  `primes_mem_P`, [AKS2004]) with `p ∤ D m (a)` and `R ≡ a - A (mod p)`: guess `m + 1` strictly
  increasing nodes `t_0 < … < t_m < p` where `D m (A + t_r • R) ≢ 0 (mod p)` together with the
  `m + 1` coefficients of `Matrix.permanentLinePoly A R` over `ZMod p`, verify
  `D m (A + t_r • R) * g(t_r) ≡ N m (A + t_r • R) (mod p)` via `Polynomial.evalCoeffListMod`,
  and read bit `i` of `g(0) = ZeroOnePermanent A`.

## Scope and limitations

* **Encoded bit-size of rational constants (#16470, #891).** `HasPolyBitSizeRatDivCircuits` and
  `HasSubexpBitSizeRatDivCircuits` charge every rational constant's binary encoding (`encRat`),
  input count in unary, and wire indices in binary (`encRatDivArithCircuit 1`). They leave open
  unrestricted-constant `VPDiv ℚ` (where a single constant denominator could be divisible by all
  primes of polynomial bit length, tracked in #16470 / #891), though
  `HasPolyBitSizeRatDivCircuits.mem_VP` embeds bounded-degree families into `VP ℚ` via
  `VPDiv_eq_VP`, `HasPolyBitSizeIntCircuits` / `HasSubexpBitSizeIntCircuits` embed with at
  most a factor-`3` encoding blowup, and `hasPolyBitSizeRatDivCircuits_iff_signType` /
  `hasSubexpBitSizeRatDivCircuits_iff_signType` equate encoded bit size with circuit size over
  constants `{0, 1, -1}` (`SignType`) together with polynomially / subexponentially many inputs
  (so combining them with `kabanets_impagliazzo_ratDiv_of_*` directly rules out polynomial /
  subexponential-size `arithDivSignature SignType` permanent circuits).
* **Division validity and 0/1 permanent oracle (#16470, #891).** Every division gate of a circuit
  (including any unreachable gate) must have a formally nonzero denominator
  (`Circuit.IsDivisionValid`). The verification theorems target
  `bitGraph encBoolTable ZeroOnePermanent`; the rational-division integer-matrix permanent oracle
  and word-returning `PWithFunctionOracle` bridges remain open under #16470 and #891.
* **Independence from `Separation/*`.** This module does not import any
  `Circuit/Arithmetic/Separation/*` module (directly or transitively).

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeRatDivCircuits`: polynomial encoded
  bit-size division-valid rational arithmetic circuits with division.
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeRatDivCircuits`: subexponential
  encoded bit-size division-valid rational arithmetic circuits with division.

## Main results

* `PolynomialFamily.HasPolyBitSizeRatDivCircuits.polynomiallyBounded_vars`,
  `PolynomialFamily.HasPolyBitSizeRatDivCircuits.subexp`,
  `PolynomialFamily.HasPolyBitSizeRatDivCircuits.mem_VP`: variable width bound, inclusion in
  subexponential bit size, and (under polynomial degree, via `VPDiv_eq_VP`) `VP ℚ` membership.
* `Cslib.Circuits.Arithmetic.PolynomialFamily.hasPolyBitSizeRatDivCircuits_iff_signType`,
  `Cslib.Circuits.Arithmetic.PolynomialFamily.hasSubexpBitSizeRatDivCircuits_iff_signType`:
  encoded polynomial/subexponential bit size with division equals polynomial/subexponential gate
  count with constants `{0, 1, -1}` (`SignType`).
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeIntCircuits.toRatDiv`,
  `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeIntCircuits.toRatDiv`: division-free
  integer circuits embed into rational circuits with division (factor-`3` encoding length).
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NP_of_ratDiv`,
  `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv`,
  `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv`: intermediate
  `NP ∩ coNP` 0/1 permanent verification and oracle-collapse steps under `IntPIT ∈ NP` and
  `(permFamily ℚ).HasPolyBitSizeRatDivCircuits`.
* `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv`,
  `Cslib.Circuits.Arithmetic.compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv`:
  intermediate subexponential 0/1 permanent verification steps (encoded-bit-size model).
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_coRP_subset_NSUBEXP`: intermediate
  encoded-bit-size disjunction steps yielding
  `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits`.
* `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PIT_mem_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_PITInP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_coRP_subset_NP`,
  `Cslib.Circuits.Arithmetic.kabanets_impagliazzo_ratDiv_of_BPP_eq_P`: intermediate
  encoded-bit-size disjunction steps yielding
  `NEXP ⊄ P/poly ∨ ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits` (combining these with
  `hasPolyBitSizeRatDivCircuits_iff_signType` / `hasSubexpBitSizeRatDivCircuits_iff_signType`
  rules out `{0, 1, -1}`-constant division circuits for `permFamily ℚ`).

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits

open MvPolynomial Filter _root_.Turing.MultiTapeTM

/-! ### Bounded-bit-size rational circuits with division -/

namespace Arithmetic

/-- Embed an integer division-free circuit as a rational circuit with division by casting each
constant to `ℚ`. -/
private def intToRatDiv {n m : ℕ} (c : Circuit (arithSignature ℤ) n m) :
    Circuit (arithDivSignature ℚ) n m :=
  (c.mapOp (ArithOp.map (Int.cast : ℤ → ℚ))).mapOp ArithDivOp.ofArith

private theorem length_encList_map_le_three {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (f : α → β) (hf : ∀ a, (eB (f a)).length ≤ 3 * (eA a).length) (l : List α) :
    (encList eB (l.map f)).length ≤ 3 * (encList eA l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hf a
    rw [List.map_cons]
    enc_len

private theorem length_encRatDiv_intToRatDiv_le {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (encRatDivArithCircuit 1 ⟨n, intToRatDiv c⟩).length ≤
      3 * (encIntArithCircuit 1 ⟨n, c⟩).length := by
  have hop (op : ArithOp ℤ) :
      (ArithDivOp.encoding encRat (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) op))).length ≤
        3 * (ArithOp.encoding encIntBin op).length := by
    cases op with
    | add =>
      change (encSum encUnit (ArithOp.encoding encRat) (.inr .add)).length ≤
        3 * (encSum encBool encIntBin (.inl false)).length
      simp [ArithOp.encoding, ArithOp.equivSum]
    | mul =>
      change (encSum encUnit (ArithOp.encoding encRat) (.inr .mul)).length ≤
        3 * (encSum encBool encIntBin (.inl true)).length
      simp [ArithOp.encoding, ArithOp.equivSum]
    | const z =>
      change (encSum encUnit (ArithOp.encoding encRat) (.inr (.const (z : ℚ)))).length ≤
        3 * (encSum encBool encIntBin (.inr z)).length
      have hrat : (encRat (z : ℚ)).length = 2 * z.natAbs.size + 4 := by
        rw [length_encRat]; simp
      simp only [ArithOp.encoding, ArithOp.equivSum, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, encSum_inr, List.length_cons, hrat,
        length_encIntBin]
      omega
  have hgate (g : ArithOp ℤ × List ℕ) :
      (Circuit.encGate (ArithDivOp.encoding encRat)
        (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) g.1), g.2)).length ≤
        3 * (Circuit.encGate (ArithOp.encoding encIntBin) g).length := by
    have h := hop g.1
    dsimp only [Circuit.encGate]
    enc_len
  have hgates := length_encList_map_le_three
    (Circuit.encGate (ArithOp.encoding encIntBin))
    (Circuit.encGate (ArithDivOp.encoding encRat)) _ hgate c.code.1
  have hcode : (intToRatDiv c).code =
      (c.code.1.map fun g =>
        (ArithDivOp.ofArith (ArithOp.map (Int.cast : ℤ → ℚ) g.1), g.2), c.code.2) := by
    simp [intToRatDiv, Circuit.code_mapOp, List.map_map, Function.comp_def]
  simp only [encRatDivArithCircuit, encIntArithCircuit, Circuit.encCircuit_apply, Circuit.encCode,
    length_encProd, hcode]
  omega

namespace PolynomialFamily

/-- The polynomials of `f : PolynomialFamily ℚ` are computed as formal rational functions by
division-valid rational arithmetic circuits with division whose binary encoding
`encRatDivArithCircuit 1` has polynomially bounded length. -/
@[expose] def HasPolyBitSizeRatDivCircuits (f : PolynomialFamily ℚ) : Prop :=
  ∃ c : ∀ n, Circuit (arithDivSignature ℚ) (f.vars n) 1,
    PolynomiallyBounded (fun n => (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length) ∧
    (∀ n, (c n).IsDivisionValid) ∧
    ∀ n, (c n).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
        (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n)

/-- The polynomials of `f : PolynomialFamily ℚ` are computed as formal rational functions by
division-valid rational arithmetic circuits with division whose binary encoding
`encRatDivArithCircuit 1` has length `2 ^ n ^ o(1)`. One nonuniform choice of circuits serves every
`ε > 0`. -/
@[expose] def HasSubexpBitSizeRatDivCircuits (f : PolynomialFamily ℚ) : Prop :=
  ∃ c : ∀ n, Circuit (arithDivSignature ℚ) (f.vars n) 1,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
    (∀ n, (c n).IsDivisionValid) ∧
    ∀ n, (c n).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
        (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n)

/-- A family of polynomial encoded bit size with division has polynomially many variables: the
encoding writes the input count in unary. -/
theorem HasPolyBitSizeRatDivCircuits.polynomiallyBounded_vars {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits) : PolynomiallyBounded f.vars :=
  let ⟨c, hc, _⟩ := h
  hc.mono_of_le fun n => Circuit.le_length_encCircuit _ ⟨f.vars n, c n⟩

/-- Polynomial bit size with division implies subexponential bit size with division. -/
theorem HasPolyBitSizeRatDivCircuits.subexp {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits) : f.HasSubexpBitSizeRatDivCircuits :=
  let ⟨c, hb, hv, hp⟩ := h
  ⟨c, fun _ hε => hb.eventually_le_two_pow_ceil_rpow hε, hv, hp⟩

/-- By `VPDiv_eq_VP` (an infinite-field division-elimination step after [Strassen1973b]), a family
of polynomial encoded bit size with division and polynomially bounded total degree lies in `VP ℚ`
(the eliminated circuit preserves polynomial gate count, not necessarily polynomial constant bit
length). -/
theorem HasPolyBitSizeRatDivCircuits.mem_VP {f : PolynomialFamily ℚ}
    (h : f.HasPolyBitSizeRatDivCircuits)
    (hdeg : PolynomiallyBounded fun n => (f.poly n).totalDegree) : f ∈ VP ℚ := by
  rw [← VPDiv_eq_VP ℚ]
  have hvars := h.polynomiallyBounded_vars
  obtain ⟨c, hb, hv, hp⟩ := h
  exact ⟨⟨hvars, hdeg⟩,
    c, hb.mono_of_le fun n =>
      Circuit.size_le_length_encCircuit (σ := arithDivSignature ℚ) (ArithDivOp.encoding encRat)
        (⟨f.vars n, c n⟩ : Σ m, Circuit (arithDivSignature ℚ) m 1), hv, hp⟩

private theorem rationalFunction_intToRatDiv {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (intToRatDiv c).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) (c.polynomial 0)) := by
  rw [intToRatDiv, Circuit.rationalFunction_mapOp_ofArith]
  congr 1
  exact Circuit.polynomial_mapOp_ringHom (Int.castRingHom ℚ) c 0

/-- Division-free integer circuits of polynomial bit size embed as rational circuits with division
of polynomial bit size (increasing encoded length by at most a factor of `3`). -/
theorem HasPolyBitSizeIntCircuits.toRatDiv {f : PolynomialFamily ℤ}
    (h : f.HasPolyBitSizeIntCircuits) :
    ({ vars := f.vars, poly := fun n => MvPolynomial.map (Int.castRingHom ℚ) (f.poly n) } :
      PolynomialFamily ℚ).HasPolyBitSizeRatDivCircuits := by
  obtain ⟨c, hb, hp⟩ := h
  refine ⟨fun n => intToRatDiv (c n),
    (show PolynomiallyBounded fun n => 3 * (encIntArithCircuit 1 ⟨f.vars n, c n⟩).length by
      fun_prop).mono_of_le fun n => length_encRatDiv_intToRatDiv_le (c n),
    fun n => Circuit.isDivisionValid_mapOp_ofArith _,
    fun n => by rw [rationalFunction_intToRatDiv, hp n]⟩

private theorem eventually_three_mul_le_two_pow_ceil_rpow {f g : ℕ → ℕ}
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, g n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊)
    (hf : ∀ n, f n ≤ 3 * g n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  intro ε hε
  filter_upwards [hg (ε / 2) (half_pos hε),
    tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hε) hε 1 3)] with n hn hexp
  have h1 : f n ≤ 2 ^ (⌈(n : ℝ) ^ (ε / 2)⌉₊ + 2) := by
    have hle := (hf n).trans (Nat.mul_le_mul_left 3 hn)
    rw [pow_add]
    omega
  refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
  have hceil : (⌈(n : ℝ) ^ (ε / 2)⌉₊ : ℝ) ≤ (n : ℝ) ^ (ε / 2) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg _)).le
  exact_mod_cast (by cast_linarith [Nat.le_ceil ((n : ℝ) ^ ε)] :
    ((⌈(n : ℝ) ^ (ε / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ ε⌉₊ : ℝ))

/-- Division-free integer circuits of subexponential bit size embed as rational circuits with
division of subexponential bit size. -/
theorem HasSubexpBitSizeIntCircuits.toRatDiv {f : PolynomialFamily ℤ}
    (h : f.HasSubexpBitSizeIntCircuits) :
    ({ vars := f.vars, poly := fun n => MvPolynomial.map (Int.castRingHom ℚ) (f.poly n) } :
      PolynomialFamily ℚ).HasSubexpBitSizeRatDivCircuits := by
  obtain ⟨c, hb, hp⟩ := h
  refine ⟨fun n => intToRatDiv (c n),
    eventually_three_mul_le_two_pow_ceil_rpow hb (fun n => length_encRatDiv_intToRatDiv_le (c n)),
    fun n => Circuit.isDivisionValid_mapOp_ofArith _,
    fun n => by rw [rationalFunction_intToRatDiv, hp n]⟩

/-- **Polynomial encoded bit size with division is polynomial size over `{0, 1, -1}`.**
A rational polynomial family has division-valid rational circuits with division of polynomially
bounded encoded length iff it has polynomially many variables and polynomial-size division-valid
circuits over `arithDivSignature SignType`, cast into `ℚ`. -/
theorem hasPolyBitSizeRatDivCircuits_iff_signType {f : PolynomialFamily ℚ} :
    f.HasPolyBitSizeRatDivCircuits ↔ PolynomiallyBounded f.vars ∧
      ∃ c : ∀ n, Circuit (arithDivSignature SignType) (f.vars n) 1,
        PolynomiallyBounded (fun n => (c n).size) ∧
        (∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid) ∧
        ∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
          algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
            (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n) := by
  constructor
  · intro h
    have hvars := h.polynomiallyBounded_vars
    obtain ⟨c, hc, hv, hpoly⟩ := h
    choose d hdv hd_rat hd_sz using fun n => Circuit.exists_signRatDivCircuit (c n) (hv n)
    exact ⟨hvars, d, (show PolynomiallyBounded fun n =>
        3 * (encRatDivArithCircuit 1 ⟨f.vars n, c n⟩).length by fun_prop).mono_of_le hd_sz,
      hdv, fun n => (hd_rat n).trans (hpoly n)⟩
  · rintro ⟨_, d, hd, hdv, hpoly⟩
    refine ⟨fun n => (d n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ)), ?_, hdv, hpoly⟩
    exact (show PolynomiallyBounded fun n => 128 * (f.vars n + (d n).size + 1) ^ 2 by
      fun_prop).mono_of_le fun n => Circuit.length_encRatDiv_mapOp_sign_le (d n)

/-- **Subexponential encoded bit size with division is subexponential size over `{0, 1, -1}`.**
A rational polynomial family has division-valid rational circuits with division of encoded length
`2 ^ n ^ o(1)` iff its input width is `2 ^ n ^ o(1)` and it is computed by division-valid
circuits of gate count `2 ^ n ^ o(1)` over `arithDivSignature SignType`, cast into `ℚ`. -/
theorem hasSubexpBitSizeRatDivCircuits_iff_signType {f : PolynomialFamily ℚ} :
    f.HasSubexpBitSizeRatDivCircuits ↔
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f.vars n ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      ∃ c : ∀ n, Circuit (arithDivSignature SignType) (f.vars n) 1,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n).size ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
        (∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid) ∧
        ∀ n, ((c n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
          algebraMap (MvPolynomial (Fin (f.vars n)) ℚ)
            (FractionRing (MvPolynomial (Fin (f.vars n)) ℚ)) (f.poly n) := by
  constructor
  · rintro ⟨c, hb, hv, hpoly⟩
    choose d hdv hd_rat hd_sz using fun n => Circuit.exists_signRatDivCircuit (c n) (hv n)
    exact ⟨fun ε hε => (hb ε hε).mono fun n hn => (Circuit.le_length_encCircuit _ _).trans hn,
      d, eventually_three_mul_le_two_pow_ceil_rpow hb hd_sz, hdv,
      fun n => (hd_rat n).trans (hpoly n)⟩
  · rintro ⟨hvars, d, hd, hdv, hpoly⟩
    refine ⟨fun n => (d n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ)), fun ε hε => ?_,
      hdv, hpoly⟩
    filter_upwards [hvars (ε / 3) (by positivity), hd (ε / 3) (by positivity),
      tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_add_le_rpow (by linarith : ε / 3 < ε) hε 2 13)]
      with n hvn hdn hexp
    set E := ⌈(n : ℝ) ^ (ε / 3)⌉₊
    have hsum : f.vars n + (d n).size + 1 ≤ 2 ^ (E + 2) := by
      have h1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]
      omega
    have h1 : (encRatDivArithCircuit 1
        ⟨f.vars n, (d n).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))⟩).length ≤
        2 ^ (2 * E + 11) := by
      have hq := (Circuit.length_encRatDiv_mapOp_sign_le (d n)).trans
        (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hsum 2))
      rw [show 128 * (2 ^ (E + 2)) ^ 2 = 2 ^ (2 * E + 11) by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_mul, ← pow_add]
        congr 1
        ring] at hq
      exact hq
    have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg (ε / 3))).le
    refine h1.trans (Nat.pow_le_pow_right two_pos (Nat.cast_le (α := ℝ).mp ?_))
    cast_linarith [Nat.le_ceil ((n : ℝ) ^ ε)]

end PolynomialFamily

end Arithmetic

/-! ### Integer evaluation bound and good-prime existence -/

section GoodPrime

private theorem natAbs_intOp_le {B : ℕ} (hB : 2 ≤ B) (op : ArithOp ℤ)
    (args : Fin ((arithSignature ℤ).Arity op) → ℤ)
    (hc : ∀ z, op = .const z → z.natAbs ≤ B)
    (ha : ∀ s, (args s).natAbs ≤ B) :
    (arithInterpretation ℤ op args).natAbs ≤ B * B := by
  cases op with
  | add =>
    change (args 0 + args 1).natAbs ≤ B * B
    exact (Int.natAbs_add_le _ _).trans (by have h0 := ha 0; have h1 := ha 1; nlinarith)
  | mul =>
    change (args 0 * args 1).natAbs ≤ B * B
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha 0) (ha 1)
  | const z =>
    change z.natAbs ≤ B * B
    exact (hc z rfl).trans (by nlinarith)

private theorem size_le_length_encIntArithCode {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    c.size ≤ (encIntArithCode c.code).length := by
  rw [← Circuit.length_code_fst c]
  exact (length_le_length_encList (Circuit.encGate (ArithOp.encoding encIntBin)) c.code.1).trans
    (length_le_encProd_left _ _ c.code)

private theorem natAbs_const_le_two_pow_encCode {n : ℕ} (c : Circuit (arithSignature ℤ) n 1)
    (k : Fin c.size) {z : ℤ} (hz : (c.program.lines k).op = .const z) :
    z.natAbs ≤ 2 ^ (encIntArithCode c.code).length := by
  set g := (c.program.lines k).code
  have hmem : g ∈ c.code.1 := by
    change (c.program.lines k).code ∈ c.program.code
    rw [Program.code_eq_ofFn_lines]; exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have h1 : (encIntBin z).length ≤ (ArithOp.encoding encIntBin g.1).length := by
    rw [show g.1 = .const z from hz]
    change _ ≤ (encSum encBool encIntBin (.inr z)).length
    simp
  have h14 : (encIntBin z).length ≤ (encIntArithCode c.code).length :=
    h1.trans ((length_le_encProd_left (ArithOp.encoding encIntBin) (encList encNat) g).trans
      ((SizedListEncoding.length_elem_le (encA := Circuit.encGate (ArithOp.encoding encIntBin))
        (encL := encList (Circuit.encGate (ArithOp.encoding encIntBin))) c.code.1 g hmem).trans
        (length_le_encProd_left _ (encList encNat) c.code)))
  rw [length_encIntBin] at h14
  exact (Nat.lt_size_self z.natAbs).le.trans (Nat.pow_le_pow_right two_pos (by omega))

private theorem natAbs_eval_intCircuit_le {n B : ℕ} (hB : 1 ≤ B)
    (c : Circuit (arithSignature ℤ) n 1)
    (hc : ∀ (k : Fin c.size) (z : ℤ), (c.program.lines k).op = .const z → z.natAbs ≤ 2 ^ B)
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ 2 ^ B) :
    (c.eval (arithInterpretation ℤ) x 0).natAbs ≤ 2 ^ (B * 2 ^ c.size) := by
  let lvl : Wire n c.size → ℕ
    | .input _ => 0
    | .gate k => k.val + 1
  have htr : ∀ w, (c.program.trace (arithInterpretation ℤ) x w).natAbs ≤ 2 ^ (B * 2 ^ lvl w) := by
    refine c.program.wire_induction (fun i => by simpa [lvl] using hx i) fun k ih => ?_
    rw [c.program.trace_gate]
    have harg (s : Fin ((arithSignature ℤ).Arity (c.program.lines k).op)) :
        (c.program.trace (arithInterpretation ℤ) x ((c.program.lines k).wires s)).natAbs ≤
          2 ^ (B * 2 ^ k.val) := by
      refine (ih s).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left B
        (Nat.pow_le_pow_right two_pos ?_)))
      cases hw : (c.program.lines k).wires s with
      | input _ => simp [lvl]
      | gate j => exact c.program.lt_of_lines_wires_eq_gate k s j hw
    have h2 : 2 ≤ 2 ^ (B * 2 ^ k.val) := by
      have hpos : 1 ≤ B * 2 ^ k.val := Nat.mul_pos hB (Nat.two_pow_pos _)
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos hpos
    have hck : ∀ z, (c.program.lines k).op = .const z → z.natAbs ≤ 2 ^ (B * 2 ^ k.val) :=
      fun z hz => (hc k z hz).trans (Nat.pow_le_pow_right two_pos
        (Nat.le_mul_of_pos_right B (Nat.two_pow_pos _)))
    refine (natAbs_intOp_le h2 (c.program.lines k).op _ hck harg).trans_eq ?_
    dsimp only [lvl]; rw [← pow_add, pow_succ, mul_two, Nat.mul_add]
  refine (htr (c.outputs 0)).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right two_pos ?_)))
  cases c.outputs 0 with
  | input _ => simp [lvl]
  | gate k => exact k.isLt

/-- For any nonzero integer circuit `D` of raw encoded length `L` and any `M : ℕ`, there exist a
small point `a : Fin n → ℕ` and a prime `p ∈ [2 ^ M, 2 ^ (2 * M + 4 * L + 12))` such that
`D(a) ≢ 0 (mod p)`. -/
private theorem exists_point_and_prime_eval_ne_zero {n : ℕ}
    (D : Circuit (arithSignature ℤ) n 1) (hD : D.polynomial 0 ≠ 0) (M : ℕ) :
    let L := (encIntArithCode D.code).length
    ∃ (a : Fin n → ℕ) (p : ℕ),
      p.Prime ∧ 2 ^ M ≤ p ∧ p < 2 ^ (2 * M + 4 * L + 12) ∧
      ((D.eval (arithInterpretation ℤ) (fun i => (a i : ℤ)) 0 : ℤ) : ZMod p) ≠ 0 := by
  intro L
  have hsL : D.size ≤ L := size_le_length_encIntArithCode D
  let S : Finset ℤ := (Finset.range (2 ^ D.size + 1)).image (Nat.cast : ℕ → ℤ)
  have hScard : S.card = 2 ^ D.size + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨az, hazS, haz⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hD (S := S)
      (by rw [hScard]; exact Nat.lt_succ_of_le (D.totalDegree_polynomial_le_two_pow 0))
  have ha_ex (i : Fin n) : ∃ v : ℕ, v ≤ 2 ^ D.size ∧ (v : ℤ) = az i := by
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (hazS i)
    exact ⟨v, Nat.lt_succ_iff.mp (Finset.mem_range.mp hv), hveq⟩
  choose a ha_le ha_eq using ha_ex
  set val : ℤ := D.eval (arithInterpretation ℤ) (fun i => (a i : ℤ)) 0
  have hval_ne : val ≠ 0 := by
    dsimp only [val]
    rw [show (fun i => (a i : ℤ)) = az from funext ha_eq, ← Circuit.eval_polynomial]
    exact haz
  set N := val.natAbs
  have hNpos : 0 < N := Int.natAbs_pos.mpr hval_ne
  have hNle : N ≤ 2 ^ ((L + 1) * 2 ^ L) := by
    have hev := natAbs_eval_intCircuit_le (B := L + 1) (by omega) D
      (fun k z hz => (natAbs_const_le_two_pow_encCode D k hz).trans
        (Nat.pow_le_pow_right two_pos (by omega)))
      (fun i => (a i : ℤ))
      (fun i => by
        rw [Int.natAbs_natCast]
        exact (ha_le i).trans (Nat.pow_le_pow_right two_pos (by omega)))
    exact hev.trans (Nat.pow_le_pow_right two_pos
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hsL)))
  set K := 2 * M + 4 * L + 12
  let P := (Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime
  have hpd : 2 ^ (K - 1) ≤ 3 * K * P.card := Nat.two_pow_sub_one_le_three_mul_card_primes (by omega)
  have hbad : N.primeFactors.card ≤ (L + 1) * 2 ^ L :=
    (Nat.card_primeFactors_le_log N).trans
      ((Nat.log_mono_right hNle).trans_eq (Nat.log_pow Nat.one_lt_two _))
  have hlt : 3 * K * ((L + 1) * 2 ^ L) < 2 ^ (K - 1) := by
    have hML : M + L + 1 ≤ 2 ^ (M + L) := Nat.lt_two_pow_self
    have hL1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    have hK1 : K ≤ 12 * 2 ^ (M + L) := by dsimp only [K]; omega
    calc 3 * K * ((L + 1) * 2 ^ L)
        ≤ 3 * (12 * 2 ^ (M + L)) * (2 ^ L * 2 ^ L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hK1) (Nat.mul_le_mul_right _ hL1)
      _ = 36 * 2 ^ (M + 3 * L) := by
          rw [show M + 3 * L = (M + L) + L + L by omega, pow_add, pow_add]; ring
      _ < 2 ^ 11 * 2 ^ (M + 3 * L) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 2 ^ (M + 3 * L + 11) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right two_pos (by dsimp only [K]; omega)
  have hcard_lt : N.primeFactors.card < P.card := by nlinarith
  obtain ⟨p, hpP, hpN⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨hpIco, hp⟩ := Finset.mem_filter.mp hpP
  obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ico.mp hpIco
  refine ⟨a, p, hp, (Nat.pow_le_pow_right two_pos (by dsimp only [K]; omega)).trans hp_lo,
    hp_hi, fun h0 => hpN ?_⟩
  have hdvd : (p : ℤ) ∣ val := (ZMod.intCast_zmod_eq_zero_iff_dvd val p).mp h0
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp hdvd, hNpos.ne'⟩

private theorem intCast_eval_eq_eval_map (p : ℕ) {n : ℕ} (c : Circuit (arithSignature ℤ) n 1)
    (x : Fin n → ℤ) :
    ((c.eval (arithInterpretation ℤ) x 0 : ℤ) : ZMod p) =
      MvPolynomial.eval (fun i => (x i : ZMod p))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)) := by
  rw [← Circuit.eval_polynomial, MvPolynomial.eval_map]
  change Int.castRingHom (ZMod p) (MvPolynomial.eval₂ (RingHom.id ℤ) x (c.polynomial 0)) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  rfl

private theorem intNumDen_eq_mul_of_ratDiv {n : ℕ} {N D P : MvPolynomial (Fin n) ℤ}
    (hD : D ≠ 0)
    (hrat :
      ((algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))) N /
      ((algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
        (MvPolynomial.map (Int.castRingHom ℚ))) D =
      algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) P)) :
    N = P * D := by
  let φ := (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
    (MvPolynomial.map (Int.castRingHom ℚ))
  have hinj : Function.Injective φ :=
    (IsFractionRing.injective (MvPolynomial (Fin n) ℚ)
      (FractionRing (MvPolynomial (Fin n) ℚ))).comp
      (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  have hD' : φ D ≠ 0 := fun h0 => hD (hinj (by rwa [map_zero]))
  exact hinj (by rw [map_mul]; exact (div_eq_iff hD').mp hrat)

end GoodPrime

/-! ### Cleared-denominator Laplace-expansion check circuits -/

namespace Arithmetic

open Cslib.Complexity Cslib.Circuits.Boolean

section RatLaplace

private def mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    Circuit (arithSignature ℤ) n 1 :=
  (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id).comp (A.append B)

private def prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    Circuit (arithSignature ℤ) n 1 :=
  Circuit.balanced (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id)
    (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0) cs

private def minorC (k : ℕ) (j : Fin (k + 1)) (C : Circuit (arithSignature ℤ) (k * k) 1) :
    Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  C.comp (Circuit.wiring (arithSignature ℤ) (minorIndex k j))

private theorem polynomial_mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    (mulC A B).polynomial 0 = A.polynomial 0 * B.polynomial 0 := by
  simp only [mulC, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_oneGate,
    Circuit.eval_append, id_eq, arithInterpretationWith_mul]
  rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
    show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_left, Fin.append_right]

private theorem polynomial_prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    (prodC cs).polynomial 0 = (cs.map fun c => c.polynomial 0).prod := by
  let I := arithInterpretationWith ℤ (C : ℤ → MvPolynomial (Fin n) ℤ)
  have hmul (u v : Fin 1 → MvPolynomial (Fin n) ℤ) :
      (Circuit.oneGate (σ := arithSignature ℤ) .mul _root_.id).eval I (Fin.append u v) 0 =
        u 0 * v 0 := by
    simp only [I, Circuit.eval_oneGate, arithInterpretationWith_mul, id_eq]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_left, Fin.append_right]
  have hone : (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0).eval I X 0 = 1 := by
    simp [I]
  change (prodC cs).eval I X 0 = _
  unfold prodC
  rw [Circuit.eval_balanced,
    List.balancedFold_hom (fun f : Fin 1 → MvPolynomial (Fin n) ℤ => f 0) (op' := (· * ·)) hmul,
    hone, List.balancedFold_eq_foldr, List.prod_eq_foldr]
  rfl

private theorem polynomial_minorC (k : ℕ) (j : Fin (k + 1))
    (C : Circuit (arithSignature ℤ) (k * k) 1) :
    (minorC k j C).polynomial 0 = rename (minorIndex k j) (C.polynomial 0) := by
  rw [Circuit.rename_polynomial, minorC, Circuit.polynomial, Circuit.eval_comp]
  rfl

private def ratLaplaceTerm (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (j : Fin (k + 1)) : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  mulC
    (mulC (Circuit.wiring (arithSignature ℤ) fun _ : Fin 1 => finProdFinEquiv (0, j))
      (minorC k j N))
    (prodC (List.ofFn fun l : Fin (k + 1) =>
      if l = j then Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0
      else minorC k l D))

/-- Cleared-denominator Laplace step check:
`N' * ∏ j, D(M_j) - D' * ∑ j, X_{0,j} * N(M_j) * ∏_{l ≠ j} D(M_l)`. -/
private def ratLaplaceStep (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1 :=
  subCircuit
    (mulC N' (prodC (List.ofFn fun j : Fin (k + 1) => minorC k j D)))
    (mulC D' (sumCircuit (List.ofFn (ratLaplaceTerm k N D))))

private theorem polynomial_ratLaplaceStep_eq_zero_iff {k : ℕ}
    {N D : Circuit (arithSignature ℤ) (k * k) 1}
    (hD : D.polynomial 0 ≠ 0)
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ k).permanent)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    (ratLaplaceStep k N D N' D').polynomial 0 = 0 ↔
      N'.polynomial 0 = D'.polynomial 0 * (genericMatrix ℤ (k + 1)).permanent := by
  let dMin (j : Fin (k + 1)) := rename (minorIndex k j) (D.polynomial 0)
  have hprod_ne : (∏ j : Fin (k + 1), dMin j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h0 =>
      hD (MvPolynomial.rename_injective _ (minorIndex_injective k j) (by rwa [map_zero]))
  have hterm (j : Fin (k + 1)) :
      (ratLaplaceTerm k N D j).polynomial 0 =
        (genericMatrix ℤ (k + 1) 0 j *
          rename (minorIndex k j) (genericMatrix ℤ k).permanent) * ∏ l, dMin l := by
    rw [ratLaplaceTerm, polynomial_mulC, polynomial_mulC, polynomial_minorC, polynomial_prodC,
      List.map_ofFn, List.prod_ofFn, hND, map_mul]
    have hX : (Circuit.wiring (arithSignature ℤ)
        fun _ : Fin 1 => finProdFinEquiv ((0 : Fin (k + 1)), j)).polynomial 0 =
        genericMatrix ℤ (k + 1) 0 j := rfl
    have hother : (∏ l : Fin (k + 1),
        (if l = j then (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0 :
            Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1)
          else minorC k l D).polynomial 0) =
        ∏ l ∈ Finset.univ.erase j, dMin l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
      have h1 : (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0 :
          Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1).polynomial 0 = 1 := by
        simp [Circuit.polynomial]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hl), polynomial_minorC]
    simp only [Function.comp_apply]
    rw [hX, hother]
    have hfull : dMin j * ∏ l ∈ Finset.univ.erase j, dMin l = ∏ l, dMin l :=
      Finset.mul_prod_erase Finset.univ dMin (Finset.mem_univ j)
    change _ * (dMin j * _) * _ = _
    rw [← hfull]; ring
  rw [ratLaplaceStep, polynomial_subCircuit, polynomial_mulC, polynomial_mulC, polynomial_prodC,
    polynomial_sumCircuit, List.map_ofFn, List.prod_ofFn, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, polynomial_minorC, hterm, ← Finset.sum_mul,
    rename_minorIndex_permanent, ← Matrix.permanent_succ_row_zero, sub_eq_zero, ← mul_assoc]
  exact mul_left_inj' hprod_ne

/-! ### Raw codes and polynomial-time compilation of cleared-denominator Laplace checks -/

private def mulCode (n : ℕ) (a b : IntArithCode) : IntArithCode :=
  Circuit.compCode n ([(.mul, [0, 1])], [2]) (Circuit.appendCode n a b)

private def prodCode (n : ℕ) (cs : List IntArithCode) : IntArithCode :=
  Circuit.balancedCode n ([(.mul, [0, 1])], [2]) ([(.const 1, [])], [n]) cs

private def ratLaplaceTermCode (k j : ℕ) (nc dc : IntArithCode) : IntArithCode :=
  let n := (k + 1) * (k + 1)
  mulCode n (mulCode n ([], [j]) (minorCode k j nc))
    (prodCode n ((List.range (k + 1)).map fun l =>
      if l = j then ([(.const 1, [])], [n]) else minorCode k l dc))

private def ratLaplaceStepCode (k : ℕ) (nc dc nc' dc' : IntArithCode) : IntArithCode :=
  let n := (k + 1) * (k + 1)
  subCode n
    (mulCode n nc' (prodCode n ((List.range (k + 1)).map fun j => minorCode k j dc)))
    (mulCode n dc' (Circuit.balancedCode n ([(.add, [0, 1])], [2]) ([(.const 0, [])], [n])
      ((List.range (k + 1)).map fun j => ratLaplaceTermCode k j nc dc)))

private theorem code_mulC {n : ℕ} (A B : Circuit (arithSignature ℤ) n 1) :
    (mulC A B).code = mulCode n A.code B.code := by
  simp only [mulC, mulCode, Circuit.code_comp, Circuit.code_append, Circuit.code_oneGate]; rfl

private theorem code_prodC {n : ℕ} (cs : List (Circuit (arithSignature ℤ) n 1)) :
    (prodC cs).code = prodCode n (cs.map Circuit.code) := by
  simp only [prodC, prodCode, Circuit.code_balanced, Circuit.code_oneGate]; rfl

private theorem code_minorC (k : ℕ) (j : Fin (k + 1)) (C : Circuit (arithSignature ℤ) (k * k) 1) :
    (minorC k j C).code = minorCode k j C.code :=
  code_minorWiring k j C

private theorem code_ratLaplaceStep (k : ℕ) (N D : Circuit (arithSignature ℤ) (k * k) 1)
    (N' D' : Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1) :
    (ratLaplaceStep k N D N' D').code =
      ratLaplaceStepCode k N.code D.code N'.code D'.code := by
  have hdens : (List.ofFn fun j : Fin (k + 1) => minorC k j D).map Circuit.code =
      (List.range (k + 1)).map fun j => minorCode k j D.code :=
    List.ext_getElem (by simp) fun j _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, code_minorC]
  have hterm (j : Fin (k + 1)) :
      (ratLaplaceTerm k N D j).code = ratLaplaceTermCode k j.val N.code D.code := by
    have hfac : (List.ofFn fun l : Fin (k + 1) =>
        if l = j then (Circuit.oneGate (σ := arithSignature ℤ) (.const 1) Fin.elim0 :
            Circuit (arithSignature ℤ) ((k + 1) * (k + 1)) 1)
        else minorC k l D).map Circuit.code =
        (List.range (k + 1)).map fun l =>
          if l = j.val then ([(.const 1, [])], [(k + 1) * (k + 1)])
          else minorCode k l D.code := by
      refine List.ext_getElem (by simp) fun l hl _ => ?_
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, Fin.ext_iff]
      split_ifs <;> simp [Circuit.code_oneGate, code_minorC]
    rw [ratLaplaceTerm, ratLaplaceTermCode, code_mulC, code_mulC, code_minorC, code_prodC, hfac,
      Circuit.code_wiring]
    simp
  have hterms : (List.ofFn (ratLaplaceTerm k N D)).map Circuit.code =
      (List.range (k + 1)).map fun j => ratLaplaceTermCode k j N.code D.code :=
    List.ext_getElem (by simp) fun j _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, hterm]
  rw [ratLaplaceStep, ratLaplaceStepCode, code_subCircuit, code_mulC, code_mulC, code_prodC, hdens]
  unfold sumCircuit
  rw [Circuit.code_balanced, hterms, Circuit.code_oneGate, Circuit.code_oneGate]
  rfl

open ComputableInPolyTime

private theorem cpt_mulCode {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {a b : α → IntArithCode}
    (hn : ComputableInPolyTime n enc encNat)
    (ha : ComputableInPolyTime a enc encIntArithCode)
    (hb : ComputableInPolyTime b enc encIntArithCode) :
    ComputableInPolyTime (fun x => mulCode (n x) (a x) (b x)) enc encIntArithCode := by
  polytime [mulCode]

private theorem cpt_prodCode {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {cs : α → List IntArithCode}
    (hn : ComputableInPolyTime n enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encIntArithCode)) :
    ComputableInPolyTime (fun x => prodCode (n x) (cs x)) enc encIntArithCode :=
  Circuit.computableInPolyTime_balancedCode hn (const _) (by polytime) hcs

private theorem cpt_ratLaplaceStepCode {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    {nc dc nc' dc' : α → IntArithCode}
    (hk : ComputableInPolyTime k enc encUnary)
    (hnc : ComputableInPolyTime nc enc encIntArithCode)
    (hdc : ComputableInPolyTime dc enc encIntArithCode)
    (hnc' : ComputableInPolyTime nc' enc encIntArithCode)
    (hdc' : ComputableInPolyTime dc' enc encIntArithCode) :
    ComputableInPolyTime (fun x => ratLaplaceStepCode (k x) (nc x) (dc x) (nc' x) (dc' x))
      enc encIntArithCode := by
  have hkb : ComputableInPolyTime k enc encNat := unary_to_binary.comp hk
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  have hr := range.comp (unary_succ.comp hk)
  let enc1 := encProd enc encUnary
  have hf1 : ComputableInPolyTime Prod.fst enc1 enc := fst _ _
  have hs1 : ComputableInPolyTime Prod.snd enc1 encUnary := snd _ _
  have hs1b : ComputableInPolyTime Prod.snd enc1 encNat := unary_to_binary.comp hs1
  have hdens : ComputableInPolyTime
      (fun x => (List.range (k x + 1)).map fun j => minorCode (k x) j (dc x))
      enc (encList encIntArithCode) :=
    mapWithInput hr (computableInPolyTime_minorCode (hk.comp hf1) hs1b (hdc.comp hf1))
  have hlhs := cpt_mulCode hn hnc' (cpt_prodCode hn hdens)
  let enc2 := encProd enc1 encUnary
  have hf2 : ComputableInPolyTime Prod.fst enc2 enc1 := fst _ _
  have hs2b : ComputableInPolyTime Prod.snd enc2 encNat := unary_to_binary.comp (snd _ _)
  have hf12 := hf1.comp hf2
  have hfacStep := ite_decide (hs2b.decide_eq' (hs1b.comp hf2))
    (by have hn2 := hn.comp hf12; polytime :
      ComputableInPolyTime
        (fun q => (([(.const 1, [])],
          [(k (Prod.fst q.1) + 1) * (k (Prod.fst q.1) + 1)]) : IntArithCode))
        enc2 encIntArithCode)
    (computableInPolyTime_minorCode (hk.comp hf12) hs2b (hdc.comp hf12))
  have hfacs : ComputableInPolyTime
      (fun q : α × ℕ => (List.range (k q.1 + 1)).map fun l =>
        if l = q.2 then ([(.const 1, [])], [(k q.1 + 1) * (k q.1 + 1)])
        else minorCode (k q.1) l (dc q.1)) enc1 (encList encIntArithCode) :=
    mapWithInput (hr.comp hf1) hfacStep
  have hn1 := hn.comp hf1
  have hterm := cpt_mulCode hn1
    (cpt_mulCode hn1
      (by polytime : ComputableInPolyTime (fun q => (([], [q.2]) : IntArithCode))
        enc1 encIntArithCode)
      (computableInPolyTime_minorCode (hk.comp hf1) hs1b (hnc.comp hf1)))
    (cpt_prodCode hn1 hfacs)
  have hterms : ComputableInPolyTime
      (fun x => (List.range (k x + 1)).map fun j => ratLaplaceTermCode (k x) j (nc x) (dc x))
      enc (encList encIntArithCode) :=
    mapWithInput hr hterm
  have hsum := Circuit.computableInPolyTime_balancedCode hn
    (const (([(.add, [0, 1])], [2]) : IntArithCode))
    (by polytime : ComputableInPolyTime
      (fun x => (([(.const 0, [])], [(k x + 1) * (k x + 1)]) : IntArithCode)) enc encIntArithCode)
    hterms
  exact (computableInPolyTime_subCode hn hlhs (cpt_mulCode hn hdc' hsum)).of_enc_eq
    fun _ => rfl

end RatLaplace

/-! ### Candidate `(N, D)` chains, affine-line recovery, and verification -/

section Verification

private abbrev IntCodePair := IntArithCode × IntArithCode
private abbrev encIntCodePair : IntCodePair ↪ List Bool :=
  encProd encIntArithCode encIntArithCode

/-- Certificate for polynomial interpolation along a line through the input matrix. -/
private structure LineCert where
  /-- Candidate prime `p` for evaluating the numerator and denominator modulo `p`. -/
  modulus : ℕ
  /-- Row-major entries of the direction matrix `R` in the line `A + tR`. -/
  direction : List ℕ
  /-- Proposed strictly increasing values of `t` below `p` where the denominator is nonzero. -/
  nodes : List ℕ
  /-- Claimed coefficients of `perm (A + tR)` modulo `p`, constant term first. -/
  coeffs : List ℕ

private enc_structure encLineCert : LineCert where
  modulus : encNat,
  direction : (encList encNat),
  nodes : (encList encNat),
  coeffs : (encList encNat)

/-- The field order and framing agree with the original nested-product wire format. -/
private theorem encLineCert_eq (c : LineCert) :
    encLineCert c =
      encProd encNat (encProd (encList encNat) (encProd (encList encNat) (encList encNat)))
        (c.modulus, c.direction, c.nodes, c.coeffs) := rfl

/-- Raw numerator/denominator chains, a denominator nonzero witness, and a line certificate. -/
private structure RatWitness where
  /-- Numerator and denominator circuit codes for each matrix size, starting at size zero. -/
  pairs : List IntCodePair
  /-- Witness for the verifier that checks all denominator polynomials are nonzero. -/
  nonzero : List Bool
  /-- Interpolation certificate for the pair at the input matrix size. -/
  line : LineCert

private enc_structure encRatWitness : RatWitness where
  pairs : (encList encIntCodePair),
  nonzero : encBits,
  line : encLineCert

private abbrev encPermInst : (List (List Bool) × ℕ) ↪ List Bool :=
  encProd encBoolTable encNat
private abbrev encNzInst : (ℕ × List IntCodePair) ↪ List Bool :=
  encProd encUnary (encList encIntCodePair)

private def emptyPair : IntCodePair := (([], []), ([], []))

private def numCand (pairs : List IntCodePair) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (k * k) 1 (pairs.getD k emptyPair).1

private def denCand (pairs : List IntCodePair) (k : ℕ) :
    Option (Circuit (arithSignature ℤ) (k * k) 1) :=
  Circuit.ofCode (k * k) 1 (pairs.getD k emptyPair).2

private def fallbackZero : Σ n, Circuit (arithSignature ℤ) n 1 :=
  ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (.const 0) Fin.elim0⟩

private def denQuery (pairs : List IntCodePair) (k : ℕ) :
    Σ n, Circuit (arithSignature ℤ) n 1 :=
  match denCand pairs k with
  | some D => ⟨k * k, D⟩
  | none => fallbackZero

private def denNonzero : Set (ℕ × List IntCodePair) :=
  {y | ∀ k < y.1 + 1, denQuery y.2 k ∈ IntPITᶜ}

private def ratQuery (pairs : List IntCodePair) : ℕ → Σ n, Circuit (arithSignature ℤ) n 1
  | 0 =>
    match numCand pairs 0, denCand pairs 0 with
    | some N, some D => ⟨0 * 0, subCircuit N D⟩
    | _, _ => fallbackZero
  | k + 1 =>
    match numCand pairs k, denCand pairs k, numCand pairs (k + 1), denCand pairs (k + 1) with
    | some N, some D, some N', some D' => ⟨(k + 1) * (k + 1), ratLaplaceStep k N D N' D'⟩
    | _, _, _, _ => fallbackZero

private def ratQueryCode (pairs : List IntCodePair) (k : ℕ) : ℕ × IntArithCode :=
  if k = 0 then
    if (numCand pairs 0).isSome && (denCand pairs 0).isSome then
      (0, subCode 0 (pairs.getD 0 emptyPair).1 (pairs.getD 0 emptyPair).2)
    else (0, ([(.const 0, [])], [0]))
  else if ((numCand pairs (k - 1)).isSome && (denCand pairs (k - 1)).isSome) &&
      ((numCand pairs k).isSome && (denCand pairs k).isSome) then
    (k * k, ratLaplaceStepCode (k - 1)
      (pairs.getD (k - 1) emptyPair).1 (pairs.getD (k - 1) emptyPair).2
      (pairs.getD k emptyPair).1 (pairs.getD k emptyPair).2)
  else (0, ([(.const 0, [])], [0]))

private theorem enc_ratQuery (pairs : List IntCodePair) (k : ℕ) :
    encIntArithCircuit 1 (ratQuery pairs k) =
      encProd encUnary encIntArithCode (ratQueryCode pairs k) := by
  rw [Circuit.encCircuit_apply]; congr 1
  match k with
  | 0 =>
    rw [ratQuery, ratQueryCode, ite_eq_left rfl]
    match hn : numCand pairs 0, hd : denCand pairs 0 with
    | some N, some D =>
      simp [code_subCircuit, Circuit.code_of_ofCode_eq_some hn, Circuit.code_of_ofCode_eq_some hd]
    | none, _ | some _, none => simp [fallbackZero, Circuit.code_oneGate]
  | k + 1 =>
    rw [ratQuery, ratQueryCode, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    match hn : numCand pairs k, hd : denCand pairs k,
        hn' : numCand pairs (k + 1), hd' : denCand pairs (k + 1) with
    | some N, some D, some N', some D' =>
      simp [code_ratLaplaceStep, Circuit.code_of_ofCode_eq_some hn,
        Circuit.code_of_ofCode_eq_some hd, Circuit.code_of_ofCode_eq_some hn',
        Circuit.code_of_ofCode_eq_some hd']
    | none, _, _, _ | some _, none, _, _ | some _, some _, none, _
    | some _, some _, some _, none => simp [fallbackZero, Circuit.code_oneGate]

/-- Row-major evaluation point `(A + t • dir) mod p` for an `m`-row Boolean table `A`. -/
private def lineInputs (A : List (List Bool)) (p t : ℕ) (dir : List ℕ) : List ℕ :=
  (List.range (A.length * A.length)).map fun idx =>
    (((A.getD (idx / A.length) []).getD (idx % A.length) false).toNat + t * dir.getD idx 0) % p

/-- Check the affine-line interpolation certificate `(p, dir, ts, coeffs)` for bit `i` of `perm A`
against the top candidate pair `(nc, dc)`. -/
private def lineCheck (isPrime : ℕ → Bool) (b : Bool) (A : List (List Bool)) (i : ℕ)
    (nc dc : IntArithCode) (p : ℕ) (dir ts coeffs : List ℕ) : Bool :=
  let m := A.length
  isPrime p &&
  decide (2 ^ (m * m + 1) ≤ p) &&
  decide (coeffs.length = m + 1) &&
  decide (coeffs.headD 0 < p) &&
  decide (ts.length = m + 1) &&
  (List.range (m + 1)).all (fun r => decide (ts.getD r 0 < p)) &&
  (List.range m).all (fun r => decide (ts.getD r 0 < ts.getD (r + 1) 0)) &&
  (List.range (m + 1)).all (fun r =>
    let t := ts.getD r 0
    let xs := lineInputs A p t dir
    let nr := (intModularOutputs p xs nc).headD 0
    let dr := (intModularOutputs p xs dc).headD 0
    let yr := Polynomial.evalCoeffListMod p t coeffs
    decide (1 ≤ dr) && decide ((dr * yr) % p = nr)) &&
  ((coeffs.headD 0).testBit i == b)

private def pairsValid (m : ℕ) (pairs : List IntCodePair) : Bool :=
  (List.range (m + 1)).all fun k => (numCand pairs k).isSome && (denCand pairs k).isSome

private def ratGuard (isPrime : ℕ → Bool) (qNz : Polynomial ℕ)
    (vNz : (ℕ × List IntCodePair) × List Bool → Bool) (b : Bool) :
    (List (List Bool) × ℕ) × RatWitness → Bool
  | ((A, i), w) =>
    let pairs := w.pairs
    let u := w.nonzero
    let c := w.line
    let m := A.length
    let top := pairs.getD m emptyPair
    pairsValid m pairs &&
    decide (u.length = qNz.eval (encNzInst (m, pairs)).length) &&
    vNz ((m, pairs), u) &&
    lineCheck isPrime b A i top.1 top.2 c.modulus c.direction c.nodes c.coeffs

private def ratChecksHold : Set ((List (List Bool) × ℕ) × RatWitness) :=
  {y | ∀ k < y.1.1.length + 1, ratQuery y.2.pairs k ∈ IntPIT}

private def ratCertified (isPrime : ℕ → Bool) (qNz : Polynomial ℕ)
    (vNz : (ℕ × List IntCodePair) × List Bool → Bool) (b : Bool) :
    Set ((List (List Bool) × ℕ) × RatWitness) :=
  {y | ratGuard isPrime qNz vNz b y = true ∧ y ∈ ratChecksHold}

open ComputableInPolyTime

private theorem denNonzero_mem_NP : denNonzero ∈ NP encNzInst := by
  have hctt : PolyTimeCTTReducible encNzInst (encIntArithCircuit 1) denNonzero IntPITᶜ := by
    let encQ := encProd encNzInst encUnary
    have hy : ComputableInPolyTime Prod.fst encQ encNzInst := fst _ _
    have hk : ComputableInPolyTime Prod.snd encQ encUnary := snd _ _
    have hpair := listGetDWithInput hy.snd' hk emptyPair
    have hdc := hpair.snd'
    have hkk := unary_mul' hk hk
    have hok : ComputableInPolyTime
        (fun q : (ℕ × List IntCodePair) × ℕ => decide ((denCand (Prod.snd q.1) q.2).isSome = true))
        encQ encBool :=
      (computableInPolyTime_isSome_ofCode hkk (const 1) hdc).of_enc_eq fun _ => by simp [denCand]
    have hraw := ite_decide hok (hkk.prod hdc)
      (const ((0, ([(.const 0, [])], [0])) : ℕ × IntArithCode))
    have hq : ComputableInPolyTime
        (fun q : (ℕ × List IntCodePair) × ℕ => denQuery (Prod.snd q.1) q.2)
        encQ (encIntArithCircuit 1) :=
      hraw.of_enc_eq fun ⟨⟨_, pairs⟩, k⟩ => by
        rw [Circuit.encCircuit_apply]; congr 1
        dsimp only [denQuery]
        match hd : denCand pairs k with
        | none => simp [fallbackZero, Circuit.code_oneGate]
        | some D => simp [Circuit.code_of_ofCode_eq_some hd]
    exact ⟨fun y => y.1 + 1, _, ⟨by polytime, hq⟩, fun _ => Iff.rfl⟩
  exact hctt.mem_NP (RP_subset_NP IntPIT_mem_coRP)

private theorem cpt_ratQuery {γ : Type} {encIn : γ ↪ List Bool}
    {pairs : γ → List IntCodePair} {k : γ → ℕ}
    (hpairs : ComputableInPolyTime pairs encIn (encList encIntCodePair))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => ratQuery (pairs a) (k a)) encIn (encIntArithCircuit 1) := by
  have hz : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encUnary := const 0
  have hpred : ComputableInPolyTime (fun a => k a - 1) encIn encUnary := by polytime
  have hp0 := listGetDWithInput hpairs hz emptyPair
  have hpp := listGetDWithInput hpairs hpred emptyPair
  have hpk := listGetDWithInput hpairs hk emptyPair
  have hok {j : γ → ℕ} (hj : ComputableInPolyTime j encIn encUnary)
      {c : γ → IntArithCode} (hc : ComputableInPolyTime c encIn encIntArithCode) :=
    computableInPolyTime_isSome_ofCode (unary_mul' hj hj) (const 1) hc
  have h0ok := bool_and' (hok hz hp0.fst') (hok hz hp0.snd')
  have hpok := bool_and' (hok hpred hpp.fst') (hok hpred hpp.snd')
  have hkok := bool_and' (hok hk hpk.fst') (hok hk hpk.snd')
  have hbase := computableInPolyTime_subCode (const 0) hp0.fst' hp0.snd'
  have hstep := cpt_ratLaplaceStepCode hpred hpp.fst' hpp.snd' hpk.fst' hpk.snd'
  have hraw : ComputableInPolyTime (fun a => ratQueryCode (pairs a) (k a)) encIn
      (encProd encUnary encIntArithCode) := by
    polytime [ratQueryCode]
  exact hraw.of_enc_eq fun a => enc_ratQuery (pairs a) (k a)

private theorem ratChecksHold_ctt :
    PolyTimeCTTReducible (encProd encPermInst encRatWitness) (encIntArithCircuit 1)
      ratChecksHold IntPIT := by
  let encIn := encProd encPermInst encRatWitness
  have hinst : ComputableInPolyTime Prod.fst encIn encPermInst := fst _ _
  have hwit : ComputableInPolyTime Prod.snd encIn encRatWitness := snd _ _
  have hr : ComputableInPolyTime (fun y : (List (List Bool) × ℕ) × RatWitness =>
      y.1.1.length + 1) encIn encUnary := by polytime
  have hqF : ComputableInPolyTime Prod.fst (encProd encIn encUnary) encIn := fst _ _
  have hqS : ComputableInPolyTime Prod.snd (encProd encIn encUnary) encUnary := snd _ _
  have hpairs := encRatWitness_pairs_polyTime hwit
  exact ⟨_, _, ⟨hr, cpt_ratQuery (hpairs.comp hqF) hqS⟩, fun _ => Iff.rfl⟩

attribute [local fun_prop] binary_mod' binary_div' in
private theorem cpt_lineInputs {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → List (List Bool)} {p t : γ → ℕ} {dir : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn encBoolTable)
    (hp : ComputableInPolyTime p encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hdir : ComputableInPolyTime dir encIn (encList encNat)) :
    ComputableInPolyTime (fun x => lineInputs (A x) (p x) (t x) (dir x)) encIn
      (encList encNat) := by
  have hm := length_list' hA
  let encQ := encProd encIn encUnary
  have hf : ComputableInPolyTime Prod.fst encQ encIn := fst _ _
  have hs : ComputableInPolyTime Prod.snd encQ encUnary := snd _ _
  have hsb := unary_to_binary.comp hs
  have hmb := unary_to_binary.comp (hm.comp hf)
  have hrow := listGetD_binary (encA := encList encBool) (encL := encBoolTable)
    (d := ([] : List Bool)) (hA.comp hf) (binary_div' hsb hmb)
  have hbit := listGetD_binary (encA := encBool) (encL := encList encBool) (d := false)
    hrow (binary_mod' hsb hmb)
  have hbitN : ComputableInPolyTime (fun q : γ × ℕ =>
      (((A q.1).getD (q.2 / (A q.1).length) []).getD (q.2 % (A q.1).length) false).toNat)
      encQ encNat := by
    have hb : ComputableInPolyTime (fun q : γ × ℕ =>
        ((A q.1).getD (q.2 / (A q.1).length) []).getD (q.2 % (A q.1).length) false)
        encQ encBool := hbit
    polytime
  have hd := listGetDWithInput (hdir.comp hf) hs 0
  exact listTabulate (unary_mul' hm hm)
    (binary_mod' (binary_add' hbitN (binary_mul' (ht.comp hf) hd)) (hp.comp hf))

private theorem cpt_lineCheck {γ : Type} {encIn : γ ↪ List Bool}
    {isPrime : ℕ → Bool} (hPrime : ComputableInPolyTime isPrime encNat encBool) (b : Bool)
    {A : γ → List (List Bool)} {i p : γ → ℕ} {nc dc : γ → IntArithCode}
    {dir ts coeffs : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn encBoolTable)
    (hi : ComputableInPolyTime i encIn encNat)
    (hnc : ComputableInPolyTime nc encIn encIntArithCode)
    (hdc : ComputableInPolyTime dc encIn encIntArithCode)
    (hp : ComputableInPolyTime p encIn encNat)
    (hdir : ComputableInPolyTime dir encIn (encList encNat))
    (hts : ComputableInPolyTime ts encIn (encList encNat))
    (hcoeffs : ComputableInPolyTime coeffs encIn (encList encNat)) :
    ComputableInPolyTime (fun x =>
      lineCheck isPrime b (A x) (i x) (nc x) (dc x) (p x) (dir x) (ts x) (coeffs x))
      encIn encBool := by
  have hm := length_list' hA
  have hm1 := unary_add' hm (const 1)
  have hr1 := range.comp hm1
  have hrm := range.comp hm
  have hc0 := listHeadDWithInput hcoeffs (const 0)
  let encQ := encProd encIn encUnary
  have hf : ComputableInPolyTime Prod.fst encQ encIn := fst _ _
  have hs : ComputableInPolyTime Prod.snd encQ encUnary := snd _ _
  have htr := listGetDWithInput (hts.comp hf) hs 0
  have htr1 := listGetDWithInput (hts.comp hf) (unary_add' hs (const 1)) 0
  have hpq := hp.comp hf
  have hxs := cpt_lineInputs (hA.comp hf) hpq htr (hdir.comp hf)
  have hnr := listHeadDWithInput
    (computableInPolyTime_intModularOutputs.comp (hpq.prod (hxs.prod (hnc.comp hf)))) (const 0)
  have hdr := listHeadDWithInput
    (computableInPolyTime_intModularOutputs.comp (hpq.prod (hxs.prod (hdc.comp hf)))) (const 0)
  have hyr := ComputableInPolyTime.evalCoeffListMod hpq htr (hcoeffs.comp hf)
  have hevalAll : ComputableInPolyTime (fun x =>
      (List.range ((A x).length + 1)).all fun r =>
        let t := (ts x).getD r 0
        let xs := lineInputs (A x) (p x) t (dir x)
        let nr := (intModularOutputs (p x) xs (nc x)).headD 0
        let dr := (intModularOutputs (p x) xs (dc x)).headD 0
        let yr := Polynomial.evalCoeffListMod (p x) t (coeffs x)
        decide (1 ≤ dr) && decide ((dr * yr) % p x = nr)) encIn encBool :=
    allWithInput hr1 (bool_and' (binary_le' (const 1) hdr)
      ((binary_mod' (binary_mul' hdr hyr) hpq).decide_eq' hnr))
  have hltAll : ComputableInPolyTime (fun x =>
      (List.range ((A x).length + 1)).all fun r => decide ((ts x).getD r 0 < p x)) encIn encBool :=
    allWithInput hr1 (binary_lt' htr hpq)
  have hincAll : ComputableInPolyTime (fun x =>
      (List.range (A x).length).all fun r => decide ((ts x).getD r 0 < (ts x).getD (r + 1) 0))
      encIn encBool :=
    allWithInput hrm (binary_lt' htr htr1)
  have h1 := bool_and' (hPrime.comp hp)
    (binary_le' (binary_pow' (const 2) (unary_add' (unary_mul' hm hm) (const 1))) hp)
  have h2 := bool_and' h1 ((length_list' hcoeffs).decide_eq' hm1)
  have h3 := bool_and' h2 (binary_lt' hc0 hp)
  have h4 := bool_and' h3 ((length_list' hts).decide_eq' hm1)
  have h5 := bool_and' (bool_and' (bool_and' h4 hltAll) hincAll) hevalAll
  exact (bool_and' h5 (beq (binary_testBit_binary hc0 hi) (const b))).of_enc_eq fun _ => rfl

private theorem cpt_ratGuard {isPrime : ℕ → Bool}
    (hPrime : ComputableInPolyTime isPrime encNat encBool)
    (qNz : Polynomial ℕ) {vNz : (ℕ × List IntCodePair) × List Bool → Bool}
    (hvNz : ComputableInPolyTime vNz (encProd encNzInst encBits) encBool) (b : Bool) :
    ComputableInPolyTime (ratGuard isPrime qNz vNz b)
      (encProd encPermInst encRatWitness) encBool := by
  let encIn := encProd encPermInst encRatWitness
  have hinst : ComputableInPolyTime Prod.fst encIn encPermInst := fst _ _
  have hwit : ComputableInPolyTime Prod.snd encIn encRatWitness := snd _ _
  have hA := hinst.fst'
  have hi := hinst.snd'
  have hm := length_list' hA
  have hpairs := encRatWitness_pairs_polyTime hwit
  have hu := encRatWitness_nonzero_polyTime hwit
  have hline := encRatWitness_line_polyTime hwit
  have hp := encLineCert_modulus_polyTime hline
  have hdir := encLineCert_direction_polyTime hline
  have hts := encLineCert_nodes_polyTime hline
  have hcoeffs := encLineCert_coeffs_polyTime hline
  have htop := listGetDWithInput hpairs hm emptyPair
  have hf : ComputableInPolyTime Prod.fst (encProd encIn encUnary) encIn := fst _ _
  have hs : ComputableInPolyTime Prod.snd (encProd encIn encUnary) encUnary := snd _ _
  have hpk := listGetDWithInput (hpairs.comp hf) hs emptyPair
  have hvalid : ComputableInPolyTime
      (fun y : (List (List Bool) × ℕ) × RatWitness =>
        pairsValid (Prod.fst y.1).length y.2.pairs) encIn encBool :=
    allWithInput (range.comp (unary_add' hm (const 1)))
      (bool_and' (computableInPolyTime_isSome_ofCode (unary_mul' hs hs) (const 1) hpk.fst')
        (computableInPolyTime_isSome_ofCode (unary_mul' hs hs) (const 1) hpk.snd'))
  have hnzIn := hm.prod hpairs
  have hulen := (encoding_length encBits).comp hu
  have hqlen := (unary_eval qNz).comp ((encoding_length encNzInst).comp hnzIn)
  have hlenEq := hulen.decide_eq' hqlen
  have hv := hvNz.comp (hnzIn.prod hu)
  have hlc := cpt_lineCheck hPrime b hA hi htop.fst' htop.snd' hp hdir hts hcoeffs
  polytime [ratGuard]

private def decoderLineCert : Decoder encLineCert :=
  Decoder.map
    (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list Decoder.nat)
        (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list Decoder.nat))))
    (fun (modulus, direction, nodes, coeffs) => { modulus, direction, nodes, coeffs })
    (fun c => (c.modulus, c.direction, c.nodes, c.coeffs))
    (fun _ => rfl) (fun (_, _, _, _) => rfl)

private def decoderRatWitness : Decoder encRatWitness :=
  Decoder.map
    (Decoder.pair (Decoder.list (Decoder.pair intCodeDecoder intCodeDecoder))
      (Decoder.pair Decoder.bits decoderLineCert))
    (fun (pairs, nonzero, line) => { pairs, nonzero, line })
    (fun w => (w.pairs, w.nonzero, w.line))
    (fun _ => rfl) (fun (_, _, _) => rfl)

private abbrev decoderPermInst : Decoder encPermInst :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.bool)) Decoder.nat

/-! ### Soundness of `ratCertified` -/

private def linePtInt (A : List (List Bool)) (t : ℕ) (dir : List ℕ)
    (q : Fin (A.length * A.length)) : ℤ :=
  let ij := finProdFinEquiv.symm q
  ((boolTableMatrix A ij.1 ij.2 + t * dir.getD q.val 0 : ℕ) : ℤ)

private theorem lineInputs_eq_ofFn (A : List (List Bool)) {p : ℕ} (t : ℕ)
    (dir : List ℕ) :
    lineInputs A p t dir =
      List.ofFn fun q : Fin (A.length * A.length) => (linePtInt A t dir q : ZMod p).val := by
  refine List.ext_getElem (by simp [lineInputs]) fun idx h₁ _ => ?_
  have hidx : idx < A.length * A.length := by simpa [lineInputs] using h₁
  have hdiv : idx / A.length < A.length := Nat.div_lt_of_lt_mul hidx
  simp only [lineInputs, linePtInt, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    boolTableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Fin.getElem_fin, Int.cast_natCast, ZMod.val_natCast]
  rw [List.getD_eq_getElem _ _ hdiv]

private theorem headD_intModularOutputs_lineInputs (A : List (List Bool)) {p : ℕ} [NeZero p]
    (t : ℕ) (dir : List ℕ) (C : Circuit (arithSignature ℤ) (A.length * A.length) 1) :
    (intModularOutputs p (lineInputs A p t dir) C.code).headD 0 =
      ((MvPolynomial.eval (linePtInt A t dir) (C.polynomial 0) : ℤ) : ZMod p).val := by
  rw [lineInputs_eq_ofFn A t dir, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero,
    List.headD_cons, ← Circuit.eval_polynomial]

private theorem eval_genericPermanent_line (A : List (List Bool)) (p t : ℕ) (dir : List ℕ) :
    let m := A.length
    let AM : Matrix (Fin m) (Fin m) (ZMod p) := fun r c => (boolTableMatrix A r c : ZMod p)
    let RM : Matrix (Fin m) (Fin m) (ZMod p) :=
      fun r c => (dir.getD (finProdFinEquiv (r, c)).val 0 : ZMod p)
    ((MvPolynomial.eval (linePtInt A t dir) (genericMatrix ℤ m).permanent : ℤ) : ZMod p) =
      (Matrix.permanentLinePoly AM RM).eval (t : ZMod p) := by
  intro m AM RM
  rw [Matrix.eval_permanentLinePoly, RingHom.map_permanent]
  change Int.castRingHom (ZMod p) _ = _
  rw [(Int.castRingHom (ZMod p)).map_permanent]
  congr 1; ext r c
  have hpt : linePtInt A t dir (finProdFinEquiv (r, c)) =
      ((boolTableMatrix A r c + t * dir.getD (finProdFinEquiv (r, c)).val 0 : ℕ) : ℤ) := by
    dsimp only [linePtInt]; rw [Equiv.symm_apply_apply]
  simp [genericMatrix, hpt, AM, RM]; rfl

private theorem poly_eq_of_eq_on_inc_nodes {p m : ℕ} [Fact p.Prime] {ts : List ℕ}
    (hlt : ∀ r < m + 1, ts.getD r 0 < p) (hinc : ∀ r < m, ts.getD r 0 < ts.getD (r + 1) 0)
    {g f : Polynomial (ZMod p)} (hg : g.natDegree ≤ m) (hf : f.natDegree ≤ m)
    (hagree : ∀ r : Fin (m + 1), g.eval (ts.getD r.val 0 : ZMod p) =
      f.eval (ts.getD r.val 0 : ZMod p)) : g = f := by
  let nodes : Finset (ZMod p) := Finset.univ.image fun r : Fin (m + 1) => (ts.getD r.val 0 : ZMod p)
  have hinj : Function.Injective fun r : Fin (m + 1) => (ts.getD r.val 0 : ZMod p) := by
    intro r₁ r₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt r₁.val r₁.isLt),
      ZMod.val_natCast_of_lt (hlt r₂.val r₂.isLt)] at hv
    exact (show StrictMono fun r : Fin (m + 1) => ts.getD r.val 0 from
      Fin.strictMono_iff_lt_succ.2 fun r => hinc r.val r.isLt).injective hv
  have hcard : nodes.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (g - f) nodes (fun z hz => ?_) ?_)
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.eval_sub, hagree r, sub_self]
  · have hsub := (Polynomial.natDegree_sub_le g f).trans (max_le hg hf)
    omega

private theorem lineCheck_sound {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {b : Bool} {A : List (List Bool)} {i p : ℕ}
    {N D : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ A.length).permanent)
    {dir ts coeffs : List ℕ}
    (hlc : lineCheck isPrime b A i N.code D.code p dir ts coeffs = true) :
    (ZeroOnePermanent A).testBit i = b := by
  let m := A.length
  simp only [lineCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hlc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpt, hp_ge⟩, hclen⟩, hc0_lt⟩, -⟩, hts_lt⟩, hts_inc⟩, heval⟩, hbit⟩ := hlc
  have hp : p.Prime := (hPrime p).mpr hpt
  have hfact : Fact p.Prime := ⟨hp⟩
  let AM : Matrix (Fin m) (Fin m) (ZMod p) := fun r c => (boolTableMatrix A r c : ZMod p)
  let RM : Matrix (Fin m) (Fin m) (ZMod p) :=
    fun r c => (dir.getD (finProdFinEquiv (r, c)).val 0 : ZMod p)
  let f : Polynomial (ZMod p) := Matrix.permanentLinePoly AM RM
  let g : Polynomial (ZMod p) := Polynomial.ofNatCoeffList p coeffs
  have hagree (r : Fin (m + 1)) : g.eval (ts.getD r.val 0 : ZMod p) =
      f.eval (ts.getD r.val 0 : ZMod p) := by
    obtain ⟨hdr_pos, hmul⟩ := heval r.val r.isLt
    set t := ts.getD r.val 0
    rw [headD_intModularOutputs_lineInputs A t dir D] at hdr_pos hmul
    rw [headD_intModularOutputs_lineInputs A t dir N] at hmul
    set dv : ZMod p := ((MvPolynomial.eval (linePtInt A t dir) (D.polynomial 0) : ℤ) : ZMod p)
    have hdv_ne : dv ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hdr_pos; omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hmul
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Polynomial.natCast_evalCoeffListMod] at hcast
    have hNv : ((MvPolynomial.eval (linePtInt A t dir) (N.polynomial 0) : ℤ) : ZMod p) =
        dv * f.eval (t : ZMod p) := by
      rw [hND, map_mul, Int.cast_mul, eval_genericPermanent_line A p t dir]
    exact mul_left_cancel₀ hdv_ne (hcast.trans hNv)
  have hfg : g = f := poly_eq_of_eq_on_inc_nodes hts_lt hts_inc
    (by simpa [g, Polynomial.ofNatCoeffList, hclen] using
      Polynomial.natDegree_ofCoeffList_le (coeffs.map (Nat.cast : ℕ → ZMod p)))
    (by simpa [f] using Matrix.natDegree_permanentLinePoly_le AM RM) hagree
  have h0 : (coeffs.headD 0 : ZMod p) = (ZeroOnePermanent A : ZMod p) := by
    have hg0 : g.eval 0 = (coeffs.headD 0 : ZMod p) := by
      rw [show g = Polynomial.ofCoeffList (coeffs.map Nat.cast) from rfl,
        Polynomial.eval_ofCoeffList, Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
      cases coeffs <;> simp
    have hf0 : f.eval 0 = (ZeroOnePermanent A : ZMod p) := by
      rw [Matrix.eval_zero_permanentLinePoly, ZeroOnePermanent, ← Nat.coe_castRingHom,
        (Nat.castRingHom (ZMod p)).map_permanent]
      rfl
    rw [← hg0, hfg, hf0]
  have hc0_eq : coeffs.headD 0 = ZeroOnePermanent A := by
    have hv := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt hc0_lt,
      ZMod.val_natCast_of_lt ((zeroOnePermanent_lt_two_pow A).trans_le hp_ge)] at hv
  rwa [← hc0_eq]

private theorem ratCertified_sound {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {qNz : Polynomial ℕ}
    {vNz : (ℕ × List IntCodePair) × List Bool → Bool}
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true)
    {b : Bool} {x : List (List Bool) × ℕ} {w : RatWitness}
    (h : (x, w) ∈ ratCertified isPrime qNz vNz b) :
    (ZeroOnePermanent x.1).testBit x.2 = b := by
  rcases x with ⟨A, i⟩
  rcases w with ⟨pairs, u, ⟨p, dir, ts, coeffs⟩⟩
  obtain ⟨hguard, hchecks⟩ := h
  simp only [ratGuard, Bool.and_eq_true, decide_eq_true_eq, pairsValid, List.all_eq_true,
    List.mem_range] at hguard
  obtain ⟨⟨⟨hvalid, hulen⟩, hvu⟩, hlc⟩ := hguard
  have hnz : ∀ k < A.length + 1, denQuery pairs k ∉ IntPIT :=
    (hvSpec (A.length, pairs)).mpr ⟨u, hulen, hvu⟩
  have hchain : ∀ k ≤ A.length, ∀ N D, numCand pairs k = some N → denCand pairs k = some D →
      D.polynomial 0 ≠ 0 ∧ N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ k).permanent := by
    intro k
    induction k with
    | zero =>
      intro _ N D hN hD
      have hDne : D.polynomial 0 ≠ 0 := by
        have h0 := hnz 0 (Nat.succ_pos _); simpa [denQuery, hD] using h0
      have hchk := hchecks 0 (Nat.succ_pos _)
      simp only [ratQuery, hN, hD, mem_IntPIT, polynomial_subCircuit, sub_eq_zero] at hchk
      exact ⟨hDne, by rw [hchk, Matrix.permanent_isEmpty, mul_one]⟩
    | succ k ih =>
      intro hk N' D' hN' hD'
      obtain ⟨hNk_s, hDk_s⟩ := hvalid k (by omega)
      obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hNk_s
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hDk_s
      obtain ⟨hDne, hND⟩ := ih (by omega) N D hN hD
      have hD'ne : D'.polynomial 0 ≠ 0 := by
        have hs := hnz (k + 1) (by omega); simpa [denQuery, hD'] using hs
      have hchk := hchecks (k + 1) (Nat.lt_succ_of_le hk)
      simp only [ratQuery, hN, hD, hN', hD', mem_IntPIT] at hchk
      exact ⟨hD'ne, (polynomial_ratLaplaceStep_eq_zero_iff hDne hND N' D').mp hchk⟩
  obtain ⟨hNm_s, hDm_s⟩ := hvalid A.length (Nat.lt_succ_self _)
  obtain ⟨Nm, hNm⟩ := Option.isSome_iff_exists.mp hNm_s
  obtain ⟨Dm, hDm⟩ := Option.isSome_iff_exists.mp hDm_s
  have hNDm := (hchain A.length le_rfl Nm Dm hNm hDm).2
  rw [← Circuit.code_of_ofCode_eq_some hNm, ← Circuit.code_of_ofCode_eq_some hDm] at hlc
  exact lineCheck_sound hPrime hNDm hlc

/-! ### Completeness and polynomial witness-length bound -/

private theorem exists_nonroot_nodes {p deg m : ℕ} [Fact p.Prime] {qPoly : Polynomial (ZMod p)}
    (hq_ne : qPoly ≠ 0) (hq_deg : qPoly.natDegree ≤ deg) (hgrid : deg + m + 1 ≤ p) :
    ∃ ts : List ℕ, ts.length = m + 1 ∧ (∀ v ∈ ts, v < p) ∧
      (∀ r < m, ts.getD r 0 < ts.getD (r + 1) 0) ∧
      ∀ r < m + 1, qPoly.eval (ts.getD r 0 : ZMod p) ≠ 0 := by
  let G := (Finset.range (deg + m + 1)).filter fun t : ℕ => qPoly.eval (t : ZMod p) ≠ 0
  have hG_card : m + 1 ≤ G.card := by
    have hroots : ((Finset.range (deg + m + 1)).filter
        fun t : ℕ => qPoly.eval (t : ZMod p) = 0).card ≤ deg :=
      (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hq_ne
        (fun t₁ h₁ t₂ h₂ heq => by
          have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1).trans_le hgrid
          have h2 := (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1).trans_le hgrid
          simpa only [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using
            congrArg ZMod.val heq)
        fun _ ht => (Finset.mem_filter.mp ht).2).trans hq_deg
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.range (deg + m + 1)) (p := fun t => qPoly.eval (t : ZMod p) = 0)
    rw [Finset.card_range] at hsplit
    change _ + G.card = _ at hsplit; omega
  let ts : List ℕ := (G.sort (· ≤ ·)).take (m + 1)
  have hlen : ts.length = m + 1 := by simp [ts, Finset.length_sort, hG_card]
  have hmemG : ∀ v ∈ ts, v ∈ G := fun v hv =>
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hv)
  refine ⟨ts, hlen, fun v hv => (Finset.mem_range.mp (Finset.mem_filter.mp (hmemG v hv)).1).trans_le
      hgrid, fun r hr => ?_, fun r hr => ?_⟩
  · have hle : ts.Pairwise (· ≤ ·) := (G.pairwise_sort (· ≤ ·)).take
    have hne : ts.Pairwise (· ≠ ·) := (G.sort_nodup (· ≤ ·)).take
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hle r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
      (List.pairwise_iff_getElem.mp hne r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact (Finset.mem_filter.mp (hmemG _ (List.getElem_mem _))).2

private theorem exists_affine_nonroot_nodes {p n deg m : ℕ} [Fact p.Prime]
    (Dp : MvPolynomial (Fin n) (ZMod p)) (hdeg : Dp.totalDegree ≤ deg)
    (u v : Fin n → ZMod p) (h1 : MvPolynomial.eval (fun q => u q + v q) Dp ≠ 0)
    (hgrid : deg + m + 1 ≤ p) :
    ∃ ts : List ℕ, ts.length = m + 1 ∧ (∀ t ∈ ts, t < p) ∧
      (∀ r < m, ts.getD r 0 < ts.getD (r + 1) 0) ∧
      ∀ r < m + 1, MvPolynomial.eval (fun q => u q + (ts.getD r 0 : ZMod p) * v q) Dp ≠ 0 := by
  let qPoly : Polynomial (ZMod p) := Dp.restrictAffineLine u v
  have hq_eval (t : ZMod p) :
      qPoly.eval t = MvPolynomial.eval (fun q => u q + t * v q) Dp :=
    MvPolynomial.eval_restrictAffineLine Dp u v t
  have hq_ne : qPoly ≠ 0 := fun h0 => h1 (by simpa [h0] using (hq_eval 1).symm)
  have hq_deg : qPoly.natDegree ≤ deg :=
    (MvPolynomial.natDegree_restrictAffineLine_le Dp u v).trans hdeg
  obtain ⟨ts, hlen, hlt, hinc, hne⟩ := exists_nonroot_nodes hq_ne hq_deg hgrid
  exact ⟨ts, hlen, hlt, hinc, fun r hr => by simpa only [hq_eval] using hne r hr⟩

private theorem length_encLineCert_le {p K m : ℕ} {dir ts coeffs : List ℕ}
    (hp : p < 2 ^ K) (hd_len : dir.length ≤ m * m) (hd : ∀ v ∈ dir, v < p)
    (ht_len : ts.length ≤ m + 1) (ht : ∀ v ∈ ts, v < p)
    (hc_len : coeffs.length ≤ m + 1) (hc : ∀ v ∈ coeffs, v < p) :
    (encLineCert ⟨p, dir, ts, coeffs⟩).length ≤
      2 * K + 1 + (2 * (m * m * (2 * K + 1)) + 1 +
        (2 * ((m + 1) * (2 * K + 1)) + 1 + (m + 1) * (2 * K + 1))) := by
  have hltK : ∀ v < p, (encNat v).length ≤ K := fun _ hv =>
    length_encNat_le_of_lt_two_pow (hv.trans hp)
  have h0 := length_encNat_le_of_lt_two_pow hp
  have h1 := length_encList_le_mul encNat hd_len fun v hv => hltK v (hd v hv)
  have h2 := length_encList_le_mul encNat ht_len fun v hv => hltK v (ht v hv)
  have h3 := length_encList_le_mul encNat hc_len fun v hv => hltK v (hc v hv)
  rw [encLineCert_eq]
  enc_len

private theorem lineCheck_node_ok (A : List (List Bool)) {p : ℕ} [Fact p.Prime]
    {N D : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ A.length).permanent)
    (dir coeffs : List ℕ) (t : ℕ)
    (hcoeffs : Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod p)) =
      Matrix.permanentLinePoly (fun r c => (boolTableMatrix A r c : ZMod p))
        (fun r c => (dir.getD (finProdFinEquiv (r, c)).val 0 : ZMod p)))
    (hDne : ((MvPolynomial.eval (linePtInt A t dir) (D.polynomial 0) : ℤ) : ZMod p) ≠ 0) :
    1 ≤ (intModularOutputs p (lineInputs A p t dir) D.code).headD 0 ∧
      (intModularOutputs p (lineInputs A p t dir) D.code).headD 0 *
        Polynomial.evalCoeffListMod p t coeffs % p =
        (intModularOutputs p (lineInputs A p t dir) N.code).headD 0 := by
  rw [headD_intModularOutputs_lineInputs A t dir D, headD_intModularOutputs_lineInputs A t dir N]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by rwa [ne_eq, ZMod.val_eq_zero]), ?_⟩
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, Polynomial.natCast_evalCoeffListMod,
    hcoeffs, hND, map_mul, Int.cast_mul, eval_genericPermanent_line A p t dir]

private theorem exists_lineCert {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {b : Bool} (A : List (List Bool)) (i : ℕ)
    (hx : (ZeroOnePermanent A).testBit i = b)
    {N D : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hDne : D.polynomial 0 ≠ 0)
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ A.length).permanent) :
    let m := A.length
    let LD := (encIntArithCode D.code).length
    let K := 2 * (m * m + LD + 2) + 4 * LD + 12
    ∃ (p : ℕ) (dir ts coeffs : List ℕ),
      lineCheck isPrime b A i N.code D.code p dir ts coeffs = true ∧
      (encLineCert ⟨p, dir, ts, coeffs⟩).length ≤
        2 * K + 1 + (2 * (m * m * (2 * K + 1)) + 1 +
          (2 * ((m + 1) * (2 * K + 1)) + 1 + (m + 1) * (2 * K + 1))) := by
  intro m LD K
  obtain ⟨a, p, hp, hp_lo, hp_hi, hDa⟩ :=
    exists_point_and_prime_eval_ne_zero D hDne (m * m + LD + 2)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ^ (m * m + 1) ≤ p := (Nat.pow_le_pow_right two_pos (by omega)).trans hp_lo
  have hgrid_le : 2 ^ D.size + m + 1 ≤ p := by
    have h1 : 2 ^ D.size ≤ 2 ^ (m * m + LD) :=
      Nat.pow_le_pow_right two_pos ((size_le_length_encIntArithCode D).trans (Nat.le_add_left _ _))
    have h2 : m + 1 ≤ 2 ^ (m * m + LD) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos ((Nat.le_mul_self m).trans (Nat.le_add_right _ LD)))
    have h3 : 2 ^ (m * m + LD + 2) = 2 ^ (m * m + LD) * 4 := pow_add 2 _ 2
    omega
  let AM : Matrix (Fin m) (Fin m) (ZMod p) := fun r c => (boolTableMatrix A r c : ZMod p)
  let u : Fin (m * m) → ZMod p := fun q =>
    AM (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  let dir : List ℕ := List.ofFn fun q : Fin (m * m) => ((a q : ZMod p) - u q).val
  have hdir_get (q : Fin (m * m)) : (dir.getD q.val 0 : ZMod p) = (a q : ZMod p) - u q := by
    simp [dir, q.isLt]
  let Dp := MvPolynomial.map (Int.castRingHom (ZMod p)) (D.polynomial 0)
  have hDa' : MvPolynomial.eval (fun q => u q + (dir.getD q.val 0 : ZMod p)) Dp ≠ 0 := by
    rwa [show (fun q => u q + (dir.getD q.val 0 : ZMod p)) = fun q => ((a q : ℤ) : ZMod p) from
      funext fun q => by rw [hdir_get, add_sub_cancel, Int.cast_natCast],
      ← intCast_eval_eq_eval_map]
  obtain ⟨ts, hts_len, hts_lt, hts_inc, hts_ne⟩ := exists_affine_nonroot_nodes Dp
    ((MvPolynomial.totalDegree_map_le _ _).trans (D.totalDegree_polynomial_le_two_pow 0))
    u (fun q => (dir.getD q.val 0 : ZMod p)) hDa' hgrid_le
  let f : Polynomial (ZMod p) := Matrix.permanentLinePoly AM
    (fun r c => (dir.getD (finProdFinEquiv (r, c)).val 0 : ZMod p))
  let coeffs : List ℕ := (f.coeffsBelow (m + 1)).map ZMod.val
  have hcoeffs_poly : Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod p)) = f := by
    rw [show coeffs.map (Nat.cast : ℕ → ZMod p) = f.coeffsBelow (m + 1) by
      simp [coeffs, List.map_map, Function.comp_def]]
    exact Polynomial.ofCoeffList_coeffsBelow
      (Nat.lt_succ_of_le (by simpa [f] using Matrix.natDegree_permanentLinePoly_le AM _))
  have hAM : AM.permanent = (ZeroOnePermanent A : ZMod p) :=
    ((Nat.castRingHom (ZMod p)).map_permanent (boolTableMatrix A)).symm
  have hc0 : coeffs.headD 0 = ZeroOnePermanent A := by
    rw [show coeffs.headD 0 = (f.coeff 0).val by
        simp [coeffs, Polynomial.coeffsBelow, List.range_succ_eq_map],
      Polynomial.coeff_zero_eq_eval_zero,
      show f.eval 0 = AM.permanent from Matrix.eval_zero_permanentLinePoly AM _, hAM,
      ZMod.val_natCast_of_lt ((zeroOnePermanent_lt_two_pow A).trans_le hp_ge)]
  refine ⟨p, dir, ts, coeffs, ?_, length_encLineCert_le hp_hi (by simp [dir])
    (fun _ hv => (List.mem_ofFn.mp hv).elim fun _ h => h ▸ ZMod.val_lt _)
    hts_len.le hts_lt (by simp [coeffs])
    (fun _ hv => (List.mem_map.mp hv).elim fun _ h => h.2 ▸ ZMod.val_lt _)⟩
  simp only [lineCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨(hPrime p).mp hp, hp_ge⟩, by simp [coeffs, m]⟩,
    hc0.symm ▸ (zeroOnePermanent_lt_two_pow A).trans_le hp_ge⟩, hts_len⟩,
    fun r hr => (List.getD_eq_getElem ts 0 (hts_len.symm ▸ hr)).symm ▸
      hts_lt _ (List.getElem_mem _)⟩,
    hts_inc⟩, fun r hr => lineCheck_node_ok A hND dir coeffs (ts.getD r 0) hcoeffs_poly ?_⟩,
    hc0.symm ▸ hx⟩
  rw [Circuit.eval_polynomial, intCast_eval_eq_eval_map,
    show (fun q => (linePtInt A (ts.getD r 0) dir q : ZMod p)) =
      fun q => u q + (ts.getD r 0 : ZMod p) * (dir.getD q.val 0 : ZMod p) from
      funext fun q => by simp [linePtInt, u, AM]]
  exact hts_ne r hr

private def ratWitnessBound (qNz : Polynomial ℕ) (T : ℕ) : ℕ :=
  let Bpairs := T * (2 * (1537 * T ^ 2) + 1)
  let BK := 2 * (T ^ 2 + 512 * T ^ 2 + 2) + 4 * (512 * T ^ 2) + 12
  let Bline := 2 * BK + 1 + (2 * (T ^ 2 * (2 * BK + 1)) + 1 +
    (2 * (T * (2 * BK + 1)) + 1 + T * (2 * BK + 1)))
  2 * Bpairs + 1 + (2 * qNz.eval (2 * T + 1 + Bpairs) + 1 + Bline)

private theorem polynomiallyBounded_ratWitnessBound (qNz : Polynomial ℕ) :
    PolynomiallyBounded (ratWitnessBound qNz) := by
  have hqc : PolynomiallyBounded fun T =>
      qNz.eval (2 * T + 1 + T * (2 * (1537 * T ^ 2) + 1)) :=
    (PolynomiallyBounded.polynomial_eval qNz).comp (by fun_prop)
  unfold ratWitnessBound
  dsimp only
  fun_prop

private theorem length_encRatWitness_le (qNz : Polynomial ℕ) {m T LD : ℕ}
    (hm1 : m + 1 ≤ T) (hLD : LD ≤ 512 * T ^ 2) {pairs : List IntCodePair}
    (hplen : pairs.length ≤ m + 1)
    (hpe : ∀ e ∈ pairs, (encIntArithCode e.1).length ≤ 512 * T ^ 2 ∧
      (encIntArithCode e.2).length ≤ 512 * T ^ 2)
    {u : List Bool} (hulen : u.length = qNz.eval (encNzInst (m, pairs)).length)
    {lc : LineCert}
    (hlc : let K := 2 * (m * m + LD + 2) + 4 * LD + 12
      (encLineCert lc).length ≤ 2 * K + 1 + (2 * (m * m * (2 * K + 1)) + 1 +
        (2 * ((m + 1) * (2 * K + 1)) + 1 + (m + 1) * (2 * K + 1)))) :
    (encRatWitness ⟨pairs, u, lc⟩).length ≤ ratWitnessBound qNz T := by
  have hT1 : 1 ≤ T := by omega
  have hpairs : (encList encIntCodePair pairs).length ≤ T * (2 * (1537 * T ^ 2) + 1) :=
    (length_encList_le_mul encIntCodePair (b := 1537 * T ^ 2) hplen fun e he => by
      obtain ⟨h1, h2⟩ := hpe e he
      have heq : (encIntCodePair e).length =
          2 * (encIntArithCode e.1).length + 1 + (encIntArithCode e.2).length :=
        length_encProd _ _ e
      nlinarith).trans (Nat.mul_le_mul_right _ hm1)
  have hnz : (encNzInst (m, pairs)).length ≤ 2 * T + 1 + T * (2 * (1537 * T ^ 2) + 1) := by
    dsimp only [encNzInst]
    enc_len
  have hu : u.length ≤ qNz.eval (2 * T + 1 + T * (2 * (1537 * T ^ 2) + 1)) := by
    rw [hulen, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]; gcongr
  have hK : 2 * (m * m + LD + 2) + 4 * LD + 12 ≤
      2 * (T ^ 2 + 512 * T ^ 2 + 2) + 4 * (512 * T ^ 2) + 12 := by nlinarith
  have hmm : m * m ≤ T ^ 2 := by nlinarith
  set BK := 2 * (T ^ 2 + 512 * T ^ 2 + 2) + 4 * (512 * T ^ 2) + 12
  have hline : (encLineCert lc).length ≤ 2 * BK + 1 + (2 * (T ^ 2 * (2 * BK + 1)) + 1 +
      (2 * (T * (2 * BK + 1)) + 1 + T * (2 * BK + 1))) := hlc.trans (by gcongr)
  have hw1 : (encRatWitness ⟨pairs, u, lc⟩).length =
      2 * (encList encIntCodePair pairs).length + 1 +
        (encProd encBits encLineCert (u, lc)).length := by
    rw [encRatWitness_apply, encRatWitnessFields, length_encProd]
  have hw2 : (encProd encBits encLineCert (u, lc)).length =
      2 * u.length + 1 + (encLineCert lc).length := by
    rw [length_encProd encBits encLineCert, encBits_apply]
  dsimp only [ratWitnessBound]; dsimp only [BK] at hline; omega

private theorem exists_ratWitness_polyBound {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {qNz : Polynomial ℕ}
    {vNz : (ℕ × List IntCodePair) × List Bool → Bool}
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true) :
    ∃ Cw dw : ℕ, ∀ {b : Bool} {c : ∀ k, Circuit (arithDivSignature ℚ) (k * k) 1},
      (∀ k, (c k).IsDivisionValid) →
      (∀ k, (c k).rationalFunction 0 =
        algebraMap (MvPolynomial (Fin (k * k)) ℚ) (FractionRing (MvPolynomial (Fin (k * k)) ℚ))
          (genericMatrix ℚ k).permanent) →
      ∀ {x : List (List Bool) × ℕ} {L : ℕ},
        (∀ k ≤ x.1.length, (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length ≤ L) →
        (ZeroOnePermanent x.1).testBit x.2 = b →
        ∃ w : RatWitness, (x, w) ∈ ratCertified isPrime qNz vNz b ∧
          (encRatWitness w).length ≤ Cw * (x.1.length + L + 1) ^ dw := by
  obtain ⟨Cw, dw, hCw⟩ := polynomiallyBounded_iff_le.mp (polynomiallyBounded_ratWitnessBound qNz)
  refine ⟨Cw * 2 ^ dw, dw, fun {b c} hv hc {x L} hL hx => ?_⟩
  rcases x with ⟨A, i⟩
  set m := A.length
  set T := m + L + 1
  choose N D _ _ hNlen hDlen hDne hrat _ _ using fun k => (c k).exists_intNumDen_of_ratDiv (hv k)
  have hND (k : ℕ) : (N k).polynomial 0 = (D k).polynomial 0 * (genericMatrix ℤ k).permanent :=
    (intNumDen_eq_mul_of_ratDiv (hDne k) ((hrat k).trans ((hc k).trans
      (by rw [← map_permanent_genericMatrix (Int.castRingHom ℚ)])))).trans (mul_comm _ _)
  let pairs : List IntCodePair := (List.range (m + 1)).map fun k => ((N k).code, (D k).code)
  have hget (k : ℕ) (hk : k < m + 1) : pairs.getD k emptyPair = ((N k).code, (D k).code) := by
    rw [List.getD_eq_getElem _ _ (by simp [pairs, hk])]
    simp only [pairs, List.getElem_map]
    exact congrArg (fun j => ((N j).code, (D j).code)) (List.getElem_range _)
  have hnc (k : ℕ) (hk : k < m + 1) : numCand pairs k = some (N k) := by
    simp only [numCand, hget k hk, Circuit.ofCode_code]
  have hdc (k : ℕ) (hk : k < m + 1) : denCand pairs k = some (D k) := by
    simp only [denCand, hget k hk, Circuit.ofCode_code]
  obtain ⟨u, hulen, hvu⟩ := (hvSpec (m, pairs)).mp fun k hk => by simp [denQuery, hdc k hk, hDne k]
  obtain ⟨p, dir, ts, coeffs, hlc, hlc_len⟩ := exists_lineCert hPrime A i hx (hDne m) (hND m)
  refine ⟨⟨pairs, u, ⟨p, dir, ts, coeffs⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [ratGuard, Bool.and_eq_true, decide_eq_true_eq, pairsValid, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨fun k hk => by simp [hnc k hk, hdc k hk], hulen⟩, hvu⟩, ?_⟩
    rwa [show A.length = m from rfl, hget m (Nat.lt_succ_self m)]
  · intro k hk
    cases k with
    | zero =>
      simp [ratQuery, hnc 0 hk, hdc 0 hk, polynomial_subCircuit, hND 0, Matrix.permanent_isEmpty]
    | succ k =>
      have hk' : k < m + 1 := Nat.lt_trans (Nat.lt_succ_self k) hk
      simp only [ratQuery, hnc k hk', hdc k hk', hnc (k + 1) hk, hdc (k + 1) hk, mem_IntPIT]
      exact (polynomial_ratLaplaceStep_eq_zero_iff (hDne k) (hND k) _ _).mpr (hND (k + 1))
  · have hpair_le (k : ℕ) (hk : k ≤ m) :
        (encIntArithCode (N k).code).length ≤ 512 * T ^ 2 ∧
          (encIntArithCode (D k).code).length ≤ 512 * T ^ 2 := by
      have hLk : (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length + 1 ≤ T :=
        (Nat.add_le_add_right (hL k hk) 1).trans (by omega)
      exact ⟨(hNlen k).trans (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hLk 2)),
        (hDlen k).trans (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hLk 2))⟩
    have htot := length_encRatWitness_le qNz (by omega) (hpair_le m le_rfl).2
      (by simp [pairs]) (fun e he => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        exact hpair_le k (Nat.lt_succ_iff.mp (List.mem_range.mp hk))) hulen hlc_len
    calc _ ≤ ratWitnessBound qNz T := htot
      _ ≤ Cw * (T + 1) ^ dw := hCw T
      _ ≤ Cw * (2 * T) ^ dw := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = Cw * 2 ^ dw * T ^ dw := by rw [mul_pow, mul_assoc]

private theorem length_fst_le_encPermInst (x : List (List Bool) × ℕ) :
    x.1.length ≤ (encPermInst x).length :=
  (length_le_length_encList (encList encBool) x.1).trans
    (by enc_len [encPermInst, encBoolTable])

private theorem setOf_testBit_eq_exists_ratCertified {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {qNz : Polynomial ℕ}
    {vNz : (ℕ × List IntCodePair) × List Bool → Bool}
    (hvSpec : ∀ y, y ∈ denNonzero ↔ ∃ u, u.length = qNz.eval (encNzInst y).length ∧
      vNz (y, u) = true)
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    ∃ P : Polynomial ℕ,
      {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} =
        {x | ∃ w : RatWitness, (encRatWitness w).length ≤ P.eval (encPermInst x).length ∧
          (x, w) ∈ ratCertified isPrime qNz vNz b} := by
  obtain ⟨c, hbound, hv, hc⟩ := hperm
  obtain ⟨B, d, hB⟩ := polynomiallyBounded_iff_le.mp hbound
  obtain ⟨Cw, dw, hW⟩ := exists_ratWitness_polyBound hPrime hvSpec
  refine ⟨Polynomial.C Cw * (Polynomial.X + Polynomial.C B * (Polynomial.X + 1) ^ d + 1) ^ dw,
    Set.ext fun x => ⟨fun hx => ?_, fun ⟨_, _, hw⟩ => ratCertified_sound hPrime hvSpec hw⟩⟩
  have hL : ∀ k ≤ x.1.length,
      (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length ≤ B * (x.1.length + 1) ^ d := fun k hk =>
    (hB k).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) d))
  obtain ⟨w, hw, hlen⟩ := hW hv hc hL hx
  refine ⟨w, hlen.trans ?_, hw⟩
  have hm := length_fst_le_encPermInst x
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  gcongr

/-! ### Permanent verification theorems for rational circuits with division -/

private theorem setOf_testBit_mem_NP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨P, hP⟩ := setOf_testBit_eq_exists_ratCertified hPrime hvSpec hperm b
  have hcert : ratCertified isPrime qNz vNz b ∈ NP (encProd encPermInst encRatWitness) :=
    mem_NP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  rw [hP]
  exact mem_NP_setOf_exists_mem decoderRatWitness hcert P

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (`NP` side): if `IntPIT ∈ NP` and `permFamily ℚ` has division-valid rational
arithmetic circuits with division of polynomial encoded bit size (`HasPolyBitSizeRatDivCircuits`,
charging `encRatDivArithCircuit 1`), then `bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits`.
Unrestricted-constant `VPDiv ℚ` and the rational-division integer-matrix and word-returning
`PWithFunctionOracle` permanent oracle bridges remain open (#16470, #891). -/
theorem bitGraph_zeroOnePermanent_mem_NP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NP encBits :=
  mem_NP_image decoderPermInst (setOf_testBit_mem_NP_of_ratDiv hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (`coNP` side): if `IntPIT ∈ NP` and `permFamily ℚ` has division-valid rational
arithmetic circuits with division of polynomial encoded bit size (`HasPolyBitSizeRatDivCircuits`,
charging `encRatDivArithCircuit 1`), then `bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits`.
Unrestricted-constant `VPDiv ℚ` and the rational-division integer-matrix and word-returning
`PWithFunctionOracle` permanent oracle bridges remain open (#16470, #891). -/
theorem bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ coNP encBits := by
  have hfalse := mem_NP_image decoderPermInst (setOf_testBit_mem_NP_of_ratDiv hPIT hperm false)
  have hout : (encPermInst '' Set.univ)ᶜ ∈ NP encBits :=
    P_subset_NP (compl_mem_P (mem_P_image decoderPermInst univ_mem_P))
  rw [mem_coNP]
  refine (Set.ext fun w => ?_ : (bitGraph encBoolTable ZeroOnePermanent)ᶜ = _) ▸
    union_mem_NP hfalse hout
  change w ∉ encPermInst '' {x | (ZeroOnePermanent x.1).testBit x.2 = true} ↔
    w ∈ encPermInst '' {x | (ZeroOnePermanent x.1).testBit x.2 = false} ∨
      w ∉ encPermInst '' Set.univ
  by_cases hw : ∃ x, encPermInst x = w
  · obtain ⟨x, rfl⟩ := hw
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      encPermInst.injective.eq_iff, exists_eq_right, exists_eq, not_true_eq_false, or_false,
      Bool.not_eq_true]
  · exact ⟨fun _ => Or.inr fun ⟨x, _, hx⟩ => hw ⟨x, hx⟩, fun _ ⟨x, _, hx⟩ => hw ⟨x, hx⟩⟩

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (0/1 permanent oracle collapse): if `IntPIT ∈ NP` and `permFamily ℚ` has
division-valid rational arithmetic circuits with division of polynomial encoded bit size
(`HasPolyBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), then `P` with oracle
`bitGraph encBoolTable ZeroOnePermanent` lies in `NP ∩ coNP`. Unrestricted-constant `VPDiv ℚ` and
the rational-division integer-matrix and word-returning `PWithFunctionOracle` permanent oracle
bridges remain open (#16470, #891). -/
theorem PWithOracle_bitGraph_zeroOnePermanent_subset_of_ratDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encBoolTable ZeroOnePermanent) enc ⊆ NP enc ∩ coNP enc :=
  PWithOracle_subset_NP_inter_coNP (bitGraph_zeroOnePermanent_mem_NP_of_ratDiv hPIT hperm)
    (bitGraph_zeroOnePermanent_mem_coNP_of_ratDiv hPIT hperm)

private theorem setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨P, hP⟩ := setOf_testBit_eq_exists_ratCertified hPrime hvSpec hperm b
  have hcert : ratCertified isPrime qNz vNz b ∈ NSUBEXP (encProd encPermInst encRatWitness) :=
    mem_NSUBEXP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NSUBEXP hPIT)
      fun _ => Iff.rfl
  rw [hP]
  exact mem_NSUBEXP_setOf_exists_mem decoderRatWitness hcert P

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential `IntPIT` regime, positive side): if `IntPIT ∈ NSUBEXP` and
`permFamily ℚ` has division-valid rational arithmetic circuits with division of polynomial encoded
bit size (`HasPolyBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), then
`bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits`. Unrestricted-constant `VPDiv ℚ` and the
rational-division integer-matrix and word-returning `PWithFunctionOracle` permanent oracle bridges
remain open (#16470, #891). -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderPermInst (setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential `IntPIT` regime, complement side): if `IntPIT ∈ NSUBEXP` and
`permFamily ℚ` has division-valid rational arithmetic circuits with division of polynomial encoded
bit size (`HasPolyBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), then
`(bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits`. Unrestricted-constant `VPDiv ℚ` and
the rational-division integer-matrix and word-returning `PWithFunctionOracle` permanent oracle
bridges remain open (#16470, #891). -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderPermInst ?_
  convert setOf_testBit_mem_NSUBEXP_of_ratDiv_NSUBEXP hPIT hperm false using 1
  ext x; simp

private theorem setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) (b : Bool) :
    {x : List (List Bool) × ℕ | (ZeroOnePermanent x.1).testBit x.2 = b} ∈ NSUBEXP encPermInst := by
  obtain ⟨isPrime, hIsPrime, hPrime⟩ := mem_P.mp primes_mem_P
  obtain ⟨qNz, vNz, hvNz, hvSpec⟩ := mem_NP.mp denNonzero_mem_NP
  obtain ⟨Cw, dw, hW⟩ := exists_ratWitness_polyBound hPrime hvSpec
  obtain ⟨c, hsubexp, hv, hc⟩ := hperm
  have hcert : ratCertified isPrime qNz vNz b ∈ NP (encProd encPermInst encRatWitness) :=
    mem_NP_of_guard (cpt_ratGuard hIsPrime qNz hvNz b) (ratChecksHold_ctt.mem_NP hPIT)
      fun _ => Iff.rfl
  refine mem_NSUBEXP_of_NP_subexp_witness decoderRatWitness hcert
    (fun _ _ => ratCertified_sound hPrime hvSpec) fun δ hδ => ?_
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsubexp (δ / 2) (half_pos hδ))
  let B₀ : ℕ := (Finset.range K₀).sup fun k => (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((show PolynomiallyBounded fun n => n + B₀ + 1 by
        fun_prop).eventually_le_two_pow_ceil_rpow (half_pos hδ)).and
      (tendsto_natCast_atTop_atTop.eventually
        (Real.eventually_mul_rpow_add_le_rpow (half_lt_self hδ) hδ dw (Cw + 2 * dw))))
  refine ⟨N₀, fun x hx hbig => ?_⟩
  set n := (encPermInst x).length
  set E := ⌈(n : ℝ) ^ (δ / 2)⌉₊
  obtain ⟨hdom, hexp⟩ := hN₀ n hbig
  have hm := length_fst_le_encPermInst x
  have hL : ∀ k ≤ x.1.length,
      (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length ≤ B₀ + 2 ^ E := fun k hk => by
    by_cases hkl : K₀ ≤ k
    · have hmono : ⌈(k : ℝ) ^ (δ / 2)⌉₊ ≤ E :=
        Nat.ceil_mono (Real.rpow_le_rpow k.cast_nonneg
          (by exact_mod_cast hk.trans hm) (half_pos hδ).le)
      exact ((hK₀ k hkl).trans (Nat.pow_le_pow_right two_pos hmono)).trans (Nat.le_add_left _ _)
    · exact (Finset.le_sup (f := fun k => (encRatDivArithCircuit 1 ⟨k * k, c k⟩).length)
        (Finset.mem_range.mpr (by omega))).trans (Nat.le_add_right _ _)
  obtain ⟨w, hw, hlen⟩ := hW hv hc hL hx
  have hbase : x.1.length + (B₀ + 2 ^ E) + 1 ≤ 2 ^ (E + 1) := by
    change n + B₀ + 1 ≤ 2 ^ E at hdom
    rw [pow_succ]; omega
  have hpow : Cw * (x.1.length + (B₀ + 2 ^ E) + 1) ^ dw ≤ 2 ^ (dw * E + (Cw + dw)) := by
    calc Cw * (x.1.length + (B₀ + 2 ^ E) + 1) ^ dw
        ≤ 2 ^ Cw * (2 ^ (E + 1)) ^ dw :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase dw)
      _ = 2 ^ (dw * E + (Cw + dw)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp' : dw * E + (Cw + dw) ≤ ⌈(n : ℝ) ^ δ⌉₊ := by
    have hceil : (E : ℝ) ≤ (n : ℝ) ^ (δ / 2) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg _)).le
    have hdw : (0 : ℝ) ≤ (dw : ℝ) := Nat.cast_nonneg dw
    have hmul : (dw : ℝ) * E ≤ (dw : ℝ) * ((n : ℝ) ^ (δ / 2) + 1) :=
      mul_le_mul_of_nonneg_left hceil hdw
    have hcast : ((dw * E + (Cw + dw) : ℕ) : ℝ) ≤ (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := by
      cast_linarith [Nat.le_ceil ((n : ℝ) ^ δ)]
    exact_mod_cast hcast
  exact ⟨w, hw, hlen.trans (hpow.trans (Nat.pow_le_pow_right two_pos hexp'))⟩

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential encoded-bit-size regime, positive side): if `IntPIT ∈ NP` and
`permFamily ℚ` has division-valid rational arithmetic circuits with division of subexponential
encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), then
`bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits`. Unrestricted-constant `VPDiv ℚ` and the
rational-division integer-matrix and word-returning `PWithFunctionOracle` permanent oracle bridges
remain open (#16470, #891). -/
theorem bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    bitGraph encBoolTable ZeroOnePermanent ∈ NSUBEXP encBits :=
  mem_NSUBEXP_image decoderPermInst (setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm true)

/-- Intermediate step, a step of [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
result itself (subexponential encoded-bit-size regime, complement side): if `IntPIT ∈ NP` and
`permFamily ℚ` has division-valid rational arithmetic circuits with division of subexponential
encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`), then
`(bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits`. Unrestricted-constant `VPDiv ℚ` and
the rational-division integer-matrix and word-returning `PWithFunctionOracle` permanent oracle
bridges remain open (#16470, #891). -/
theorem compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits) :
    (bitGraph encBoolTable ZeroOnePermanent)ᶜ ∈ NSUBEXP encBits := by
  refine compl_image_mem_NSUBEXP decoderPermInst ?_
  convert setOf_testBit_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm false using 1
  ext x; simp

end Verification

/-! ### Encoded-bit-size disjunction steps for rational circuits with division -/

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`IntPIT ∈ NSUBEXP` regime): if `IntPIT ∈ NSUBEXP`, then either
`NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with division
of polynomial encoded bit size (`HasPolyBitSizeRatDivCircuits`, charging `encRatDivArithCircuit 1`).
Unrestricted-constant `VPDiv ℚ` and the rational-division integer-matrix and word-returning
`PWithFunctionOracle` permanent oracle bridges remain open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits := by
  by_cases hperm : (permFamily ℚ).HasPolyBitSizeRatDivCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_ratDiv_IntPIT_NSUBEXP hPIT hperm))
  · exact Or.inr hperm

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`PIT ∈ NSUBEXP` regime): if division-free `PIT ∈ NSUBEXP`, then
either `NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with
division of polynomial encoded bit size (`HasPolyBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP
    (hPIT : PIT ∈ NSUBEXP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NSUBEXP
    (polyTimeReducible_IntPIT_PIT.mem_NSUBEXP hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`coRP ⊆ NSUBEXP` regime): if `coRP` on raw bit strings lies in
`NSUBEXP`, then either `NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic
circuits with division of polynomial encoded bit size (`HasPolyBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_coRP_subset_NSUBEXP
    (h : coRP encBits ⊆ NSUBEXP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NSUBEXP
    ((polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_NSUBEXP (h image_PIT_mem_coRP))

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`IntPIT ∈ NP` regime): if `IntPIT ∈ NP`, then either `NEXP ⊄ P/poly`
or `permFamily ℚ` has no division-valid rational arithmetic circuits with division of
subexponential encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits := by
  by_cases hperm : (permFamily ℚ).HasSubexpBitSizeRatDivCircuits
  · exact Or.inl (exists_NEXP_notMem_PPoly_of_bitGraph_mem_NSUBEXP
      (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm)
      (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpRatDiv hPIT hperm))
  · exact Or.inr hperm

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`PIT ∈ NP` regime): if division-free `PIT ∈ NP`, then either
`NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with division
of subexponential encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_PIT_mem_NP
    (hPIT : PIT ∈ NP (encRatArithCircuit 1)) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_IntPIT_mem_NP (polyTimeReducible_IntPIT_PIT.mem_NP hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`PITInP` regime): if division-free `PIT ∈ P`, then either
`NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with division
of subexponential encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_PITInP (hPIT : PITInP) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NP (P_subset_NP hPIT)

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`coRP ⊆ NP` regime): if `coRP` on raw bit strings lies in `NP`, then
either `NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with
division of subexponential encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` remains open (#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_coRP_subset_NP (h : coRP encBits ⊆ NP encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PIT_mem_NP
    ((polyTimeReducible_image (encRatArithCircuit 1) PIT).mem_NP (h image_PIT_mem_coRP))

/-- Intermediate step, after [KabanetsImpagliazzo2004] and [AroraBarak07], and not the cited
Kabanets–Impagliazzo theorem (`BPP = P` regime): if `BPP encBits = P encBits`, then either
`NEXP ⊄ P/poly` or `permFamily ℚ` has no division-valid rational arithmetic circuits with division
of subexponential encoded bit size (`HasSubexpBitSizeRatDivCircuits`, charging
`encRatDivArithCircuit 1`). Unrestricted-constant `VPDiv ℚ` and the rational-division
integer-matrix and word-returning `PWithFunctionOracle` permanent oracle bridges remain open
(#16470, #891). -/
theorem kabanets_impagliazzo_ratDiv_of_BPP_eq_P (h : BPP encBits = P encBits) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ∨
      ¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
  kabanets_impagliazzo_ratDiv_of_PITInP
    (PITInP_of_coRP_subset_P (coRP_subset_BPP.trans h.subset))

end Arithmetic

end Cslib.Circuits

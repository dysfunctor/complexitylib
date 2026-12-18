/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Sign.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen

/-!
# Integer arithmetic circuits of bounded bit size

An arithmetic circuit over `ℤ` may write any integer as a constant. Its number of gates then says
little about the cost of working with it: one gate can hold a constant with exponentially many
bits. This module measures a family of integer circuits by the length of its binary encoding
`Cslib.Circuits.encIntArithCircuit`, which charges every constant its bit length, the input count
in unary and all wire numbers.

`PolynomialFamily.HasPolyBitSizeIntCircuits f` says that the polynomials of `f` are computed by
integer circuits of polynomially bounded encoded length, and
`PolynomialFamily.HasSubexpBitSizeIntCircuits f` that the encoded length is eventually at most
`2 ^ ⌈n ^ ε⌉` for every `ε > 0`. Both are nonuniform: nothing relates the circuits for different
`n`.

Polynomial encoded length is the same as polynomial size without large constants
(`hasPolyBitSizeIntCircuits_iff_signType`): a constant of `b` bits is built from `0`, `1` and `-1`
by doubling with at most `3 * b + 3` gates, and conversely a circuit whose constants are signs has
encoded length polynomial in its numbers of inputs and gates. Circuits whose constants are `0`,
`1` and `-1` are written as circuits over `arithSignature SignType`, read in `ℤ` along the cast
`SignType → ℤ`. Such a circuit may still compute a constant with exponentially many bits, by
repeated squaring, so neither side bounds the coefficients of the polynomial.

A family of polynomial bit size whose degree is polynomially bounded is in `VP ℤ`
(`HasPolyBitSizeIntCircuits.mem_VP`). The degree bound is needed: the family `X ^ 2 ^ n` has
polynomial bit size (`powTwoPowFamily_hasPolyBitSizeIntCircuits`) and is not in `VP ℤ`.

## Main definitions

* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeIntCircuits`: integer circuits of
  polynomially bounded encoded length.
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasSubexpBitSizeIntCircuits`: integer circuits of
  encoded length `2 ^ n ^ o(1)`.

## Main results

* `Cslib.Circuits.Arithmetic.PolynomialFamily.hasPolyBitSizeIntCircuits_iff_signType`: polynomial
  encoded length is polynomial size with constants `0`, `1` and `-1`.
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeIntCircuits.mem_VP`: with a polynomial
  degree bound, polynomial bit size gives membership in `VP ℤ`.
* `Cslib.Circuits.Arithmetic.PolynomialFamily.HasPolyBitSizeIntCircuits.subexp`: polynomial
  bit size is subexponential bit size.
* `Cslib.Circuits.Arithmetic.powTwoPowFamily_hasPolyBitSizeIntCircuits`: `X ^ 2 ^ n` has polynomial
  bit size.
* `Cslib.Circuits.Arithmetic.exists_signCircuit_int`: every integer constant is built from
  `SignType` constants with at most `3 * z.natAbs.size + 3` gates.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Turing.MultiTapeTM Filter

/-! ### Integer constants from signs -/

section SignConstants

variable {R : Type*} [Ring R] {n : ℕ} {s : Set ((Fin n → R) → R)}

/-- Addition and multiplication in a ring `R`, with the three sign constants read in `R`. -/
private abbrev signInterpretation (R : Type*) [Ring R] :
    Interpretation (arithSignature SignType) R :=
  arithInterpretationWith SignType fun t => ((t : ℤ) : R)

private theorem synthesis_sign (t : SignType) :
    Synthesis (signInterpretation R) s {fun _ => ((t : ℤ) : R)} 1 :=
  Synthesis.arith_const t

/-- A natural number is built from `0` and `1` by doubling, with three gates per binary digit. -/
private theorem synthesis_natCast (m : ℕ) :
    Synthesis (signInterpretation R) s {fun _ => (m : R)} (3 * m.size + 1) := by
  induction m using Nat.binaryRec with
  | zero => simpa using synthesis_sign (R := R) (s := s) 0
  | bit b m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases b
      · simpa using synthesis_sign (R := R) (s := s) 0
      · exact (by simpa using synthesis_sign (R := R) (s := s) 1 :
          Synthesis (signInterpretation R) s {fun _ => ((Nat.bit true 0 : ℕ) : R)} 1).mono
          subset_rfl subset_rfl (by omega)
    · have hsize : (Nat.bit b m).size = m.size + 1 :=
        Nat.size_bit (by rw [Nat.bit_val]; omega)
      have hdouble : Synthesis (signInterpretation R) s {fun _ => (m : R) + m}
          (3 * m.size + 1 + 1) :=
        ih.trans (Synthesis.arith_add (Set.mem_union_right _ rfl) (Set.mem_union_right _ rfl))
      cases b
      · have h : (fun _ : Fin n → R => ((Nat.bit false m : ℕ) : R)) = fun _ => (m : R) + m := by
          funext
          rw [Nat.bit_val]
          push_cast
          simp [two_mul]
        rw [h, hsize]
        exact hdouble.mono subset_rfl subset_rfl (by omega)
      · have h : (fun _ : Fin n → R => ((Nat.bit true m : ℕ) : R)) =
            fun _ => (m : R) + m + (((1 : SignType) : ℤ) : R) := by
          funext
          rw [Nat.bit_val]
          push_cast
          simp [two_mul]
        rw [h, hsize]
        exact (Synthesis.combine hdouble (synthesis_sign 1) (Synthesis.arith_add
          (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono subset_rfl subset_rfl
          (by omega)

/-- An integer is built from `0`, `1` and `-1` with at most three gates per binary digit of its
magnitude and three more. -/
private theorem synthesis_intCast (z : ℤ) :
    Synthesis (signInterpretation R) s {fun _ => (z : R)} (3 * z.natAbs.size + 3) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact (synthesis_natCast m).mono subset_rfl (by simp) (by simp)
  · have h : (fun _ : Fin n → R => ((-(m : ℤ) : ℤ) : R)) =
        fun _ => (m : R) * (((-1 : SignType) : ℤ) : R) := by
      funext
      simp
    rw [h, Int.natAbs_neg, Int.natAbs_natCast]
    exact (Synthesis.combine (synthesis_natCast m) (synthesis_sign (-1)) (Synthesis.arith_mul
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))).mono subset_rfl subset_rfl
      (by omega)

/-- The sign constants simulate integer constants at a cost of three gates per bit of the encoded
operation. -/
private theorem simulatesWithCost_sign (R : Type*) [Ring R] :
    (signInterpretation R).SimulatesWithCost (arithInterpretationWith ℤ (Int.cast : ℤ → R))
      fun op => 3 * (ArithOp.encoding encIntBin op).length := by
  rintro (_ | _ | z)
  · obtain ⟨c, hc, hsize⟩ := (Synthesis.arith_add (K := SignType)
      (constant := fun t : SignType => ((t : ℤ) : R)) (s := inputs 2)
      (f := fun x => x 0) (g := fun x => x 1) ⟨0, rfl⟩ ⟨1, rfl⟩).exists_circuit
    exact ⟨c, hc, hsize.trans (by simp [ArithOp.encoding, ArithOp.equivSum])⟩
  · obtain ⟨c, hc, hsize⟩ := (Synthesis.arith_mul (K := SignType)
      (constant := fun t : SignType => ((t : ℤ) : R)) (s := inputs 2)
      (f := fun x => x 0) (g := fun x => x 1) ⟨0, rfl⟩ ⟨1, rfl⟩).exists_circuit
    exact ⟨c, hc, hsize.trans (by simp [ArithOp.encoding, ArithOp.equivSum])⟩
  · obtain ⟨c, hc, hsize⟩ := (synthesis_intCast (R := R) (s := inputs 0) z).exists_circuit
    refine ⟨c, hc, hsize.trans ?_⟩
    change _ ≤ 3 * (ArithOp.encoding encIntBin (.const z)).length
    have h : (ArithOp.encoding encIntBin (.const z)).length = z.natAbs.size + 2 := by
      simp [ArithOp.encoding, ArithOp.equivSum, Nat.size_eq_bits_len]
    omega

end SignConstants

/-- An integer constant `z` is computed by a `0`-input circuit over `arithSignature SignType`
with at most `3 * z.natAbs.size + 3` gates. -/
theorem exists_signCircuit_int (z : ℤ) :
    ∃ d : Circuit (arithSignature SignType) 0 1,
      (d.mapOp (ArithOp.map ((↑) : SignType → ℤ))).polynomial 0 = C z ∧
        d.size ≤ 3 * z.natAbs.size + 3 := by
  have hC : (C : ℤ → MvPolynomial (Fin 0) ℤ) = Int.cast := funext fun a => eq_intCast C a
  obtain ⟨d, hd, hsize⟩ := (synthesis_intCast (R := MvPolynomial (Fin 0) ℤ)
    (s := inputs 0) z).exists_circuit
  refine ⟨d, ?_, hsize⟩
  have hJ : (C ∘ ((↑) : SignType → ℤ) : SignType → MvPolynomial (Fin 0) ℤ) =
      fun t : SignType => ((t : ℤ) : MvPolynomial (Fin 0) ℤ) := by
    rw [hC]
    rfl
  rw [Circuit.polynomial_mapOp, hJ, congrFun (hd X) 0]
  exact (eq_intCast C z).symm

/-- An integer circuit is computed by a circuit whose constants are signs, with at most three
gates per bit of its encoding. -/
private theorem exists_signCircuit {N : ℕ} (c : Circuit (arithSignature ℤ) N 1) :
    ∃ d : Circuit (arithSignature SignType) N 1,
      (d.mapOp (ArithOp.map ((↑) : SignType → ℤ))).polynomial 0 = c.polynomial 0 ∧
        d.size ≤ 3 * (encIntArithCircuit 1 ⟨N, c⟩).length := by
  have hC : (C : ℤ → MvPolynomial (Fin N) ℤ) = Int.cast := funext fun z => eq_intCast C z
  obtain ⟨d, hd, hsize⟩ := c.exists_simulationWithCost _
    (simulatesWithCost_sign (MvPolynomial (Fin N) ℤ))
  refine ⟨d, ?_, hsize.trans ?_⟩
  · have hJ : (C ∘ ((↑) : SignType → ℤ) : SignType → MvPolynomial (Fin N) ℤ) =
        fun t : SignType => ((t : ℤ) : MvPolynomial (Fin N) ℤ) := by rw [hC]; rfl
    rw [Circuit.polynomial_mapOp, hJ, congrFun (congrFun hd X) 0, Circuit.polynomial, hC]
  · rw [Program.cost_eq_sum, ← Finset.mul_sum,
      ← Program.cost_eq_sum c.program fun op => (ArithOp.encoding encIntBin op).length]
    refine Nat.mul_le_mul_left 3 ((Program.cost_length_le_length_encList _ c.program).trans ?_)
    rw [Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
    change _ ≤ _ + (2 * (encList (Circuit.encGate (ArithOp.encoding encIntBin))
      c.program.code).length + 1 + _)
    omega

/-- A circuit whose constants are signs, read as an integer circuit, has encoded length polynomial
in its numbers of inputs and gates. -/
private theorem length_encIntArithCircuit_mapOp_sign_le {N : ℕ}
    (d : Circuit (arithSignature SignType) N 1) :
    (encIntArithCircuit 1 ⟨N, d.mapOp (ArithOp.map ((↑) : SignType → ℤ))⟩).length ≤
      2 * N + 1 + (2 * (d.size * (2 * (2 * 3 + 1 + 2 * (2 * (N + d.size) + 1)) + 1)) + 1 +
        1 * (2 * (N + d.size) + 1)) := by
  rw [Circuit.encCircuit_apply, length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  refine Nat.add_le_add_left ?_ _
  refine length_encCode_le encIntBin (d.mapOp (ArithOp.map ((↑) : SignType → ℤ)))
    (P := 3) (L := N + d.size) (fun g hg => ?_)
    fun w => (length_encNat_le_self _).trans (Wire.toNat_lt w).le
  rw [Circuit.code_mapOp] at hg
  obtain ⟨⟨op, args⟩, -, rfl⟩ := List.mem_map.mp hg
  rcases op with _ | _ | t
  · change (encSum encBool encIntBin (Sum.inl false)).length ≤ 3
    simp
  · change (encSum encBool encIntBin (Sum.inl true)).length ≤ 3
    simp
  · change (encSum encBool encIntBin (Sum.inr ((t : SignType) : ℤ))).length ≤ 3
    have ht : (t : ℤ).natAbs.size ≤ 1 := Nat.size_le.mpr (by cases t <;> decide)
    enc_len [length_encIntBin]

/-! ### Families of bounded bit size -/

namespace PolynomialFamily

/-- The polynomials of `f` are computed by integer arithmetic circuits whose binary encoding
`encIntArithCircuit 1`, with the input count in unary and every constant in sign-magnitude binary,
has polynomially bounded length. Nothing relates the circuits for different `n`, and the degree
and the coefficients of `f` are not bounded. -/
@[expose] def HasPolyBitSizeIntCircuits (f : PolynomialFamily ℤ) : Prop :=
  ∃ c : ∀ n, Circuit (arithSignature ℤ) (f.vars n) 1,
    PolynomiallyBounded (fun n => (encIntArithCircuit 1 ⟨f.vars n, c n⟩).length) ∧
      ∀ n, (c n).polynomial 0 = f.poly n

/-- The polynomials of `f` are computed by integer arithmetic circuits whose binary encoding
`encIntArithCircuit 1` has length `2 ^ n ^ o(1)`: for every `ε > 0` it is eventually at most
`2 ^ ⌈n ^ ε⌉`. One nonuniform choice of circuits serves every `ε`. -/
@[expose] def HasSubexpBitSizeIntCircuits (f : PolynomialFamily ℤ) : Prop :=
  ∃ c : ∀ n, Circuit (arithSignature ℤ) (f.vars n) 1,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (encIntArithCircuit 1 ⟨f.vars n, c n⟩).length ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊) ∧
      ∀ n, (c n).polynomial 0 = f.poly n

variable {f : PolynomialFamily ℤ}

/-- A family of polynomial bit size has polynomially many variables: the encoding writes the input
count in unary. -/
theorem HasPolyBitSizeIntCircuits.polynomiallyBounded_vars (h : f.HasPolyBitSizeIntCircuits) :
    PolynomiallyBounded f.vars :=
  let ⟨c, hc, _⟩ := h
  hc.mono_of_le fun n => Circuit.le_length_encCircuit _ ⟨f.vars n, c n⟩

/-- **Polynomial bit size is polynomial size with constants `0`, `1` and `-1`.** A family has
integer circuits of polynomially bounded encoded length exactly when it has polynomially many
variables and is computed by circuits of polynomially bounded size over `arithSignature SignType`,
read in `ℤ` along the cast `SignType → ℤ`. -/
theorem hasPolyBitSizeIntCircuits_iff_signType :
    f.HasPolyBitSizeIntCircuits ↔ PolynomiallyBounded f.vars ∧
      ∃ c : ∀ n, Circuit (arithSignature SignType) (f.vars n) 1,
        PolynomiallyBounded (fun n => (c n).size) ∧
          ∀ n, ((c n).mapOp (ArithOp.map ((↑) : SignType → ℤ))).polynomial 0 = f.poly n := by
  constructor
  · intro h
    obtain ⟨c, hc, hpoly⟩ := h
    choose d hd hsize using fun n => exists_signCircuit (c n)
    exact ⟨HasPolyBitSizeIntCircuits.polynomiallyBounded_vars ⟨c, hc, hpoly⟩, d,
      (show PolynomiallyBounded fun n => 3 * (encIntArithCircuit 1 ⟨f.vars n, c n⟩).length by
        fun_prop).mono_of_le hsize, fun n => (hd n).trans (hpoly n)⟩
  · rintro ⟨hvars, d, hd, hpoly⟩
    refine ⟨fun n => (d n).mapOp (ArithOp.map ((↑) : SignType → ℤ)), ?_, hpoly⟩
    exact (show PolynomiallyBounded fun n => 2 * f.vars n + 1 +
      (2 * ((d n).size * (2 * (2 * 3 + 1 + 2 * (2 * (f.vars n + (d n).size) + 1)) + 1)) + 1 +
        1 * (2 * (f.vars n + (d n).size) + 1)) by fun_prop).mono_of_le
      fun n => length_encIntArithCircuit_mapOp_sign_le (d n)

/-- A family of polynomial bit size and polynomially bounded degree is in `VP ℤ`. The degree bound
cannot be dropped (`powTwoPowFamily_hasPolyBitSizeIntCircuits`, `powTwoPowFamily_not_mem_VP`). -/
theorem HasPolyBitSizeIntCircuits.mem_VP (h : f.HasPolyBitSizeIntCircuits)
    (hdeg : PolynomiallyBounded fun n => (f.poly n).totalDegree) : f ∈ VP ℤ :=
  let ⟨c, hc, hpoly⟩ := h
  ⟨⟨h.polynomiallyBounded_vars, hdeg⟩, c,
    hc.mono_of_le fun n => Circuit.size_le_length_encCircuit _ ⟨f.vars n, c n⟩, hpoly⟩

/-- Polynomial bit size is subexponential bit size, with the same circuits. -/
theorem HasPolyBitSizeIntCircuits.subexp (h : f.HasPolyBitSizeIntCircuits) :
    f.HasSubexpBitSizeIntCircuits :=
  let ⟨c, hc, hpoly⟩ := h
  ⟨c, fun _ hε => hc.eventually_le_two_pow_ceil_rpow hε, hpoly⟩

end PolynomialFamily

/-- **Repeated squaring has polynomial bit size.** The family `X ^ 2 ^ n` is computed by `n`
multiplications and no constants, so it has integer circuits of polynomially bounded encoded
length, although its degree is not polynomially bounded and it is not in `VP ℤ`
(`powTwoPowFamily_not_mem_VP`). -/
theorem powTwoPowFamily_hasPolyBitSizeIntCircuits :
    (powTwoPowFamily ℤ).HasPolyBitSizeIntCircuits := by
  choose c hc hsize using fun n => (Synthesis.arith_pow_two_pow (K := SignType)
    (constant := (C ∘ ((↑) : SignType → ℤ) : SignType → MvPolynomial (Fin 1) ℤ))
    (s := inputs 1) (f := fun x => x 0) ⟨0, rfl⟩ n).exists_circuit
  refine PolynomialFamily.hasPolyBitSizeIntCircuits_iff_signType.mpr
    ⟨PolynomiallyBounded.const 1, c, PolynomiallyBounded.id.mono_of_le hsize, fun n => ?_⟩
  exact (Circuit.polynomial_mapOp _ (c n) 0).trans (congrFun (hc n X) 0)

end Cslib.Circuits.Arithmetic

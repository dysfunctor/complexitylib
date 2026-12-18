/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Complexity.Classes.P
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial Identity Testing (PIT) for encoded rational arithmetic circuits

*Polynomial Identity Testing* (`Cslib.Circuits.Arithmetic.PIT`) is the decision problem asking,
given a single-output arithmetic circuit `C` over `ℚ` (encoded via
`Cslib.Circuits.encRatArithCircuit 1`), whether the formal polynomial `C.polynomial 0` in
`MvPolynomial (Fin n) ℚ` is identically zero [Kabanets and Impagliazzo][KabanetsImpagliazzo2004],
[Allender, Bürgisser, Kjeldgaard-Pedersen, and Miltersen]
[AllenderBurgisserKjeldgaardPedersenMiltersen2009].

Because `ℚ` is an infinite field, a circuit computes the formal zero polynomial if and only if its
evaluation vanishes at every rational input vector
(`Cslib.Circuits.Arithmetic.mem_PIT_iff_forall_eval_zero`). Whether `PIT ∈ P`
(`Cslib.Circuits.Arithmetic.PITInP`) is one of the central open problems in algebraic complexity
and derandomization.

## Main definitions

* `Cslib.Circuits.Arithmetic.PIT`: single-output rational arithmetic circuits computing the zero
  polynomial.
* `Cslib.Circuits.Arithmetic.PITInP`: the open conjecture `PIT ∈ P` under `encRatArithCircuit 1`
  [KabanetsImpagliazzo2004], [AllenderBurgisserKjeldgaardPedersenMiltersen2009].

## Main results

* `Cslib.Circuits.Circuit.polynomial_eq_zero_iff_forall_eval_eq_zero`: over an infinite integral
  domain, an output of an arithmetic circuit is the zero polynomial if and only if it evaluates
  to `0` on every input vector.
* `Cslib.Circuits.Arithmetic.mem_PIT_iff_forall_eval_zero`: a rational arithmetic circuit lies in
  `PIT` if and only if it evaluates to `0` on every rational input vector.

## References

* [E. Allender, P. Bürgisser, J. Kjeldgaard-Pedersen, P. B. Miltersen, *On the complexity of
  numerical analysis*][AllenderBurgisserKjeldgaardPedersenMiltersen2009]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits

/-- Over an infinite integral domain, an arithmetic circuit computes the formal zero polynomial at
output `j` if and only if that output evaluates to `0` at every input vector. -/
theorem Circuit.polynomial_eq_zero_iff_forall_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    [Infinite K] {n m : ℕ} (c : Circuit (arithSignature K) n m) (j : Fin m) :
    c.polynomial j = 0 ↔ ∀ x : Fin n → K, c.eval (arithInterpretation K) x j = 0 := by
  constructor
  · intro h x
    rw [← c.eval_polynomial x j, h, map_zero]
  · intro h
    refine MvPolynomial.funext fun x => ?_
    rw [c.eval_polynomial x j, h x, map_zero]

end Cslib.Circuits

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity MvPolynomial

/-- **Polynomial Identity Testing (`PIT`)** over `ℚ`: single-output rational arithmetic circuits
whose formal output polynomial in `MvPolynomial (Fin n) ℚ` is `0` [KabanetsImpagliazzo2004],
[AllenderBurgisserKjeldgaardPedersenMiltersen2009]. -/
@[expose] def PIT : Set (Σ n, Circuit (arithSignature ℚ) n 1) :=
  {p | p.2.polynomial 0 = 0}

/-- **Deterministic Polynomial Identity Testing (`PIT ∈ P`)**, as a hypothesis
[KabanetsImpagliazzo2004], [AllenderBurgisserKjeldgaardPedersenMiltersen2009]: `PIT` is decidable
in deterministic polynomial time under the binary encoding `encRatArithCircuit 1`. -/
@[expose] def PITInP : Prop :=
  PIT ∈ Complexity.P (encRatArithCircuit 1)

/-- Membership in `PIT` means the formal output polynomial `c.polynomial 0` vanishes. -/
@[simp] theorem mem_PIT {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) :
    (⟨n, c⟩ : Σ m, Circuit (arithSignature ℚ) m 1) ∈ PIT ↔ c.polynomial 0 = 0 :=
  Iff.rfl

/-- Over the infinite field `ℚ`, a rational arithmetic circuit computes the formal zero polynomial
if and only if it evaluates to `0` at every rational input vector. -/
theorem mem_PIT_iff_forall_eval_zero {n : ℕ} (c : Circuit (arithSignature ℚ) n 1) :
    (⟨n, c⟩ : Σ m, Circuit (arithSignature ℚ) m 1) ∈ PIT ↔
      ∀ x : Fin n → ℚ, c.eval (arithInterpretation ℚ) x 0 = 0 :=
  c.polynomial_eq_zero_iff_forall_eval_eq_zero 0

end Cslib.Circuits.Arithmetic

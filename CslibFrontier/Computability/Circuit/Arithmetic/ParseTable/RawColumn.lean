/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.LaurentGuesses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry

/-!
# A signed column with executable raw entry guesses

One code word is fixed before the wiring is chosen. The public verifier can read
unrestricted binary torus and threshold guesses and reject malformed coordinates.
This realizes the entry factors in the Section 19 column of [OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent

open CartierRow MvPolynomial

/-- Binary advice length for the projected torus field circuit, including its outputs. -/
@[expose] noncomputable def graphTorusCodeBound (k : Type*) [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (u S n s h c b : ℕ) : ℕ :=
  let E := EvaluationField k p ((p ^ u - 1) * S)
  let W := Nat.clog 2 (Nat.card E)
  let m := n * 2
  let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
  let T := 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (p ^ u - 1)).size + (h + 1) * (4 * W + 4)
  let G := T * (b * (1 + 4 * b ^ 2))
  let X := Nat.clog 2 ((c * (W + 1) + 1) * b + G + 1)
  let P := Nat.clog 2 p + 2
  2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1)

end Cslib.Circuits.Arithmetic.ParseTable

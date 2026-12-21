/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBorderDiagonalInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGuardJobColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWords
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBoundaryColumn
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramMain

/-!
# Diagonal entry bridge

Identify the binary entry choices counted by the Cartier machine with matrix entry
choices. The observer lemmas connect the machine's job list to the public signed count.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Cslib.ForMathlib.FiniteField.Laurent

open Turing.MultiTapeTM.Universal
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open CartierRow

/-- The `Option.elim` observer used by `completed_local_guard_job_column` matches the
`Option.bind` observer used by `exists_verifierDiagram_publicCount`. -/
theorem observe_bind_eq_elim {r : ℕ} (cap n : ℕ) (d : Desc) (o : Option (JobPath r)) :
    (o.bind (JobPath.accepted cap)).elim 0 (privateWeight n d) =
      o.elim 0 (fun z => (z.accepted cap).elim 0 (privateWeight n d)) := by
  cases o <;> rfl

/-- `BinaryPolynomialEntryChoices` has the same cardinality as `MatrixEntryChoices`. -/
theorem card_binaryPolynomialEntryChoices_eq_matrixEntryChoices
    {k ι β : Type*} [Field k] [Finite k] {p b : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :
    Nat.card (BinaryPolynomialEntryChoices B u S H V g μ i j) =
      Nat.card (MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l)) μ i j) :=
  (Nat.card_congr (binaryPolynomialEntryChoicesEquiv B u S H V g μ i j)).symm

/-- Specialized to the natural-number exponent function `t.elim 0 (fun z => (m z).val)` used by
`FixedCartierEntry`, the cardinality matches `MatrixEntryChoices` at `ambientExponent m`. -/
theorem card_binaryPolynomialEntryChoices_natExponent_eq
    {k ι β : Type*} [Field k] [Finite k] {p b L : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (m : ι → Fin (L + 1)) (i j : Index ι β H) :
    Nat.card (BinaryPolynomialEntryChoices B u S H V g
      (fun t : Option ι => ((t.elim 0 (fun z => (m z).val) : ℕ) : ℤ)) i j) =
      Nat.card (MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l))
        (ambientExponent m) i j) := by
  have hμ : (fun t : Option ι => ((t.elim 0 (fun z => (m z).val) : ℕ) : ℤ)) =
      ambientExponent m := by
    funext t
    exact intCast_indexExponent m t
  rw [hμ]
  exact card_binaryPolynomialEntryChoices_eq_matrixEntryChoices B u S H V g (ambientExponent m) i j

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPorts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeMatrixStatic
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PrimeDescentColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixReduction
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockScalarCatalog
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedScalarCatalog
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # A fixed algebraic compressor and the varying prime of a signed column -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open CompressorMatrix

/-- Reserve the scan header and time to read a full table. Its dimensions are fixed
before the descent prime is chosen. -/
private def matrixBudget (s d M : ℕ) : ℕ := 9 + 31 * (s * M * (columnPrimeBits M * (d * d)))

private theorem matrixBudget_poly (s d : ℕ) : PolynomiallyBounded (matrixBudget s d) := by
  unfold matrixBudget
  fun_prop

/-- The catalog of algebraic constants and its common exceptional factor are fixed
before the input length. For each approximation, choose a prime outside that factor
and evaluate the matrix tally and the graph column modulo this same prime. -/
theorem signed_diagonal_of_charZero_ports (hp : PartyTensor.HasPorts (AlgebraicClosure ℚ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ¬ ApproximatedWithinDegree
        (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (Signed.polynomial n)) n
        ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ := by
  obtain ⟨_, _, D, _, _, T, v, encT⟩ :=
    BlockTables.exists_encoded (PartyTensor.TableFields.constant (AlgebraicClosure ℚ)) hp
  obtain ⟨C⟩ := T.nonempty_scalarCatalog
  obtain ⟨E, d, hE, hd, hred⟩ := exists_compressor_matrix_reduction C.scalar
  let := C.numbering
  let := C.indexedTables
  refine signed_diagonal_of_columns T v encT (N := Nat.clog 2 E)
    (branch := LocalGuardTail.matrixCode) (matrixBudget_poly C.size d) ?_
  intro n R sz wc budget hn hN hw hb happrox
  let M := sz + n + wc
  obtain ⟨p, hprime, hgood, hbits, heff⟩ :=
    exists_bounded_column_of_signed_border_charZero (Q := Fin R) (M := M) hn (by omega)
      (by omega) hE (by omega) (RecordWords.counterIndex (n * 2) sz n) happrox
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A, hA⟩ := hred p hprime hgood
  let j : Fin d := ⟨0, hd⟩
  refine ⟨p, hprime, hbits, heff, TallyData.matrix_supplied (width := columnPrimeBits M)
    (CompressorMatrix.table A wc) j (fun i => powers_length _ _)
    (fun i _ hm => powers_lt (A i) wc hm) ?_ hbits hw ?_⟩
  · -- A diagonal entry of the matrix identity recovers the integer count.
    change ReducesTo (p := p) C.scalar
      (fun t => paths (List.ofFn fun i => select (CompressorMatrix.table A wc i) (t i)).flatten
        j j) (2 ^ wc)
    intro ι _ w t k ht hk
    simp_rw [paths_eq A wc _ (ht _) j j]
    have heq := congrArg (fun X : Matrix (Fin d) (Fin d) (ZMod p) => X j j) (hA ι w t k hk)
    simpa [Matrix.sum_apply, ← nsmul_eq_mul, Matrix.smul_apply, Matrix.natCast_apply] using heq
  · rw [length_tableWords_stride]
    refine le_trans ?_ hb
    unfold matrixBudget
    gcongr
    · exact le_rfl
    · exact Nat.le_add_left ..

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

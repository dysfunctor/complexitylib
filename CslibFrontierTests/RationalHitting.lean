/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

import CslibFrontier.Computability.Circuit.Rational
import CslibFrontier.Computability.Circuit.Rational.Runtime
import CslibFrontier.Computability.Circuit.Rational.Runtime.Encode

/-!
# Rational hitting list regression tests

Concrete formula evaluation, admissibility/nonzeroness boundary witnesses (`1 × 1` vs `2 × 2`,
singular inverses, `s = 0`/`n = 0`), and executable checks for the runtime pipeline (`detRows`,
binary division/GCD/rational encodings, integer lift tables, Cramer normalization, and input
parsing).
-/

namespace CslibFrontierTests.RationalHitting

open Cslib.Circuits.Rational
open Turing MultiTapeTM ComputableInPolyTime

/-! ### Concrete formulas, evaluation, and admissibility/nonzeroness witnesses -/

/-- The commutator `x₀ x₁ - x₁ x₀`. -/
def commutator : Formula 2 :=
  .add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.mul (.var 1) (.var 0)))

/-- The formula `x₀ - x₀`, identically zero wherever defined. -/
def cancel : Formula 1 := .add (.var 0) (.mul (.const (-1)) (.var 0))

/-- info: [9, 5] -/
#guard_msgs in
#eval [commutator.nodeCount, cancel.nodeCount]

example : (Formula.mul (.var 0) (.var 1) : Formula 2) ≠ .mul (.var 1) (.var 0) := by decide

-- In `ℚ`, the inverse of `0` is undefined, not `0`.
example : ¬ ∃ v, (Formula.inv (.var 0) : Formula 1).Eval (RingHom.id ℚ) ![0] v := by
  rintro ⟨v, a, ha, h, -⟩
  simp only [Formula.eval_var_iff, Matrix.cons_val_zero] at ha
  simp [ha] at h

/-- An upper unitriangular `2 × 2` matrix and its inverse. -/
def unipotent : Mat 2 := !![1, 1; 0, 1]
def unipotentInv : Mat 2 := !![1, -1; 0, 1]
def e01 : Mat 2 := !![0, 1; 0, 0]
def e10 : Mat 2 := !![0, 0; 1, 0]

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval [
  decide ((Formula.inv (.var 0) : Formula 1).evalMatrix? ![unipotent] = some unipotentInv),
  decide ((Formula.inv (.var 0) : Formula 1).evalMatrix? ![!![2]] = some !![1 / 2]),
  decide ((Formula.inv (.var 0) : Formula 1).evalMatrix? ![!![0]] = none),
  decide ((Formula.inv (.const 0) : Formula 1).evalMatrix? ![unipotent] = none),
  decide ((Formula.inv cancel).evalMatrix? ![unipotent] = none),
  decide (cancel.evalMatrix? ![unipotent] = some 0)]

/-- On `1 × 1` matrices the commutator vanishes, while on `2 × 2` matrices it is nonzero. -/
theorem commutator_eq_zero_of_dim_one {d : ℕ} (hd : d = 1) (X : Tuple 2 d) {v : Mat d}
    (h : Evaluates commutator X v) : v = 0 := by
  subst hd
  obtain ⟨_, _, ⟨_, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := h
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Matrix.algebraMap_eq_diagonal, mul_comm]

theorem nonzero_commutator : Nonzero commutator := by
  refine ⟨2, two_pos, ![e01, e10], _,
    .add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.mul (.var 1) (.var 0))), fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [e01, e10, Matrix.algebraMap_eq_diagonal] at h00

theorem not_admissible_inv_cancel : ¬ Admissible (.inv cancel) := by
  intro h
  obtain ⟨d, _, X, v, hv, hne⟩ := (admissible_inv_iff_nonzero _).mp h
  obtain ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩ := hv
  exact hne (by simp)

def smallList : Output 1 := ⟨2, two_pos, [![e01], ![unipotent]]⟩
def singularList : Output 1 := ⟨2, two_pos, [![e01]]⟩

/-- info: [true, true, false, true, false, false, false, true] -/
#guard_msgs in
#eval [
  smallList.nonzeroTest (.var 0),
  smallList.admissibilityTest (.inv (.var 0)),
  smallList.nonzeroTest cancel,
  smallList.admissibilityTest cancel,
  smallList.admissibilityTest (.inv cancel),
  singularList.nonzeroTest (.var 0),
  singularList.admissibilityTest (.inv (.var 0)),
  singularList.admissibilityTest (.var 0)]

-- Positive dimension is not enough: the hitting list for `commutator` must have dimension ≥ 2.
example : 2 ≤ (hittingList 2 9).dimension := by
  obtain ⟨X, -, v, hv, hu⟩ := hittingList_hits 2 9 commutator (by simp [commutator])
    nonzero_commutator
  by_contra h
  have hd : (hittingList 2 9).dimension = 1 := by
    have := (hittingList 2 9).dimension_pos
    omega
  have hv0 := commutator_eq_zero_of_dim_one hd X hv
  subst hv0
  have : Nonempty (Fin (hittingList 2 9).dimension) := ⟨⟨0, by omega⟩⟩
  exact not_isUnit_zero hu

/-! ### Executable generator, parameters, and small grid runs -/

example : (hittingList 0 0).dimension = 8 := by decide
example : (hittingList 1 1).dimension = 32768 := by decide
example : generatorParameters 0 0 = ⟨2, 1, 4, 2, 385, 8⟩ := by decide
example : generatorParameters 1 1 = ⟨208, 7, 256, 128, 452984833, 32768⟩ := by decide

-- Encoded words are unchanged from the former right-nested six-tuple of unary naturals.
example (p : GeneratorParameters) :
    encGeneratorParameters p =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd encUnary encUnary))))
        (p.truncation, p.exponent, p.ambientDimension, p.degree, p.gridSize, p.matrixDimension) :=
  rfl

/-- info: [2, 1, 4, 385] -/
#guard_msgs in
#eval [Parameters.truncation 0 0, Parameters.exponent 0 0, Parameters.ambientDimension 0 0,
  Parameters.gridSize 0 0]

/-- info: [{ truncation := 2,
   exponent := 1,
   ambientDimension := 4,
   degree := 2,
   gridSize := 385,
   matrixDimension := 8 },
 { truncation := 208,
   exponent := 7,
   ambientDimension := 256,
   degree := 128,
   gridSize := 452984833,
   matrixDimension := 32768 },
 { truncation := 350,
   exponent := 8,
   ambientDimension := 512,
   degree := 256,
   gridSize := 3623878657,
   matrixDimension := 131072 },
 { truncation := 16,
   exponent := 4,
   ambientDimension := 32,
   degree := 16,
   gridSize := 196609,
   matrixDimension := 512 }] -/
#guard_msgs (whitespace := lax) in
#eval [generatorParameters 0 0, generatorParameters 1 1, generatorParameters 2 1,
  generatorParameters 1 0]

/-- info: [5, -2, 0, 1] -/
#guard_msgs in
#eval [DeterminantAlgorithm.determinant (DeterminantAlgorithm.tabulate !![2, 1; 1, 3]),
  DeterminantAlgorithm.determinant (DeterminantAlgorithm.tabulate !![1, 2; 3, 4]),
  DeterminantAlgorithm.determinant (DeterminantAlgorithm.tabulate !![1, 2, 3; 4, 5, 6; 7, 8, 9]),
  DeterminantAlgorithm.determinant (DeterminantAlgorithm.tabulate (1 : Matrix (Fin 4) (Fin 4) ℤ))]

/-- info: [false, true] -/
#guard_msgs in
#eval [ExecutableGenerator.atPoint 0 (Parameters.truncation 0 0) (Parameters.exponent 0 0)
    ![1, 1, 1] |>.isSome,
  ExecutableGenerator.atPoint 0 (Parameters.truncation 0 0) (Parameters.exponent 0 0)
    ![1, 2, 1] |>.isSome]

/-- info: 48 -/
#guard_msgs in
#eval (ExecutableGenerator.output 0 (Parameters.truncation 0 0) (Parameters.exponent 0 0)
  4).tuples.length

def smallGenerated : Output 1 :=
  ExecutableGenerator.output 1 (Parameters.truncation 0 0) (Parameters.exponent 0 0) 2

/-- info: 4 -/
#guard_msgs in
#eval smallGenerated.tuples.length

/-- info: some [-5 / 4, -5 / 4, -5 / 4, -5 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4] -/
#guard_msgs in
#eval smallGenerated.tuples.head?.map fun X => (List.finRange 8).map fun i => X 0 i i

/-- info: [true, true] -/
#guard_msgs in
#eval [smallGenerated.admissibilityTest cancel,
  smallGenerated.admissibilityTest (.mul (.var 0) (.add (.var 0) (.const 1)))]

/-! ### Runtime pipeline: determinant, binary encoding, lift, Cramer point, and parser -/

-- Determinant: nonsingular, singular, empty (`0 × 0`), and ragged input (zero-padded/truncated).
example : detRows [[2, 1], [1, 3]] = 5 := by decide +kernel
example : detRows [[1, 2, 3], [4, 5, 6], [7, 8, 9]] = 0 := by decide +kernel
example : detRows [] = 1 := by decide +kernel
example : detRows [[1, 2, 99], [3]] = -6 := by decide +kernel
example : intBits 0 = 1 ∧ intBits 1 = 2 ∧ intBits (-5) = 4 := by decide +kernel

/-- info: [5, -2, 24, 0, 1, -6, 1] -/
#guard_msgs in
#eval [detRows [[2, 1], [1, 3]], detRows [[1, 2], [3, 4]],
  detRows [[2, -1, 0], [1, 3, 2], [0, 1, 4]], detRows [[1, 2, 3], [4, 5, 6], [7, 8, 9]],
  detRows [], detRows [[1, 2, 99], [3]],
  detRows (rowsOf (1 : Matrix (Fin 4) (Fin 4) ℤ))]

/-- info: ([[24, 0, 0], [0, 0, 0], [0, 0, 0]], [[6, 1, 1], [1, 1, 1], [1, 1, 1]]) -/
#guard_msgs in
#eval (stagesRows [[2, -1, 0], [1, 3, 2], [0, 1, 4]] 2,
  (stagesRows [[2, -1, 0], [1, 3, 2], [0, 1, 4]] 2).map (·.map intBits))

-- Binary division (including division by zero), Euclidean GCD, and canonical rational encodings.
example : (43 : ℕ).bits.reverse.foldl (BinaryDiv.divModStep 6) (0, 0) = (7, 1) := by decide +kernel
example : (43 : ℕ).bits.reverse.foldl (BinaryDiv.divModStep 0) (0, 0) = (0, 43) := by decide +kernel
example : BinaryGcd.gcdStep^[BinaryGcd.gcdCount (42, 30)] (42, 30) = (6, 0) := by
  rw [BinaryGcd.iterate_gcdStep_eq]; decide +kernel
example : encodeNat 0 = [false] := by rw [encodeNat_eq]; decide +kernel
example : encodeNat 6 = [true, true, true, false, false, true, true] := by
  rw [encodeNat_eq]; decide +kernel
example : encodeRat (Rat.divInt (-6) 4) =
    [true, true, true, false, true, true, true, true, false, false, true] := by
  rw [encodeRat_divInt]; decide +kernel
example : encodeRat (Rat.divInt 5 0) = [false, false, true, false, true] := by
  rw [encodeRat_divInt]; decide +kernel

-- Lift rows, Taylor test matrices, and agreement with `ExecutableGenerator`.
example : coeffRow 2 3 = [8, 12, 6, 1] := by decide +kernel
example : testRows 4 2 1 2 = [[-1, 1, 0, 0], [3, -1, 0, 0], [-3, -1, 0, 0], [1, 1, 0, 0]] := by
  decide +kernel
example : liftRows 0 1 2 1 1 1 1 = [[[0, 0], [2, 0]]] := by decide +kernel
example : liftBits 1 4 3 = 86 := by decide +kernel

/-- info: ([8, 12, 6, 1], [1, -4, 6, -4, 1], 270) -/
#guard_msgs in
#eval (coeffRow 2 3, coeffRow (-1) 4, (coeffRow 3 5).getD 2 0)

/-- info: (true, true) -/
#guard_msgs in
#eval (testRows 4 2 1 2 == rowsOf (IntegralTest.padded 4 2 1 2),
  testRows 4 3 (-2) 5 == rowsOf (IntegralTest.padded 4 3 (-2) 5))

/-- info: [[-1, 1, 0, 0], [3, -1, 0, 0], [-3, -1, 0, 0], [1, 1, 0, 0]] -/
#guard_msgs in
#eval rowsOf (IntegralTest.padded 4 2 1 2)

/-- info: true -/
#guard_msgs in
#eval liftRows 1 2 4 2 1 2 3 == (ExecutableGenerator.inputTables 1 2 1 ![1, 2, 3]).toList.map
  fun A => rowsOf (DeterminantAlgorithm.denote A)

/-- info: 10 -/
#guard_msgs in
#eval ((liftRows 1 2 4 2 1 2 3).flatten.flatten.map intBits).foldr max 0

/-- info: (53, 4654) -/
#guard_msgs in
#eval (((liftRows 0 2 4 2 385 385 385).flatten.flatten.map intBits).foldr max 0,
  liftBits 0 4 385)

-- Cramer normalization: nonsingular and singular `U₀`.
example : cramerRows [[2, 0], [0, 2]] [[4, 2], [0, 6]] 0 1 = [[2, 0], [6, 2]] := by decide +kernel
example : pointWordOfTables [[[2, 0], [0, 2]], [[4, 2], [0, 6]]] =
    encodeRat 2 ++ encodeRat 1 ++ encodeRat 0 ++ encodeRat 3 := by decide +kernel
example : pointWordOfTables [[[0, 0], [2, 0]], [[4, 2], [0, 6]]] = [] := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval pointWord 1 2 4 2 1 2 3 ==
  (ExecutableGenerator.atPoint 1 2 1 ![1, 2, 3]).elim [] encodeTuple

-- Unary input parser (valid and malformed) and full generator output word.
example : inputWord 2 3 = [true, true, false, true, true, true] := by decide +kernel
example : parseInput (inputWord 2 3) = some (2, 3) := by decide +kernel
example : parseInput [] = none ∧ parseInput [true, true] = none ∧
    parseInput (inputWord 0 2) = none ∧ parseInput (inputWord 2 0) = none ∧
    parseInput [true, false, true, false, true] = none := by decide +kernel
example : hittingGenerator [] = [] ∧ hittingGenerator (inputWord 0 2) = [] := by decide +kernel
example : outputWord 0 1 2 1 1 = encodeNat 2 ++ encodeNat 0 := by decide +kernel

/-- info: true -/
#guard_msgs in
#eval outputWord 1 2 4 2 1 == encodeOutput (ExecutableGenerator.output 1 2 1 1)

end CslibFrontierTests.RationalHitting

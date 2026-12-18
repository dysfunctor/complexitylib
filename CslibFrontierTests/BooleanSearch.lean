/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Space.Image
import CslibFrontier.Computability.GenericRAM.Native.BooleanSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BoundedSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.PolyTime.LinearAlgebra.BooleanMeasurements

/-!
# Boolean search, bounded search, and Boolean linear-measurement tests

Consolidated executable and native-complexity tests for bounded Boolean search and Boolean
measurement representatives.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BooleanSearch

-- Regression tests intentionally export no declarations.

open Cslib.GenericRAM Cslib.GenericRAM.BooleanSearch Turing.MultiTapeTM

-- A one-row measurement selecting the first coordinate, with the desired value in context.
private def measurementTest (p : Bool × List Bool) : Bool := p.2.headD false == p.1

-- Measurements are checked without the later fixed-bit constraint x₀ = true.
-- The unrestricted representative may fail that constraint although its fiber contains a word
-- satisfying it (the second scan uses that word).
private def secondCoordinate (p : Bool × List Bool) : Bool := p.2[1]?.getD false == p.1

-- Empty cube, first-match order, context-dependent measurement tests, unrestricted second
-- coordinate, and prefix state/length bounds.
example :
    (run (fun _ : Unit × List Bool => true) ((), 0) = some [] ∧
      run (fun _ : Unit × List Bool => false) ((), 0) = none ∧
      run (fun _ : Unit × List Bool => false) ((), 3) = none) ∧
    (run (fun _ : Unit × List Bool => true) ((), 3) = some [false, false, false] ∧
      run (fun p : Unit × List Bool => p.2.headD false) ((), 2) = some [true, false] ∧
      (runPrefix (fun p : Unit × List Bool => p.2.headD false) ((), 2) 4).2.acc.2 =
        some [true, false]) ∧
    ((run measurementTest (false, 2) = some [false, false] ∧
        run measurementTest (true, 2) = some [true, false]) ∧
      run measurementTest (true, 0) = none) ∧
    (run secondCoordinate (false, 2) = some [false, false] ∧
      secondCoordinate (false, [true, false]) = true ∧
      ([false, false] : List Bool).headD false = false) ∧
    runPrefix measurementTest (true, 2) 4 = (4, ⟨2, (true, some [true, false])⟩) ∧
    (BooleanFold.encStreamState (encProd encBool (encSilentOption (encList encBool)))
      (runPrefix measurementTest (true, 2) 4)).length ≤ 22 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   length_prefix_le measurementTest (true, 2) 4 (by decide)⟩

private theorem measurementTest_polyTime :
    ComputableInPolyTime measurementTest (encProd encBool (encList encBool)) encBool := by
  have hword := ComputableInPolyTime.snd encBool (encList encBool)
  have hctx := ComputableInPolyTime.fst encBool (encList encBool)
  exact ((ComputableInPolyTime.headD false).comp hword).beq hctx

private noncomputable def measurementCertificate :
    NativeCertificate measurementTest (encProd encBool (encList encBool)) encBool :=
  NativeCertificate.ofPolyTime measurementTest_polyTime

-- Step-certificate polynomiality, `ComputableInOWithOutput` search bound, native computability, and
-- concrete `run_some` witness.
example :
    (stepCertificate measurementCertificate).IsPolynomial ∧
    (∃ overhead workspace : Bool × ℕ → ℕ,
      PolyBounded (fun p => (encProd encBool encUnary p).length) overhead ∧
      PolyBounded (fun p => (encProd encBool encUnary p).length) workspace ∧
      ComputableInOWithOutput (run measurementTest) (encProd encBool encUnary)
        (encSilentOption (encList encBool)) (fun p => (2 ^ p.2 + 1) * overhead p) workspace) ∧
    IsComputable (run measurementTest) (encProd encBool encUnary)
      (encSilentOption (encList encBool)) ∧
    (∃ word, run measurementTest (true, 2) = some word ∧
      word.length = 2 ∧ measurementTest (true, word) = true) :=
  ⟨stepCertificate_isPolynomial _ (NativeCertificate.ofPolyTime_isPolynomial _),
   exists_computableInO measurementCertificate (NativeCertificate.ofPolyTime_isPolynomial _),
   (certificate measurementCertificate).isComputable,
   ⟨[true, false], by decide, run_some measurementTest (true, 2) (by decide)⟩⟩

end CslibFrontierTests.Merged.BooleanSearch

namespace CslibFrontierTests.Merged.BooleanMeasurements

-- Regression tests intentionally export no declarations.

open Cslib Cslib.GenericRAM Cslib.LinearAlgebra.BooleanMeasurements Turing.MultiTapeTM
open scoped BigOperators

private abbrev Context := List (List ℤ) × List ℤ

private def representative (p : Context × ℕ) : Option (List Bool) :=
  search Prod.fst Prod.snd p

private def contextEncoding : Context ↪ List Bool :=
  encProd (encList (encList encIntBin)) (encList encIntBin)

-- Signed coefficients, padding/truncation/ragged rows, retained runtime context, first-match
-- order, zero-row/zero-column regimes, target-length mismatch, and unrestricted representatives.
example :
    (evalBoolRow [-3, 2, 2] [true, false, true] = -1 ∧
      evalBoolMatrix [[2, -3, 2], [-1, 0, 4]] [true, true, true] = [1, 3] ∧
      (evalBoolRow [5] [] = 0 ∧ evalBoolRow [-3, 2] [true] = -3) ∧
      evalBoolRow [2, -3] [true, true, true] = -1 ∧
      evalBoolMatrix [[], [3, -2], [5]] [true] = [0, 3, 5]) ∧
    (representative (([[1, 0]], [1]), 2) = some [true, false] ∧
      representative (([[0, 1]], [1]), 2) = some [false, true] ∧
      representative (([[1, 0]], [0]), 2) = some [false, false]) ∧
    (representative (([[1, 1]], [1]), 2) = some [true, false] ∧
      representative (([[1, 1]], [3]), 2) = none ∧
      representative (([[2, -3, 2], [-1, 0, 4]], [-1, -1]), 3) = some [true, true, false]) ∧
    ((representative (([], []), 0) = some [] ∧
        representative (([], []), 2) = some [false, false]) ∧
      (representative (([[], []], [0, 0]), 0) = some [] ∧
        representative (([[], []], [0, 1]), 0) = none)) ∧
    ((representative (([[1, 1]], []), 2) = none ∧
        representative (([], [0]), 2) = none) ∧
      representative (([[], [3, -2], [5]], [0, 3, 5]), 1) = some [true]) ∧
    (representative (([[0, 1]], [0]), 2) = some [false, false] ∧
      evalBoolMatrix [[0, 1]] [true, false] = [0] ∧
      ([false, false] : List Bool).headD false = false) := by
  decide

-- A concrete successful native search gives the actual finite system of integer equations.
example : ∃ y : List Bool,
    representative (([[2, -3, 2], [-1, 0, 4]], [1, 3]), 3) = some y ∧ y.length = 3 ∧
      ∀ i : Fin 2, (∑ j : Fin 3,
        rowEntry [[2, -3, 2], [-1, 0, 4]] i j * BitString.bitVal ℤ (y.getD j false)) =
          ([1, 3] : List ℤ).getD i 0 := by
  let M : List (List ℤ) := [[2, -3, 2], [-1, 0, 4]]
  let y := [true, true, true]
  have hf : search Prod.fst Prod.snd ((M, [1, 3]), 3) = some y := by decide
  have hs := search_some Prod.fst Prod.snd ((M, [1, 3]), 3) hf
  refine ⟨y, hf, hs.1, fun i => ?_⟩
  rw [← evalBoolMatrix_getD_eq_sum (M := M) (by simp [IsTableShape, M]) y i, hs.2]

-- The finite-cube completeness statement rules out an unrealizable target.
example : ∀ y : BitString 2, evalBoolMatrix [[1, 1]] (List.ofFn y) ≠ [3] := by
  exact (search_eq_none_iff_cube Prod.fst Prod.snd (([[1, 1]], [3]), 2)).mp (by decide)

private theorem matrixProjection :
    ComputableInPolyTime (Prod.fst : Context → List (List ℤ)) contextEncoding
      (encList (encList encIntBin)) :=
  ComputableInPolyTime.fst (encList (encList encIntBin)) (encList encIntBin)

private theorem targetProjection :
    ComputableInPolyTime (Prod.snd : Context → List ℤ) contextEncoding (encList encIntBin) :=
  ComputableInPolyTime.snd (encList (encList encIntBin)) (encList encIntBin)

-- Compose real runtime projections with evaluation, equality testing, and both codecs.
private noncomputable def nativeRepresentative :
    NativeCertificate representative (encProd contextEncoding encUnary) (encSilentOption encBits) :=
  searchCertificate matrixProjection targetProjection

-- Native certificate computability, polynomial space/time bounds, `ComputableInOWithOutput`, and
-- raw-bit
-- result encoding length.
example :
    IsComputable representative (encProd contextEncoding encUnary) (encSilentOption encBits) ∧
    PolyBounded (fun p => (encProd contextEncoding encUnary p).length)
      nativeRepresentative.space ∧
    (∃ overhead : Context × ℕ → ℕ,
      PolyBounded (fun p => (encProd contextEncoding encUnary p).length) overhead ∧
      ∀ p, nativeRepresentative.time p = (2 ^ p.2 + 1) * overhead p) ∧
    (∃ overhead workspace : Context × ℕ → ℕ,
      PolyBounded (fun p => (encProd contextEncoding encUnary p).length) overhead ∧
      PolyBounded (fun p => (encProd contextEncoding encUnary p).length) workspace ∧
      ComputableInOWithOutput representative (encProd contextEncoding encUnary)
        (encSilentOption encBits)
        (fun p => (2 ^ p.2 + 1) * overhead p) workspace) ∧
    ((encSilentOption encBits (representative (([[1, 1]], [1]), 2))).length = 3 ∧
      (encSilentOption (encList encBool) (representative (([[1, 1]], [1]), 2))).length = 7) :=
  ⟨nativeRepresentative.isComputable,
   polyBounded_searchCertificate_space matrixProjection targetProjection,
   exists_polyBounded_searchCertificate_time matrixProjection targetProjection,
   exists_computableInO_search matrixProjection targetProjection,
   by decide⟩

end CslibFrontierTests.Merged.BooleanMeasurements

namespace CslibFrontierTests.Merged.BoundedSearch

open Cslib Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM

-- Width zero still has one candidate: the empty word.
example : BooleanSearch.run (fun (_ : Unit × List Bool) => true) ((), 0) = some [] := by decide
example : BooleanSearch.run (fun (_ : Unit × List Bool) => false) ((), 0) = none := by decide
example : BooleanSearch.run (fun p : Unit × List Bool => p.2.all id) ((), 3) =
    some [true, true, true] := by decide

private def shortInputs : Set (List Bool) := {w | w.length ≤ 2}

private theorem shortInputs_mem_PSPACE : shortInputs ∈ PSPACE encBits := by
  apply P_subset_PSPACE
  exact ⟨fun w => decide (w.length ≤ 2), by fun_prop, fun _ => by simp [shortInputs]⟩

-- The image map has collisions; the balance condition holds only on accepted source words.
example : (fun _ : List Bool => []) '' shortInputs ∈ PSPACE encBits := by
  apply bounded_image_mem_PSPACE shortInputs_mem_PSPACE (ComputableInPolyTime.const [])
    (ComputableInPolyTime.const (encOut := encUnary) 2)
  intro w hw
  exact hw

example : (fun _ : List Bool => ([] : List Bool)) [false] =
    (fun _ : List Bool => ([] : List Bool)) [true] := rfl
example : [false] ∈ shortInputs ∧ [true] ∈ shortInputs := by simp [shortInputs]
example : [false, false, false] ∉ shortInputs := by simp [shortInputs]

-- The shared search theorem can retain a test's arbitrary time bound. Its space bound is
-- still the width plus its constant workspace allowance; polynomial-time membership is unused.
example {test : Unit × List Bool → Bool} {time : Unit × List Bool → ℕ}
    (htest : ComputableInOWithOutput test (encProd encUnit encBits) encBool time (fun _ => 1)) :
    ∃ overhead : Unit × ℕ → ℕ,
      PolyBounded (fun p => (encProd encUnit encUnary p).length) overhead ∧
      ComputableInOWithOutput (fun p => (BitString.enumList p.2).any fun w => test (p.1, w))
        (encProd encUnit encUnary) encBool
        (fun p => (2 ^ p.2 + 1) * (overhead p +
          listMax (fun w => time (p.1, w)) (BitString.enumList p.2)))
        (fun p => overhead p + 1) := by
  exact htest.exists_bits
    (fun p w hw => le_listMax (f := fun w => time (p.1, w)) (BitString.mem_enumList.mpr hw))
    (fun _ _ _ => le_rfl)

end CslibFrontierTests.Merged.BoundedSearch

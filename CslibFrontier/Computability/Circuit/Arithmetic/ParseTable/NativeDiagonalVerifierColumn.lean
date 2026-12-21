/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPrepared

/-!
# Initial memory for the fixed diagonal verifier

The entry circuit is fixed before choosing the target. The verifier and the wiring queries use
the same padded static words, store and parameter order. Only the target suffix varies.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open NativeBoundary CartierRow RecordWords

attribute [local instance] degreeIndexFintype

/-- The entry circuit accepts exactly the guesses below the threshold for every
pair of indices, exponent vector and torus point of the advice equations. -/
@[expose] def DiagonalEntryCorrect
    {p₀ : ℕ} [Fact p₀.Prime]
    {F_e : Type} [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
    {n sz a b_e : ℕ}
    (B_e : Module.Basis (Fin a) (ZMod p₀) F_e)
    (eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) F_e)
    (axes : Option (Param (n * 2) sz n) ≃ Fin (counterSpan (n * 2) sz n + 1))
    (u S H W_e : ℕ)
    (V_e : Module.Basis (Fin b_e) (ZMod p₀) (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S)))
    (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) : Prop :=
  ∀ (i j : Index (Param (n * 2) sz n) (Fin a) H)
    (μ : Option (Param (n * 2) sz n) → ℕ)
    (z : Option (Param (n * 2) sz n) → (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S))ˣ) (guess : ℕ),
    (rawTorusEntryOfIndices axes B_e u S H W_e V_e i j μ z circuit guess).accepts =
      decide (guess < polynomialEntryThreshold B_e u S H eAdv.equations
        (fun l => (μ l : ℤ)) i j z)

namespace DiagonalInstance.Prepared

variable {p₀ : ℕ} [Fact p₀.Prime]
  {K D F_e : Type} [Field K] [ScalarIndex K]
  [Fintype D] [DecidableEq D]
  [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  {T : BlockTables K D} [IndexedTables T] {P : DiagonalMachines T}
  {X : DiagonalInstance (p₀ := p₀) P F_e} {hdrBound : ℕ} (ready : X.Prepared hdrBound)

/-- Static words padded to the common length for every column. -/
noncomputable abbrev words :=
  padWords X.wc X.pad (packStaticRegion X.input).rawWords ready.rawLength ready.static.raw

theorem words_length : ready.words.length = X.pad :=
  padWords_length X.wc X.pad _ _ _

/-- Program, words, seed and graph advice before appending the target. -/
noncomputable abbrev store :=
  diagonalStore X.n X.R X.sz X.colL P.program ready.words (counterIndex (X.n * 2) X.sz X.n)
    X.seed X.B_e X.eAdv

theorem store_length : ready.store.serialize.length = X.layout.storeLen := by
  rw [store, diagonalStore_serialize_length, ready.words_length]
  rfl

variable (target : Index (Param (X.n * 2) X.sz X.n) (Fin X.a) X.H)

/-- Read the static prefix of a column description at the verifier's word address. -/
theorem read_static (j : ℕ) (hj : j < (packStaticRegion X.input).rawWords.length) :
    let desc := description ready.store (counterIndex (X.n * 2) X.sz X.n) target
    desc[X.input.topPtr + j]?.getD 0 = (packStaticRegion X.input).rawWords[j] := by
  have hw : j < ready.words.length := ready.words_length.symm ▸ hj.trans_le ready.rawLength
  exact (diagonalStore_read_word X.n X.R X.sz X.colL P.program ready.words
    (counterIndex (X.n * 2) X.sz X.n) X.seed target X.B_e X.eAdv hw).trans
      (congrArg Fin.val (padWords_read X.wc X.pad _ ready.rawLength ready.static.raw hj))

end DiagonalInstance.Prepared

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end

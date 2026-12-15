/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeWeightedDiscrepancy
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn

/-! # Read the algebraic column by its wiring coefficients in the target ring -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow MvPolynomial

variable {Q R : Type*} [Fintype Q] [Ring R]
  {n s h a H bits : ℕ}

local notation "Par" => Param (n * 2) s n
local notation "Idx" => Index Par (Fin a) H
local notation "degree" => Fintype.card Q * (2 * n - 1)

/-- After reducing in the target ring, each algebraic column term uses the actual wiring
coefficient and the independent Cartier entry cardinality. -/
theorem cast_card_binaryProcessorColumn
    {A : Idx → Type*} [∀ i, Fintype (A i)]
    (param : Par ≃ Fin h) (word : (i : Idx) → A i → Q → Fin n → Bool)
    (hH : 2 * H < 2 ^ bits) (hb : a ≤ 2 ^ bits) (hL : degree < 2 ^ bits)
    (entry : (Par → Fin (degree + 1)) → Idx → Idx → Type*)
    [∀ m x y, Finite (entry m x y)] (seed target : Idx) :
    (Nat.card (BinaryProcessorColumn param (Equiv.refl _) bits hH hb hL word
      entry seed target) : R) =
      (if target = seed then 1 else 0) +
        ∑ pair : Idx × {m : Fin h → Fin (degree + 1) // InDegree m},
          let m := fun j => pair.2.val (param j)
          (((wiringPolynomial s (word pair.1)).coeff (codedExponent m) : ℤ) : R) *
            (Nat.card (entry m pair.1 target) : R) := by
  classical
  let := Classical.decEq {raw : Fin (h + 2) → BitString bits // ValidIndexWords h a H
    (fun j => (BitString.equivFin bits (raw j)).val)}
  let rowCode := indexBitsEquiv param (Equiv.refl _) bits hH hb
  let expCode := exponentBitsEquiv (σ := Par) degree bits hL
  let choices (i : Idx) (m : Par → Fin (degree + 1)) :=
    ↥(wiringRecords s (word i) (codedExponent m))
  unfold BinaryProcessorColumn
  have cardinality := card_guessedColumnChoices_mixed param rowCode expCode choices
    entry seed target
  change (↑(Nat.card (GuessedColumnChoices InDegree rowCode expCode choices entry seed target))
    : R) = _
  rw [cardinality, Nat.cast_add, Nat.cast_sum]
  congr 1
  · by_cases eq : target = seed <;> simp [eq]
  · apply Finset.sum_congr rfl
    intro pair _
    dsimp only [choices]
    rw [Nat.cast_mul, wiringPolynomial, coeff_contraction_eq_card_records, Int.cast_natCast,
      Nat.card_eq_fintype_card,
      Fintype.card_coe]

end Cslib.Circuits.Arithmetic.ParseTable

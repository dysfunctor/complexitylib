/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.CharacteristicTwo
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AlgebraicColumn

/-!
# The incidence-CNF lower bound over arbitrary fields

The signed diagonal argument over the algebraic closure of the rationals gives
characteristic zero. Together with the prime case, this supplies an exponent and
threshold depending only on the characteristic.
-/

public section

namespace Cslib.Circuits.IncidenceCNF

/-- The characteristic-zero bound is uniform over fields, including those with
transcendental circuit constants. -/
theorem exists_uniform_rpow_le_size_charZero : ∃ δ > 0, UniformSMLBound 0 δ :=
  exists_uniform_rpow_le_size_of_diagonal (AlgebraicClosure ℚ) 0
    Arithmetic.ParseTable.NativeLocalJob.signed_diagonal_of_charZero_ports

/-- For each field characteristic, one positive exponent and threshold work for
all fields of that characteristic and all syntactically multilinear circuits. -/
theorem exists_uniform_rpow_le_size (p : ℕ) (hp : p.Prime ∨ p = 0) :
    ∃ δ > 0, UniformSMLBound p δ := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact exists_uniform_rpow_le_size_charP p
  · exact exists_uniform_rpow_le_size_charZero

/-- Over any field, computing the multilinear extension of the incidence CNF
on `N = n + n.choose 2` variables requires size at least `2 ^ (N ^ δ)` for some
`δ > 0` and all sufficiently large `n`. -/
theorem exists_rpow_le_size (F : Type*) [Field F] : ∃ δ > 0, SMLBound F δ := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_uniform_rpow_le_size (ringChar F) (CharP.char_is_prime_or_zero F _)
  exact ⟨δ, hδ, h.specialize F⟩

end Cslib.Circuits.IncidenceCNF

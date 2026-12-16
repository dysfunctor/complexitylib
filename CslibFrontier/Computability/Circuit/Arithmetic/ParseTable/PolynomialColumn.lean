/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.TestPoleBound
import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchParameter

/-!
# The Frobenius budget of a binary column on a polynomial branch

Let a branch satisfy polynomial equations whose Jacobian determinant does not vanish on it.
Then the ordinary embedding of those equations gives both the matrix-entry polynomial of the
binary column and its Jacobian differential. A linear bound `D * N + C` on the Hilbert function
of the coordinates then bounds the Frobenius power for the distinguished column. The bound is
explicit in `D`, the field size, the number of coordinates and the equation degrees, and holds
for all word wirings at once.

## Main results

* `exists_binary_column_of_polynomial_branch`: on a nonsingular polynomial branch with Hilbert
  slope at most `D`, one Frobenius power within an explicit budget and one distinguished column
  separate every signed word wiring from the binary-guess column.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.2
  (test pole bound) and Section 19 (column count)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow MvPolynomial Turing.MultiTapeTM.Universal.Signed
open scoped LaurentSeries

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}
variable {k κ : Type*} [Field k] [Field κ] [Finite k] [Finite κ] {p : ℕ} [Fact p.Prime]
  [CharP k p] [Algebra (ZMod p) k]

/-- If a branch of nonsingular polynomial equations has Hilbert slope at most `D`, one
Frobenius power within the stated budget and one distinguished column suffice to separate
every signed word wiring from the binary-guess column. -/
theorem exists_binary_column_of_polynomial_branch (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k)
    (e : BranchEvaluation k κ⸨X⸩ (Param (n * 2) s n))
    (hz : ∀ i, eval₂Hom e.constants e.values (g i) = 0)
    (hJ : eval₂Hom e.constants e.values (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    {D C : ℕ} (hHilb : ∀ N, e.hilbertFunction N ≤ D * N + C)
    (ht : 0 < (e.parameter : κ⸨X⸩).order)
    (hs : ∃ s ∈ e.functionField, s.order = 1)
    (hlift : ∀ a : κ, a ≠ 0 → ∃ w ∈ e.functionField, w.order = 0 ∧ w.leadingCoeff = a)
    (hx : ∀ x, (1 : WithTop ℤ) ≤
      (eval₂Hom (Int.castRingHom κ⸨X⸩) e.coordinates (coord (n * 2) s n (parseExponent x)) -
        HahnSeries.C (universalCount (List.ofFn x) : κ)).orderTop) :
    let S := ∑ i, (g i).totalDegree
    let G := polynomialAmbient (∏ i, g i)
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    ∃ u : ℕ, p ^ u ≤ Nat.card k * max 1 (D * ((h + 2) * Hmax + S)) ∧
      ∃ (H₀ : J) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ {A : J → Type*} [∀ i, Fintype (A i)]
          (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p) := by
  classical
  let : CharP κ⸨X⸩ p := charP_of_injective_ringHom e.constants.injective p
  let : CharP κ p := RingHom.charP (HahnSeries.C (Γ := ℤ) (R := κ)) HahnSeries.C_injective p
  let := ZMod.algebra κ p
  let := Finite.of_equiv (Fin b) basisIndex.symm
  let := Fintype.ofFinite β
  let S := ∑ i, (g i).totalDegree
  let H := 4 * (Fintype.card Q * (2 * n - 1) + S + 2)
  have hj : e.jacobian (polynomialAmbient ∘ g) ≠ 0 :=
    (e.jacobian_polynomialAmbient g).symm ▸ hJ
  have hprod : (∏ i, (polynomialAmbient ∘ g) i) = polynomialAmbient (∏ i, g i) :=
    (map_prod ..).symm
  have hsupp (m) (hm : m ∈ (∏ i, (polynomialAmbient ∘ g) i).coeff.support) (i) :
      0 ≤ m i ∧ m i ≤ S := by
    rw [hprod] at hm
    obtain ⟨h₀, h₁⟩ := polynomialAmbient_support _ hm i
    exact ⟨h₀, h₁.trans (by exact_mod_cast totalDegree_finsetProd Finset.univ g)⟩
  obtain ⟨u, hbound, H₀, hH, hb, hL, -, hcol⟩ := exists_signed_binary_column_disagreement_bounded
    (Q := Q) B eParam basisIndex S (polynomialAmbient ∘ g) e
    (fun i => ordinary_polynomialAmbient _) (fun i => (e.evaluate_polynomialAmbient _).trans (hz i))
    hj hsupp ht.ne' hs hlift (e.derivative_parameter_ne_zero (p := p) g hz hJ hs) hx
  refine ⟨u, hbound.trans ?_, H₀, hH, hb, hL, ?_⟩
  · have hcard : Fintype.card (Param (n * 2) s n) = h := by simpa using Fintype.card_congr eParam
    have h := e.poleBound_tests_le B g hj ht.le hs hHilb H
    rw [hcard] at h
    exact Nat.mul_le_mul_left _ h
  · intro A _ word
    simpa only [hprod] using hcol word

end Cslib.Circuits.Arithmetic.ParseTable

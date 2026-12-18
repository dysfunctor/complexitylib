/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers

/-!
# Window polynomials over `𝔽₂`

For a set `L` of coordinates, the number of ones of `x` on `L` is `weightOn L x`. On a window
`a ≤ weightOn L x ≤ a + D`, every function of the weight agrees with an `𝔽₂`-polynomial of total
degree at most `D` (`exists_window_poly`). This is the step "a function of the sum on a window of
width `D` is a degree-`D` polynomial" in the list approximation of `1hotSUM` of
[Chen, Tal, Wang, Lemma 5.1][ChenTalWang2026].

The proof restricts the integer interpolation polynomial on consecutive layers
(`Cslib.exists_multilinear_of_consecutive_weights`) to the variables of `L` and reduces it
modulo `2`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.weightOn`: number of ones of `x` on `L`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.exists_window_poly`: functions of the weight on a window of
  width `D` are `𝔽₂`-polynomials of total degree at most `D`.

## References

* [L. Chen, A. Tal, Y. Wang, *ECCC TR26-039*, Lemma 5.1][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset MvPolynomial Cslib.BitString

variable {m : ℕ}

/-- Number of ones of `x` on the coordinate set `L`. -/
@[expose]
def weightOn (L : Finset (Fin m)) (x : BitString m) : ℕ := #{i ∈ L | x i = true}

/-- **Window lemma.** On the window `a ≤ weightOn L x ≤ a + D`, every function of the weight is an
`𝔽₂`-polynomial of total degree at most `D`. -/
theorem exists_window_poly (L : Finset (Fin m)) (g : ℕ → ZMod 2) (a D : ℕ) :
    ∃ p : MvPolynomial (Fin m) (ZMod 2), p.totalDegree ≤ D ∧ ∀ x : BitString m,
      a ≤ weightOn L x → weightOn L x ≤ a + D →
        eval (fun i => bitVal (ZMod 2) (x i)) p = g (weightOn L x) := by
  classical
  obtain ⟨p, hdeg, -, hp⟩ :=
    exists_multilinear_of_consecutive_weights #L a (D + 1) (fun w => ((g w).val : ℤ))
  set e := L.orderEmbOfFin rfl
  refine ⟨map (Int.castRingHom (ZMod 2)) (rename e p),
    (Finset.sup_mono (support_map_subset _ _)).trans
      ((totalDegree_rename_le _ _).trans (by simpa using hdeg)), fun x h1 h2 => ?_⟩
  set S : Finset (Fin #L) := {j | x (e j) = true}
  have hS : #S = weightOn L x := by
    rw [weightOn, ← card_map e.toEmbedding]
    congr 1
    ext i
    simp only [S, mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨L.orderEmbOfFin_mem rfl j, hj⟩
    · rintro ⟨hi, hx⟩
      obtain ⟨j, rfl⟩ : i ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨j, hx, rfl⟩
  have hval := hp S (hS ▸ h1) (by omega)
  rw [eval_map, eval₂_rename, show (fun i => bitVal (ZMod 2) (x i)) ∘ e =
      Int.castRingHom (ZMod 2) ∘ fun j => if j ∈ S then (1 : ℤ) else 0 by
    funext j
    by_cases hj : x (e j) = true <;> simp [S, bitVal, hj], ← eval₂_comp, hval, hS]
  simp

end Cslib.Circuits.Boolean.ChenTalWang

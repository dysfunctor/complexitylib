/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Diagonal restrictions of a triangle of wires

The finite restriction in [OpenAI2026EuclideanSpectrum, §5.1, pp. 24–25] labels diagonal
entries by a starting point `i < m` and a difference `d` in a three-term-progression-free
subset of `[0, m)`. Each party keeps its two coordinates from the triple
`(i, i + d, i + 2 * d)`. For a mixed choice of diagonal labels at the three parties,
compatibility of the wire indices would make the three differences an arithmetic progression.
Hence only equal diagonal labels survive. The restriction uses coefficients zero and one over
any commutative semiring.
-/

public section

namespace Cslib.PartyTensor

private theorem compatible_labels {m : ℕ} {B : Finset ℕ} (hfree : ThreeAPFree (B : Set ℕ))
    (a b c : Fin m × B) :
    ((a.1 : ℕ) = c.1 ∧ (a.1 : ℕ) + a.2 = (b.1 : ℕ) + b.2 ∧
      (b.1 : ℕ) + 2 * b.2 = (c.1 : ℕ) + 2 * c.2) ↔ a = b ∧ b = c := by
  constructor
  · rintro ⟨hac, hab, hbc⟩
    have had : (a.2 : ℕ) = c.2 :=
      hfree a.2.property c.2.property b.2.property (by lia)
    have hbd : (b.2 : ℕ) = c.2 := by lia
    exact ⟨Prod.ext (Fin.ext (by lia)) (Subtype.ext (by lia)),
      Prod.ext (Fin.ext (by lia)) (Subtype.ext hbd)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- Restrict the three wires of width `3 * m` to a diagonal with one label per
starting point below `m` and per difference in the progression-free set `B`. This also
applies when the diagonal has no labels. -/
theorem unit_le_triangle_of_threeAPFree (K : Type*) [CommSemiring K] {m : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.range m) (hfree : ThreeAPFree (B : Set ℕ)) :
    unit K (Fin 3) (m * B.card) ≤ matrixWires K (3 * m) (3 * m) (3 * m) := by
  classical
  let labels : Fin (m * B.card) ≃ Fin m × B :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      ((finCongr (Fintype.card_coe B).symm).trans (Fintype.equivFin B).symm))
  let coords (a : Fin m × B) (e : Fin 3) : Fin ((![3 * m, 3 * m, 3 * m] : Fin 3 → ℕ) e) :=
    have hd : (a.2 : ℕ) < m := Finset.mem_range.mp (hB a.2.property)
    have hi := a.1.isLt
    Fin.cons (α := fun e : Fin 3 => Fin ((![3 * m, 3 * m, 3 * m] : Fin 3 → ℕ) e))
      (⟨a.1, by lia⟩ : Fin (3 * m))
      (Fin.cons (⟨(a.1 : ℕ) + a.2, by lia⟩ : Fin (3 * m))
        (Fin.cons (⟨(a.1 : ℕ) + 2 * a.2, by lia⟩ : Fin (3 * m)) (fun i => Fin.elim0 i))) e
  refine le_of_entry_eq (fun _ j e _ => coords (labels j) e) fun x => ?_
  change (Fin 3 → Fin (m * B.card)) at x
  let y : ∀ p, (matrixWires K (3 * m) (3 * m) (3 * m)).Index p :=
    fun p e _ => coords (labels (x p)) e
  change _ = (matrixWires K (3 * m) (3 * m) (3 * m)).entry y
  rw [matrixWires_entry K (3 * m) (3 * m) (3 * m) y, unit_entry, Tensor.mm_apply]
  have hcompat := compatible_labels hfree (labels (x 0)) (labels (x 1)) (labels (x 2))
  congr 1
  apply propext
  change (∀ i j, x i = x j) ↔
    (coords (labels (x 0)) 0 = coords (labels (x 2)) 0 ∧
      coords (labels (x 0)) 1 = coords (labels (x 1)) 1 ∧
      coords (labels (x 1)) 2 = coords (labels (x 2)) 2)
  have hdiag : (∀ i j, x i = x j) ↔
      labels (x 0) = labels (x 1) ∧ labels (x 1) = labels (x 2) := by
    constructor
    · intro hx
      exact ⟨congrArg labels (hx 0 1), congrArg labels (hx 1 2)⟩
    · rintro ⟨h01, h12⟩ i j
      have h01' := labels.injective h01
      have h12' := labels.injective h12
      fin_cases i <;> fin_cases j <;> simp [h01', h12']
  rw [hdiag]
  simp only [Fin.ext_iff, coords]
  exact hcompat.symm

/-- The uniform triangle restriction obtained from a largest progression-free subset of
`[0, m)`. -/
theorem unit_le_triangle_rothNumberNat (K : Type*) [CommSemiring K] (m : ℕ) :
    unit K (Fin 3) (m * rothNumberNat m) ≤ matrixWires K (3 * m) (3 * m) (3 * m) := by
  obtain ⟨B, hB, hcard, hfree⟩ := rothNumberNat_spec m
  rw [← hcard]
  exact unit_le_triangle_of_threeAPFree K hB hfree

end Cslib.PartyTensor

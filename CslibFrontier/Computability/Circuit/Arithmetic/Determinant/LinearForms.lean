/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant

/-!
# Circuits for determinants of linear forms

Compute all entries from the same inputs, then compose with Bird's determinant circuit.
This gives a single bound for minors of linear maps and for homogenized affine matrices.
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

variable {K : Type*} [CommRing K] {r : ℕ}

/-- Synthesizing `m` linear forms in `N` variables uses at most `1 + m * (3 * N)` gates. -/
private theorem synthesis_linearForms {σ : Type*} {N m : ℕ} (c : Fin m → Fin N → K) :
    Synthesis (arithInterpretationWith K (MvPolynomial.C : K → MvPolynomial σ K))
      (inputs N)
      (Set.range fun k (z : Fin N → MvPolynomial σ K) =>
        ∑ j : Fin N, MvPolynomial.C (c k j) * z j)
      (1 + m * (3 * N)) := by
  let interp := arithInterpretationWith K (MvPolynomial.C : K → MvPolynomial σ K)
  let g : Fin m → (Fin N → MvPolynomial σ K) → MvPolynomial σ K :=
    fun k z => ∑ j : Fin N, MvPolynomial.C (c k j) * z j
  have hzero : Synthesis interp (inputs N) {fun _ => (0 : MvPolynomial σ K)} 1 := by
    simpa only [map_zero] using Synthesis.arith_const (R := MvPolynomial σ K)
      (constant := MvPolynomial.C) (s := inputs N) (0 : K)
  have hg_one (k : Fin m) :
      Synthesis interp (inputs N ∪ {fun _ => (0 : MvPolynomial σ K)}) {g k} (3 * N) := by
    have hsum := Synthesis.arith_sum (constant := MvPolynomial.C)
      (s := inputs N ∪ {fun _ => (0 : MvPolynomial σ K)})
      (Finset.univ : Finset (Fin N))
      (fun j z => MvPolynomial.C (c k j) * z j)
      (fun _ => 2)
      (Or.inr rfl)
      fun j _ =>
        Synthesis.combine
          (Synthesis.arith_const (c k j))
          (Synthesis.of_mem (I := interp) (Or.inl ⟨j, rfl⟩))
          (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
    refine hsum.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    lia
  have hfam := Synthesis.family g (fun _ => 3 * N) hg_one
  have hcost : ∑ _k : Fin m, 3 * N = m * (3 * N) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hcost] at hfam
  exact hzero.trans hfam

/-- The determinant of an `r × r` matrix of linear forms in `N` variables costs at most
`3r⁴ + 3r²N + N + 5` nodes, counting the common inputs just once. -/
theorem computedWithin_det_linearForms {σ : Type*} [Fintype σ] (a : Fin r → Fin r → σ → K) :
    ComputedWithin (Matrix.of fun i j : Fin r => ∑ v, C (a i j v) * X v).det
      (3 * r ^ 4 + 3 * r ^ 2 * Fintype.card σ + Fintype.card σ + 5) := by
  classical
  set N := Fintype.card σ
  set e : σ ≃ Fin N := Fintype.equivFin σ
  let cEntry : Fin (r * r) → Fin N → K := fun k j =>
    a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (e.symm j)
  obtain ⟨cEntries, hcEntries_eval, hcEntries_size⟩ :=
    (synthesis_linearForms (σ := σ) cEntry).exists_circuit_outputs
  obtain ⟨cDet, hcDet_size, hcDet_eval⟩ := exists_circuit_det_eval (K := K) r
  refine ⟨N, e.symm, cDet.comp cEntries, ?_, ?_⟩
  · rw [Circuit.size_comp]
    have hmul : r * r * (3 * N) = 3 * r ^ 2 * N := by ring
    nlinarith
  · rw [Circuit.rename_polynomial, Circuit.eval_comp, hcEntries_eval]
    refine Eq.trans ?_ (hcDet_eval (Matrix.of fun i j : Fin r => ∑ v, C (a i j v) * X v))
    refine congrArg (fun z => cDet.eval (arithInterpretationWith K C) z 0) (funext fun k => ?_)
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

end Cslib.Circuits.Arithmetic

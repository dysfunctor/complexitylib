/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences
import Mathlib.Data.Fin.VecNotation

/-!
# Witness and boundary checks for `SubcubicEquivalences`

Concrete non-vacuity and subtle boundary witnesses (`n = 3`, including `⊤` entries, `C i j = ⊤`
with negative `(A * B) i j`, `M = 0` degenerate zero weights, both sides of `IsPseudoEMetricMatrix`,
and a negative-edge digraph for log-free Kleene `apspViaMinPlus` and bounded-entry
`apspViaVerify` / `apspViaMetricity`).
-/

namespace CslibFrontierTests.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences

open MinTropical Cslib.Algorithms.ShortestPaths Cslib.Query

private def arithOracle : {ι : Type} → ArithQuery (MinTropical (WithTop ℤ)) ι → ι
  | _, .add a b => a + b
  | _, .sub a _ => a
  | _, .mul a b => a * b

private lemma eval_schoolbook (m : ℕ)
    (X Y : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (schoolbookMatMul m m m X Y).eval arithOracle = X * Y :=
  eval_schoolbookMatMul arithOracle (fun _ _ => rfl) (fun _ _ => rfl) m m m X Y

private lemma eval_verify (m : ℕ)
    (X Y Z : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (minPlusVerifyViaMinPlus (schoolbookMatMul m m m) X Y Z).eval arithOracle = true ↔
      X * Y = Z :=
  eval_minPlusVerifyViaMinPlus arithOracle (eval_schoolbook m X Y) Z

private lemma eval_metricity (m : ℕ)
    (D : Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ))) :
    (metricityViaMinPlusVerify (minPlusVerifyViaMinPlus (schoolbookMatMul m m m)) D).eval
        arithOracle = true ↔ IsPseudoEMetricMatrix D := by
  rw [eval_metricityViaMinPlusVerify arithOracle (eval_verify m) D, decide_eq_true_eq]

private def w (x : ℤ) : MinTropical (WithTop ℤ) := trop (x : WithTop ℤ)

/-- Edges `0 → 1` (weight `4`), `0 → 2` (`5`), `1 → 2` (`-2`), and `2 → 1` (`3`); the only cycle
`1 → 2 → 1` has weight `+1 ≥ 0`, so `NoNegCycle W₃` and `FiniteEntriesBounded W₃ 5`. -/
private def W₃ : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of ![![0, w 4, w 5], ![0, 0, w (-2)], ![0, w 3, 0]]

/-- Exact shortest-distance matrix of `W₃`: `0 → 2` improves from `5` to `2` via `1`. -/
private def D₃ : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
  Matrix.of ![![w 0, w 4, w 2], ![0, w 0, w (-2)], ![0, w 3, w 0]]

private lemma noNegCycle_W₃ : NoNegCycle W₃ := by decide +kernel

private lemma finiteEntriesBounded_W₃ : FiniteEntriesBounded W₃ 5 := by
  intro i j x hx
  fin_cases i <;> fin_cases j <;>
    (simp only [W₃, w, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val'] at hx
     first
     | exact absurd hx WithTop.top_ne_coe
     | (have h := WithTop.coe_injective hx
        subst h
        decide))

private lemma isShortestDistances_W₃_D₃ : IsShortestDistances W₃ D₃ := by
  have h := isShortestDistances_one_add_pow noNegCycle_W₃ (k := 2) (by simp)
  have hEq : (1 + W₃) ^ 2 = D₃ := by decide +kernel
  rwa [hEq] at h

/-- Both sides of `IsPseudoEMetricMatrix` (`⊤` entries allowed in valid metrics). -/
example :
    let mat3 (f : Fin 3 → Fin 3 → WithTop ℤ) :
        Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun i j => trop (f i j)
    let metricMat3 := mat3 fun i j =>
      if i = j then (0 : ℤ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 : ℤ)
      else ⊤
    let nonMetricMat3 := mat3 fun i j =>
      if i = j then (0 : ℤ)
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (5 : ℤ)
      else (1 : ℤ)
    IsPseudoEMetricMatrix metricMat3 ∧ ¬ IsPseudoEMetricMatrix nonMetricMat3 := by
  dsimp only
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun i j k => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · intro ⟨_, _, htri⟩
    have h := htri 0 2 1
    simp only [Matrix.of_apply, untrop_trop, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      and_self, or_false] at h
    exact absurd h (by decide)

/-- Degenerate `M = 0` all-zero witness for `negTriViaMetricity` and `negTriViaMinPlusVerify`. -/
example :
    let zeroMat3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun _ _ => w 0
    let verify (m : ℕ) := minPlusVerifyViaMinPlus (schoolbookMatMul m m m)
    let metricity (m : ℕ) := metricityViaMinPlusVerify (verify m)
    (negTriViaMetricity (metricity (3 * 3)) zeroMat3 zeroMat3 zeroMat3).eval arithOracle = false ∧
    (negTriViaMinPlusVerify (verify (2 * 3)) zeroMat3 zeroMat3 zeroMat3).eval arithOracle =
      false := by
  intro zeroMat3 verify metricity
  rw [eval_negTriViaMetricity arithOracle (eval_metricity 9),
    eval_negTriViaMinPlusVerify arithOracle (eval_verify 6)]
  have h : ¬ HasNegTriangle zeroMat3 zeroMat3 zeroMat3 := by
    rintro ⟨i, j, k, hneg⟩
    simp [IsNegTriangle, zeroMat3, w] at hneg
  simp [h]

/-- Boundary witness with `HasNegTriangle = false` despite `(A * B) 0 2 = -3 < 0` because
`C i j = ⊤` (exercises the `C i j = ⊤` threshold logic in both reductions). -/
example :
    let negA3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun i k => trop (if i = 0 ∧ k = 1 then ((2 : ℤ) : WithTop ℤ) else ⊤)
    let negB3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun k j => trop (if k = 1 ∧ j = 2 then ((-5 : ℤ) : WithTop ℤ) else ⊤)
    let topC3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) := 0
    let verify (m : ℕ) := minPlusVerifyViaMinPlus (schoolbookMatMul m m m)
    let metricity (m : ℕ) := metricityViaMinPlusVerify (verify m)
    (negA3 * negB3) 0 2 = w (-3) ∧
    (negTriViaMinPlusVerify (verify (2 * 3)) negA3 negB3 topC3).eval arithOracle = false ∧
    (negTriViaMetricity (metricity (3 * 3)) negA3 negB3 topC3).eval arithOracle = false := by
  intro negA3 negB3 topC3 verify metricity
  rw [eval_negTriViaMinPlusVerify arithOracle (eval_verify 6),
    eval_negTriViaMetricity arithOracle (eval_metricity 9)]
  have hval : (negA3 * negB3) 0 2 = w (-3) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [negA3, negB3, Matrix.of_apply, Fin.isValue, Fin.reduceEq, false_and, and_false,
      and_self, ↓reduceIte]
    rfl
  have hno : ¬ HasNegTriangle negA3 negB3 topC3 := by
    rintro ⟨i, j, k, hneg⟩
    rw [IsNegTriangle, show topC3 i j = 0 from rfl, untrop_zero, add_top] at hneg
    exact not_top_lt hneg
  exact ⟨hval, by simp [hno], by simp [hno]⟩

/-- Positive witness (`HasNegTriangle = true`) for `negTriViaMinPlusVerify` and
`negTriViaMetricity`. -/
example :
    let negA3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun i k => trop (if i = 0 ∧ k = 1 then ((2 : ℤ) : WithTop ℤ) else ⊤)
    let negB3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun k j => trop (if k = 1 ∧ j = 2 then ((-5 : ℤ) : WithTop ℤ) else ⊤)
    let negC3 : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℤ)) :=
      Matrix.of fun i j => trop (if i = 0 ∧ j = 2 then ((1 : ℤ) : WithTop ℤ) else ⊤)
    let verify (m : ℕ) := minPlusVerifyViaMinPlus (schoolbookMatMul m m m)
    let metricity (m : ℕ) := metricityViaMinPlusVerify (verify m)
    (negTriViaMinPlusVerify (verify (2 * 3)) negA3 negB3 negC3).eval arithOracle = true ∧
    (negTriViaMetricity (metricity (3 * 3)) negA3 negB3 negC3).eval arithOracle = true := by
  intro negA3 negB3 negC3 verify metricity
  rw [eval_negTriViaMinPlusVerify arithOracle (eval_verify 6),
    eval_negTriViaMetricity arithOracle (eval_metricity 9)]
  have hneg : HasNegTriangle negA3 negB3 negC3 :=
    ⟨0, 2, 1, by
      simp only [IsNegTriangle, negA3, negB3, negC3, Matrix.of_apply, untrop_trop, and_self,
        ↓reduceIte]
      decide⟩
  exact ⟨by simp [hneg], by simp [hneg]⟩

/-- Concrete kernel-checked run of log-free Kleene `apspViaMinPlus` with `schoolbookMatMul`, plus
exact agreement of bounded-entry `isShortestDistances_apspViaVerify` and
`isShortestDistances_apspViaMetricity` on the negative-edge 3-vertex graph `W₃`. -/
example :
    (apspViaMinPlus (fun m => schoolbookMatMul m m m) (fun _ A B => pure (A + B)) W₃).eval
      arithOracle = D₃ := by
  decide +kernel

example :
    (apspBySquaring
        (minPlusViaNegTri
          (fun m =>
            negTriViaMinPlusVerify (minPlusVerifyViaMinPlus (schoolbookMatMul (2 * m) (2 * m)
              (2 * m))))
          ((3 - 1) * 5))
        W₃).eval arithOracle = D₃ ∧
    (apspBySquaring
        (minPlusViaNegTri
          (fun m =>
            negTriViaMetricity
              (metricityViaMinPlusVerify
                (minPlusVerifyViaMinPlus (schoolbookMatMul (3 * m) (3 * m) (3 * m)))))
          ((3 - 1) * 5))
        W₃).eval arithOracle = D₃ := by
  refine ⟨?_, ?_⟩
  · exact (isShortestDistances_apspViaVerify arithOracle eval_verify noNegCycle_W₃
      finiteEntriesBounded_W₃).unique isShortestDistances_W₃_D₃
  · exact (isShortestDistances_apspViaMetricity arithOracle eval_metricity noNegCycle_W₃
      finiteEntriesBounded_W₃).unique isShortestDistances_W₃_D₃

end CslibFrontierTests.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences

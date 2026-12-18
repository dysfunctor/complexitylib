/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyTaskData
public import CslibFrontier.Computability.LogSpaceDerandomization.PilotCorrection
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtendBlock

/-!
# Extension of a matrix by zero

A stage of the exact hierarchy has its vertices in an initial segment of a prime field. Its matrix
is extended by zero using `Matrix.extendBlock`. The detectors, pilot and corrections of the
extension are the extensions of those of the matrix.

## Main results

* `Cslib.LogSpaceDerandomization.columnDetector_extendBlock`: the detector of an extension.
* `Cslib.LogSpaceDerandomization.pilot_extendBlock`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.pilot_extendBlock`: the pilot.
* `Cslib.LogSpaceDerandomization.HierarchyParams.correctionIter_extendBlock`,
  `Cslib.LogSpaceDerandomization.HierarchyParams.residual_extendBlock`: the correction and the
  residual.
-/

public section

open Finset Cslib
open scoped BigOperators

namespace Cslib.LogSpaceDerandomization
open Matrix

variable {W V : Type*} [Fintype W] [Fintype V] {e : W ↪ V}

section Detector

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → V → Prop} {Y : κ → V → Prop}
  {ϕ ρ : ℝ → ℝ} {J K : ℕ} {f : ℝ}

omit [Fintype κ] in
open Classical in
private theorem rowGate_extendBlock (hK : 0 < K) (G : Matrix W W ℝ) (t : κ) (a : W) :
    rowGate ρ K f (extendBlock e e G) ({w | Y t w} : Finset V) (e a) =
      rowGate ρ K f G ({w | Y t (e w)} : Finset W) a := by
  unfold rowGate
  have hpre : ({w | Y t w} : Finset V).preimage e e.injective.injOn =
      ({w | Y t (e w)} : Finset W) := by ext w; simp
  rw [← kthLargest_preimage e hK {w | Y t w} _ (fun x _ hx => by
    rw [extendBlock_eq_zero G (Or.inr hx), zero_div]), hpre]
  simp [Function.comp_def, extendBlock_apply_apply e.injective e.injective]

open Classical in
/-- The detector of an extension by zero. -/
theorem columnDetector_extendBlock (hJ : 0 < J) (hK : 0 < K) (hϕ : ϕ 0 = 0) (G : Matrix W W ℝ) :
    columnDetector X Y ϕ ρ J K f (extendBlock e e G) =
      Function.extend e
        (columnDetector (fun s a => X s (e a)) (fun t a => Y t (e a)) ϕ ρ J K f G) 0 := by
  funext y
  by_cases hy : ∃ b, e b = y
  · obtain ⟨b, rfl⟩ := hy
    rw [e.injective.extend_apply]
    unfold columnDetector
    refine expect_congr rfl fun s _ => expect_congr rfl fun t _ => ?_
    unfold detectorTrial
    have hpre : ({x | X s x} : Finset V).preimage e e.injective.injOn =
        ({a | X s (e a)} : Finset W) := by ext a; simp
    rw [← kthLargest_preimage e hJ {x | X s x} _ (fun x _ hx => by
      rw [extendBlock_eq_zero G (Or.inl hx), zero_div, hϕ, zero_mul]), hpre]
    refine kthLargest_congr fun a _ => ?_
    simp only [Function.comp_apply, extendBlock_apply_apply e.injective e.injective,
      rowGate_extendBlock hK]
  · rw [Function.extend_apply' _ _ _ hy, Pi.zero_apply]
    unfold columnDetector
    refine expect_eq_zero fun s _ => expect_eq_zero fun t _ => ?_
    unfold detectorTrial
    refine le_antisymm (kthLargest_le le_rfl fun x _ => ?_) kthLargest_nonneg
    rw [extendBlock_eq_zero G (Or.inr hy), zero_div, hϕ, zero_mul]

end Detector

section Pilot

variable {c γ : ℝ → ℝ} {U : Matrix V V ℝ → V → ℝ} {U' : Matrix W W ℝ → W → ℝ}

/-- The pilot of an extension by zero. -/
theorem pilot_extendBlock (hc : c 0 = 0)
    (hU : ∀ G, U (extendBlock e e G) = Function.extend e (U' G) 0)
    (C : Matrix W W ℝ) (i : ℕ) :
    pilotCorrection c γ U (extendBlock e e C) i = extendBlock e e (pilotCorrection c γ U' C i) ∧
      ∀ a, pilotMax c γ U (extendBlock e e C) i (e a) = pilotMax c γ U' C i a := by
  induction i with
  | zero => exact ⟨by simp, fun a => by simp⟩
  | succ i ih =>
    have hin : extendBlock e e C + pilotCorrection c γ U (extendBlock e e C) i * extendBlock e e C =
        extendBlock e e (C + pilotCorrection c γ U' C i * C) := by
      rw [ih.1, extendBlock_add e.injective e.injective,
        extendBlock_mul e.injective e.injective e.injective]
    have hmax (a : W) : pilotMax c γ U (extendBlock e e C) (i + 1) (e a) =
        pilotMax c γ U' C (i + 1) a := by
      rw [pilotMax_succ, pilotMax_succ, Pi.sup_apply, Pi.sup_apply, ih.2]
      congr 1
      rw [pilotInput, hin, hU, e.injective.extend_apply, pilotInput]
    refine ⟨?_, hmax⟩
    refine eq_extendBlock e.injective e.injective (fun a b => ?_) fun x y hxy => ?_
    · rw [pilotCorrection_succ_apply, pilotCorrection_succ_apply, hmax, pilotInput, hin,
        extendBlock_apply_apply e.injective e.injective, pilotInput]
    · rw [pilotCorrection_succ_apply, pilotInput, hin, extendBlock_eq_zero _ hxy, hc, zero_mul]

/-- The correction of an extension by zero, for multipliers that agree on the image. -/
private theorem cutoffCorrectionIter_extendBlock {φ : V → ℝ → ℝ} {φ' : W → ℝ → ℝ}
    (h0 : ∀ y, φ y 0 = 0) (hφ : ∀ a t, φ (e a) t = φ' a t) (C : Matrix W W ℝ) (i : ℕ) :
    cutoffCorrectionIter φ (extendBlock e e C) i =
      extendBlock e e (cutoffCorrectionIter φ' C i) := by
  induction i with
  | zero => exact extendBlock_zero.symm
  | succ i ih =>
    have hin : extendBlock e e C +
        cutoffCorrectionIter φ (extendBlock e e C) i * extendBlock e e C =
        extendBlock e e (C + cutoffCorrectionIter φ' C i * C) := by
      rw [ih, extendBlock_add e.injective e.injective,
        extendBlock_mul e.injective e.injective e.injective]
    refine eq_extendBlock e.injective e.injective (fun a b => ?_) fun x y hxy => ?_
    · simp only [cutoffCorrectionIter_succ, cutoffCorrection, of_apply, hin,
        extendBlock_apply_apply e.injective e.injective, hφ]
    · simp only [cutoffCorrectionIter_succ, cutoffCorrection, of_apply, hin,
        extendBlock_eq_zero _ hxy, h0]

end Pilot

namespace HierarchyParams

variable {q cπ Cπ Cpair Cvar : ℝ} (P : HierarchyParams q cπ Cπ Cpair Cvar) {ι κ : Type*}
  [Fintype ι] [Fintype κ] (X : ι → V → Prop) (Y : κ → V → Prop) (f : ℝ) (C : Matrix W W ℝ)
  (hK : 0 < P.K)

private theorem Q_zero : P.Q 0 = 0 :=
  le_antisymm ((P.Q_le 0).trans (max_le (by linarith [P.θ_pos]) le_rfl)) (P.Q_nonneg 0)

private theorem cutoff_zero : P.cutoff f 0 = 0 := by rw [cutoff_apply, zero_div, Q_zero, mul_zero]

private theorem ϕ_at_zero : P.ϕ 0 = 0 := P.ϕ_zero 0 P.δ₀_pos.le

include hK

open Classical in
theorem pilot_extendBlock (a : W) : P.pilot X Y f (extendBlock e e C) (e a) =
    P.pilot (fun s a => X s (e a)) (fun t a => Y t (e a)) f C a := by
  rw [pilot_eq, pilot_eq]
  exact (Cslib.LogSpaceDerandomization.pilot_extendBlock (P.cutoff_zero f)
    (fun G => columnDetector_extendBlock P.J_pos hK P.ϕ_at_zero G) C P.k).2 a

open Classical in
theorem correctionIter_extendBlock (i : ℕ) : P.correctionIter X Y f (extendBlock e e C) i =
    extendBlock e e (P.correctionIter (fun s a => X s (e a)) (fun t a => Y t (e a)) f C i) :=
  cutoffCorrectionIter_extendBlock (fun y => by rw [cutoff_zero, zero_mul])
    (fun a t => by rw [pilot_extendBlock P X Y f C hK]) C i

open Classical in
theorem correction_extendBlock : P.correction X Y f (extendBlock e e C) =
    extendBlock e e (P.correction (fun s a => X s (e a)) (fun t a => Y t (e a)) f C) := by
  rw [← correctionIter_last, ← correctionIter_last, correctionIter_extendBlock P X Y f C hK]

open Classical in
theorem residual_extendBlock : P.residual X Y f (extendBlock e e C) =
    extendBlock e e (P.residual (fun s a => X s (e a)) (fun t a => Y t (e a)) f C) := by
  rw [residual_eq, residual_eq, correction_extendBlock P X Y f C hK,
    ← extendBlock_mul e.injective e.injective e.injective,
    ← extendBlock_sub e.injective e.injective, ← extendBlock_add e.injective e.injective]

end HierarchyParams

end Cslib.LogSpaceDerandomization

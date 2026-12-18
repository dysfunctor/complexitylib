/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.DetectedStage

/-!
# Concrete pilot evaluation tests for `DetectedStage`
-/

namespace CslibFrontierTests.Detectors

open Matrix Cslib.LogSpaceDerandomization Cslib.Probability

private noncomputable def down (a t : ℝ) : ℝ := if t ≤ a then 1 else 0

private noncomputable def C : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 0; 0, 0, 1 / 2; 0, 0, 0]

private noncomputable def c (t : ℝ) : ℝ := max (t - 1 / 8) 0

private noncomputable def flag2 : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ :=
  fun _ y => if y = 2 then 1 else 0

-- After one pilot step the running maximum flags column `2`, which loses its multiplier.
example : pilotMax c (down (1 / 2)) flag2 C 1 2 = 1 := by
  rw [pilotMax_succ]; norm_num [flag2]

-- Column `1` is corrected, `Ê₁ (0, 1) = c (1 / 2) = 3 / 8`; column `2` is not.
example : pilotCorrection c (down (1 / 2)) flag2 C 1 0 1 = 3 / 8 := by
  rw [pilotCorrection_succ_apply, pilotMax_succ]
  norm_num [pilotInput, flag2, c, C, down]

example : pilotCorrection c (down (1 / 2)) flag2 C 1 1 2 = 0 := by
  rw [pilotCorrection_succ_apply, pilotMax_succ]
  norm_num [flag2, down]

end CslibFrontierTests.Detectors

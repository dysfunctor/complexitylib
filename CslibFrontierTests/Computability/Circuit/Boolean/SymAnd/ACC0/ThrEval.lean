/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval

/-!
# Tests for `AND_K ∘ THR` all-input count-table evaluation (`ThrEval`)

Boundary and non-vacuity checks for
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval` using only its public module
interface:

* `SymAndThrInstance.countList` on boundary instances: `n = 0`, `gates = []`, empty AND gate
  (`[[]]`), trailing weights (`L.weights.length > n`), and exact threshold ties
  (`sum == threshold`).
* Non-vacuity of the rectangular matrix-multiplication regime hypothesis in
  `symAndThrEvalTime_le_of_regime` at `M = 1 ≥ 1, K = 1 ≥ 1`, paired with
  `computableInO_symAndThrCountList` and `SymAndThrInstance.getElem_countList`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd Turing.MultiTapeTM

/-! ### `countList` boundary witnesses -/

/-- `n = 0`: empty gate list gives `[0]`; a single LTF with threshold `0` passes on the unique
empty input (`0 ≥ 0`), while threshold `1` fails (`0 < 1`). -/
example :
    SymAndThrInstance.countList ⟨0, []⟩ = [0] ∧
    SymAndThrInstance.countList ⟨0, [[⟨[], 0⟩]]⟩ = [1] ∧
    SymAndThrInstance.countList ⟨0, [[⟨[], 1⟩]]⟩ = [0] := by
  decide

/-- `gates = []`: zero satisfied gates across all `2 ^ n` inputs. -/
example : SymAndThrInstance.countList ⟨2, []⟩ = [0, 0, 0, 0] := by decide

/-- Empty AND gate (`[[]]`): vacuously satisfied on every input. -/
example :
    SymAndThrInstance.countList ⟨2, [[]]⟩ = [1, 1, 1, 1] ∧
    SymAndThrInstance.countList ⟨2, [[], [⟨[1, 1], 2⟩]]⟩ = [1, 1, 1, 2] := by
  decide

/-- Trailing weights (`L.weights.length > n`) beyond input index `n - 1` are ignored by
`evalIntLTFCode`. -/
example :
    SymAndThrInstance.countList ⟨1, [[⟨[0, 100], 1⟩]]⟩ = [0, 0] ∧
    SymAndThrInstance.countList ⟨2, [[⟨[1, 1, 99, -50], 2⟩]]⟩ = [0, 0, 0, 1] := by
  decide

/-- Exact threshold ties (`sum == threshold`) are satisfied: at input `1 = (true, false)`,
`2 * 1 + (-1) * 0 = 2 == 2` and `1 * 1 + 1 * 0 = 1 == 1`, whereas at input `3 = (true, true)` the
first gate drops to `1 < 2`. -/
example :
    SymAndThrInstance.countList ⟨2, [[⟨[2, -1], 2⟩, ⟨[1, 1], 1⟩]]⟩ = [0, 1, 0, 0] := by
  decide

/-! ### Fast-regime non-vacuity witness (`M ≥ 1`, `K ≥ 1`) -/

/-- Concrete instance with `n = 35`, `M = 1 ≥ 1`, `K = 1 ≥ 1` satisfying the exact fast-regime
threshold `(4 * M * (max 1 (M * K)) ^ K) ^ 9 = 4 ^ 9 = 2 ^ 18 ≤ 2 ^ ((35 + 1) / 2)`. -/
def fastRegimeWitness : SymAndThrInstance where
  n := 35
  gates := [[⟨[1], 1⟩]]

/-- **Non-vacuity of `symAndThrEvalTime_le_of_regime`** at `M = 1 ≥ 1, K = 1 ≥ 1`:
`fastRegimeWitness` satisfies both the regime inequality and the weight-length validity hypothesis,
so `symAndThrEvalTime c fastRegimeWitness` collapses to the simplified exponential-times-polynomial
bound while `computableInO_symAndThrCountList` certifies native `MultiTapeTM` evaluation. -/
theorem fastRegimeWitness_nonvacuous :
    1 ≤ fastRegimeWitness.gates.length ∧
    1 ≤ fastRegimeWitness.maxFanIn ∧
    ∃ c, ComputableInOWithOutput SymAndThrInstance.countList encSymAndThrInstance (encList encNat)
      (symAndThrEvalTime c) (symAndThrEvalTime c) ∧
      symAndThrEvalTime c fastRegimeWitness ≤
        46 * 11 ^ c * ((2 ^ 35 + 1) * (35 + 1 + 2 + 1) ^ (c + 1)) := by
  obtain ⟨c, hc⟩ := computableInO_symAndThrCountList
  have hreg : (4 * fastRegimeWitness.gates.length *
      (max 1 (fastRegimeWitness.gates.length * fastRegimeWitness.maxFanIn)) ^
        fastRegimeWitness.maxFanIn) ^ 9 ≤ 2 ^ ((fastRegimeWitness.n + 1) / 2) := by
    decide
  have hw : ∀ g ∈ fastRegimeWitness.gates, ∀ L ∈ g, L.weights.length ≤ fastRegimeWitness.n := by
    decide
  refine ⟨by decide, by decide, c, hc, ?_⟩
  have hK : fastRegimeWitness.maxFanIn = 1 := by decide
  have hW : fastRegimeWitness.maxWeightBits = 2 := by decide
  have hbd := symAndThrEvalTime_le_of_regime c hreg hw
  rw [hK, hW] at hbd
  exact hbd

/-- Concrete behavioral check on `fastRegimeWitness` via the public `module` API
(`length_countList` and `getElem_countList`): the single gate `[1] · x ≥ 1` rejects input `0`
(`x₀ = false`) and accepts input `1` (`x₀ = true`). -/
example :
    (fastRegimeWitness.countList)[0]'(by
        rw [fastRegimeWitness.length_countList]; exact Nat.two_pow_pos _) = 0 ∧
    (fastRegimeWitness.countList)[1]'(by
        rw [fastRegimeWitness.length_countList]
        exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by decide))) = 1 := by
  have h0 : (Cslib.BitString.equivFin 35).symm ⟨0, Nat.two_pow_pos _⟩ = fun _ => false :=
    (Cslib.BitString.equivFin 35).symm_apply_eq.mpr
      (Fin.ext (Cslib.BitString.val_equivFin_false 35).symm)
  have h1lt : 1 < 2 ^ 35 :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
  have h1 : (Cslib.BitString.equivFin 35).symm ⟨1, h1lt⟩ =
      (Fin.cons true (fun _ : Fin 34 => false) : Cslib.BitString 35) :=
    (Cslib.BitString.equivFin 35).symm_apply_eq.mpr (Fin.ext (by
      rw [Cslib.BitString.val_equivFin_cons, Cslib.BitString.val_equivFin_false]; rfl))
  constructor
  · rw [fastRegimeWitness.getElem_countList]
    change fastRegimeWitness.count ((Cslib.BitString.equivFin 35).symm ⟨0, Nat.two_pow_pos _⟩) = 0
    rw [h0]
    decide
  · rw [fastRegimeWitness.getElem_countList]
    change fastRegimeWitness.count ((Cslib.BitString.equivFin 35).symm ⟨1, h1lt⟩) = 1
    rw [h1]
    decide

end CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (comparison with OpenAI’s matrix exponent library)

import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.VolumeToSize
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.ManyListTransfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import MatrixExponent.Tagged

/-!
# A superlinear Boolean circuit lower bound for element distinctness

Apply the tagged-permutation obstruction over the two-element field, then use the
one-list case of the batch transfer to obtain a dyadic volume bound.
Pinning filler records handles every sufficiently large record count. The conclusion also
states the growth of the minimum gate count relative to the input length.
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter

/-- Every full binary Boolean circuit for distinctness on `m` records of `2 ⌈log₂ m⌉` bits
needs more than `c N (log₂ N)^ε` gates for all sufficiently large `m`, where `N` is the
total number of input bits. Depth and fan-out are unrestricted. The minimum size eventually
exceeds each fixed multiple of `N`. -/
theorem elementDistinctness_circuit_lower_bound :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      (∀ᶠ m : ℕ in atTop, let k := 2 * Nat.clog 2 m
        let N := m * k
        ∀ C : Circuit (fullSignature 2 Bool) N 1,
          C.Computes fullInterpretation (single (elementDistinctness m k)) →
          c * N * (Real.logb 2 N) ^ ε < C.size) ∧
      ∀ A : ℝ, ∀ᶠ m : ℕ in atTop, A * (m * (2 * Nat.clog 2 m) : ℕ) <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))) := by
  obtain ⟨ε, he, hvol⟩ := exists_batchVolume_lower_of_taggedPermutation_lower
    (taggedPermutationHard_of_finiteField (ZMod 2))
  have gates := eventual_complexity_of_single_copy_volume (ZMod 2) (a := 1) he zero_lt_one (by
    filter_upwards [hvol] with w h
    intro V E _ _ _ N hN hD
    have hM := batchVolume_one_le (w := w) hN hD
    have h' := (h 1 (by decide) Nat.one_le_two_pow).le.trans (Nat.cast_le.mpr hM)
    simpa only [one_mul] using h')
  refine ⟨ε, 1 / (64 * 4 ^ ε), he, by positivity, ?_,
    eventually_gt_mul_of_log_power he (by positivity) gates⟩
  filter_upwards [gates] with m hm
  dsimp only
  intro C hc
  exact lt_of_lt_of_le hm (Nat.cast_le.mpr (complexity_le_of_computes C hc))

end Cslib.Circuits.Boolean.ElementDistinctness

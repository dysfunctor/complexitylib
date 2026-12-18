/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchTransfer
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchVolume
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.NoPortsVolume
import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The two source inputs to the element-distinctness lower bound

Over a field without ports, the routing rectangle gives a superlinear lower bound directly.
Over a finite field with ports, [OpenAI2026EuclideanSpectrum, Proposition 14.1] supplies the exact
tagged compiler and [OpenAI2026HamiltonianPermanent, §12.1 and Theorem 12.1] supplies the
polynomial-size signed verifier and its hardness on joint batches. The theorem below assumes
these two inputs for the field under consideration. These are the remaining source results
needed for an unconditional native proof of [OpenAI2026MatrixExponentNineFourths, Theorem 2.2]
over a finite field. No field classification is required by the transfer.
-/

public section

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter Frontier

private theorem eventually_lt_mul_rpow {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    ∀ᶠ w : ℕ in atTop, (w : ℝ) ^ (a / 2) < v * (w : ℝ) ^ a := by
  have hhalf : 0 < a / 2 := by positivity
  have ht := (tendsto_rpow_atTop hhalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop (1 / v), eventually_ge_atTop 1] with w hw hpos
  have hp : 0 < (w : ℝ) := by exact_mod_cast hpos
  have hg : 1 < v * (w : ℝ) ^ (a / 2) := by simpa [mul_comm] using (div_lt_iff₀ hv).mp hw
  have hm := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hp (a / 2))
  rwa [one_mul, mul_assoc, ← Real.rpow_add hp, add_halves] at hm

/-- Conditional transfer to the finite-field list-volume theorem and its unrestricted circuit
corollary. The two hypotheses are the exact tagged compiler and the existence of a polynomial
signed verifier whose batches remain hard over the field. Each is needed only in the ports
case. Their proofs for the source's universal verifier and compiler remain open in #8448. -/
theorem exists_bounds_of_exact_compiler_of_hard_verifier (K : Type) [Field K]
    (compiler : PartyTensor.HasPorts K →
      ∃ (a κ : ℝ) (C : ℕ), 0 < a ∧ HasExactTaggedCompiler K a κ C)
    (workload : PartyTensor.HasPorts K →
      ∃ (g : ℕ → ℕ) (ver : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + g ℓ) 2)
        (δ ξ : ℝ) (A : ℕ), 0 < δ ∧ 0 < ξ ∧
        (∀ᶠ ℓ : ℕ in atTop, ℓ + g ℓ + (ver ℓ).size + 1 ≤ ℓ ^ A) ∧
        HasHardVerifierBatches K ver δ ξ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      (∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w →
        (t * listBits w : ℕ) * (w : ℝ) ^ ε < batchVolume K w t) ∧
      (∀ᶠ m : ℕ in atTop, let N := m * (2 * Nat.clog 2 m)
        c * N * (Real.logb 2 N) ^ ε <
          complexity (fullInterpretation (k := 2))
            (single (elementDistinctness m (2 * Nat.clog 2 m)))) ∧
      ∀ A : ℝ, ∀ᶠ m : ℕ in atTop, A * (m * (2 * Nat.clog 2 m) : ℕ) <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))) := by
  have vol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w →
      (t * listBits w : ℕ) * (w : ℝ) ^ ε < batchVolume K w t := by
    by_cases ports : PartyTensor.HasPorts K
    · obtain ⟨a, κ, C, ha, hc⟩ := compiler ports
      obtain ⟨g, ver, δ, ξ, A, hδ, hξ, hp, hh⟩ := workload ports
      let v := 1 / (32 * max (2 * κ) 1 * (2 : ℝ) ^ a)
      have hv : 0 < v := by dsimp [v]; positivity
      refine ⟨a / 2, by positivity, ?_⟩
      filter_upwards [eventually_batch_volume_of_hard_verifier_of_compiler K ver ha hδ hξ
        hp hh hc, eventually_lt_mul_rpow ha hv, eventually_ge_atTop 1] with w hw hpow hw1
      intro t ht hmax
      obtain ⟨V, E, _, _, _, M, hM, hD, hmin⟩ := exists_network_eq_batchVolume K w t
      have hc := hw t ht hmax V E M hM hD
      let b := t * (2 ^ w * (2 * w))
      have hb : 0 < (b : ℝ) := by dsimp [b]; positivity
      calc
        (b : ℝ) * (w : ℝ) ^ (a / 2) < b * (v * (w : ℝ) ^ a) :=
          mul_lt_mul_of_pos_left hpow hb
        _ = v * b * (w : ℝ) ^ a := by ring
        _ ≤ M.volume := hc
        _ = batchVolume K w t := by rw [hmin]
    · refine ⟨1 / 4, by norm_num, ?_⟩
      filter_upwards [eventually_elementDistinctness_volume_of_not_hasPorts K ports
        (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with w hw
      intro t ht hmax
      obtain ⟨_, _, _, _, _, M, hM, hc, hmin⟩ := exists_network_eq_batchVolume K w t
      simpa only [Nat.cast_mul, hmin] using hw t ht hmax M hM hc
  obtain ⟨ε, he, hvol⟩ := vol
  have gates := eventual_complexity_of_single_copy_volume K (a := 1) he zero_lt_one (by
    filter_upwards [hvol] with w h
    intro V E _ _ _ N hN hD
    have hM := batchVolume_one_le (w := w) hN hD
    have h' := (h 1 (by decide) Nat.one_le_two_pow).le.trans (Nat.cast_le.mpr hM)
    simpa only [one_mul] using h')
  refine ⟨ε, _, he, by positivity, hvol, gates, ?_⟩
  exact eventually_gt_mul_of_log_power he (by positivity) gates

end Cslib.Circuits.Boolean.ElementDistinctness

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.StrongRSA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Concrete finite-control bounds and guessing lower bounds for strong RSA

Finite-control (`ControlTime.ControlProfile`) admissibility (`WithinStrongRSAControl`), asymptotic
`StrongRSA` recovery (`strongRSA_of_controlWithin`), and trivial `(1, 2)` guessing lower bounds for
`strongRSAGame` (`CslibFrontier/Crypto/Computational/StrongRSA.lean`).

`WithinStrongRSAControl` parameterizes admissibility by a full `ControlProfile` (tapes, states, and
step profile) rather than a bare halting-step-only bound (`#5285`), and
`strongRSA_of_controlWithin` recovers uniform strict-PPT `StrongRSA` from any error surface that is
negligible for every polynomially bounded step profile (matching
`CslibFrontier/Crypto/Computational/RSAUnitInversion/Concrete.lean`).

`strongRSATrivialOneAdversary` is uniform strict PPT (`isPPT_strongRSATrivialOneAdversary`),
succeeds with probability at least `(setup n p₀).toNNReal` whenever `1 ≡ p₀.base [MOD p₀.modulus]`
(`succProbability_strongRSAGame_trivialOne_ge_of_base_one`, without excluding `p₀.modulus = 0`),
and achieves exact success probability
`(∑' desc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal` on `rsaGUOSetup gen`
(`succProbability_strongRSAGame_trivialOne`), yielding the `(M : ℝ≥0)⁻¹` lower bound whenever
supported totients are at most `M` (`succProbability_strongRSAGame_trivialOne_ge`).

## Main definitions

* `Cslib.Crypto.WithinStrongRSAControl`: finite-control `ControlProfile` admissibility predicate
  on `StrongRSAAdversary`.
* `Cslib.Crypto.strongRSATrivialOneAdversary`: trivial constant adversary returning `(1, 2)`.

## Main results

* `Cslib.Crypto.strongRSA_of_controlWithin`: asymptotic recovery of `StrongRSA` from negligible
  finite-control `WithinStrongRSAControl` bounds.
* `Cslib.Crypto.isPPT_strongRSATrivialOneAdversary`: uniform PPT certificate for
  `strongRSATrivialOneAdversary`.
* `Cslib.Crypto.succProbability_strongRSAGame_trivialOne_ge_of_base_one`: lower bound at any
  supported parameter with `1 ≡ p₀.base [MOD p₀.modulus]`.
* `Cslib.Crypto.succProbability_strongRSAGame_trivialOne`,
  `Cslib.Crypto.succProbability_strongRSAGame_trivialOne_ge`: exact `φ(N)⁻¹` success probability
  and `(M : ℝ≥0)⁻¹` lower bound on `rsaGUOSetup gen`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.9, pp. 420–421.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

section FiniteControl

/-- A `StrongRSAAdversary` runs within finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `(encUnary, encGUOParams)` -> `encProd encNat encNat`. -/
abbrev WithinStrongRSAControl (n : ℕ) (B : ControlProfile) (A : StrongRSAAdversary) : Prop :=
  WithinControlProfile (encProd encUnary encGUOParams) (encProd encNat encNat) n B fun p =>
    A p.1 p.2

/-- Recover uniform strict-PPT `StrongRSA` from finite-control `WithinStrongRSAControl` bounds whose
error surface is negligible for every polynomially bounded step profile. -/
theorem strongRSA_of_controlWithin {setup : ℕ → PMF GUOParams}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin (strongRSAGame setup) WithinStrongRSAControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    StrongRSA setup := by
  intro A hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hconc n B A (hw n)

end FiniteControl

section TrivialGuessSharpness

/-- Trivial constant Strong-RSA adversary returning `(1, 2)`: wins whenever the sampled base `g`
equals `1`. -/
@[expose] def strongRSATrivialOneAdversary : StrongRSAAdversary := fun _ _ => pure (1, 2)

/-- `strongRSATrivialOneAdversary` is uniformly PPT. -/
theorem isPPT_strongRSATrivialOneAdversary : strongRSATrivialOneAdversary.IsPPT := by
  have hconst : ComputableInPolyTime (fun _ : ℕ × GUOParams => (1, 2))
      (encProd encUnary encGUOParams) (encProd encNat encNat) := by fun_prop
  exact hconst.isPPTOn

private theorem isStrongRSASolution_trivialOne_iff (desc : RSADesc) (g : (ZMod desc.modulus)ˣ) :
    isStrongRSASolution ⟨desc.modulus, (g : ZMod desc.modulus).val⟩ (1, 2) = true ↔ g = 1 := by
  have h1 : 1 < desc.modulus := desc.modulus_gt_one
  have : Fact (1 < desc.modulus) := ⟨h1⟩
  rw [isStrongRSASolution_eq_true_iff desc.modulus_pos, one_pow]
  refine ⟨fun ⟨hmod, _⟩ => ?_, fun hg => ⟨?_, by decide⟩⟩
  · apply Units.ext
    apply ZMod.val_injective
    have hlt := ZMod.val_lt (g : ZMod desc.modulus)
    rw [Units.val_one, ZMod.val_one]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hlt] using hmod.symm
  · subst hg
    simp [Nat.ModEq, ZMod.val_one, Nat.mod_eq_of_lt h1]

/-- For any setup law `setup`, `strongRSATrivialOneAdversary` succeeds with probability at least
`(setup n p₀).toNNReal` for any parameter `p₀` satisfying `1 ≡ p₀.base [MOD p₀.modulus]`
(including `p₀.modulus = 0` with `p₀.base = 1`). -/
theorem succProbability_strongRSAGame_trivialOne_ge_of_base_one (setup : ℕ → PMF GUOParams)
    (n : ℕ) (p₀ : GUOParams) (hp₀ : 1 ≡ p₀.base [MOD p₀.modulus]) :
    (setup n p₀).toNNReal ≤
      Game.succProbability (strongRSAGame setup strongRSATrivialOneAdversary n) := by
  have hsol : isStrongRSASolution p₀ (1, 2) = true := by
    rcases Nat.eq_zero_or_pos p₀.modulus with h0 | hN0
    · have hb1 : p₀.base = 1 := by
        simpa [Nat.ModEq, h0] using hp₀.symm
      simp [isStrongRSASolution, powMod, h0, hb1]
    · rw [isStrongRSASolution_eq_true_iff hN0, one_pow]
      exact ⟨hp₀, by decide⟩
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  simp only [strongRSAGame, Game.withSetup, strongRSATrivialOneAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
    ENNReal.coe_toNNReal (_root_.PMF.apply_ne_top _ _)]
  exact le_trans (by simp [hsol]) (le_tsum _ p₀)

private theorem strongRSAGame_rsaGUOSetup_trivialOne_apply_true (gen : RSAGen) (n : ℕ) :
    strongRSAGame (rsaGUOSetup gen) strongRSATrivialOneAdversary n true =
      ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  rw [strongRSAGame, Game.withSetup, rsaGUOSetup]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    strongRSATrivialOneAdversary, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_apply, PMF.pure_apply, eq_comm (a := true)]
  refine tsum_congr fun desc => ?_
  congr 1
  simp [isStrongRSASolution_trivialOne_iff, tsum_fintype, ZMod.card_units_eq_totient]

/-- On `rsaGUOSetup gen`, the `1`-guess adversary `strongRSATrivialOneAdversary` wins with
exact probability `(∑' desc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal`. -/
theorem succProbability_strongRSAGame_trivialOne (gen : RSAGen) (n : ℕ) :
    Game.succProbability
        (strongRSAGame (rsaGUOSetup gen) strongRSATrivialOneAdversary n) =
      (∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹).toNNReal := by
  rw [Game.succProbability, strongRSAGame_rsaGUOSetup_trivialOne_apply_true]

/-- When every RSA modulus in `(gen n).support` has `desc.modulus.totient ≤ M`,
`strongRSATrivialOneAdversary` wins `strongRSAGame (rsaGUOSetup gen)` with probability at
least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_strongRSAGame_trivialOne_ge (gen : RSAGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (strongRSAGame (rsaGUOSetup gen) strongRSATrivialOneAdversary n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [strongRSAGame_rsaGUOSetup_trivialOne_apply_true,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM), ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))

end TrivialGuessSharpness

end Cslib.Crypto

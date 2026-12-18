/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Factoring.Concrete
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Bounds and Separations for Rabin Factoring

Original secondary concrete-security infrastructure (`#4088`, `#5285`) built on top of the
underlying asymptotic assumptions and textbook factoring attacks in
`CslibFrontier/Crypto/Computational/RabinFactoring.lean`,
`CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`, and
`CslibFrontier/Crypto/Computational/QuadraticResiduosity/Concrete.lean` (`[GoldwasserBellare2008]`,
`[BonehShoup2023]`):
provides the finite-control `ControlTime.ControlProfile` admissibility predicate
`WithinRabinInversionControl`, reduction-overhead lifting across `factorToRabin` and
`rabinToFactor` by composing
`CslibFrontier/Computability/Probabilistic/ControlTime/Composition.lean`'s
`prepareControlProfile`, `wrapControlProfile`, and `samplePrepareControlProfile` (reusing
`WithinModulusFactoringControl` from `CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`
and `exists_withinQRControl_factorToQR` / `modulusFactoring_succWithin_of_qrControlWithin` from
`CslibFrontier/Crypto/Computational/QuadraticResiduosity/Concrete.lean`),
concrete `Game.SuccWithin` transfers with universal overhead constants hoisted ahead of
`gen`/`setup`/`ε`, asymptotic recovery of `FactoringHard` and `RabinOneWay`, a baseline
`(M : ℝ≥0)⁻¹` Rabin squaring guessing floor (`rabinTrivialOneInverter`), and weak-modulus attacks
lifted to `BlumGen` and `rabinInversionGame`.

## Main definitions

* `Cslib.Crypto.WithinRabinInversionControl`: finite-control `ControlProfile` admissibility
  predicate for Rabin inverters on `encModulusChallengeInput`.
* `Cslib.Crypto.rabinTrivialOneInverter`: constant `1`-returning uniform strict-PPT Rabin
  inverter.

## Main results

* `Cslib.Crypto.factoringHard_of_controlWithin`, `Cslib.Crypto.rabinOneWay_of_controlWithin`:
  asymptotic recovery from polynomially bounded finite-control bounds.
* `Cslib.Crypto.exists_withinRabinInversionControl_factorToRabin`,
  `Cslib.Crypto.exists_withinFactoringControl_rabinToFactor`: adversary-independent finite-control
  lifting of `factorToRabin` and `rabinToFactor` (reusing `WithinModulusFactoringControl`).
* `Cslib.Crypto.factoring_succWithin_of_rabinControlWithin`,
  `Cslib.Crypto.rabinInversion_succWithin_of_factoringControlWithin`,
  `Cslib.Crypto.factoring_succWithin_of_qrControlWithin`,
  `Cslib.Crypto.rabinInversion_succWithin_of_qrControlWithin`: concrete `Game.SuccWithin` transfers
  with factor-`1` (no multiplicative loss) and constant factor-`3` reduction losses, with all
  overhead constants hoisted ahead of `gen`, `setup`, and `ε`.
* `Cslib.Crypto.succProbability_rabinInversionGame_trivialOne_ge`,
  `Cslib.Crypto.not_rabinInversion_succWithin_of_modulus_le`,
  `Cslib.Crypto.not_rabinOneWay_of_nonnegl_modulus_inv`: baseline `(M : ℝ≥0)⁻¹` guessing floor
  and small-modulus refutations of `rabinInversionGame` and `RabinOneWay`.
* `Cslib.Crypto.not_rabinControlWithin_of_sharedFactor`,
  `Cslib.Crypto.not_rabinControlWithin_of_closeFactors`,
  `Cslib.Crypto.not_rabinControlWithin_of_linearCloseFactors`: shared-factor, Fermat
  close-factor, and linear-relation concrete refutations lifted through `factorToRabin`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Section 9.2.3 and Section 15.5.2 (context only).
* [S. Goldwasser, M. Bellare, *Lecture Notes on Cryptography*][GoldwasserBellare2008],
  Sections 2.3.4–2.3.5, pp. 29–33, and Appendix B.2, p. 252 (for the underlying assumptions).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 16.4.2 and 16.4.2.1, pp. 698–699, Exercise 16.9(a), p. 709, and Exercise 16.14, p. 710
  (for the underlying factoring attacks and square-root reduction).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control predicates, shared lifting, and asymptotic recovery -/

/-- A Rabin inverter runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encModulusChallengeInput ⟨n, (N, y)⟩`. -/
abbrev WithinRabinInversionControl (n : ℕ) (B : ControlProfile)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) : Prop :=
  WithinControlProfile encModulusChallengeInput encNat n B fun input => A input.1 input.2

-- Checked input-reading non-vacuity witness for `WithinRabinInversionControl`.
private example :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinRabinInversionControl n B fun _ Ny => pure (rabinEval Ny.1 Ny.2) := by
  have hrab : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => rabinEval x.2.1 x.2.2)
      encModulusChallengeInput encNat :=
    computableInPolyTime_rabinEval (by fun_prop) (by fun_prop)
  exact exists_withinControlProfile_of_isPPTOn hrab.isPPTOn

/-- Recover asymptotic `FactoringHard gen` from finite-control `WithinModulusFactoringControl`
bounds negligible along every polynomially bounded step profile. -/
theorem factoringHard_of_controlWithin {gen : BlumGen} {ε : ℕ → ControlProfile → ℝ≥0}
    (hFac : Game.SuccWithin (factoringGame gen) WithinModulusFactoringControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    FactoringHard gen :=
  (factoringHard_iff_modulusFactoringHard gen).mpr <|
    modulusFactoringHard_of_controlWithin
      (fun n B F hF => factoringGame_eq_modulusFactoringGame gen F n ▸ hFac n B F hF) hneg

/-- Recover asymptotic `RabinOneWay gen` from finite-control `WithinRabinInversionControl` bounds
negligible along every polynomially bounded step profile. -/
theorem rabinOneWay_of_controlWithin {gen : BlumGen} {ε : ℕ → ControlProfile → ℝ≥0}
    (hRab : Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RabinOneWay gen := by
  intro A hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hRab n B A (hw n)

/-- Adversary-independent finite-control overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` lifting
every `WithinModulusFactoringControl` solver `F` to `WithinRabinInversionControl` on
`factorToRabin F`. -/
theorem exists_withinRabinInversionControl_factorToRabin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        WithinModulusFactoringControl n B F →
        WithinRabinInversionControl n
          (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B))
          (factorToRabin F) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      encModulusChallengeInput (encProd encUnary encNat) := by fun_prop
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_withinControlProfile_prepare hprep
  have _ : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ => crtSqrt z.1.2.2 z.2.1 z.2.2)
      (encProd encModulusChallengeInput (encProd encNat encNat)) encNat :=
    computableInPolyTime_crtSqrt (by fun_prop) (by fun_prop) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
        if 1 < z.2.1 ∧ 1 < z.2.2 ∧ z.2.1 * z.2.2 = z.1.2.1 then
          crtSqrt z.1.2.2 z.2.1 z.2.2
        else 0)
      (encProd encModulusChallengeInput (encProd encNat encNat)) encNat := by
    realize_ppt
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_withinControlProfile_wrap (ComputableInPolyTime.id' (encIn := encModulusChallengeInput))
      hpost
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B F hF => ?_⟩
  refine (h2 n _ _ (h1 n B (fun p => F p.1 p.2) hF)).congr fun x => ?_
  simp only [factorToRabin, ProbComp.eval_bind, ProbComp.eval_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (ProbComp.eval (F x.1 x.2.1))) (funext fun a => ?_)
  dsimp only [Function.comp_def]
  split_ifs <;> simp only [ProbComp.eval_pure]

/-- Adversary-independent finite-control overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃,
d₃)` lifting every `WithinRabinInversionControl` inverter `A` to `WithinModulusFactoringControl`
on `rabinToFactor A`. -/
theorem exists_withinFactoringControl_rabinToFactor :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → ℕ × ℕ → ProbComp ℕ),
        WithinRabinInversionControl n B A →
        WithinModulusFactoringControl n
          (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B)))
          (rabinToFactor A) := by
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2.bits.length)
      (encProd encUnary encNat) encUnary := by fun_prop
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × List Bool =>
        (z.1.1, (z.1.2, rabinEval z.1.2 (ofBits z.2))))
      (encProd (encProd encUnary encNat) encBits) encModulusChallengeInput := by
    have _ : ComputableInPolyTime
        (fun z : (ℕ × ℕ) × List Bool => rabinEval z.1.2 (ofBits z.2))
        (encProd (encProd encUnary encNat) encBits) encNat :=
      computableInPolyTime_rabinEval (by fun_prop) (by fun_prop)
    fun_prop
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_withinControlProfile_prepare hprep
  have hpost : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × List Bool) × ℕ =>
        let x := ofBits w.1.2
        let N := w.1.1.2
        let g0 := Nat.gcd x N
        if 1 < g0 ∧ g0 < N then rabinFactorPair x N else rabinFactorPair (x + w.2) N)
      (encProd (encProd (encProd encUnary encNat) encBits) encNat) (encProd encNat encNat) := by
    realize_ppt [rabinFactorPair]
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_withinControlProfile_wrap
      (ComputableInPolyTime.id' (encIn := encProd (encProd encUnary encNat) encBits)) hpost
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_withinControlProfile_samplePrepare hlen.sampleList
      (ComputableInPolyTime.id' (encIn := encProd (encProd encUnary encNat) encBits))
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n B A hA => ?_⟩
  refine (h1 n _ _ (h2 n _ _ (h3 n B (fun x => A x.1 x.2) hA))).congr fun p => ?_
  simp only [rabinToFactor, ProbComp.eval_bind, ProbComp.eval_map]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  by_cases hg : 1 < Nat.gcd (ofBits r) p.2 ∧ Nat.gcd (ofBits r) p.2 < p.2
  · rw [ite_eq_left hg, ProbComp.eval_pure]
    simp only [hg, true_and, ↓reduceIte, ← PMF.bind_pure_comp]
    exact PMF.bind_const _ _
  · rw [ite_eq_right hg, ProbComp.eval_bind]
    simp only [hg, ↓reduceIte, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- Concrete factoring security from concrete `WithinRabinInversionControl` security bounds
(factor-`1` / no multiplicative loss; universal overhead constants hoisted ahead of `gen` and `ε`).
-/
theorem factoring_succWithin_of_rabinControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε →
        Game.SuccWithin (factoringGame gen) WithinModulusFactoringControl fun n B =>
          ε n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hwrap⟩ :=
    exists_withinRabinInversionControl_factorToRabin
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun gen ε hRab n B F hF =>
    (succProbability_factoringGame_le gen F n).trans
      (hRab n _ (factorToRabin F) (hwrap n B F hF))⟩

/-- Concrete Rabin inversion security from concrete `WithinModulusFactoringControl` security bounds
(constant factor-`3` loss; universal overhead constants hoisted ahead of `gen` and `ε`). -/
theorem rabinInversion_succWithin_of_factoringControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (factoringGame gen) WithinModulusFactoringControl ε →
        Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl fun n B =>
          3 * ε n (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₃ s₃ c₃ d₃ B))) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hwrap⟩ := exists_withinFactoringControl_rabinToFactor
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun gen ε hFac n B A hA =>
    (succProbability_rabinInversionGame_le gen A n).trans
      (mul_le_mul_of_nonneg_left (hFac n _ (rabinToFactor A) (hwrap n B A hA)) (by positivity))⟩

/-- Concrete factoring security for `BlumGen` from concrete `WithinQRControl` bounds on a
matching `ModulusDesc` setup (`1`-to-`1`; universal overhead constants hoisted ahead of `setup`,
`gen`, and `ε`). -/
theorem factoring_succWithin_of_qrControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ {setup : ℕ → PMF ModulusDesc} (gen : BlumGen),
        (∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup)
            WithinQRControl ε →
          Game.SuccWithin (factoringGame gen) WithinModulusFactoringControl fun n B =>
            ε n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmodSucc⟩ :=
    modulusFactoring_succWithin_of_qrControlWithin
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun {setup} gen hmod ε hQR n B F hF => ?_⟩
  have hgen : (fun k => (setup k).map ModulusDesc.modulus) =
      fun k => (gen k).map BlumDesc.modulus := funext hmod
  rw [factoringGame_eq_modulusFactoringGame, ← hgen]
  exact hmodSucc setup hQR n B F hF

/-- Concrete Rabin inversion security from concrete `WithinQRControl` bounds on a matching
`ModulusDesc` setup (constant `3 * ε` composition; universal overhead constants hoisted ahead of
`setup`, `gen`, and `ε`). -/
theorem rabinInversion_succWithin_of_qrControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ k₃ s₃ c₃ d₃ k₄ s₄ c₄ d₄ k₅ s₅ c₅ d₅ : ℕ,
      1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧ 1 ≤ c₄ ∧ 1 ≤ d₄ ∧ 1 ≤ c₅ ∧ 1 ≤ d₅ ∧
      ∀ {setup : ℕ → PMF ModulusDesc} (gen : BlumGen),
        (∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup)
            WithinQRControl ε →
          Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl fun n B =>
            3 * ε n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁
              (samplePrepareControlProfile k₃ s₃ c₃ d₃
                (wrapControlProfile k₄ s₄ c₄ d₄ (prepareControlProfile k₅ s₅ c₅ d₅ B))))) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hFac⟩ :=
    factoring_succWithin_of_qrControlWithin
  obtain ⟨k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅,
    hc₃, hd₃, hc₄, hd₄, hc₅, hd₅, hRab⟩ := rabinInversion_succWithin_of_factoringControlWithin
  exact ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, k₃, s₃, c₃, d₃, k₄, s₄, c₄, d₄, k₅, s₅, c₅, d₅,
    hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, hc₄, hd₄, hc₅, hd₅, fun {setup} gen hmod ε hQR =>
    hRab gen (hFac gen hmod hQR)⟩

/-! ### 2. Baseline guessing floor and weak-modulus breaks -/

/-- Constant `1`-returning uniform strict-PPT Rabin inverter: succeeds whenever the challenge
equals `1 mod N` (in particular on both `1` and `N - 1 mod N` preimages). -/
@[expose] def rabinTrivialOneInverter : ℕ → ℕ × ℕ → ProbComp ℕ :=
  fun _ _ => pure 1

/-- `rabinTrivialOneInverter` is uniformly strict PPT. -/
theorem isPPTOn_rabinTrivialOneInverter :
    IsPPTOn encModulusChallengeInput encNat fun input =>
      rabinTrivialOneInverter input.1 input.2 := by
  realize_ppt [rabinTrivialOneInverter]

/-- Whenever every Blum modulus in `(gen n).support` satisfies `desc.modulus ≤ M`,
`rabinTrivialOneInverter` inverts `rabinInversionGame gen` at `n` with probability at least
`(M : ℝ≥0)⁻¹` (note `(gen n).support_nonempty` forces `21 ≤ M`). -/
theorem succProbability_rabinInversionGame_trivialOne_ge (gen : BlumGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (rabinInversionGame gen rabinTrivialOneInverter n) := by
  obtain ⟨d₀, hd₀⟩ := (gen n).support_nonempty
  have hMpos : 21 ≤ M := d₀.twentyOne_le_modulus.trans (hle d₀ hd₀)
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast]
  simp only [rabinInversionGame, rabinTrivialOneInverter, Bind.bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_apply, PMF.monad_pure_eq_pure, PMF.pure_apply,
    eq_comm (a := true), decide_eq_true_eq, ite_mul, one_mul, zero_mul, tsum_ite_eq]
  refine Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc => ?_
  set N := desc.modulus; set L := 2 * N.bits.length
  have hN21 := desc.twentyOne_le_modulus
  have hq : 1 ≤ 2 ^ L / N := le_trans (by omega) (le_two_pow_two_mul_bits_length_div N (by omega))
  have hmul : 2 ^ L ≤ 2 * (2 ^ L / N) * N := by
    have := Nat.lt_div_mul_add (a := 2 ^ L) (by omega : 0 < N); nlinarith
  have hsum_eq : (∑' r : List Bool, BitString.uniformList L r *
      if 1 ^ 2 % N = rabinEval N (ofBits r) then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter fun x : Fin (2 ^ L) =>
        1 ^ 2 % N = rabinEval N x.val).card : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
    rw [show (∑' r : List Bool, BitString.uniformList L r *
          if 1 ^ 2 % N = rabinEval N (ofBits r) then (1 : ℝ≥0∞) else 0) =
        ((BitString.uniformList L).map fun r =>
          decide (1 ^ 2 % N = rabinEval N (ofBits r))) true from by
        rw [PMF.map_apply]; exact tsum_congr fun r => by split_ifs <;> simp_all [eq_comm],
      BitString.uniformList_map_apply]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    refine congrArg (· / _) (congrArg Nat.cast <| Finset.card_bij
      (fun f _ => BitString.equivFin L f)
      (fun f hf => by simpa [← ofBits_ofFn] using hf)
      (fun _ _ _ _ h => (BitString.equivFin L).injective h)
      (fun x hx => ⟨(BitString.equivFin L).symm x, by simpa [ofBits_ofFn] using hx, by simp⟩))
  have hclass : ∀ r, r ^ 2 % N = 1 ^ 2 % N →
      Finset.univ.filter (fun x : Fin (2 ^ L) => x.val % N = r) ⊆
        Finset.univ.filter (fun x : Fin (2 ^ L) => 1 ^ 2 % N = rabinEval N x.val) :=
    fun r hr x hx => by
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by simp only [rabinEval]; rw [← hr, Nat.pow_mod x.val, hx.2]⟩
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin (2 ^ L) => x.val % N = 1)
      (Finset.univ.filter fun x : Fin (2 ^ L) => x.val % N = N - 1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hm1 : (N - 1) ^ 2 % N = 1 ^ 2 % N := by
    have : Fact (1 < N) := ⟨by omega⟩
    change (N - 1) ^ 2 ≡ 1 ^ 2 [MOD N]
    simp [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub (by omega : 1 ≤ N)]
  have hcard : 2 * (2 ^ L / N) ≤
      (Finset.univ.filter fun x : Fin (2 ^ L) => 1 ^ 2 % N = rabinEval N x.val).card := by
    finset_card [hclass 1 rfl, hclass (N - 1) hm1,
      le_card_residueClass (L := L) (by omega : 1 < N),
      le_card_residueClass (L := L) (by omega : N - 1 < N)]
  rw [hsum_eq]
  calc (M : ℝ≥0∞)⁻¹ ≤ (N : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))
    _ ≤ ((2 * (2 ^ L / N) : ℕ) : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
          ← Nat.cast_mul]
        exact Nat.cast_le.mpr (hmul.trans_eq (mul_comm _ _))
    _ ≤ ((Finset.univ.filter fun x : Fin (2 ^ L) =>
          1 ^ 2 % N = rabinEval N x.val).card : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by gcongr

/-- **Concrete `WithinRabinInversionControl` refutation:** there exists a polynomially bounded
`ControlProfile` `B` admitting `rabinTrivialOneInverter` at every security parameter that refutes
any `Game.SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` whenever all supported moduli at `n` are
bounded by `M`. -/
theorem not_rabinInversion_succWithin_of_modulus_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B rabinTrivialOneInverter) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_rabinTrivialOneInverter
  refine ⟨B, hB, hw, fun gen ε n M hle hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_rabinInversionGame_trivialOne_ge gen n M hle)

/-- **Asymptotic small-modulus refutation of `RabinOneWay`:** if every modulus in `(gen n).support`
is eventually at most `M n` and `n ↦ (M n : ℝ≥0)⁻¹` is non-negligible, then
`rabinTrivialOneInverter` breaks `RabinOneWay gen`. -/
theorem not_rabinOneWay_of_nonnegl_modulus_inv {gen : BlumGen} {M : ℕ → ℕ}
    (hle : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.modulus ≤ M n)
    (hnonneg : ¬ Negligible fun n => (M n : ℝ≥0)⁻¹) :
    ¬ RabinOneWay gen := fun h => by
  refine hnonneg fun d => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h _ isPPTOn_rabinTrivialOneInverter d) (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle] with n hn
  exact mul_le_mul_of_nonneg_left
    (succProbability_rabinInversionGame_trivialOne_ge gen n (M n) hn) (by positivity)

private theorem exists_rabinControlRefutation_of_factoring (F : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun p => F p.1 p.2) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin F)) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) {c : ℝ≥0},
        c ≤ Game.succProbability (factoringGame gen F n) →
        ε n B < c →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn hF
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hwrap⟩ :=
    exists_withinRabinInversionControl_factorToRabin
  refine ⟨wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B₀),
    polynomiallyBounded_wrapSteps (polynomiallyBounded_prepareSteps hB₀),
    fun m => hwrap m B₀ F (hw₀ m), fun gen ε n c hc hε => ?_⟩
  refine Game.SuccWithin.not_of_lt n _ (factorToRabin F) (hwrap n B₀ F (hw₀ n)) ?_
  exact lt_of_lt_of_le hε (hc.trans (succProbability_factoringGame_le gen F n))

/-- **Shared-factor refutation of concrete `WithinRabinInversionControl` security:** lifts
`knownCompanionGcdAdversary M₀` through `factorToRabin` when `M₀` is polytime computable (`B`
depends only on `M₀`, independent of `gen`, `ε`, `n`, and `S`). -/
theorem not_rabinControlWithin_of_sharedFactor {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin (knownCompanionGcdAdversary M₀))) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, SharesFactorWith (M₀ n) N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    (knownCompanionGcdAdversary M₀) (isPPTOn_knownCompanionGcdAdversary hM)
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) M₀ n S hS

/-- **Fermat close-factor refutation of concrete `WithinRabinInversionControl` security:** lifts
`fermatFactorAdversary` through `factorToRabin` (`B` is universal, independent of `gen`, `ε`, `n`,
and `S`). -/
theorem not_rabinControlWithin_of_closeFactors :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin fermatFactorAdversary)) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, HasCloseFactors N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    fermatFactorAdversary isPPTOn_fermatFactorAdversary
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) n S hS

/-- **Linear-relation Fermat refutation of concrete `WithinRabinInversionControl` security:** lifts
`fermatFactorLinearAdversary a b` through `factorToRabin` (`B` depends only on `(a, b)`,
independent of `gen`, `ε`, `n`, and `S`). -/
theorem not_rabinControlWithin_of_linearCloseFactors (a b : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B
        (factorToRabin (fermatFactorLinearAdversary a b))) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, HasLinearCloseFactors a b N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    (fermatFactorLinearAdversary a b) (isPPTOn_fermatFactorLinearAdversary a b)
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) a b n S hS

end Cslib.Crypto

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Computational.Factoring.Concrete
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Finite-Control Concrete Bounds and Factoring Break for Quadratic Residuosity

Shared finite-control concrete predicate `WithinQRControl`, asymptotic recovery
`quadraticResiduosityHard_of_controlWithin`, and factoring-oracle refutation
`not_quadraticResiduosityHard_of_factoringOracle` over `Cslib.Crypto.qrRealGame` and
`Cslib.Crypto.qrIdealGame`.

## Main definitions

* `Cslib.Crypto.WithinQRControl`: finite-control `ControlTime.ControlProfile` admissibility
  predicate for quadratic-residuosity distinguishers on `encQRInput`.

## Main results

* `Cslib.Crypto.quadraticResiduosityHard_of_controlWithin`: asymptotic recovery of uniform
  strict-PPT `QuadraticResiduosityHard` from finite-control `WithinQRControl` bounds that are
  negligible for every polynomially bounded step profile.
* `Cslib.Crypto.exists_withinQRControl_factorToQR`: adversary-independent finite-control
  lifting of `factorToQR` from `WithinModulusFactoringControl` to `WithinQRControl`.
* `Cslib.Crypto.modulusFactoring_succWithin_of_qrControlWithin`: concrete finite-control
  `modulusFactoringGame` security transfer from `WithinQRControl` bounds over
  `(setup n).map ModulusDesc.modulus` (`1`-to-`1`).
* `Cslib.Crypto.not_quadraticResiduosityHard_of_factoringOracle`: any polynomial-time factoring
  oracle yielding nontrivial factorizations across `(setup n).support` refutes
  `QuadraticResiduosityHard setup` (via `QuadraticResiduosityHard.modulusFactoringHard` and
  `succProbability_modulusFactoringGame_pure_eq_one`, without requiring Blum primes or prime
  bit-length bounds).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- A quadratic-residuosity distinguisher runs within the finite-control profile `B`
(`B.tapes`, `B.states`, `B.profile`) on encoded inputs `encQRInput (n, N, y)`. -/
abbrev WithinQRControl (n : ℕ) (B : ControlProfile)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) : Prop :=
  WithinControlProfile encQRInput encBool n B fun x => distinguisher x.1 x.2

/-- Recover uniform strict-PPT `QuadraticResiduosityHard` from finite-control concrete
`WithinQRControl` bounds that are negligible for every polynomially bounded step profile
(`#11120`). -/
theorem quadraticResiduosityHard_of_controlWithin {setup : ℕ → PMF ModulusDesc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup)
      WithinQRControl ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    QuadraticResiduosityHard setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hQR n b D (hw n)

/-- Any polynomial-time factoring oracle returning nontrivial factors of `d.p * d.q` across
`(setup n).support` refutes `QuadraticResiduosityHard setup`. -/
theorem not_quadraticResiduosityHard_of_factoringOracle {setup : ℕ → PMF ModulusDesc}
    {factorN : ℕ → ℕ × ℕ}
    (hfacPoly : ComputableInPolyTime factorN encNat (encProd encNat encNat))
    (hfac : ∀ n, ∀ d ∈ (setup n).support,
      1 < (factorN (d.p * d.q)).1 ∧ 1 < (factorN (d.p * d.q)).2 ∧
        (factorN (d.p * d.q)).1 * (factorN (d.p * d.q)).2 = d.p * d.q) :
    ¬ QuadraticResiduosityHard setup := by
  intro hQR
  refine not_negligible_const (c := 1) one_ne_zero ?_
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input => (pure (factorN input.2) : ProbComp (ℕ × ℕ))) :=
    (hfacPoly.comp (.snd _ _)).isPPTOn
  refine (hQR.modulusFactoringHard (fun _ N => pure (factorN N)) hF).congr fun n => ?_
  refine succProbability_modulusFactoringGame_pure_eq_one _ (fun _ N => factorN N) n ?_
  intro N hN
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, hd, rfl⟩ := hN
  exact hfac n d hd

/-- Adversary-independent finite-control overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` lifting
every `WithinModulusFactoringControl` solver `F` to `WithinQRControl` on `factorToQR F`. -/
theorem exists_withinQRControl_factorToQR :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        WithinModulusFactoringControl n B F →
        WithinQRControl n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B))
          (factorToQR F) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      encQRInput (encProd encUnary encNat) := by fun_prop
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_withinControlProfile_prepare hprep
  have hpost : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ => qrEulerTest z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      (encProd encQRInput (encProd encNat encNat)) encBool :=
    computableInPolyTime_qrEulerTest (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ :=
    exists_withinControlProfile_wrap (ComputableInPolyTime.id' (encIn := encQRInput)) hpost
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B F hF => ?_⟩
  exact (h2 n _ _ (h1 n B (fun p => F p.1 p.2) hF)).congr fun x => by
    simp only [factorToQR, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rfl

/-- Concrete finite-control `modulusFactoringGame` security from concrete `WithinQRControl` bounds
over `(setup n).map ModulusDesc.modulus` (`1`-to-`1`; universal overhead constants hoisted ahead
of `setup` and `ε`). -/
theorem modulusFactoring_succWithin_of_qrControlWithin :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (setup : ℕ → PMF ModulusDesc) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) WithinQRControl ε →
        Game.SuccWithin (modulusFactoringGame fun k => (setup k).map ModulusDesc.modulus)
          WithinModulusFactoringControl fun n B =>
            ε n (wrapControlProfile k₂ s₂ c₂ d₂ (prepareControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hwrap⟩ :=
    exists_withinQRControl_factorToQR
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun setup ε hQR n B F hF => ?_⟩
  rw [← advantage_qrGame_factorToQR setup F n]
  exact hQR n _ (factorToQR F) (hwrap n B F hF)

end Cslib.Crypto

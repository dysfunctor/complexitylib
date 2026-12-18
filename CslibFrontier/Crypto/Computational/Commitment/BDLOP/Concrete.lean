/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Binding
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Hiding
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.Module.Concrete
public import CslibFrontier.Crypto.Computational.SIS.Hermite.Concrete
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Crypto.Computational.LWE.Module.ControlUpTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Security and Parameter Breaks for BDLOP

Provides finite-control concrete reductions, asymptotic recovery, and concrete
parameter-degeneration breaks for the systematic BDLOP commitment scheme of
`CslibFrontier/Crypto/Computational/Commitment/BDLOP/Binding.lean` and
`CslibFrontier/Crypto/Computational/Commitment/BDLOP/Hiding.lean`, building on
`WithinHermiteModuleSISControl` from
`CslibFrontier/Crypto/Computational/SIS/Hermite/Concrete.lean`:

* **Finite-control BDLOP binding (`WithinBDLOPBindingControl`,
  `exists_withinControl_bdlopBindingToHermiteSIS`, `bdlopBindingControlWithin_of_hermiteSIS`,
  `bdlopBinding_of_controlWithin`)**: tracks fixed adversary-, `κ`-, `β_f`-, and
  `β_r`-independent `ControlProfile` composition overheads (`samplePrepareControlProfile` around
  `wrapControlProfile`) for `bdlopBindingToHermiteSIS`, transfers `WithinHermiteModuleSISControl`
  bounds into `Game.SuccWithin` for `bdlopBindingExperiment`, and recovers asymptotic PPT binding
  security.
* **Finite-control BDLOP hiding (`bdlop_hiding_ensemble_advantage_le_moduleLWE`,
  `bdlopHidingControlWithin_uniform_of_moduleLWE`, `bdlopHidingControlWithin_of_moduleLWE`,
  `bdlop_hiding_indistinguishable_uniform_of_controlWithin`,
  `bdlop_hiding_indistinguishable_of_controlWithin`)**: lifts `BDLOP.bdlopHidingWordProc` to
  uniform `samplePrepareControlProfile` overheads (independent of `r₁Law, r₂Law, r₃Law, ε`),
  transfers `WithinModuleLWEControl` concrete bounds to `WithinDistinguisherControl` hiding for
  both single commitments and message pairs, and recovers asymptotic hiding.
* **Parameter-degeneration breaks**:
  - `bdlopSystematicKeyBindingAdversary`: uniform strict-PPT binding breaker winning
    `bdlopBindingExperiment` with probability `1` whenever `0 < l κ`, `0 < d κ`, `2 ≤ q κ`,
    `1 ≤ β_f κ`, `1 ≤ β_r κ`, and `(0 < n_b κ → q κ / 2 ≤ β_r κ)` (covering both `n_b = 0` and
    insufficient modulus `q / 2 ≤ β_r`).
  - `bdlopT2ZeroDistinguisher`: uniform strict-PPT distinguisher breaking BDLOP hiding with
    advantage `1 - (q κ : ℝ≥0)⁻¹` when `0 < l κ`, `0 < d κ`, `r₂ = 0`, `(k_s = 0 ∨ r₃ = 0)`, and
    `m κ 0 0 = 0` (and `1` between `m₀ κ 0 0 = 0` and `m₁ κ 0 0 ≠ 0`), regardless of `r₁`.
  - `bdlopParityAtOneDistinguisher`: uniform strict-PPT even-modulus parity-at-`1` distinguisher
    achieving exact advantage `1 / 4` when `k_s = 1`, `r₂ = 0`, `m = 0`, `0 < l κ`, `0 < d κ`, and
    `2 ∣ q κ`, even with arbitrary `r₁` and `r₃`.

## Scope

* All concrete reductions, finite-control wrappers, and parameter-degeneration breaks in this module
  are original library formalization infrastructure.
* Binding uses systematic BDLOP keys (`bdlopSystematicKey`, `bdlopSystematicKeyLaw`), matching
  `BDLOP.Binding`; `bdlopBinding_of_controlWithin` assumes concrete `WithinHermiteModuleSISControl`
  (not asymptotic uniform `ModuleSIS`).
* Hiding is standard-model, single-challenge, and for fixed (non-adaptive) poly-time message(s),
  using the modular-sampled word bridge `BDLOP.bdlopHidingWordProc` with `A₁₁` sampling precision
  fixed to `κ` (`2 * (n_b * l * d) / 2 ^ κ` slack; `4 * (n_b * l * d) / 2 ^ κ` for message pairs).
* The breaks give exact attacker success probabilities and advantages in degenerate parameter
  regimes; they do not establish tightness of the `2 * d * β_f * β_r` binding bound or the
  factor-`2` and sampling-slack constants in the hiding reductions.

## Main definitions

* `Cslib.Crypto.WithinBDLOPBindingControl`: finite-control admissibility predicate for systematic
  BDLOP binding adversaries.
* `Cslib.Crypto.bdlopHidingWordDistinguisher`: certified word-level Module-LWE distinguisher
  wrapping `BDLOP.bdlopHidingWordProc`.
* `Cslib.Crypto.bdlopSystematicKeyBindingAdversary`: uniform strict-PPT systematic-key BDLOP
  binding breaker.
* `Cslib.Crypto.bdlopT2ZeroDistinguisher`, `Cslib.Crypto.bdlopParityAtOneDistinguisher`: uniform
  strict-PPT hiding distinguishers for degenerate randomness and even-modulus unmasked commitments.

## Main results

* `Cslib.Crypto.exists_withinControl_bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlopBindingControlWithin_of_hermiteSIS`,
  `Cslib.Crypto.bdlopBinding_of_controlWithin`: concrete finite-control binding reductions and
  asymptotic recovery.
* `Cslib.Crypto.isPPT_bdlopHidingWordDistinguisher`,
  `Cslib.Crypto.exists_withinControl_bdlopHidingWordDistinguisher`,
  `Cslib.Crypto.bdlop_hiding_ensemble_advantage_le_moduleLWE`,
  `Cslib.Crypto.bdlopHidingControlWithin_uniform_of_moduleLWE`,
  `Cslib.Crypto.bdlopHidingControlWithin_of_moduleLWE`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_uniform_of_controlWithin`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_of_controlWithin`: concrete finite-control hiding
  reductions and asymptotic recovery.
* `Cslib.Crypto.succProbability_bdlopBindingExperiment_systematicBreak`,
  `Cslib.Crypto.not_bdlopBindingControlWithin_of_systematicBreak`,
  `Cslib.Crypto.not_bdlopBinding_of_systematicBreak`: concrete and asymptotic binding refutations.
* `Cslib.Crypto.advantage_bdlopT2ZeroDistinguisher_eq`,
  `Cslib.Crypto.advantage_bdlopT2ZeroDistinguisher_pair_eq_one`,
  `Cslib.Crypto.not_bdlopHidingControlWithin_of_zeroHidingRand`,
  `Cslib.Crypto.not_bdlopHiding_indistinguishable_of_zeroHidingRand`,
  `Cslib.Crypto.not_bdlopHiding_pair_indistinguishable_of_zeroHidingRand`,
  `Cslib.Crypto.advantage_bdlopParityAtOneDistinguisher_eq_quarter`,
  `Cslib.Crypto.not_bdlopHidingControlWithin_of_evenMod_zeroR2`,
  `Cslib.Crypto.not_bdlopHiding_indistinguishable_of_evenMod_zeroR2`: exact advantage formulas and
  concrete/asymptotic hiding refutations.

## References

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [L. Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*][DucasEtAl2018],
  TCHES 2018.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped _root_.Matrix ENNReal NNReal

/-! ### Section 1: Finite-Control BDLOP Binding -/

section ConcreteBinding

/-- Finite-control admissibility predicate for `BDLOPBindingAdversary n_b l k_s d q` over
`BDLOPBindingInput.encInput`. -/
abbrev WithinBDLOPBindingControl (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (_κ : ℕ) (B : ControlProfile) (𝒜 : BDLOPBindingAdversary n_b l k_s d q) : Prop :=
  WithinControlProfile (BDLOPBindingInput.encInput n_b l k_s d q) encBits _κ B fun x =>
    encodeBDLOPBindingOutput <$> 𝒜 x.secParam x.key

/-- Explicit finite-control overhead witness for `bdlopBindingToHermiteSIS`: fixed overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `β_f`, `β_r`, `κ`, `B`, and `𝒜` lift any
`WithinBDLOPBindingControl` adversary to `WithinHermiteModuleSISControl` at
`samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B)`. -/
theorem exists_withinControl_bdlopBindingToHermiteSIS
    (n_b l k_s d q prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (β_f β_r : ℕ → ℕ) (κ : ℕ) (B : ControlProfile)
        (𝒜 : BDLOPBindingAdversary n_b l k_s d q),
        WithinBDLOPBindingControl n_b l k_s d q κ B 𝒜 →
        WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq) κ
          (samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B))
          (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜) := by
  let M₀ := bdlopSISParams n_b l k_s d q (fun _ => 0) (fun _ => 0) hq
  let samp : M₀.Input → ProbComp (BDLOPBindingInput n_b l k_s d q) := fun x => do
    let A₂_right ← sampleModMatrix (l x.secParam) (k_s x.secParam) (d x.secParam)
      ((q x.secParam).size + prec x.secParam) (q x.secParam)
    return ⟨x.secParam, bdlopSystematicKey x.matrix A₂_right⟩
  have hsamp := isPPTOn_bdlopBindingSampleInput n_b l k_s d q (fun _ => 0) (fun _ => 0) prec hq
    hn_b hl hks hd hq_pt hprec
  have hyWords : ComputableInPolyTime
      (BDLOPBindingInput.words (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q))
      (BDLOPBindingInput.encInput n_b l k_s d q) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hySec : ComputableInPolyTime
      (fun y : BDLOPBindingInput n_b l k_s d q => y.secParam)
      (BDLOPBindingInput.encInput n_b l k_s d q) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp' hyWords
  let post : BDLOPBindingInput n_b l k_s d q × List Bool → List Bool := fun ⟨y, w⟩ =>
    BDLOP.extractBindingDiffWord (n_b y.secParam + (l y.secParam + k_s y.secParam)) (d y.secParam) w
  have hpost : ComputableInPolyTime post
      (encProd (BDLOPBindingInput.encInput n_b l k_s d q) encBits) encBits := by
    have hsecP : ComputableInPolyTime
        (fun p : BDLOPBindingInput n_b l k_s d q × List Bool => p.1.secParam)
        (encProd (BDLOPBindingInput.encInput n_b l k_s d q) encBits) encUnary :=
      hySec.comp' (ComputableInPolyTime.fst _ _)
    exact BDLOP.computableInPolyTime_extractBindingDiffWord
      (by polytime) (by polytime) (ComputableInPolyTime.snd _ _)
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrap⟩ := exists_withinControlProfile_wrap
    (ComputableInPolyTime.id' (encIn := BDLOPBindingInput.encInput n_b l k_s d q)) hpost
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hsp⟩ := exists_withinControlProfile_samplePrepare
    (output := encBits) hsamp (ComputableInPolyTime.snd _ _)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun β_f β_r κ B 𝒜 h𝒜 => ?_⟩
  have hbase : WithinHermiteModuleSISControl M₀ κ
      (samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B))
      (bdlopBindingToHermiteSIS n_b l k_s d q prec 𝒜) := by
    refine (hsp κ _ _ (hwrap κ B _ h𝒜)).congr fun ⟨k, A₁m⟩ => ?_
    dsimp only [M₀, bdlopSISParams, samp, post, bdlopBindingToHermiteSIS] at A₁m ⊢
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm,
      Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _)
      (funext fun out => congrArg PMF.pure (BDLOP.extractBindingDiffWord_encode out)))
  rcases hbase with ⟨t, State, hfin, machine, ht, hs, hmachine⟩
  exact ⟨t, State, hfin, machine, ht, hs, fun ⟨sec, mat⟩ => hmachine ⟨sec, mat⟩⟩

/-- **Concrete finite-control BDLOP binding reduction**: with fixed overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `β_f`, `β_r`, `ε`, and `hSIS`, any concrete
`WithinHermiteModuleSISControl` bound `ε` transfers to `Game.SuccWithin` for
`bdlopBindingExperiment` with sampling slack `(l * k_s * d) / 2 ^ prec`. -/
theorem bdlopBindingControlWithin_of_hermiteSIS
    (n_b l k_s d q prec : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq_pt : ComputableInPolyTime q encUnary encNat)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (β_f β_r : ℕ → ℕ) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun (S : (bdlopSISParams n_b l k_s d q β_f β_r hq).HermiteSolver) κ =>
            ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ) (S κ)))
          (WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)) ε →
        Game.SuccWithin
          (fun 𝒜 κ => ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ)))
          (WithinBDLOPBindingControl n_b l k_s d q)
          (fun κ B =>
            ε κ (samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B)) +
              ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ prec κ) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControl_bdlopBindingToHermiteSIS n_b l k_s d q prec hq hn_b hl hks hd hq_pt
      hprec
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun β_f β_r ε hSIS κ B 𝒜 h𝒜 => ?_⟩
  refine (bdlop_binding_succProbability_le_hermiteExperiment n_b l k_s d q β_f β_r prec hq 𝒜
    κ).trans (add_le_add ?_ le_rfl)
  exact hSIS κ _ _ (hmap β_f β_r κ B 𝒜 h𝒜)

/-- **Asymptotic BDLOP binding recovery from finite-control Hermite Module-SIS**: if concrete
`WithinHermiteModuleSISControl` bounds `ε` are negligible along every polynomially bounded profile,
then every uniform strict-PPT BDLOP binding adversary has negligible success probability. -/
theorem bdlopBinding_of_controlWithin (n_b l k_s d q β_f β_r : ℕ → ℕ) (hq : ∀ κ, NeZero (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) (hq_pt : ComputableInPolyTime q encUnary encNat)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin
      (fun (S : (bdlopSISParams n_b l k_s d q β_f β_r hq).HermiteSolver) κ =>
        ProbComp.eval (ModuleSIS.hermiteExperiment (2 * d κ * β_f κ * β_r κ) (S κ)))
      (WithinHermiteModuleSISControl (bdlopSISParams n_b l k_s d q β_f β_r hq)) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ∀ 𝒜 : BDLOPBindingAdversary n_b l k_s d q, 𝒜.IsPPT → Negligible fun κ =>
      Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hconc⟩ :=
    bdlopBindingControlWithin_of_hermiteSIS n_b l k_s d q id hq
      hn_b hl hks hd hq_pt ComputableInPolyTime.id'
  have hconc' := hconc β_f β_r hSIS
  have hsampNeg : Negligible fun κ => ((l κ * k_s κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ := by negligible
  intro 𝒜 h𝒜; obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn h𝒜
  exact negligible_of_le ((hneg _ (polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_wrapSteps hB))).add hsampNeg) fun κ => hconc' κ B 𝒜 (hctrl κ)

end ConcreteBinding

/-! ### Section 2: Concrete Finite-Control BDLOP Hiding and Asymptotic Recovery -/

section ConcreteHiding

/-- Certified word-level Module-LWE distinguisher wrapping `BDLOP.bdlopHidingWordProc` around a
word distinguisher `W` for encoded BDLOP `(key, com)` samples. -/
@[expose] noncomputable def bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) (mRes : ℕ → List (List ℕ)) (W : Distinguisher) :
    ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q :=
  ModuleLWE.Distinguisher.ofWords fun κ sw =>
    BDLOP.bdlopHidingWordProc n_b l k_s d q mRes κ sw >>= W κ

/-- Finite-control overhead certificate for `bdlopHidingWordDistinguisher`: fixed reduction
overheads `(kGlue, sGlue, c, dGlue)` independent of `κ`, `B`, and `W` lift any
`WithinDistinguisherControl` distinguisher to `WithinModuleLWEControl`. -/
theorem exists_withinControl_bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary encPolyVecResidues) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (κ : ℕ) (B : ControlProfile) (W : Distinguisher),
        WithinDistinguisherControl κ B W →
        WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
          (samplePrepareControlProfile kGlue sGlue c dGlue B)
          (bdlopHidingWordDistinguisher n_b l k_s d q mRes W) := by
  let samp : ℕ × List Bool → ProbComp (List Bool) := fun p =>
    BDLOP.bdlopHidingWordProc n_b l k_s d q mRes p.1 p.2
  let prep : (ℕ × List Bool) × List Bool → ℕ × List Bool := fun ⟨p, w⟩ => (p.1, w)
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits samp :=
    (BDLOP.isPPT_bdlopHidingWordProc n_b l k_s d q mRes hn_b hl hks hd hq hm).on
  have hprep : ComputableInPolyTime prep (encProd (encProd encUnary encBits) encBits)
      (encProd encUnary encBits) := by polytime
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hctrl⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun κ B W hW => ?_⟩
  have hword : WithinDistinguisherControl κ (samplePrepareControlProfile kGlue sGlue c dGlue B)
      (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q mRes k sw >>= W k) := by
    refine (hctrl κ B (fun p => W p.1 p.2) hW).congr fun p => ?_
    simp only [samp, prep, ProbComp.eval_bind]
  exact withinModuleLWEControl_ofWords hword

/-- Uniform strict-PPT efficiency witness for `bdlopHidingWordDistinguisher`. -/
theorem isPPT_bdlopHidingWordDistinguisher
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (mRes : ℕ → List (List ℕ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mRes encUnary encPolyVecResidues)
    {W : Distinguisher} (hW : IsPPT encBool W) :
    (bdlopHidingWordDistinguisher n_b l k_s d q mRes W).IsPPT := by
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn hW.on
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, hmap⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q mRes hn_b hl hks hd hq hm
  exact isPPTOn_of_withinControlProfile (B := samplePrepareControlProfile kGlue sGlue c dGlue B)
    (polynomiallyBounded_samplePrepareSteps hB) (hmap 0 B W (hctrl 0))

private lemma advantage_bind_distinguisher_le_of_closeTo
    {left right : PMF (List Bool)} {δ : ℝ≥0}
    (hcl : CloseTo left right (δ : ℝ≥0∞)) (W : List Bool → ProbComp Bool) :
    Game.advantage (distinguishingGame left W) (distinguishingGame right W) ≤ δ := by
  simp only [distinguishingGame_eq_bind]
  exact Game.advantage_bind_le_of_closeTo hcl (fun w => ProbComp.eval (W w))

/-- **Concrete single-instance BDLOP hiding advantage bound from Module-LWE**: for any word
distinguisher `W` and security parameter `κ`, the distinguishing advantage between
`bdlopHidingEnsemble` and `bdlopUniformEnsemble` is bounded by the `ModuleLWE.advantage` of
`bdlopHidingWordDistinguisher` plus `2 * ((n_b κ * l κ * d κ) / 2 ^ κ)`. -/
theorem bdlop_hiding_ensemble_advantage_le_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (W : Distinguisher) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) ≤
      ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ))
        (bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m j)) W κ) +
        2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) := by
  let δ : ℝ≥0 := ((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ
  have h1 := advantage_bind_distinguisher_le_of_closeTo
    (bdlop_hiding_closeTo_real_at n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ)
  have h2 := advantage_bind_distinguisher_le_of_closeTo
    (bdlop_hiding_closeTo_uniform_at n_b l k_s d q m κ) (W κ)
  let D := bdlopHidingWordDistinguisher n_b l k_s d q (fun j => polyVecResidues (m j)) W
  have heqR : distinguishingGame ((ModuleLWE.realEnsemble (fun k => n_b k + l k) k_s d q r₃Law
      (fun k => bdlopCombineError (r₁Law k) (r₂Law k)) κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun k => polyVecResidues (m k)) κ sw)) (W κ) =
      ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ) := by
    have hr := ModuleLWE.distinguishingGame_realEnsemble (m := fun k => n_b k + l k) (d := k_s)
      (n := d) (q := q) r₃Law (fun k => bdlopCombineError (r₁Law k) (r₂Law k))
      (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q (fun j => polyVecResidues (m j)) k sw >>=
        W k) κ
    dsimp only [D, bdlopHidingWordDistinguisher]; rw [← hr]
    simp only [distinguishingGame_eq_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
  have heqU : distinguishingGame ((ModuleLWE.uniformEnsemble (fun k => n_b k + l k) k_s d q
      κ).bind fun sw =>
        ProbComp.eval (BDLOP.bdlopHidingWordProc n_b l k_s d q
          (fun k => polyVecResidues (m k)) κ sw)) (W κ) =
      ModuleLWE.randomGame (D κ) := by
    have hu := ModuleLWE.distinguishingGame_uniformEnsemble (m := fun k => n_b k + l k) (d := k_s)
      (n := d) (q := q) (fun k sw => BDLOP.bdlopHidingWordProc n_b l k_s d q
        (fun j => polyVecResidues (m j)) k sw >>= W k) κ
    dsimp only [D, bdlopHidingWordDistinguisher]; rw [← hu]
    simp only [distinguishingGame_eq_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
  dsimp only [polyVecResidues, polyResidues] at heqR heqU
  rw [heqR] at h1; rw [heqU] at h2
  rw [← show δ + Game.advantage
      (ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (ModuleLWE.randomGame (D κ)) + δ =
      ModuleLWE.advantage (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ) + 2 * δ by
    dsimp only [D, δ, ModuleLWE.advantage]; ring]
  game_trans [ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ),
    ModuleLWE.randomGame (D κ)] using [h1, le_rfl, h2]

/-- **Concrete finite-control BDLOP uniform hiding**: with fixed overheads
`(kGlue, sGlue, c, dGlue)` independent of `r₁Law`, `r₂Law`, `r₃Law`, `ε`, and `hlwe`, transfers any
concrete `WithinModuleLWEControl` bound `ε` to `Game.IndistinguishableWithin` between
`bdlopHidingEnsemble` and `bdlopUniformEnsemble` over `WithinDistinguisherControl`. -/
theorem bdlopHidingControlWithin_uniform_of_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => polyVecResidues (m κ)) encUnary encPolyVecResidues) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
        (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
        (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
            ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ) (W κ))
          (fun W κ => distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B) +
            2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hmap⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m k)) hn_b hl hks hd hq hm
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun r₁Law r₂Law r₃Law ε hlwe κ B W hW => ?_⟩
  exact (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m κ
    W).trans (add_le_add (hlwe κ _ _ (hmap κ B W hW)) le_rfl)

/-- **Concrete finite-control BDLOP message-pair hiding**: with shared fixed overheads
`(kGlue, sGlue, c, dGlue)` independent of `r₁Law`, `r₂Law`, `r₃Law`, `ε`, and `hlwe`, transfers any
concrete `WithinModuleLWEControl` bound `ε` to `Game.IndistinguishableWithin` between two
polynomial-time message ensembles `m₀` and `m₁`. -/
theorem bdlopHidingControlWithin_of_moduleLWE
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => polyVecResidues (m₀ κ)) encUnary encPolyVecResidues)
    (hm₁ : ComputableInPolyTime (fun κ => polyVecResidues (m₁ κ)) encUnary encPolyVecResidues) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
        (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
        (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
        {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
            ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
          (fun D κ => ModuleLWE.randomGame (D κ))
          (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε →
        Game.IndistinguishableWithin
          (fun W κ =>
            distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
          (fun W κ =>
            distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ))
          WithinDistinguisherControl
          (fun κ B => 2 * ε κ (samplePrepareControlProfile kGlue sGlue c dGlue B) +
            4 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ)) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hmap₀⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m₀ k)) hn_b hl hks hd hq hm₀
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hmap₁⟩ :=
    exists_withinControl_bdlopHidingWordDistinguisher n_b l k_s d q
      (fun k => polyVecResidues (m₁ k)) hn_b hl hks hd hq hm₁
  let kG := max k₀ k₁
  let sG := max s₀ s₁
  let cG := max c₀ c₁
  let dG := max d₀ d₁
  refine ⟨kG, sG, cG, dG, hc₀.trans (le_max_left _ _), hd₀.trans (le_max_left _ _),
    fun r₁Law r₂Law r₃Law ε hlwe κ B W hW => ?_⟩
  have hmono (k s c' d' : ℕ) (hk : k ≤ kG) (hs : s ≤ sG) (hc : c' ≤ cG) (hd' : d' ≤ dG)
      {D : ModuleLWE.Distinguisher (fun k => n_b k + l k) k_s d q}
      (hD : WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
        (samplePrepareControlProfile k s c' d' B) D) :
      WithinModuleLWEControl (fun k => n_b k + l k) k_s d q κ
        (samplePrepareControlProfile kG sG cG dG B) D :=
    hD.mono (Nat.add_le_add_left hk _) (Nat.add_le_add_left hs _) fun x => by
      dsimp only [samplePrepareControlProfile, samplePrepareSteps]
      exact seqTime_le (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd' le_rfl))
        (fun y => prepareSteps_le hc hd' (fun _ => le_rfl) y)
        (prepareSteps_mono cG dG B.profile)
        ((ModuleLWE.encInput (fun k => n_b k + l k) k_s d q x).length)
  have hW₀ := hlwe κ _ _ (hmono k₀ s₀ c₀ d₀ (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) (hmap₀ κ B W hW))
  have hW₁ := hlwe κ _ _ (hmono k₁ s₁ c₁ d₁ (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (hmap₁ κ B W hW))
  have hb₀ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ
    W).trans (add_le_add hW₀ le_rfl)
  have hb₁ := (bdlop_hiding_ensemble_advantage_le_moduleLWE n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ
    W).trans (add_le_add hW₁ le_rfl)
  calc
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ))
      ≤ Game.advantage
          (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ) (W κ))
          (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ)) +
        Game.advantage
          (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ) (W κ))
          (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ) (W κ)) :=
        Game.advantage_triangle _ _ _
    _ ≤ _ := by
        rw [Game.advantage_comm (distinguishingGame (bdlopUniformEnsemble _ _ _ _ _ κ) (W κ))]
        exact (add_le_add hb₀ hb₁).trans_eq (by ring)

/-- Recover asymptotic `ComputationallyIndistinguishable` uniform BDLOP hiding directly from
finite-control `WithinModuleLWEControl` bounds. -/
theorem bdlop_hiding_indistinguishable_uniform_of_controlWithin
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => polyVecResidues (m κ)) encUnary encPolyVecResidues)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  obtain ⟨_, _, _, _, _, _, hconc⟩ :=
    bdlopHidingControlWithin_uniform_of_moduleLWE n_b l k_s d q m hn_b hl hks hd hq hm
  refine indistinguishable_of_controlWithin (hconc r₁Law r₂Law r₃Law hlwe) fun B hB => ?_
  exact (hneg _ (polynomiallyBounded_samplePrepareSteps hB)).add
    (by have : Negligible fun κ => 2 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) := by negligible
        exact this)

/-- Recover asymptotic `ComputationallyIndistinguishable` message-pair BDLOP hiding directly
from finite-control `WithinModuleLWEControl` bounds. -/
theorem bdlop_hiding_indistinguishable_of_controlWithin
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => polyVecResidues (m₀ κ)) encUnary encPolyVecResidues)
    (hm₁ : ComputableInPolyTime (fun κ => polyVecResidues (m₁ κ)) encUnary encPolyVecResidues)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hlwe : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => n_b κ + l κ) k_s d q) κ =>
        ModuleLWE.realGame (r₃Law κ) (bdlopCombineError (r₁Law κ) (r₂Law κ)) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => n_b κ + l κ) k_s d q) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    ComputationallyIndistinguishable (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) := by
  obtain ⟨_, _, _, _, _, _, hconc⟩ :=
    bdlopHidingControlWithin_of_moduleLWE n_b l k_s d q m₀ m₁ hn_b hl hks hd hq hm₀ hm₁
  refine indistinguishable_of_controlWithin (hconc r₁Law r₂Law r₃Law hlwe) fun B hB => ?_
  exact ((hneg _ (polynomiallyBounded_samplePrepareSteps hB)).const_mul 2).add
    (by have : Negligible fun κ => 4 * (((n_b κ * l κ * d κ : ℕ) : ℝ≥0) / 2 ^ κ) := by negligible
        exact this)

end ConcreteHiding

/-! ### Section 3: Parameter-Degeneration Refutations -/

section ConcreteBreaks

/-! #### 3A. Degenerate BDLOP Binding Breakers -/

/-- Explicit uniform strict-PPT BDLOP binding breaker for systematic keys when `n_b = 0` or
`q / 2 ≤ β_r`: lifts column `n_b` of `key.A₁` (rows `< n_b`) into `r₁` (`|r₁| ≤ q / 2`), sets
`r₂ = e_{n_b}` (`|r₂| ≤ 1`), and opens `⟨fun i => key.A₁ i colNb, 0⟩` to `0` and `-e₀`. -/
@[expose] def bdlopSystematicKeyBindingAdversary (n_b l k_s d q : ℕ → ℕ) :
    BDLOPBindingAdversary n_b l k_s d q := fun κ key =>
  pure <|
    if hl : 0 < l κ then
      let colNb : Fin (n_b κ + (l κ + k_s κ)) := ⟨n_b κ, by omega⟩
      let r₁ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
        if hj : j.val < n_b κ then (key.A₁ ⟨j.val, hj⟩ colNb t).valMinAbs else 0
      let r₂ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
        if j.val = n_b κ ∧ t.val = 0 then 1 else 0
      let m₁ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := 0
      let m₂ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := fun i t =>
        if i.val = 0 ∧ t.val = 0 then -1 else 0
      let fOne : Fin (d κ) → ℤ := (1 : Negacyclic ℤ (d κ)).coeffs
      ⟨⟨fun i => key.A₁ i colNb, 0⟩, ⟨fOne, r₁, m₁⟩, ⟨fOne, r₂, m₂⟩⟩
    else
      ⟨⟨0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

private def unitIntPoly (d : ℕ) : List ℤ :=
  (List.range d).map fun t => if t = 0 then 1 else 0

@[fun_prop]
private theorem computableInPolyTime_unitIntPoly {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => unitIntPoly (d x)) encIn (encList encIntBin) := by
  realize_ppt [unitIntPoly]

private def zeroIntPoly (d : ℕ) : List ℤ :=
  List.replicate d 0

@[fun_prop]
private theorem computableInPolyTime_zeroIntPoly {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => zeroIntPoly (d x)) encIn (encList encIntBin) := by
  realize_ppt [zeroIntPoly]

private def zeroNatPoly (d : ℕ) : List ℕ :=
  List.replicate d 0

@[fun_prop]
private theorem computableInPolyTime_zeroNatPoly {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => zeroNatPoly (d x)) encIn (encList encNat) := by
  realize_ppt [zeroNatPoly]

private def negOneUnitNatPoly (d q : ℕ) : List ℕ :=
  (List.range d).map fun t => if t = 0 then (q - 1) % q else 0

@[fun_prop]
private theorem computableInPolyTime_negOneUnitNatPoly {α : Type} {encIn : α ↪ List Bool}
    {d q : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => negOneUnitNatPoly (d x) (q x)) encIn (encList encNat) := by
  realize_ppt [negOneUnitNatPoly]

private def bdlopSystematicKeyBindingWord (n_b l k_s d q : ℕ) (keyWord : List Bool) : List Bool :=
  let keyPair := (Decoder.pair Decoder.bits Decoder.bits).decode keyWord
  let a₁Res := ModuleLWE.entryResidues n_b (n_b + (l + k_s)) d
    ((Decoder.list (Decoder.list Decoder.nat)).decode keyPair.1)
  if 0 < l then
    let r₁Int : List (List ℤ) := (List.range (n_b + (l + k_s))).map fun j =>
      if j < n_b then (List.range d).map fun t =>
        valMinAbsResidue q (((a₁Res.getD j []).getD n_b []).getD t 0)
      else zeroIntPoly d
    let t₁Res := (List.range n_b).map fun i => (a₁Res.getD i []).getD n_b []
    let t₂Res := List.replicate l (zeroNatPoly d)
    let comWord := encProd encPolyVecResidues encPolyVecResidues (t₁Res, t₂Res)
    let fOne : List ℤ := unitIntPoly d
    let r₂Int : List (List ℤ) := (List.range (n_b + (l + k_s))).map fun j =>
      if j = n_b then fOne else zeroIntPoly d
    let m₁Res : List (List ℕ) := List.replicate l (zeroNatPoly d)
    let m₂Res : List (List ℕ) := (List.range l).map fun i =>
      if i = 0 then negOneUnitNatPoly d q else zeroNatPoly d
    let op₁Word := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) encPolyVecResidues) (fOne, r₁Int, m₁Res)
    let op₂Word := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) encPolyVecResidues) (fOne, r₂Int, m₂Res)
    encProd encBits (encProd encBits encBits) (comWord, op₁Word, op₂Word)
  else
    let zF := zeroIntPoly d
    let zR := List.replicate (n_b + (l + k_s)) zF
    let zT₁ := List.replicate n_b (zeroNatPoly d)
    let zWord := encProd (encList encIntBin)
      (encProd (encList (encList encIntBin)) encPolyVecResidues) (zF, zR, [])
    let zCom := encProd encPolyVecResidues encPolyVecResidues (zT₁, [])
    encProd encBits (encProd encBits encBits) (zCom, zWord, zWord)

private lemma bdlopSystematicKeyBindingWord_eq (n_b l k_s d q : ℕ) [NeZero q]
    (key : BDLOPKey d q n_b l (n_b + (l + k_s))) :
    bdlopSystematicKeyBindingWord n_b l k_s d q (encodeBDLOPKey key) =
      encodeBDLOPBindingOutput
        (if hl : 0 < l then
          let colNb : Fin (n_b + (l + k_s)) := ⟨n_b, by omega⟩
          let r₁ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
            if hj : j.val < n_b then (key.A₁ ⟨j.val, hj⟩ colNb t).valMinAbs else 0
          let r₂ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
            if j.val = n_b ∧ t.val = 0 then 1 else 0
          let m₁ : Fin l → Fin d → ZMod q := 0
          let m₂ : Fin l → Fin d → ZMod q := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
          ⟨⟨fun i => key.A₁ i colNb, 0⟩,
            ⟨(1 : Negacyclic ℤ d).coeffs, r₁, m₁⟩, ⟨(1 : Negacyclic ℤ d).coeffs, r₂, m₂⟩⟩
        else ⟨⟨0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩) := by
  unfold bdlopSystematicKeyBindingWord unitIntPoly zeroIntPoly zeroNatPoly negOneUnitNatPoly
  simp only [encodeBDLOPKey, Decoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix]
  split_ifs with hl
  · have ht₁ : ((List.range n_b).map fun i =>
        ((List.ofFn fun i => polyVecResidues (key.A₁ i)).getD i []).getD n_b []) =
        List.ofFn fun i => polyResidues (key.A₁ i ⟨n_b, by omega⟩) := by
      rw [List.map_range_eq_ofFn]
      exact congrArg List.ofFn (funext fun i => by
        rw [List.getD_ofFn]; dsimp only [polyVecResidues]
        rw [List.getD_ofFn _ ⟨n_b, by omega⟩])
    have hr₁ : ((List.range (n_b + (l + k_s))).map fun j =>
        if j < n_b then (List.range d).map fun t => valMinAbsResidue q
          ((((List.ofFn fun i => polyVecResidues (key.A₁ i)).getD j []).getD n_b []).getD t 0)
        else List.replicate d 0) =
        List.ofFn fun j : Fin (n_b + (l + k_s)) => List.ofFn fun t : Fin d =>
          if hj : j.val < n_b then (key.A₁ ⟨j.val, hj⟩ ⟨n_b, by omega⟩ t).valMinAbs else 0 := by
      rw [List.map_range_eq_ofFn]
      refine congrArg List.ofFn (funext fun j => ?_)
      split_ifs with hj
      · rw [List.getD_ofFn _ ⟨j.val, hj⟩]; dsimp only [polyVecResidues]
        rw [List.getD_ofFn _ ⟨n_b, by omega⟩, List.map_range_eq_ofFn]
        exact congrArg List.ofFn (funext fun t => by
          rw [polyResidues, List.getD_ofFn _ t, valMinAbsResidue_val])
      · simp [List.ofFn_const]
    have hfOne : ((List.range d).map fun t => if t = 0 then (1 : ℤ) else 0) =
        List.ofFn (1 : Negacyclic ℤ d).coeffs := by
      rw [List.map_range_eq_ofFn]
      exact congrArg List.ofFn (funext fun t => by simp [Negacyclic.coeffs_one])
    have hr₂ : ((List.range (n_b + (l + k_s))).map fun j => if j = n_b then
        (List.range d).map fun t => if t = 0 then (1 : ℤ) else 0 else List.replicate d 0) =
        List.ofFn fun j : Fin (n_b + (l + k_s)) => List.ofFn fun t : Fin d =>
          if j.val = n_b ∧ t.val = 0 then (1 : ℤ) else 0 := by
      rw [List.map_range_eq_ofFn]
      exact congrArg List.ofFn (funext fun j => by
        split_ifs with hjn <;> simp [hjn, List.map_range_eq_ofFn, List.ofFn_const])
    have hm₂ : ((List.range l).map fun i => if i = 0 then (List.range d).map fun t =>
          if t = 0 then (q - 1) % q else 0 else List.replicate d 0) =
        List.ofFn fun i : Fin l => List.ofFn fun t : Fin d =>
          ((if i.val = 0 ∧ t.val = 0 then (-1 : ZMod q) else 0).val) := by
      rw [List.map_range_eq_ofFn]
      refine congrArg List.ofFn (funext fun i => ?_)
      split_ifs with hi0
      · rw [List.map_range_eq_ofFn]
        refine congrArg List.ofFn (funext fun t => ?_)
        simp only [hi0, true_and]
        split_ifs with ht0
        · rw [← ZMod.val_natCast q (q - 1), Nat.cast_sub (NeZero.pos q), ZMod.natCast_self,
            Nat.cast_one, zero_sub]
        · simp
      · simp [hi0, List.ofFn_const]
    rw [ht₁, hr₁, hr₂, hfOne, hm₂]
    simp only [encodeBDLOPBindingOutput, encodeBDLOPCom, encodeBDLOPRelaxedOpening,
      List.ofFn_const, Pi.zero_apply, ZMod.val_zero]
    rfl
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl; subst hl0
    simp [encodeBDLOPBindingOutput, encodeBDLOPCom, encodeBDLOPRelaxedOpening, Pi.zero_def,
      List.ofFn_const]

/-- `bdlopSystematicKeyBindingAdversary` runs in uniform strict polynomial time whenever the
parameter schedules `n_b, l, k_s, d` (unary) and `q` (binary) are poly-time. -/
theorem isPPT_bdlopSystematicKeyBindingAdversary (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) :
    (bdlopSystematicKeyBindingAdversary n_b l k_s d q).IsPPT := by
  have hwords : ComputableInPolyTime
      (BDLOPBindingInput.words (n_b := n_b) (l := l) (k_s := k_s) (d := d) (q := q))
      (BDLOPBindingInput.encInput n_b l k_s d q) (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsec : ComputableInPolyTime
      (fun x : BDLOPBindingInput n_b l k_s d q => x.secParam)
      (BDLOPBindingInput.encInput n_b l k_s d q) encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp' hwords
  have hkey : ComputableInPolyTime
      (fun x : BDLOPBindingInput n_b l k_s d q => encodeBDLOPKey x.key)
      (BDLOPBindingInput.encInput n_b l k_s d q) encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp' hwords
  have hcomp : ComputableInPolyTime
      (fun x : BDLOPBindingInput n_b l k_s d q =>
        bdlopSystematicKeyBindingWord (n_b x.secParam) (l x.secParam) (k_s x.secParam)
          (d x.secParam) (q x.secParam) (encodeBDLOPKey x.key))
      (BDLOPBindingInput.encInput n_b l k_s d q) encBits := by
    have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
    realize_ppt [bdlopSystematicKeyBindingWord]
  refine hcomp.isPPTOn.congr fun x => ?_
  rw [bdlopSystematicKeyBindingWord_eq (n_b x.secParam) (l x.secParam) (k_s x.secParam)
    (d x.secParam) (q x.secParam) x.key]
  rfl

private lemma bdlopSystematicKey_commits_eq {n_b l k_s d q : ℕ} (hl : 0 < l)
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    let key := bdlopSystematicKey A₁_right A₂_right
    let colNb : Fin (n_b + (l + k_s)) := ⟨n_b, by omega⟩
    let r₁ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if hj : j.val < n_b then (key.A₁ ⟨j.val, hj⟩ colNb t).valMinAbs else 0
    let r₂ : Fin (n_b + (l + k_s)) → Fin d → ℤ := fun j t =>
      if j.val = n_b ∧ t.val = 0 then 1 else 0
    let m₂ : Fin l → Fin d → ZMod q := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
    bdlopCommit key (fun j i => (r₁ j i : ZMod q)) 0 = ⟨fun i => key.A₁ i colNb, 0⟩ ∧
      bdlopCommit key (fun j i => (r₂ j i : ZMod q)) m₂ = ⟨fun i => key.A₁ i colNb, 0⟩ := by
  intro key colNb r₁ r₂ m₂
  have hr₁ : (fun j i => (r₁ j i : ZMod q)) =
      Fin.append (fun j => key.A₁ j colNb) (0 : Fin (l + k_s) → Fin d → ZMod q) := by
    funext j t
    induction j using Fin.addCases with
    | left j' => simp [r₁, ZMod.coe_valMinAbs]
    | right j' => simp [r₁]
  have hr₂ : (fun j i => (r₂ j i : ZMod q)) =
      fun j => if j = colNb then (1 : Negacyclic (ZMod q) d).coeffs else 0 := by
    funext j t
    by_cases hjn : j.val = n_b <;> by_cases ht0 : t.val = 0 <;>
      simp [r₂, Negacyclic.coeffs_one, Fin.ext_iff, colNb, hjn, ht0]
  have hr₁A₂ : moduleSISMap key.A₂ (fun j i => (r₁ j i : ZMod q)) = 0 := by
    rw [hr₁]
    funext i
    simp [moduleSISMap, Fin.sum_univ_add, key, bdlopSystematicKey]
  have hr₂A₁ : moduleSISMap key.A₁ (fun j i => (r₂ j i : ZMod q)) = fun i => key.A₁ i colNb := by
    rw [hr₂]
    funext i
    rw [moduleSISMap, Finset.sum_eq_single colNb _ (by simp)]
    · simp [Negacyclic.negacyclicMul_one]
    · intro j _ hj
      simp [hj, negacyclicMul_zero]
  have hr₂A₂ : moduleSISMap key.A₂ (fun j i => (r₂ j i : ZMod q)) + m₂ = 0 := by
    rw [hr₂]
    funext i t
    simp only [Pi.add_apply, Pi.zero_apply, moduleSISMap]
    rw [Finset.sum_eq_single colNb _ (by simp)]
    · have hcol : colNb = Fin.natAdd n_b (Fin.castAdd k_s ⟨0, hl⟩) := by
        ext
        rfl
      simp only [↓reduceIte, Negacyclic.negacyclicMul_one]
      rw [hcol]
      simp only [key, bdlopSystematicKey, Fin.append_right, Fin.append_left]
      by_cases hi0 : i.val = 0 <;> by_cases ht0 : t.val = 0
      · simp [show (⟨0, hl⟩ : Fin l) = i from Fin.ext hi0.symm, hi0, ht0, m₂]
      · simp [show (⟨0, hl⟩ : Fin l) = i from Fin.ext hi0.symm, hi0, ht0, m₂]
      · simp [show (⟨0, hl⟩ : Fin l) ≠ i from fun h => hi0 (congrArg Fin.val h).symm, hi0, m₂]
      · simp [show (⟨0, hl⟩ : Fin l) ≠ i from fun h => hi0 (congrArg Fin.val h).symm, hi0, m₂]
    · intro j _ hj
      simp [hj, negacyclicMul_zero]
  refine ⟨BDLOPCommitment.ext ?_ ?_, BDLOPCommitment.ext hr₂A₁ hr₂A₂⟩
  · change moduleSISMap (ModuleSIS.hermiteMatrix A₁_right) (fun j i => (r₁ j i : ZMod q)) = _
    rw [hr₁, ModuleSIS.moduleSISMap_hermiteMatrix, moduleSISMap_zero, add_zero]
  · simp [bdlopCommit, hr₁A₂]

/-- **Probability-`1` systematic-key BDLOP binding break**: whenever `0 < l κ`, `0 < d κ`,
`2 ≤ q κ`, `1 ≤ β_f κ`, `1 ≤ β_r κ`, and `(0 < n_b κ → q κ / 2 ≤ β_r κ)`,
`bdlopSystematicKeyBindingAdversary` wins `bdlopBindingExperiment` with probability `1`. -/
theorem succProbability_bdlopBindingExperiment_systematicBreak
    (n_b l k_s d q β_f β_r : ℕ → ℕ) (κ : ℕ) [NeZero (q κ)]
    (hl : 0 < l κ) (hd : 0 < d κ) (hq2 : 2 ≤ q κ) (hbf : 1 ≤ β_f κ) (hbr : 1 ≤ β_r κ)
    (hslk : 0 < n_b κ → q κ / 2 ≤ β_r κ) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ)
      (bdlopSystematicKeyBindingAdversary n_b l k_s d q κ))) = 1 := by
  unfold bdlopBindingExperiment
  simp only [bdlopSystematicKeyBindingAdversary, hl, ↓reduceDIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun A₁_right _ =>
    Game.succProbability_bind_eq_of_support _ fun A₂_right _ =>
      Game.succProbability_eq_one_iff.mpr ?_
  let key := bdlopSystematicKey A₁_right A₂_right
  let r₁ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
    if hj : j.val < n_b κ then (key.A₁ ⟨j.val, hj⟩ ⟨n_b κ, by omega⟩ t).valMinAbs else 0
  let r₂ : Fin (n_b κ + (l κ + k_s κ)) → Fin (d κ) → ℤ := fun j t =>
    if j.val = n_b κ ∧ t.val = 0 then 1 else 0
  let m₂ : Fin (l κ) → Fin (d κ) → ZMod (q κ) := fun i t => if i.val = 0 ∧ t.val = 0 then -1 else 0
  obtain ⟨hc₁, hc₂⟩ := bdlopSystematicKey_commits_eq hl A₁_right A₂_right
  have hr₁_bd : ∀ j i, |r₁ j i| ≤ (β_r κ : ℤ) := fun j i => by
    dsimp only [r₁]
    split_ifs with hj
    · rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ((ZMod.natAbs_valMinAbs_le _).trans (hslk (by omega)))
    · simp
  have hr₂_bd : ∀ j i, |r₂ j i| ≤ (β_r κ : ℤ) := fun j i => by
    dsimp only [r₂]; split_ifs <;> [exact Int.ofNat_le.mpr hbr; simp]
  have ho₁ : IsBDLOPRelaxedOpening key ⟨fun i => key.A₁ i ⟨n_b κ, by omega⟩, 0⟩
      ⟨(1 : Negacyclic ℤ (d κ)).coeffs, r₁, 0⟩ (β_f κ) (β_r κ) := by
    rw [← hc₁]; exact bdlopCommit_isBDLOPRelaxedOpening key r₁ 0 hbf hr₁_bd
  have ho₂ : IsBDLOPRelaxedOpening key ⟨fun i => key.A₁ i ⟨n_b κ, by omega⟩, 0⟩
      ⟨(1 : Negacyclic ℤ (d κ)).coeffs, r₂, m₂⟩ (β_f κ) (β_r κ) := by
    rw [← hc₂]; exact bdlopCommit_isBDLOPRelaxedOpening key r₂ m₂ hbf hr₂_bd
  have hm : (0 : Fin (l κ) → Fin (d κ) → ZMod (q κ)) ≠ m₂ := fun h => by
    have hv := congrFun (congrFun h ⟨0, hl⟩) ⟨0, hd⟩
    simp only [m₂, Pi.zero_apply] at hv
    have : Fact (1 < q κ) := ⟨by omega⟩
    exact one_ne_zero (neg_eq_zero.mp hv.symm)
  refine congrArg PMF.pure ?_
  classical exact decide_eq_true ⟨hm, ho₁, ho₂⟩

/-- Single `κ`-, `β_f`-, `β_r`-, and `ε`-independent polynomial `ControlProfile` refuting
`WithinBDLOPBindingControl` whenever `0 < l κ`, `0 < d κ`, `2 ≤ q κ`, `1 ≤ β_f κ`, `1 ≤ β_r κ`,
`(0 < n_b κ → q κ / 2 ≤ β_r κ)`, and `ε κ B < 1`. -/
theorem not_bdlopBindingControlWithin_of_systematicBreak
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hlp : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hdp : ComputableInPolyTime d encUnary encUnary)
    (hqp : ComputableInPolyTime q encUnary encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (β_f β_r : ℕ → ℕ) (κ : ℕ), 0 < l κ → 0 < d κ → 2 ≤ q κ → 1 ≤ β_f κ →
        1 ≤ β_r κ → (0 < n_b κ → q κ / 2 ≤ β_r κ) →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 →
          ¬ Game.SuccWithin
            (fun 𝒜 k => ProbComp.eval (bdlopBindingExperiment (β_f k) (β_r k) (𝒜 k)))
            (WithinBDLOPBindingControl n_b l k_s d q) ε := by
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bdlopSystematicKeyBindingAdversary n_b l k_s d q hn_b hlp hks hdp hqp)
  exact ⟨B, hB, fun β_f β_r κ hl hd hq2 hbf hbr hslk ε hε =>
    Game.SuccWithin.not_of_lt κ B (bdlopSystematicKeyBindingAdversary n_b l k_s d q) (hctrl κ)
      (hε.trans_eq (succProbability_bdlopBindingExperiment_systematicBreak n_b l k_s d q β_f β_r
        κ hl hd hq2 hbf hbr hslk).symm)⟩

/-- Asymptotic BDLOP binding refutation: when poly-time parameters infinitely often satisfy
`0 < l κ ∧ 0 < d κ ∧ 2 ≤ q κ ∧ 1 ≤ β_f κ ∧ 1 ≤ β_r κ ∧ (0 < n_b κ → q κ / 2 ≤ β_r κ)`, no uniform
strict-PPT binding security holds. -/
theorem not_bdlopBinding_of_systematicBreak
    (n_b l k_s d q β_f β_r : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hks : ComputableInPolyTime k_s encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop,
      0 < l κ ∧ 0 < d κ ∧ 2 ≤ q κ ∧ 1 ≤ β_f κ ∧ 1 ≤ β_r κ ∧ (0 < n_b κ → q κ / 2 ≤ β_r κ)) :
    ¬ ∀ 𝒜 : BDLOPBindingAdversary n_b l k_s d q, 𝒜.IsPPT →
      Negligible fun κ =>
        Game.succProbability (ProbComp.eval (bdlopBindingExperiment (β_f κ) (β_r κ) (𝒜 κ))) := by
  intro hsec
  exact not_negligible_of_frequently_ge (c := 1) one_ne_zero
    (hfreq.mono fun κ ⟨hlκ, hdκ, hq2, hbf, hbr, hslk⟩ =>
      le_of_eq (succProbability_bdlopBindingExperiment_systematicBreak n_b l k_s d q β_f β_r κ
        hlκ hdκ hq2 hbf hbr hslk).symm)
    (hsec _ (isPPT_bdlopSystematicKeyBindingAdversary n_b l k_s d q hn_b hl hks hd hq))

/-! #### 3B. Degenerate-Randomness and Even-Modulus Unmasked Hiding Breakers -/

private def bdlopDecodeT2 (w : List Bool) : List (List ℕ) :=
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let comPair := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).decode outer.2
  comPair.2

private lemma bdlopDecodeT2_encode {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l) :
    bdlopDecodeT2 (encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)) =
      List.ofFn fun j => List.ofFn fun i => (com.t₂ j i).val := by
  unfold bdlopDecodeT2
  rw [Decoder.decode_enc]
  dsimp only
  unfold encodeBDLOPCom
  rw [Decoder.decode_enc]

/-- Uniform strict-PPT distinguisher reading `com.t₂[0][0] == 0` from encoded `(key, com)` BDLOP
samples. -/
def bdlopT2ZeroDistinguisher : Distinguisher := fun _ w =>
  pure (decide (((bdlopDecodeT2 w).headD []).headD 0 = 0))

/-- `bdlopT2ZeroDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_bdlopT2ZeroDistinguisher : IsPPT encBool bdlopT2ZeroDistinguisher := by
  have hfn : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (((bdlopDecodeT2 p.2).headD []).headD 0 = 0))
      (encProd encUnary encBits) encBool := by
    have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
      (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
    realize_ppt [bdlopDecodeT2]
  exact hfn.isPPTOn

private lemma bdlop_commit_t2_eq {n_b l k_s d q : ℕ}
    (A₁_right : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_right : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))
    (r₁ : Fin n_b → Fin d → ZMod q) (r₂ : Fin l → Fin d → ZMod q)
    (r₃ : Fin k_s → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) :
    (bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
      (Fin.append r₁ (Fin.append r₂ r₃)) m).t₂ =
      r₂ + moduleSISMap A₂_right r₃ + m := by
  funext i
  simp only [bdlopCommit, bdlopSystematicKey, moduleSISMap, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Pi.add_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji, zero_negacyclicMul]
  · simp

private lemma headD_headD_ofFn {l d q : ℕ} (hl : 0 < l) (hd : 0 < d)
    (M : Fin l → Fin d → ZMod q) :
    ((List.ofFn fun j : Fin l => List.ofFn fun i : Fin d => (M j i).val).headD []).headD 0 =
      (M ⟨0, hl⟩ ⟨0, hd⟩).val := by
  have hl' : (List.ofFn fun j : Fin l =>
      List.ofFn fun i : Fin d => (M j i).val).headD [] =
      List.ofFn fun i : Fin d => (M ⟨0, hl⟩ i).val := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hl]
  rw [hl', List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp [hd]

private lemma uniform_bdlopCom_map_t2_row0 {n_b l d q : ℕ} [NeZero q] (hl : 0 < l) :
    (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).map (fun com => com.t₂ ⟨0, hl⟩) =
      PMF.uniformOfFintype (Fin d → ZMod q) := by
  let e : BDLOPCommitment d q n_b l ≃
      (Fin l → Fin d → ZMod q) × (Fin n_b → Fin d → ZMod q) :=
    { toFun := fun c => (c.t₂, c.t₁)
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 : (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).map (fun c => c.t₂) =
      PMF.uniformOfFintype (Fin l → Fin d → ZMod q) := by
    rw [show (fun c : BDLOPCommitment d q n_b l => c.t₂) = Prod.fst ∘ e from rfl,
      ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]
  have h2 : (fun c : BDLOPCommitment d q n_b l => c.t₂ ⟨0, hl⟩) =
      (fun f : Fin l → Fin d → ZMod q => f ⟨0, hl⟩) ∘ fun c => c.t₂ := rfl
  rw [h2, ← PMF.map_comp, h1, PMF.uniformOfFintype_pi_map_eval]

private lemma bdlop_uniform_t2_zero_prob {n_b l d q : ℕ} [NeZero q] (hl : 0 < l) (hd : 0 < d) :
    ((PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).toOuterMeasure
      {com | com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0}) = (q : ℝ≥0∞)⁻¹ := by
  have hmap : (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).map
      (fun com => com.t₂ ⟨0, hl⟩ ⟨0, hd⟩) = PMF.uniformOfFintype (ZMod q) := by
    rw [show (fun com : BDLOPCommitment d q n_b l => com.t₂ ⟨0, hl⟩ ⟨0, hd⟩) =
        (fun f : Fin d → ZMod q => f ⟨0, hd⟩) ∘ (fun com => com.t₂ ⟨0, hl⟩) from rfl,
      ← PMF.map_comp, uniform_bdlopCom_map_t2_row0 hl, PMF.uniformOfFintype_pi_map_eval]
  have hpre : {com : BDLOPCommitment d q n_b l | com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0} =
      (fun com => com.t₂ ⟨0, hl⟩ ⟨0, hd⟩) ⁻¹' {0} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ZMod.card]

private lemma bdlopT2ZeroDistinguisher_eval_uniform
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) :
    distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopT2ZeroDistinguisher κ) true = (q κ : ℝ≥0∞)⁻¹ := by
  have hev (w : List Bool) :
      bdlopT2ZeroDistinguisher κ w = pure (decide (((bdlopDecodeT2 w).headD []).headD 0 = 0)) :=
    rfl
  simp only [distinguishingGame_eq_bind, bdlopUniformEnsemble, pmf_norm, Function.comp_def, hev,
    ProbComp.eval_pure]
  have hinner (key : BDLOPKey (d κ) (q κ) (n_b κ) (l κ) (n_b κ + (l κ + k_s κ))) :
      ((PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).bind fun com =>
        PMF.pure (decide (((bdlopDecodeT2 (encProd encBits encBits
          (encodeBDLOPKey key, encodeBDLOPCom com))).headD []).headD 0 = 0))) true =
        (q κ : ℝ≥0∞)⁻¹ := by
    have heq : (fun com : BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ) =>
        PMF.pure (decide (((bdlopDecodeT2 (encProd encBits encBits
          (encodeBDLOPKey key, encodeBDLOPCom com))).headD []).headD 0 = 0))) =
        fun com => PMF.pure (decide (com.t₂ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
      funext com
      simp only [bdlopDecodeT2_encode, headD_headD_ofFn hl hd com.t₂, ZMod.val_eq_zero]
    rw [heq, Cslib.Probability.PMF.bind_pure_decide_apply_true]
    exact bdlop_uniform_t2_zero_prob hl hd
  rw [PMF.bind_apply]
  simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma bdlopT2ZeroDistinguisher_eval_hiding
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ)
    (hr₂ : r₂Law κ = PMF.pure 0) (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) :
    distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
      (bdlopT2ZeroDistinguisher κ) true =
      if m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 then 1 else 0 := by
  have hev (A₁_r : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (r₁ : Fin (n_b κ) → Fin (d κ) → ZMod (q κ))
      (r₃ : Fin (k_s κ) → Fin (d κ) → ZMod (q κ)) (hz : k_s κ = 0 ∨ r₃ = 0) :
      bdlopT2ZeroDistinguisher κ (encProd encBits encBits
        (encodeBDLOPKey (bdlopSystematicKey A₁_r A₂_r),
          encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_r A₂_r)
            (Fin.append r₁ (Fin.append 0 r₃)) (m κ)))) =
        pure (decide (m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
    have hzero : moduleSISMap A₂_r r₃ = 0 := by
      rcases hz with hk0 | rfl
      · have : IsEmpty (Fin (k_s κ)) := ⟨fun j => absurd j.isLt (by omega)⟩
        funext i t; simp [moduleSISMap]
      · exact moduleSISMap_zero A₂_r
    have hev' (w : List Bool) :
        bdlopT2ZeroDistinguisher κ w =
          pure (decide (((bdlopDecodeT2 w).headD []).headD 0 = 0)) := rfl
    simp only [hev', bdlopDecodeT2_encode, bdlop_commit_t2_eq, hzero, zero_add,
      headD_headD_ofFn hl hd, ZMod.val_eq_zero]
  simp only [distinguishingGame_eq_bind, bdlopHidingEnsemble, bdlopSystematicKeyLaw, hr₂,
    PMF.monad_bind_eq_bind, PMF.pure_bind]
  have hconst (A₁_r : Matrix (Fin (n_b κ)) (Fin (l κ + k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ)))
      (r₁ : Fin (n_b κ) → Fin (d κ) → ZMod (q κ)) :
      ((r₃Law κ).bind fun r₃ => ProbComp.eval (bdlopT2ZeroDistinguisher κ
        (encProd encBits encBits (encodeBDLOPKey (bdlopSystematicKey A₁_r A₂_r),
          encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_r A₂_r)
            (Fin.append r₁ (Fin.append 0 r₃)) (m κ)))))) =
      PMF.pure (decide (m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0)) := by
    rcases hdeg with hk0 | hr3
    · simp_rw [hev A₁_r A₂_r r₁ _ (Or.inl hk0), ProbComp.eval_pure, PMF.bind_const]
    · rw [hr3, PMF.pure_bind, hev A₁_r A₂_r r₁ 0 (Or.inr rfl), ProbComp.eval_pure]
  simp only [pmf_norm, Function.comp_def, hconst, PMF.bind_const, PMF.pure_apply,
    eq_comm (a := true)]
  by_cases hm0 : m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 <;> simp [hm0]

/-- Exact uniform-vs-real advantage `1 - (q κ)⁻¹` of `bdlopT2ZeroDistinguisher` when hiding
randomness `r₂ = 0`, `(k_s = 0 ∨ r₃ = 0)`, and `m ⟨0, hl⟩ ⟨0, hd⟩ = 0`, regardless of `r₁`. -/
theorem advantage_bdlopT2ZeroDistinguisher_eq
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ)
    (hr₂ : r₂Law κ = PMF.pure 0) (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0)
    (hm : m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
          (bdlopT2ZeroDistinguisher κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
          (bdlopT2ZeroDistinguisher κ)) =
      1 - (q κ : ℝ≥0)⁻¹ := by
  have hhh := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m κ hl hd hr₂
    hdeg
  simp only [hm, ↓reduceIte] at hhh
  have hu := bdlopT2ZeroDistinguisher_eval_uniform n_b l k_s d q κ hl hd
  have hhn : Game.succProbability (distinguishingGame
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m κ)
      (bdlopT2ZeroDistinguisher κ)) = 1 := by
    rw [Game.succProbability, hhh, ENNReal.toNNReal_one]
  have hun : Game.succProbability (distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopT2ZeroDistinguisher κ)) = (q κ : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, hu, ← ENNReal.coe_natCast,
      ← ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))), ENNReal.toNNReal_coe]
  rw [Game.advantage_eq_tsub_of_le (by
      rw [hhn, hun]; exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos (q κ))), hhn, hun]

/-- Exact message-pair advantage `1` of `bdlopT2ZeroDistinguisher` between messages with
`m₀ κ 0 0 = 0` and `m₁ κ 0 0 ≠ 0` when `r₂ = 0` and `(k_s = 0 ∨ r₃ = 0)`, regardless of `r₁`. -/
theorem advantage_bdlopT2ZeroDistinguisher_pair_eq_one
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ)
    (hr₂ : r₂Law κ = PMF.pure 0) (hdeg : k_s κ = 0 ∨ r₃Law κ = PMF.pure 0)
    (hm₀ : m₀ κ ⟨0, hl⟩ ⟨0, hd⟩ = 0) (hm₁ : m₁ κ ⟨0, hl⟩ ⟨0, hd⟩ ≠ 0) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ)
          (bdlopT2ZeroDistinguisher κ))
        (distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ)
          (bdlopT2ZeroDistinguisher κ)) = 1 := by
  have h0 := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m₀ κ hl hd
    hr₂ hdeg
  have h1 := bdlopT2ZeroDistinguisher_eval_hiding n_b l k_s d q r₁Law r₂Law r₃Law m₁ κ hl hd
    hr₂ hdeg
  simp only [hm₀, ↓reduceIte] at h0; simp only [hm₁, ↓reduceIte] at h1
  rw [Game.advantage, Game.succProbability, Game.succProbability, h0, h1]; simp

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting
`WithinDistinguisherControl` uniform BDLOP hiding whenever `0 < l κ`, `0 < d κ`, `r₂ = 0`,
`(k_s = 0 ∨ r₃ = 0)`, `m κ 0 0 = 0`, and `ε κ B < 1 - (q κ)⁻¹`, regardless of `r₁`. -/
theorem not_bdlopHidingControlWithin_of_zeroHidingRand :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
        (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
        (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
        (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
        (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ),
        r₂Law κ = PMF.pure 0 → (k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) →
        m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 - (q κ : ℝ≥0)⁻¹ →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m k)
              (W k))
            (fun W k => distinguishingGame (bdlopUniformEnsemble n_b l k_s d q k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn isPPT_bdlopT2ZeroDistinguisher.on
  exact ⟨B, hB, fun n_b l k_s d q _ r₁Law r₂Law r₃Law m κ hl hd hr₂ hdeg hm ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B bdlopT2ZeroDistinguisher (hctrl κ)
      (hε.trans_eq (advantage_bdlopT2ZeroDistinguisher_eq n_b l k_s d q r₁Law r₂Law r₃Law m κ hl
        hd hr₂ hdeg hm).symm)⟩

/-- Refutes asymptotic uniform BDLOP hiding when `r₂ = 0`, `(k_s = 0 ∨ r₃ = 0)`,
`0 < l κ`, `0 < d κ`, `2 ≤ q κ`, and `m κ 0 0 = 0` hold infinitely often, regardless of `r₁`. -/
theorem not_bdlopHiding_indistinguishable_of_zeroHidingRand
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hfreq : ∃ᶠ κ in Filter.atTop, ∃ (hl : 0 < l κ) (hd : 0 < d κ),
      2 ≤ q κ ∧ r₂Law κ = PMF.pure 0 ∧ (k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) ∧
        m κ ⟨0, hl⟩ ⟨0, hd⟩ = 0) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m)
      (bdlopUniformEnsemble n_b l k_s d q) := by
  intro hind
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hind bdlopT2ZeroDistinguisher isPPT_bdlopT2ZeroDistinguisher)
  refine hfreq.mono fun κ ⟨hlκ, hdκ, hqκ, hr₂, hdeg, hm⟩ => ?_
  rw [advantage_bdlopT2ZeroDistinguisher_eq n_b l k_s d q r₁Law r₂Law r₃Law m κ hlκ hdκ hr₂ hdeg hm]
  have hinv : (q κ : ℝ≥0)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) (by exact_mod_cast hqκ)
  exact le_tsub_of_add_le_right <| by
    rw [add_comm]
    exact (add_le_add_left hinv (1 / 2)).trans_eq (by norm_num)

/-- Refutes asymptotic message-pair BDLOP hiding between `m₀` and `m₁` when
`m₀ κ 0 0 = 0`, `m₁ κ 0 0 ≠ 0`, `r₂ = 0`, and `(k_s = 0 ∨ r₃ = 0)` hold infinitely often,
regardless of `r₁`. -/
theorem not_bdlopHiding_pair_indistinguishable_of_zeroHidingRand
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₂Law : (κ : ℕ) → PMF (Fin (l κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin (k_s κ) → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Fin (l κ) → Fin (d κ) → ZMod (q κ))
    (hfreq : ∃ᶠ κ in Filter.atTop, ∃ (hl : 0 < l κ) (hd : 0 < d κ),
      r₂Law κ = PMF.pure 0 ∧ (k_s κ = 0 ∨ r₃Law κ = PMF.pure 0) ∧
        m₀ κ ⟨0, hl⟩ ⟨0, hd⟩ = 0 ∧ m₁ κ ⟨0, hl⟩ ⟨0, hd⟩ ≠ 0) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₀)
      (bdlopHidingEnsemble n_b l k_s d q r₁Law r₂Law r₃Law m₁) := by
  intro hind
  exact not_negligible_of_frequently_ge (c := 1) one_ne_zero
    (hfreq.mono fun κ ⟨hlκ, hdκ, hr₂, hdeg, hm₀, hm₁⟩ =>
      le_of_eq (advantage_bdlopT2ZeroDistinguisher_pair_eq_one n_b l k_s d q r₁Law r₂Law r₃Law
        m₀ m₁ κ hlκ hdκ hr₂ hdeg hm₀ hm₁).symm)
    (hind bdlopT2ZeroDistinguisher isPPT_bdlopT2ZeroDistinguisher)

/-- Parity-at-`1` word recognizer for encoded systematic BDLOP samples `(key, com)`: checks
whether both `key.A₂ 0 (n_b + l)` and `com.t₂ 0` evaluate to `0 (mod 2)` at `X = 1`. -/
private def bdlopParityAtOneWord (n_b l d : ℕ) (w : List Bool) : Bool :=
  let outer := (Decoder.pair Decoder.bits Decoder.bits).decode w
  let keyPair := (Decoder.pair Decoder.bits Decoder.bits).decode outer.1
  let a₂Rows := (Decoder.list (Decoder.list Decoder.nat)).decode keyPair.2
  let aPoly := (List.range d).map fun t => (a₂Rows.getD t []).getD ((n_b + l) * d) 0
  let tPoly := (bdlopDecodeT2 w).headD []
  !(ModuleLWE.natListParity aPoly) && !(ModuleLWE.natListParity tPoly)

/-- Uniform strict-PPT even-modulus parity-at-`1` BDLOP distinguisher reading `key.A₂[0][n_b + l]`
and `com.t₂[0]`. -/
def bdlopParityAtOneDistinguisher (n_b l d : ℕ → ℕ) : Distinguisher :=
  fun κ w => pure (bdlopParityAtOneWord (n_b κ) (l κ) (d κ) w)

private theorem computableInPolyTime_bdlopParityAtOneWord (n_b l d : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => bdlopParityAtOneWord (n_b p.1) (l p.1) (d p.1) p.2)
      (encProd encUnary encBits) encBool := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := (Decoder.pair (Decoder.list (Decoder.list Decoder.nat))
    (Decoder.list (Decoder.list Decoder.nat))).computableInPolyTime
  realize_ppt [bdlopParityAtOneWord, bdlopDecodeT2]

/-- When parameter schedules `n_b`, `l`, and `d` are poly-time computable,
`bdlopParityAtOneDistinguisher` runs in uniform strict polynomial time. -/
theorem isPPT_bdlopParityAtOneDistinguisher (n_b l d : ℕ → ℕ)
    (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPT encBool (bdlopParityAtOneDistinguisher n_b l d) :=
  (computableInPolyTime_bdlopParityAtOneWord n_b l d hn_b hl hd).isPPTOn

private lemma bdlopParityAtOneWord_encode {n_b l k_s d q : ℕ} [NeZero q]
    (hl : 0 < l) (hd : 0 < d) (hk : 0 < k_s) (h2 : 2 ∣ q)
    (key : BDLOPKey d q n_b l (n_b + (l + k_s))) (com : BDLOPCommitment d q n_b l) :
    bdlopParityAtOneWord n_b l d
        (encProd encBits encBits (encodeBDLOPKey key, encodeBDLOPCom com)) =
      (decide (ModuleLWE.evalMod2 q d h2
          (Negacyclic.ofCoeffs (key.A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩)) = 0) &&
        decide (ModuleLWE.evalMod2 q d h2
          (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) = 0)) := by
  have haPoly : (List.range d).map (fun t => (Decoder.nat.list.list.decode
      (ModuleSIS.encodeMatrix key.A₂) |>.getD t []).getD ((n_b + l) * d) 0) =
      List.ofFn fun t : Fin d => (key.A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩ t).val := by
    rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun t => ?_)
    have ht := t.isLt
    have hrow : t.val < l * d := by nlinarith
    have hcol : (n_b + l) * d < (n_b + (l + k_s)) * d := by nlinarith
    have hr : (⟨t.val, hrow⟩ : Fin (l * d)) = finProdFinEquiv (⟨0, hl⟩, t) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val])
    have hc : (⟨(n_b + l) * d, hcol⟩ : Fin ((n_b + (l + k_s)) * d)) =
        finProdFinEquiv (⟨n_b + l, by omega⟩, ⟨0, hd⟩) :=
      Fin.ext (by simp [finProdFinEquiv_apply_val, Nat.mul_comm])
    rw [List.getD_ofFn _ ⟨t.val, hrow⟩, List.getD_ofFn _ ⟨(n_b + l) * d, hcol⟩, hr, hc,
      expandModuleMatrix_apply, rotMatrix]
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · simp only [Nat.sub_zero, Fin.eta]
    · exact absurd (Nat.zero_le t.val) h
  have htPoly : (List.ofFn fun j : Fin l => List.ofFn fun i : Fin d => (com.t₂ j i).val).headD [] =
      List.ofFn fun i : Fin d => (com.t₂ ⟨0, hl⟩ i).val := by
    rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [hl]
  unfold bdlopParityAtOneWord bdlopDecodeT2
  simp only [encodeBDLOPKey, encodeBDLOPCom, Decoder.decode_enc]
  rw [haPoly, htPoly]
  exact congrArg₂ (· && ·)
    (ModuleLWE.not_natListParity_ofFn_eq_decide_evalMod2 d q h2 _)
    (ModuleLWE.not_natListParity_ofFn_eq_decide_evalMod2 d q h2 _)

private lemma bind_uniform_mat_col {l k_s d q : ℕ} [NeZero q] (hl : 0 < l) (hk : 0 < k_s)
    {α : Type} (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).bind
        (fun A => f (Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, hk⟩))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  have hm : (PMF.uniformOfFintype (Matrix (Fin l) (Fin k_s) (Fin d → ZMod q))).map
      (fun A => Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, hk⟩)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
    change PMF.map (Negacyclic.coeffsEquiv.symm ∘
        (fun r : Fin k_s → Fin d → ZMod q => r ⟨0, hk⟩) ∘
        (fun A : Fin l → Fin k_s → Fin d → ZMod q => A ⟨0, hl⟩))
      (PMF.uniformOfFintype (Fin l → Fin k_s → Fin d → ZMod q)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    rw [← PMF.map_comp, ← PMF.map_comp,
      PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin l => Fin k_s → Fin d → ZMod q) ⟨0, hl⟩,
      PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin k_s => Fin d → ZMod q) ⟨0, hk⟩,
      PMF.uniformOfFintype_map_equiv Negacyclic.coeffsEquiv.symm]
  rw [← hm, PMF.bind_map]
  rfl

private lemma bind_uniform_com_t2_row0 {n_b l d q : ℕ} [NeZero q] (hl : 0 < l) {α : Type}
    (f : Negacyclic (ZMod q) d → PMF α) :
    (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).bind
        (fun com => f (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind f := by
  have hm : (PMF.uniformOfFintype (BDLOPCommitment d q n_b l)).map
      (fun com => Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) := by
    rw [show (fun com : BDLOPCommitment d q n_b l => Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) =
        Negacyclic.coeffsEquiv.symm ∘ (fun com => com.t₂ ⟨0, hl⟩) from rfl,
      ← PMF.map_comp, uniform_bdlopCom_map_t2_row0 hl,
      PMF.uniformOfFintype_map_equiv Negacyclic.coeffsEquiv.symm]
  rw [← hm, PMF.bind_map]
  rfl

private lemma bdlopSystematicKey_A2_col0 {n_b l k_s d q : ℕ} (hl : 0 < l) (hk : 0 < k_s)
    (A₁_r : Matrix (Fin n_b) (Fin (l + k_s)) (Fin d → ZMod q))
    (A₂_r : Matrix (Fin l) (Fin k_s) (Fin d → ZMod q)) :
    (bdlopSystematicKey A₁_r A₂_r).A₂ ⟨0, hl⟩ ⟨n_b + l, by omega⟩ = A₂_r ⟨0, hl⟩ ⟨0, hk⟩ := by
  rw [show (⟨n_b + l, by omega⟩ : Fin (n_b + (l + k_s))) =
    Fin.natAdd n_b (Fin.natAdd l ⟨0, hk⟩) from by ext; rfl]
  simp only [bdlopSystematicKey, Fin.append_right]

private lemma bdlopParityAtOneDistinguisher_eval_hiding
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (h2 : 2 ∣ q κ) :
    distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law (fun _ => PMF.pure 0)
      r₃Law 0 κ) (bdlopParityAtOneDistinguisher n_b l d κ) true = (1 / 2 : ℝ≥0∞) := by
  have hev (A₁_right : Matrix (Fin (n_b κ)) (Fin (l κ + 1)) (Fin (d κ) → ZMod (q κ)))
      (A₂_right : Matrix (Fin (l κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)))
      (r₁ : Fin (n_b κ) → Fin (d κ) → ZMod (q κ))
      (r₃ : Fin 1 → Fin (d κ) → ZMod (q κ)) :
      bdlopParityAtOneWord (n_b κ) (l κ) (d κ)
        (encProd encBits encBits
          (encodeBDLOPKey (bdlopSystematicKey A₁_right A₂_right),
            encodeBDLOPCom (bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
              (Fin.append r₁ (Fin.append 0 r₃)) 0))) =
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
          (Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0)) = 0) := by
    rw [bdlopParityAtOneWord_encode hl hd Nat.zero_lt_one h2]
    have ht₂ : Negacyclic.ofCoeffs ((bdlopCommit (bdlopSystematicKey A₁_right A₂_right)
        (Fin.append r₁ (Fin.append 0 r₃)) 0).t₂ ⟨0, hl⟩) =
        Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0) * Negacyclic.ofCoeffs (r₃ 0) := by
      rw [bdlop_commit_t2_eq]
      change Negacyclic.ofCoeffs
        (0 + ∑ j : Fin 1, negacyclicMul (A₂_right ⟨0, hl⟩ j) (r₃ j) + 0) = _
      rw [zero_add, add_zero, Fin.sum_univ_one, Negacyclic.ofCoeffs_negacyclicMul]
    rw [bdlopSystematicKey_A2_col0 hl Nat.zero_lt_one, ht₂, ModuleLWE.evalMod2_mul]
    by_cases ha :
        ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (A₂_right ⟨0, hl⟩ 0)) = 0 <;>
      simp [ha]
  simp only [distinguishingGame_eq_bind, bdlopHidingEnsemble, bdlopSystematicKeyLaw, pmf_norm,
    Function.comp_def, bdlopParityAtOneDistinguisher, ProbComp.eval_pure, Pi.zero_apply]
  simp_rw [hev, PMF.bind_const]
  change ((PMF.uniformOfFintype (Matrix (Fin (l κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)))).bind
      fun A => PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
        (Negacyclic.ofCoeffs (A ⟨0, hl⟩ ⟨0, Nat.zero_lt_one⟩)) = 0))) true = _
  rw [bind_uniform_mat_col hl Nat.zero_lt_one
    (fun a => PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0)))]
  exact ModuleLWE.uniform_evalMod2_zero_prob (d κ) (q κ) hd h2

private lemma bdlopParityAtOneDistinguisher_eval_uniform
    (n_b l k_s d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (hk : 0 < k_s κ) (h2 : 2 ∣ q κ) :
    distinguishingGame (bdlopUniformEnsemble n_b l k_s d q κ)
      (bdlopParityAtOneDistinguisher n_b l d κ) true = (1 / 4 : ℝ≥0∞) := by
  simp only [distinguishingGame_eq_bind, bdlopUniformEnsemble, bdlopSystematicKeyLaw, pmf_norm,
    Function.comp_def, bdlopParityAtOneDistinguisher, ProbComp.eval_pure,
    bdlopParityAtOneWord_encode hl hd hk h2]
  have hcom (A₂_r : Matrix (Fin (l κ)) (Fin (k_s κ)) (Fin (d κ) → ZMod (q κ))) :
      ((PMF.uniformOfFintype (BDLOPCommitment (d κ) (q κ) (n_b κ) (l κ))).bind fun com =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
            (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 (Negacyclic.ofCoeffs (com.t₂ ⟨0, hl⟩)) = 0))) =
      (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ))).bind fun b =>
        PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
            (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
          decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0)) :=
    bind_uniform_com_t2_row0 hl fun b => PMF.pure
      (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2
          (Negacyclic.ofCoeffs (A₂_r ⟨0, hl⟩ ⟨0, hk⟩)) = 0) &&
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0))
  simp_rw [bdlopSystematicKey_A2_col0 hl hk, hcom, PMF.bind_const]
  rw [bind_uniform_mat_col hl hk (fun a => (PMF.uniformOfFintype _).bind fun b =>
      PMF.pure (decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 a = 0) &&
        decide (ModuleLWE.evalMod2 (q κ) (d κ) h2 b = 0)))]
  exact ModuleLWE.uniform_evalMod2_pair_prob (d κ) (q κ) hd h2

/-- Exact `1 / 4` hiding advantage of `bdlopParityAtOneDistinguisher` when `k_s = 1`, `2 ∣ q`,
`0 < l κ`, `0 < d κ`, `r₂Law = PMF.pure 0`, `m = 0`, and `r₁Law, r₃Law` are arbitrary. -/
theorem advantage_bdlopParityAtOneDistinguisher_eq_quarter
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (κ : ℕ) (hl : 0 < l κ) (hd : 0 < d κ) (h2 : 2 ∣ q κ) :
    Game.advantage
        (distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law
          (fun _ => PMF.pure 0) r₃Law 0 κ) (bdlopParityAtOneDistinguisher n_b l d κ))
        (distinguishingGame (bdlopUniformEnsemble n_b l (fun _ => 1) d q κ)
          (bdlopParityAtOneDistinguisher n_b l d κ)) =
      1 / 4 := by
  have hh : Game.succProbability (distinguishingGame
      (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law (fun _ => PMF.pure 0) r₃Law 0 κ)
      (bdlopParityAtOneDistinguisher n_b l d κ)) = 1 / 2 := by
    rw [Game.succProbability, bdlopParityAtOneDistinguisher_eval_hiding n_b l d q r₁Law r₃Law κ hl
      hd h2, show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.toNNReal_coe]
  have hu : Game.succProbability (distinguishingGame
      (bdlopUniformEnsemble n_b l (fun _ => 1) d q κ)
      (bdlopParityAtOneDistinguisher n_b l d κ)) = 1 / 4 := by
    rw [Game.succProbability, bdlopParityAtOneDistinguisher_eval_uniform n_b l (fun _ => 1) d q κ hl
      hd Nat.zero_lt_one h2, show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num,
      ENNReal.toNNReal_coe]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  rw [Game.advantage_eq_tsub_of_le (by rw [hh, hu]; exact hle), hh, hu]
  apply NNReal.eq; rw [NNReal.coe_sub hle]; push_cast; norm_num

/-- Single `κ`- and `ε`-independent polynomial `ControlProfile` refuting
`WithinDistinguisherControl` uniform BDLOP hiding whenever `k_s = 1`, `r₂ = 0`, `m = 0`,
`0 < l κ`, `0 < d κ`, `2 ∣ q κ`, and `ε κ B < 1 / 4`, even for arbitrary `r₁` and `r₃`. -/
theorem not_bdlopHidingControlWithin_of_evenMod_zeroR2
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hlp : ComputableInPolyTime l encUnary encUnary)
    (hdp : ComputableInPolyTime d encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
        (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
        (κ : ℕ), 0 < l κ → 0 < d κ → 2 ∣ q κ →
        ∀ {ε : ℕ → ControlProfile → ℝ≥0}, ε κ B < 1 / 4 →
          ¬ Game.IndistinguishableWithin
            (fun W k => distinguishingGame (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law
              (fun _ => PMF.pure 0) r₃Law 0 k) (W k))
            (fun W k => distinguishingGame (bdlopUniformEnsemble n_b l (fun _ => 1) d q k) (W k))
            WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hctrl⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_bdlopParityAtOneDistinguisher n_b l d hn_b hlp hdp).on
  exact ⟨B, hB, fun r₁Law r₃Law κ hl hd h2 ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B (bdlopParityAtOneDistinguisher n_b l d) (hctrl κ)
      (hε.trans_eq (advantage_bdlopParityAtOneDistinguisher_eq_quarter n_b l d q r₁Law r₃Law κ
        hl hd h2).symm)⟩

/-- Refutes asymptotic uniform BDLOP hiding when `k_s = 1`, `r₂ = 0`, and `m = 0` hold identically
(for arbitrary `r₁` and `r₃`) and `0 < l κ ∧ 0 < d κ ∧ 2 ∣ q κ` holds infinitely often with
poly-time `n_b, l, d`. -/
theorem not_bdlopHiding_indistinguishable_of_evenMod_zeroR2
    (n_b l d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (hn_b : ComputableInPolyTime n_b encUnary encUnary)
    (hlp : ComputableInPolyTime l encUnary encUnary)
    (hdp : ComputableInPolyTime d encUnary encUnary)
    (r₁Law : (κ : ℕ) → PMF (Fin (n_b κ) → Fin (d κ) → ZMod (q κ)))
    (r₃Law : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < l κ ∧ 0 < d κ ∧ 2 ∣ q κ) :
    ¬ ComputationallyIndistinguishable
      (bdlopHidingEnsemble n_b l (fun _ => 1) d q r₁Law (fun _ => PMF.pure 0) r₃Law 0)
      (bdlopUniformEnsemble n_b l (fun _ => 1) d q) := by
  intro hind
  exact not_negligible_of_frequently_ge (c := 1 / 4) (by norm_num)
    (hfreq.mono fun κ ⟨hlκ, hdκ, h2κ⟩ => le_of_eq
      (advantage_bdlopParityAtOneDistinguisher_eq_quarter n_b l d q r₁Law r₃Law κ hlκ hdκ
        h2κ).symm)
    (hind (bdlopParityAtOneDistinguisher n_b l d)
      (isPPT_bdlopParityAtOneDistinguisher n_b l d hn_b hlp hdp))

end ConcreteBreaks

end Cslib.Crypto

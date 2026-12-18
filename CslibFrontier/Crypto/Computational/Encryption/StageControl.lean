/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Encryption.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime

/-!
# Finite-control two-stage adversary budgets and generic reduction timing

Defines concrete finite-control resource predicates `WithinStageControl` and
`WithinStageControlUpTo` on two-stage `Encryption.AdversaryOf` attackers, together with a
machine-dimension-preserving wrapper theorem (`exists_twoStageWrapper_controlTime`) for
reductions of the form

  `(prepChoose x) -> adversary.choose -> glue -> (prepGuess) -> adversary.guess -> post`.

Each `StageControlProfile` tracks finite work-tape counts and control-state cardinalities for
`choose` and `guess` alongside their halting step profiles (`#5285`). All glue overheads
`(kGlue, sGlue, c, d)` depend only on the reduction components (`prepChoose`, `glue`, `prepGuess`,
`post`) and are independent of both the adversary and the security parameter.

## Main definitions

* `Cslib.Crypto.Encryption.StageControlProfile`: separate `(choose, guess)` finite-control
  profiles.
* `Cslib.Crypto.Encryption.StageControlBudgets`: separate `(choose, guess)` finite-control scalar
  budgets (`StageControlBudget`).
* `Cslib.Crypto.Encryption.twoStageStep1`, `Cslib.Crypto.Encryption.twoStageWrapperSteps`,
  `Cslib.Crypto.Encryption.twoStageWrapperControlProfile`,
  `Cslib.Crypto.Encryption.twoStageWrapperControlBudget`,
  `Cslib.Crypto.Encryption.stageGuessControlLen`: explicit wrapper step schedule, control
  profiles/budgets, and guess input-length threshold.
* `Cslib.Crypto.Encryption.WithinStageControl`,
  `Cslib.Crypto.Encryption.WithinStageControlUpTo`: concrete two-stage finite-control predicates.

## Main results

* `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageStep1`,
  `Cslib.Crypto.Encryption.polynomiallyBounded_twoStageWrapperSteps`: polynomial closure of the
  wrapper step schedules.
* `Cslib.Crypto.Encryption.exists_keep_prep_controlTime`: finite-control `keep`-and-prepare stage
  composition.
* `Cslib.Crypto.Encryption.exists_twoStage_controlTime`,
  `Cslib.Crypto.Encryption.exists_twoStageMasked_controlTime`,
  `Cslib.Crypto.Encryption.exists_twoStageWrapper_controlTime`,
  `Cslib.Crypto.Encryption.exists_twoStageWrapper_bool_controlTime`: generic finite-control wrapper
  bounds independent of the adversary (unmasked, predicate-masked, `AdversaryOf`, and uniform
  across challenge bits).
* `Cslib.Crypto.Encryption.withinControlProfileUpTo_of_twoStageControl`,
  `Cslib.Crypto.Encryption.withinControlProfileUpTo_of_twoStageWrapperControl`: scalar length-capped
  reduction lifts with explicit `gluePoly` and `stageGuessControlLen` thresholds.
* `Cslib.Crypto.Encryption.AdversaryOf.IsPPT.exists_withinStageControl`: uniform strict-PPT
  extraction into `WithinStageControl`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.11
  and 11.2.
-/

namespace Cslib.Crypto.Encryption

open Probability Probability.ControlTime Turing.MultiTapeTM

section PublicDefs

public section

/-- Two-stage finite-control profile for an `Encryption.AdversaryOf` attacker. -/
structure StageControlProfile where
  /-- Finite-control profile for message selection `choose`. -/
  choose : ControlProfile
  /-- Finite-control profile for guessing `guess`. -/
  guess : ControlProfile

/-- Separate scalar finite-control budgets for `choose` and `guess`. -/
structure StageControlBudgets where
  /-- Scalar finite-control budget for message selection `choose`. -/
  choose : StageControlBudget
  /-- Scalar finite-control budget for guessing `guess`. -/
  guess : StageControlBudget
  deriving DecidableEq

/-- Step charge of preprocessing an input of length `m` within `gluePoly c d m` steps, calling
a stage with step schedule `t`, and keeping the original input. -/
@[expose] def twoStageStep1 (c d : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Explicit step schedule of a two-stage wrapper calling `choose` with schedule `tChoose` and
`guess` with schedule `tGuess`. -/
@[expose] def twoStageWrapperSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime
      (seqTime (twoStageStep1 c d tChoose) (fun k => 2 * gluePoly c d k))
      (twoStageStep1 c d tGuess))
    (gluePoly c d)

/-- Finite-control resource profile achieved by the two-stage wrapper for reduction overheads
`(kGlue, sGlue, c, d)` and adversary profile `B`. -/
@[expose] def twoStageWrapperControlProfile (kGlue sGlue c d : ℕ)
    (B : StageControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := twoStageWrapperSteps c d B.choose.profile B.guess.profile

/-- Scalar finite-control resource budget achieved by the two-stage wrapper at input length `m`. -/
@[expose] def twoStageWrapperControlBudget (kGlue sGlue c d : ℕ)
    (B : StageControlBudgets) (m : ℕ) : StageControlBudget where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  steps := twoStageWrapperSteps c d (fun _ => B.choose.steps) (fun _ => B.guess.steps) m

/-- Encoded input-length threshold enforced on `adversary.guess` to cover wrapper inputs up to
length `maxLen` when `adversary.choose` obeys step cap `tChooseMax`. -/
@[expose] def stageGuessControlLen (c d tChooseMax maxLen : ℕ) : ℕ :=
  gluePoly c d
    (seqTime (twoStageStep1 c d (fun _ => tChooseMax)) (fun k => 2 * gluePoly c d k) maxLen)

/-- A two-stage adversary satisfies `StageControlProfile` `B` at security parameter `n`. -/
@[expose] def WithinStageControl {Msg : Type} (encMsg : Msg ↪ List Bool) (n : ℕ)
    (B : StageControlProfile) (adversary : AdversaryOf Msg) : Prop :=
  WithinControlProfile (encProd encUnary encBits) (encChoiceOut encMsg) n B.choose
      (fun x => adversary.choose x.1 x.2) ∧
    WithinControlProfile encGuessInput encBool n B.guess
      (fun ⟨k, state, ct⟩ => adversary.guess k state ct)

/-- A two-stage adversary satisfies scalar finite-control budget `B` up to length thresholds
`chooseLen n` and `guessLen n B.choose.steps`. -/
@[expose] def WithinStageControlUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (adversary : AdversaryOf Msg) : Prop :=
  WithinControlProfileUpTo (encProd encUnary encBits) (encChoiceOut encMsg) chooseLen n B.choose
      (fun x => adversary.choose x.1 x.2) ∧
    WithinControlProfileUpTo encGuessInput encBool (fun k => guessLen k B.choose.steps) n B.guess
      (fun ⟨k, state, ct⟩ => adversary.guess k state ct)

end

end PublicDefs

public section

theorem twoStageStep1_mono (c d : ℕ) (t : ℕ → ℕ) : Monotone (twoStageStep1 c d t) :=
  keepPrepSteps_mono c d t

theorem twoStageStep1_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) : twoStageStep1 c d t m ≤ twoStageStep1 c' d' t' m :=
  keepPrepSteps_le hc hd ht m

/-- Specialize `twoStageStep1` monotonicity to a scalar length cap `M` and step cap `B`. -/
theorem twoStageStep1_le_const {c d m M B : ℕ} {T : ℕ → ℕ}
    (hm : m ≤ M) (hT : ∀ j ≤ gluePoly c d M, T j ≤ B) :
    twoStageStep1 c d T m ≤ twoStageStep1 c d (fun _ => B) M :=
  keepPrepSteps_le_const hm hT

theorem twoStageWrapperSteps_le {c d c' d' : ℕ} {t₁ t₂ t₁' t₂' : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (h₁ : ∀ m, t₁ m ≤ t₁' m) (h₂ : ∀ m, t₂ m ≤ t₂' m) (m : ℕ) :
    twoStageWrapperSteps c d t₁ t₂ m ≤ twoStageWrapperSteps c' d' t₁' t₂' m := by
  refine seqTime_le ?_ (fun k => gluePoly_mono hc hd le_rfl) (gluePoly_mono_right c' d') m
  intro k
  refine seqTime_le ?_ (fun r => twoStageStep1_le hc hd h₂ r) (twoStageStep1_mono c' d' t₂') k
  intro r
  exact seqTime_le (fun s => twoStageStep1_le hc hd h₁ s)
    (fun s => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
    (fun _ _ h => Nat.mul_le_mul_left 2 (gluePoly_mono_right c' d' h)) r

/-- Polynomial closure of `twoStageStep1`. -/
theorem polynomiallyBounded_twoStageStep1 {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (twoStageStep1 c d t) :=
  polynomiallyBounded_keepPrepSteps ht

/-- Polynomial closure of the two-stage wrapper step schedule. -/
theorem polynomiallyBounded_twoStageWrapperSteps {c d : ℕ} {t₁ t₂ : ℕ → ℕ}
    (h₁ : PolynomiallyBounded t₁) (h₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (twoStageWrapperSteps c d t₁ t₂) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      (polynomiallyBounded_seqTime (polynomiallyBounded_twoStageStep1 h₁)
        ((PolynomiallyBounded.const 2).mul hg))
      (polynomiallyBounded_twoStageStep1 h₂))
    hg

/-- Finite-control `keep`-and-prepare lifting: prepends deterministic `prepare` while preserving
the original input alongside the output at step budget `twoStageStep1 c d T`. -/
theorem exists_keep_prep_controlTime {α β : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {prepare : α → β}
    (hprep : ComputableInPolyTime prepare input middle) :
    ∃ t₀ s₀ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ {γ : Type} {output : γ ↪ List Bool}
      {program : β → ProbComp γ} {tp sp : ℕ} {T : ℕ → ℕ},
      ComputesInControlTimeOn middle output tp sp (fun b => T (middle b).length) program →
      ComputesInControlTimeOn input (encProd input output) (tp + t₀) (sp + s₀)
        (fun a => twoStageStep1 c d T (input a).length)
        (fun a => (fun b => (a, b)) <$> program (prepare a)) :=
  ControlTime.exists_keepPrep_controlTime
    (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl) hprep

/-- **Generic finite-control two-stage composition.** For polynomial-time input preparation
`prep₁`, strict-PPT intermediate stage `glue`, polynomial-time second-stage input `prep₂`, and
polynomial-time postprocessing `post`, fixed constants `(kGlue, sGlue, c, d)` (independent of
both stages and `n`) lift any `WithinControlProfile` stages `(stage₁, stage₂)` to
`twoStageWrapperControlProfile kGlue sGlue c d B`. -/
theorem exists_twoStage_controlTime
    {X I₁ C₁ Γ I₂ C₂ Out : Type}
    {encX : X ↪ List Bool} {encI₁ : I₁ ↪ List Bool} {encC₁ : C₁ ↪ List Bool}
    {encΓ : Γ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encC₂ : C₂ ↪ List Bool}
    {encOut : Out ↪ List Bool}
    {prep₁ : X → I₁} {glue : X × C₁ → ProbComp Γ}
    {prep₂ : (X × C₁) × Γ → I₂} {post : ((X × C₁) × Γ) × C₂ → Out}
    (hprep₁ : ComputableInPolyTime prep₁ encX encI₁)
    (hglue : IsPPTOn (encProd encX encC₁) encΓ glue)
    (hprep₂ : ComputableInPolyTime prep₂ (encProd (encProd encX encC₁) encΓ) encI₂)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX encC₁) encΓ) encC₂) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : StageControlProfile)
      (stage₁ : I₁ → ProbComp C₁) (stage₂ : I₂ → ProbComp C₂),
      WithinControlProfile encI₁ encC₁ n B.choose stage₁ →
      WithinControlProfile encI₂ encC₂ n B.guess stage₂ →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let c₁ ← stage₁ (prep₁ x)
          let g ← glue (x, c₁)
          let c₂ ← stage₂ (prep₂ ((x, c₁), g))
          return post (((x, c₁), g), c₂)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_prep_controlTime hprep₁
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_keep_ppt_controlTime hglue
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_keep_prep_controlTime hprep₂
  obtain ⟨t₄, s₄, c₄, d₄, hc₄, hd₄, h4⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃ + c₄
  let d := d₁ + d₂ + d₃ + d₄
  refine ⟨t₄ + (t₃ + (t₂ + t₁ + 2) + 2) + 2,
    s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates + s₄ + compOverheadStates,
    c, d, by omega, by omega, fun n B stage₁ stage₂ hs1_w hs2_w => ?_⟩
  have hs1 := (h1 hs1_w).mono le_rfl le_rfl fun _ =>
    twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs2 := h2.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs12 := hs1.bind_seqTime (fun _ _ h =>
    Nat.mul_le_mul_left 2 (gluePoly_mono_right c d h)) hs2
  have hs3 := (h3 hs2_w).mono le_rfl le_rfl fun _ =>
    twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs123 := hs12.bind_seqTime (twoStageStep1_mono c d B.guess.profile) hs3
  have hs4 := h4.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs123.bind_seqTime (gluePoly_mono_right c d) hs4
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [twoStageWrapperControlProfile]; omega
  · dsimp only [twoStageWrapperControlProfile]; omega
  simp only [pmf_norm, Function.comp_def]

/-- Generic adversary-independent finite-control lift for masked two-stage reductions of the form
`let c₁ ← stage₁ (prep₁ x); if cond (x, c₁) then glue >>= stage₂ ∘ prep₂ >>= post else fallback`.
Because `stage₂` halts within finite control on every typed input, invalid `cond` branches only
discard outputs distributionally via `PMF.bind_const`. -/
theorem exists_twoStageMasked_controlTime
    {X I₁ C₁ Γ I₂ C₂ Out : Type}
    {encX : X ↪ List Bool} {encI₁ : I₁ ↪ List Bool} {encC₁ : C₁ ↪ List Bool}
    {encΓ : Γ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {encC₂ : C₂ ↪ List Bool}
    {encOut : Out ↪ List Bool}
    {prep₁ : X → I₁} {cond : X × C₁ → Bool} {glue : X × C₁ → ProbComp Γ}
    {prep₂ : (X × C₁) × Γ → I₂} {post : ((X × C₁) × Γ) × C₂ → Out} (fallback : Out)
    (hprep₁ : ComputableInPolyTime prep₁ encX encI₁)
    (hcond : ComputableInPolyTime cond (encProd encX encC₁) encBool)
    (hglue : IsPPTOn (encProd encX encC₁) encΓ glue)
    (hprep₂ : ComputableInPolyTime prep₂ (encProd (encProd encX encC₁) encΓ) encI₂)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX encC₁) encΓ) encC₂) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (B : StageControlProfile)
      (stage₁ : I₁ → ProbComp C₁) (stage₂ : I₂ → ProbComp C₂),
      WithinControlProfile encI₁ encC₁ n B.choose stage₁ →
      WithinControlProfile encI₂ encC₂ n B.guess stage₂ →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let c₁ ← stage₁ (prep₁ x)
          if cond (x, c₁) then
            let g ← glue (x, c₁)
            let c₂ ← stage₂ (prep₂ ((x, c₁), g))
            return post (((x, c₁), g), c₂)
          else
            return fallback) := by
  have hpost' : ComputableInPolyTime
      (fun w : ((X × C₁) × Γ) × C₂ => if cond w.1.1 then post w else fallback)
      (encProd (encProd (encProd encX encC₁) encΓ) encC₂) encOut := by
    polytime
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hraw⟩ :=
    exists_twoStage_controlTime hprep₁ hglue hprep₂ hpost'
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B stage₁ stage₂ hs1 hs2 =>
    (hraw n B stage₁ stage₂ hs1 hs2).congr fun x => ?_⟩
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  by_cases hcond_x : cond (x, c₁) = true
  · simp [hcond_x, ProbComp.eval_bind, pmf_norm, PMF.map, Function.comp_def]
  · simp [hcond_x]

/-- **Finite-control two-stage wrapper bound.** For any polynomial-time input/post glue and
strict-PPT intermediate stage `glue`, fixed constants `(kGlue, sGlue, c, d)` (independent of
the adversary and parameter `n`) lift every `WithinStageControl` adversary to a
`WithinControlProfile` realization of the composed distinguisher. -/
theorem exists_twoStageWrapper_controlTime
    {α Γ Out Msg : Type} {encX : α ↪ List Bool} {encΓ : Γ ↪ List Bool}
    {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {prepChoose : α → ℕ × List Bool}
    {glue : α × ChoiceOut Msg → ProbComp Γ}
    {prepGuess : (α × ChoiceOut Msg) × Γ → ℕ × List Bool × List Bool}
    {post : ((α × ChoiceOut Msg) × Γ) × Bool → Out}
    (hprepChoose : ComputableInPolyTime prepChoose encX (encProd encUnary encBits))
    (hglue : IsPPTOn (encProd encX (encChoiceOut encMsg)) encΓ glue)
    (hprepGuess : ComputableInPolyTime prepGuess
      (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encGuessInput)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (adversary : AdversaryOf Msg)
      (B : StageControlProfile),
      WithinStageControl encMsg n B adversary →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let choice ← adversary.choose (prepChoose x).1 (prepChoose x).2
          let g ← glue (x, choice)
          let ⟨n', state, ct⟩ := prepGuess ((x, choice), g)
          let b ← adversary.guess n' state ct
          return post (((x, choice), g), b)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hraw⟩ :=
    exists_twoStage_controlTime hprepChoose hglue hprepGuess hpost
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B ⟨hchoose, hguess⟩ =>
    hraw n B (fun p => adversary.choose p.1 p.2)
      (fun ⟨n', state, ct⟩ => adversary.guess n' state ct) hchoose hguess⟩

/-- Lift a `ControlProfile` two-stage wrapper bound into scalar `WithinControlProfileUpTo` using
`twoStageWrapperControlBudget` and `stageGuessControlLen`. -/
theorem withinControlProfileUpTo_of_twoStageControl
    {α Out I₁ C₁ I₂ C₂ : Type} {encX : α ↪ List Bool} {encOut : Out ↪ List Bool}
    {encI₁ : I₁ ↪ List Bool} {encC₁ : C₁ ↪ List Bool}
    {encI₂ : I₂ ↪ List Bool} {encC₂ : C₂ ↪ List Bool}
    {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ} {B : StageControlBudgets}
    {stage₁ : I₁ → ProbComp C₁} {stage₂ : I₂ → ProbComp C₂} {red : α → ProbComp Out}
    (hwrap : ∀ B' : StageControlProfile,
      WithinControlProfile encI₁ encC₁ n B'.choose stage₁ →
      WithinControlProfile encI₂ encC₂ n B'.guess stage₂ →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B') red)
    (hs1 : WithinControlProfileUpTo encI₁ encC₁ (fun k => gluePoly c d (maxLen k)) n B.choose
      stage₁)
    (hs2 : WithinControlProfileUpTo encI₂ encC₂
      (fun k => stageGuessControlLen c d B.choose.steps (maxLen k)) n B.guess stage₂) :
    WithinControlProfileUpTo encX encOut maxLen n
      (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) red := by
  rcases hs1 with ⟨T₁, hT₁, hc₁⟩
  rcases hs2 with ⟨T₂, hT₂, hc₂⟩
  refine ⟨twoStageWrapperSteps c d T₁ T₂, fun m hm => ?_,
    hwrap ⟨⟨B.choose.tapes, B.choose.states, T₁⟩, ⟨B.guess.tapes, B.guess.states, T₂⟩⟩ hc₁ hc₂⟩
  have hm₁ := twoStageStep1_le_const hm hT₁
  have h12 :
      seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k) m ≤
        seqTime (twoStageStep1 c d (fun _ => B.choose.steps)) (fun k => 2 * gluePoly c d k)
          (maxLen n) := by
    have hg := gluePoly_mono_right c d hm₁
    simp only [seqTime] at hg ⊢
    omega
  have hm₂ := twoStageStep1_le_const h12 hT₂
  have h123 :
      seqTime (seqTime (twoStageStep1 c d T₁) (fun k => 2 * gluePoly c d k))
          (twoStageStep1 c d T₂) m ≤
        seqTime (seqTime (twoStageStep1 c d (fun _ => B.choose.steps))
            (fun k => 2 * gluePoly c d k))
          (twoStageStep1 c d (fun _ => B.guess.steps)) (maxLen n) := by
    dsimp only [seqTime] at h12 hm₂ ⊢
    omega
  have hg := gluePoly_mono_right c d h123
  dsimp only [twoStageWrapperControlBudget, twoStageWrapperSteps, seqTime] at h123 hg ⊢
  omega

/-- **Challenge-bit-uniform finite-control two-stage wrapper bound.** Merges the `false` and `true`
instances of `exists_twoStageWrapper_controlTime` into common overheads `(kGlue, sGlue, c, d)`
independent of `adversary`, `n`, and `bit : Bool`. -/
theorem exists_twoStageWrapper_bool_controlTime
    {α Γ Out Msg : Type} {encX : α ↪ List Bool} {encΓ : Γ ↪ List Bool}
    {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {prepChoose : α → ℕ × List Bool}
    {glue : Bool → α × ChoiceOut Msg → ProbComp Γ}
    {prepGuess : Bool → (α × ChoiceOut Msg) × Γ → ℕ × List Bool × List Bool}
    {post : ((α × ChoiceOut Msg) × Γ) × Bool → Out}
    (hprepChoose : ComputableInPolyTime prepChoose encX (encProd encUnary encBits))
    (hglue : ∀ bit : Bool, IsPPTOn (encProd encX (encChoiceOut encMsg)) encΓ (glue bit))
    (hprepGuess : ∀ bit : Bool, ComputableInPolyTime (prepGuess bit)
      (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encGuessInput)
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encX (encChoiceOut encMsg)) encΓ) encBool) encOut) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ ∀ (n : ℕ) (adversary : AdversaryOf Msg)
      (B : StageControlProfile) (bit : Bool),
      WithinStageControl encMsg n B adversary →
      WithinControlProfile encX encOut n (twoStageWrapperControlProfile kGlue sGlue c d B)
        (fun x => do
          let choice ← adversary.choose (prepChoose x).1 (prepChoose x).2
          let g ← glue bit (x, choice)
          let ⟨n', state, ct⟩ := prepGuess bit ((x, choice), g)
          let b ← adversary.guess n' state ct
          return post (((x, choice), g), b)) := by
  have hwrap (bit : Bool) :=
    exists_twoStageWrapper_controlTime hprepChoose (hglue bit) (hprepGuess bit) hpost
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hwrap false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hwrap true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega,
    fun n adversary B bit hA => ?_⟩
  cases bit
  · exact (h₀ n adversary B hA).mono
      (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact (h₁ n adversary B hA).mono
      (by dsimp only [twoStageWrapperControlProfile]; omega)
      (by dsimp only [twoStageWrapperControlProfile]; omega) fun _ =>
      twoStageWrapperSteps_le (by omega) (by omega) (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Lift a scalar length-capped `WithinStageControlUpTo` bound through a `ControlProfile` wrapper
reduction. -/
theorem withinControlProfileUpTo_of_twoStageWrapperControl
    {α Out Msg : Type} {encX : α ↪ List Bool} {encOut : Out ↪ List Bool} {encMsg : Msg ↪ List Bool}
    {maxLen : ℕ → ℕ} {n kGlue sGlue c d : ℕ} {B : StageControlBudgets}
    {adversary : AdversaryOf Msg} {red : α → ProbComp Out}
    (hwrap : ∀ B' : StageControlProfile,
      WithinStageControl encMsg n B' adversary →
      WithinControlProfile encX encOut n
        (twoStageWrapperControlProfile kGlue sGlue c d B') red)
    (hA : WithinStageControlUpTo encMsg (fun k => gluePoly c d (maxLen k))
      (fun k tChooseMax => stageGuessControlLen c d tChooseMax (maxLen k)) n B adversary) :
    WithinControlProfileUpTo encX encOut maxLen n
      (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) red :=
  withinControlProfileUpTo_of_twoStageControl (fun B' h1 h2 => hwrap B' ⟨h1, h2⟩) hA.1 hA.2

/-- Extract uniform `ControlProfile` realizations for both stages of a strict-PPT adversary. -/
theorem AdversaryOf.IsPPT.exists_withinStageControl {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinStageControl encMsg n B adversary := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hA.choose.on
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hA.guess
  refine ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

end

end Cslib.Crypto.Encryption

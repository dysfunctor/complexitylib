/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control bounds, converse, and refutation for bitwise encryption

Original library infrastructure equipping `Cslib.Crypto.Encryption.bitwiseEncrypt`
(`CslibFrontier/Crypto/Computational/Encryption/Bitwise.lean`) over arbitrary single-bit schemes
`(keyGen, encrypt)` with:

1. **Zero-loss single-bit converse** (`singleToWordAdversary`, `indcpa_of_indcpaOn_bitwiseEncrypt`).
2. **Bitwise finite-control stage overheads** (`BitwiseStageOverhead`), built from
   `ControlTime.SampleKeepStageOverhead` and
   `ControlTime.exists_withinControlProfile_sampleKeepPrepPost`.
3. **Zero-error dyadic finite-control transfer** (`exists_withinStageControl_bitwiseToSingle`,
   `indcpaControlWithin_bitwiseEncrypt`): lifts single-bit finite-control security
   (`WithinStageControl encBool`) through `bitwiseToSingle` with multiplicative loss
   `dyadicSize (maxLen n)` and zero additive error.
4. **Direct non-dyadic bounded-rejection transfer** (`bitwiseToSingleInterval`,
   `exists_withinStageControl_bitwiseToSingleInterval`, `isPPT_bitwiseToSingleInterval`,
   `advantage_bitwiseEncrypt_interval_le`, `indcpaControlWithin_bitwiseEncrypt_interval`): direct
   `m₀ → m₁` coordinate hybrid via `ProbComp.sampleUniformInterval` paying
   `maxLen n * ε₁ + (2 ^ attempts n)⁻¹`, beating `dyadicSize (maxLen n) * ε₁` at any common
   scalar `ε₁` whenever `(2 ^ attempts n)⁻¹ < (dyadicSize (maxLen n) - maxLen n) * ε₁`.
5. **Asymptotic recovery** (`indcpaOn_bitwiseEncrypt_of_controlWithin`,
   `wordINDCPA_bitwiseEncrypt_of_controlWithin`) and **equal-length necessity refutation**
   (`lengthDiffWordAdversary`, `isPPT_lengthDiffWordAdversary`,
   `advantage_game_bitwiseEncrypt_lengthDiff_eq_one`, `not_indcpaOf_bitwiseEncrypt`).

## Main definitions

* `Cslib.Crypto.Encryption.singleToWordAdversary`: lifts any single-bit `Adversary` to a `1`-bit
  `WordAdversary`.
* `Cslib.Crypto.Encryption.BitwiseStageOverhead`: bundled finite-control overhead constants for
  `samplePrepareControlProfile ∘ keepPrepPostControlProfile` stage lifts.
* `Cslib.Crypto.Encryption.bitwiseToSingleInterval`: direct `m₀ → m₁` coordinate hybrid reduction
  sampling the coordinate with `ProbComp.sampleUniformInterval`.
* `Cslib.Crypto.Encryption.lengthDiffWordAdversary`: strict-PPT word adversary distinguishing
  `([], [false])` by framed ciphertext length.

## Main results

* `Cslib.Crypto.Encryption.isPPT_singleToWordAdversary`,
  `Cslib.Crypto.Encryption.eval_gameOn_singleToWordAdversary`,
  `Cslib.Crypto.Encryption.indcpa_of_indcpaOn_bitwiseEncrypt`: zero-loss single-bit converse.
* `Cslib.Crypto.Encryption.exists_withinStageControl_bitwiseToSingle`,
  `Cslib.Crypto.Encryption.indcpaControlWithin_bitwiseEncrypt`: adversary-, `n`-, and
  `B`-independent finite-control lift and zero-error `dyadicSize (maxLen n) * ε₁` concrete
  transfer.
* `Cslib.Crypto.Encryption.exists_withinStageControl_bitwiseToSingleInterval`,
  `Cslib.Crypto.Encryption.isPPT_bitwiseToSingleInterval`,
  `Cslib.Crypto.Encryption.advantage_bitwiseEncrypt_interval_le`,
  `Cslib.Crypto.Encryption.indcpaControlWithin_bitwiseEncrypt_interval`: direct `m₀ → m₁`
  non-dyadic `maxLen n * ε₁ + (2 ^ attempts n)⁻¹` concrete transfer.
* `Cslib.Crypto.Encryption.indcpaOn_bitwiseEncrypt_of_controlWithin`,
  `Cslib.Crypto.Encryption.wordINDCPA_bitwiseEncrypt_of_controlWithin`: asymptotic `INDCPAOn` and
  `WordINDCPA` recovery from negligible finite-control single-bit bounds.
* `Cslib.Crypto.Encryption.isPPT_lengthDiffWordAdversary`,
  `Cslib.Crypto.Encryption.advantage_game_bitwiseEncrypt_lengthDiff_eq_one`,
  `Cslib.Crypto.Encryption.not_indcpaOf_bitwiseEncrypt`: unrestricted `INDCPAOf encBits` fails
  for `bitwiseEncrypt` on every `(keyGen, encrypt)` via `([], [false])`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (Claim 12.7 is the coordinate-hybrid context; the finite-control and
  bounded-rejection lifts are original formalization infrastructure).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-loss converse via single-bit challenge embedding -/

/-- Embed any single-bit adversary `D : Adversary` into `WordAdversary` by lifting its bit pair
`(b₀, b₁)` to `([b₀], [b₁])` and extracting the first framed ciphertext in `guess`. -/
def singleToWordAdversary (D : Adversary) : WordAdversary where
  choose n pk := do
    let choice ← D.choose n pk
    return { msg₀ := [choice.msg₀], msg₁ := [choice.msg₁], state := choice.state }
  guess n st ct :=
    D.guess n st ((frames ct).headD [])

/-- `singleToWordAdversary D` is uniform strict PPT whenever `D` is. -/
theorem isPPT_singleToWordAdversary {D : Adversary} (hD : D.IsPPT) :
    (singleToWordAdversary D).IsPPT where
  choose := by
    have _ := hD.choose.on
    realize_ppt [singleToWordAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    have _ := hD.guess
    realize_ppt [singleToWordAdversary, encGuessInput]

/-- On any scheme where `valid` accepts every `1`-bit pair `([b₀], [b₁])` on `(keyGen n).support`,
playing `gameOn valid keyGen (bitwiseEncrypt encrypt)` with `singleToWordAdversary D` has the exact
same distribution as playing single-bit `game keyGen encrypt` with `D`. -/
theorem eval_gameOn_singleToWordAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (D : Adversary) (bit : Bool) (n : ℕ)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true) :
    ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) (singleToWordAdversary D) bit n) =
      ProbComp.eval (game keyGen encrypt D bit n) := by
  simp only [gameOn, game, singleToWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine congrArg (PMF.bind _) (funext fun ⟨⟨b₀, b₁⟩, st⟩ => ?_)
  simp only [h1 keys hkeys, ↓reduceIte]
  have hbit :
      (if bit then ([b₁] : List Bool) else [b₀]) = [if bit then b₁ else b₀] := by
    cases bit <;> rfl
  rw [hbit]
  simp only [bitwiseEncrypt, List.mapM_cons, List.mapM_nil, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, frames_encList]
  rfl

/-- Asymptotic single-bit converse for `bitwiseEncrypt`: whenever `valid` admits all `1`-bit pairs
`([b₀], [b₁])` on supported keys (in particular for `WordINDCPA`), `INDCPAOn` security of
`bitwiseEncrypt encrypt` implies single-bit `INDCPA keyGen encrypt`. -/
theorem indcpa_of_indcpaOn_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (h : INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)) :
    INDCPA keyGen encrypt := by
  intro D hD
  simpa only [eval_gameOn_singleToWordAdversary valid keyGen encrypt D false _ (h1 _),
    eval_gameOn_singleToWordAdversary valid keyGen encrypt D true _ (h1 _)] using
    h (singleToWordAdversary D) (isPPT_singleToWordAdversary hD)

/-! ### Bitwise finite-control stage overheads -/

/-- Paired `(choose, guess)` finite-control overheads for bitwise-to-single-bit reductions. -/
structure BitwiseStageOverhead where
  /-- Overheads for the `choose` stage. -/
  choose : SampleKeepStageOverhead
  /-- Overheads for the `guess` stage. -/
  guess : SampleKeepStageOverhead

/-- Lift a `StageControlProfile` through `BitwiseStageOverhead`. -/
@[expose] def BitwiseStageOverhead.controlProfile (ov : BitwiseStageOverhead)
    (B : StageControlProfile) : StageControlProfile where
  choose := ov.choose.controlProfile B.choose
  guess := ov.guess.controlProfile B.guess

/-- Polynomial closure of the `choose` stage under `BitwiseStageOverhead.controlProfile`. -/
theorem BitwiseStageOverhead.polynomiallyBounded_choose (ov : BitwiseStageOverhead)
    {B : StageControlProfile} (hB : PolynomiallyBounded B.choose.profile) :
    PolynomiallyBounded (ov.controlProfile B).choose.profile :=
  ov.choose.polynomiallyBounded_profile hB

/-- Polynomial closure of the `guess` stage under `BitwiseStageOverhead.controlProfile`. -/
theorem BitwiseStageOverhead.polynomiallyBounded_guess (ov : BitwiseStageOverhead)
    {B : StageControlProfile} (hB : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (ov.controlProfile B).guess.profile :=
  ov.guess.polynomiallyBounded_profile hB

/-! ### Zero-error dyadic finite-control transfer via `bitwiseToSingle` -/

private theorem exists_withinControlProfile_bitwiseToSingle_guess
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b)) :
    ∃ ovG : SampleKeepStageOverhead,
      ∀ (valid : ℕ → List Bool → List Bool → List Bool → Bool) (maxLen : ℕ → ℕ)
        (n : ℕ) (adversary : WordAdversary) (B : ControlProfile),
        WithinControlProfile encGuessInput encBool n B
          (fun ⟨k, st, ct⟩ => adversary.guess k st ct) →
        WithinControlProfile encGuessInput encBool n (ovG.controlProfile B)
          (fun ⟨k, st, ct⟩ =>
            (bitwiseToSingle valid encrypt maxLen adversary).guess k st ct) := by
  obtain ⟨samp, prep, post, hsamp, hprep, hpost, hdecomp⟩ :=
    exists_bitwiseToSingle_guess_decomp hencrypt
  obtain ⟨ovG, _, _, _, _, hG⟩ := exists_withinControlProfile_sampleKeepPrepPost hsamp hprep hpost
  exact ⟨ovG, fun valid maxLen n adversary B hguess =>
    (hG n B (fun ⟨k, st, ct⟩ => adversary.guess k st ct) hguess).congr fun ⟨k, st, ct⟩ =>
      (hdecomp valid maxLen adversary k st ct).symm⟩

/-- **Finite-control reduction lift for `bitwiseToSingle`:** fixed overheads independent of
`adversary`, `n`, and `B` lift `WithinStageControl encBits` to `WithinStageControl encBool`. -/
theorem exists_withinStageControl_bitwiseToSingle
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)} {maxLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ∃ ov : BitwiseStageOverhead,
      ∀ (n : ℕ) (adversary : WordAdversary) (B : StageControlProfile),
        WithinStageControl encBits n B adversary →
        WithinStageControl encBool n (ov.controlProfile B)
          (bitwiseToSingle valid encrypt maxLen adversary) := by
  obtain ⟨postC, hpostC, hdecompC⟩ := exists_bitwiseToSingleAt_choose_decomp hvalid hmax
  have hsampC : IsPPTOn (encProd encUnary encBits) encUnary
      (fun x => ProbComp.sampleDyadicIndex (maxLen x.1)) :=
    isPPTOn_sampleDyadicIndex (hmax.comp (by fun_prop))
  obtain ⟨ovC, _, _, _, _, hC⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampC
    (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × ℕ => z.1) _ _) hpostC
  obtain ⟨ovG, hG⟩ := exists_withinControlProfile_bitwiseToSingle_guess hencrypt
  refine ⟨⟨ovC, ovG⟩, fun n adversary B ⟨hchoose, hguess⟩ => ⟨?_, ?_⟩⟩
  · refine (hC n B.choose (fun x => adversary.choose x.1 x.2) hchoose).congr fun ⟨k, pk⟩ => ?_
    rw [eval_bitwiseToSingle_choose]
    simp only [ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun split => by
      simpa only [ProbComp.eval_bind] using (hdecompC encrypt adversary split k pk).symm)
  · exact hG valid maxLen n adversary B.guess hguess

/-- **Zero-error dyadic finite-control IND-CPA transfer for `bitwiseEncrypt`:** lifts any
single-bit finite-control bound `ε₁` into `(dyadicSize (maxLen n)) * ε₁ n (ov.controlProfile B)`
with zero additive error and fixed `ε₁`-independent overheads `ov`. -/
theorem indcpaControlWithin_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)} {maxLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    ∃ ov : BitwiseStageOverhead, ∀ {ε₁ : ℕ → StageControlProfile → ℝ≥0},
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (game keyGen encrypt D false n))
        (fun D n => ProbComp.eval (game keyGen encrypt D true n))
        (WithinStageControl encBool) ε₁ →
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A false n))
        (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A true n))
        (WithinStageControl encBits)
        fun n B => (dyadicSize (maxLen n) : ℝ≥0) * ε₁ n (ov.controlProfile B) := by
  obtain ⟨ov, hlift⟩ := exists_withinStageControl_bitwiseToSingle (encrypt := encrypt)
    hvalid hencrypt hmax
  refine ⟨ov, fun {ε₁} hCPA => ?_⟩
  simpa only [add_zero] using Game.IndistinguishableWithin.of_reduction hCPA
    (bitwiseToSingle valid encrypt maxLen) (fun _ B => ov.controlProfile B)
    (fun n _ => (dyadicSize (maxLen n) : ℝ≥0)) (fun _ _ => 0)
    (fun n B A hA => hlift n A B hA)
    (fun n _ A _ => by
      simpa only [advantage, add_zero] using
        (advantage_bitwiseEncrypt_eq valid keyGen encrypt maxLen A n (hlen n)).le)

/-! ### Direct `m₀ → m₁` non-dyadic bounded-rejection transfer (`bitwiseToSingleInterval`) -/

/-- Direct `m₀ → m₁` coordinate-hybrid reduction using bounded rejection sampling
`ProbComp.sampleUniformInterval (maxLen n) (attempts n)` instead of `dyadicSize` padding: on
sampler exhaustion (`none`), invokes `bitwiseToSingleAt` at `maxLen n`, which unconditionally
rejects in both challenge worlds. -/
noncomputable def bitwiseToSingleInterval
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (maxLen attempts : ℕ → ℕ) (adversary : WordAdversary) : Adversary where
  choose n pk := do
    let split? ← ProbComp.sampleUniformInterval (maxLen n) (attempts n)
    (bitwiseToSingleAt valid encrypt maxLen adversary (split?.getD (maxLen n))).choose n pk
  guess := (bitwiseToSingle valid encrypt maxLen adversary).guess

/-- **Finite-control reduction lift for `bitwiseToSingleInterval`:** fixed overheads independent of
`adversary`, `n`, and `B` lift `WithinStageControl encBits` to `WithinStageControl encBool`. -/
theorem exists_withinStageControl_bitwiseToSingleInterval
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen attempts : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary) :
    ∃ ov : BitwiseStageOverhead,
      ∀ (n : ℕ) (adversary : WordAdversary) (B : StageControlProfile),
        WithinStageControl encBits n B adversary →
        WithinStageControl encBool n (ov.controlProfile B)
          (bitwiseToSingleInterval valid encrypt maxLen attempts adversary) := by
  obtain ⟨postC, hpostC, hdecompC⟩ := exists_bitwiseToSingleAt_choose_decomp hvalid hmax
  have hsampC : IsPPTOn (encProd encUnary encBits) (encSilentOption encUnary)
      (fun x => ProbComp.sampleUniformInterval (maxLen x.1) (attempts x.1)) :=
    isPPTOn_sampleUniformInterval (hmax.comp (by fun_prop)) (hattempts.comp (by fun_prop))
  have hpostI : ComputableInPolyTime
      (fun ⟨⟨⟨n, pk⟩, split?⟩, choice⟩ =>
        postC (((n, pk), split?.getD (maxLen n)), choice))
      (encProd (encProd (encProd encUnary encBits) (encSilentOption encUnary))
        (encChoiceOut encBits))
      (encChoiceOut encBool) := by
    have _ := hpostC
    have _ := hmax
    realize_ppt
  obtain ⟨ovC, _, _, _, _, hC⟩ := exists_withinControlProfile_sampleKeepPrepPost hsampC
    (by fun_prop : ComputableInPolyTime (fun z : (ℕ × List Bool) × Option ℕ => z.1) _ _) hpostI
  obtain ⟨ovG, hG⟩ := exists_withinControlProfile_bitwiseToSingle_guess hencrypt
  refine ⟨⟨ovC, ovG⟩, fun n adversary B ⟨hchoose, hguess⟩ => ⟨?_, ?_⟩⟩
  · refine (hC n B.choose (fun x => adversary.choose x.1 x.2) hchoose).congr fun ⟨k, pk⟩ => ?_
    dsimp only [bitwiseToSingleInterval]
    simp only [ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun split? => by
      simpa only [ProbComp.eval_bind] using
        (hdecompC encrypt adversary (split?.getD (maxLen k)) k pk).symm)
  · exact hG valid maxLen n adversary B.guess hguess

/-- Uniform strict-PPT admissibility of `bitwiseToSingleInterval`. -/
theorem isPPT_bitwiseToSingleInterval
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen attempts : ℕ → ℕ} {adversary : WordAdversary}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hA : adversary.IsPPT) :
    (bitwiseToSingleInterval valid encrypt maxLen attempts adversary).IsPPT := by
  obtain ⟨ov, hlift⟩ :=
    exists_withinStageControl_bitwiseToSingleInterval (encrypt := encrypt)
      hvalid hencrypt hmax hattempts
  obtain ⟨B, hBc, hBg, hwB⟩ := hA.exists_withinStageControl
  have ⟨hc, hg⟩ := hlift 0 adversary B (hwB 0)
  exact ⟨isPPTOn_of_withinControlProfile (ov.polynomiallyBounded_choose hBc) hc,
    isPPTOn_of_withinControlProfile (ov.polynomiallyBounded_guess hBg) hg⟩

private theorem eval_game_bitwiseToSingleInterval
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (maxLen attempts : ℕ → ℕ) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (game keyGen encrypt
        (bitwiseToSingleInterval valid encrypt maxLen attempts adversary) bit n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind fun split? =>
        split?.elim (PMF.pure false) fun split =>
          ProbComp.eval (game keyGen encrypt
            (bitwiseToSingleAt valid encrypt maxLen adversary split) bit n) := by
  dsimp only [game, gameOn, bitwiseToSingleInterval]
  simp only [↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
  pmf_swap with split?
  cases split? with
  | none =>
    simp only [Option.elim_none, Option.getD_none,
      bitwiseToSingle_guess_eq_at valid encrypt maxLen adversary (maxLen n)]
    simpa only [game, gameOn, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind] using
      eval_game_bitwiseToSingleAt_of_le valid keyGen encrypt maxLen adversary bit
        (le_refl (maxLen n))
  | some split =>
    simp only [Option.elim_some, Option.getD_some,
      bitwiseToSingle_guess_eq_at valid encrypt maxLen adversary split]

/-- **Direct non-dyadic coordinate-hybrid bound for `bitwiseEncrypt`:** bounds two-word
`gameOn valid keyGen (bitwiseEncrypt encrypt)` advantage directly (`m₀ → m₁`) by
`maxLen n * adv(bitwiseToSingleInterval) + (2 ^ attempts n)⁻¹`. -/
theorem advantage_bitwiseEncrypt_interval_le
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (maxLen attempts : ℕ → ℕ) (adversary : WordAdversary) (n : ℕ)
    (hlen : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    advantage (gameOn valid keyGen (bitwiseEncrypt encrypt) adversary) n ≤
      (maxLen n : ℝ≥0) *
        advantage (game keyGen encrypt
          (bitwiseToSingleInterval valid encrypt maxLen attempts adversary)) n +
      ((2 : ℝ≥0) ^ attempts n)⁻¹ := by
  have hhyb := Game.advantage_hybrid_interval_le (maxLen n) (attempts n)
    (fun split => ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary split n))
  rw [eval_bitwiseHybridGameOn_zero, eval_bitwiseHybridGameOn_of_le valid keyGen encrypt
    adversary hlen] at hhyb
  have hadv : advantage (game keyGen encrypt
        (bitwiseToSingleInterval valid encrypt maxLen attempts adversary)) n =
      Game.advantage
        ((ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind
          fun split? => split?.elim (PMF.pure false) fun split =>
            ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary split n))
        ((ProbComp.eval (ProbComp.sampleUniformInterval (maxLen n) (attempts n))).bind
          fun split? => split?.elim (PMF.pure false) fun split =>
            ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary (split + 1) n)) := by
    unfold advantage
    simpa only [one_mul] using Game.advantage_eq_mul_of_sub_eq (c := 1) (by
      rw [NNReal.coe_one, eval_game_bitwiseToSingleInterval, eval_game_bitwiseToSingleInterval]
      refine Game.succProbability_bind_gap _ _ _ _ _ 1 fun split? hsupp => ?_
      cases split? with
      | none => simp
      | some split =>
        have hlt : split < maxLen n := by
          by_contra h
          rw [PMF.mem_support_iff, ProbComp.eval_sampleUniformInterval_some,
            ite_eq_right h] at hsupp
          exact hsupp rfl
        simpa only [Option.elim_some, one_mul] using
          (bitwiseHybridGameOn_step_gap valid keyGen encrypt maxLen adversary hlt
            fun keys hkeys m₀ m₁ hv => (hlen keys hkeys m₀ m₁ hv).1).symm)
  rw [← hadv] at hhyb
  exact hhyb

/-- **Direct non-dyadic finite-control IND-CPA transfer for `bitwiseEncrypt`:** lifts any
single-bit finite-control bound `ε₁` directly (`m₀ → m₁`) into
`maxLen n * ε₁ n (ov.controlProfile B) + (2 ^ attempts n)⁻¹` with fixed `ε₁`-independent
overheads `ov`. -/
theorem indcpaControlWithin_bitwiseEncrypt_interval
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen attempts : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hattempts : ComputableInPolyTime attempts encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    ∃ ov : BitwiseStageOverhead, ∀ {ε₁ : ℕ → StageControlProfile → ℝ≥0},
      Game.IndistinguishableWithin
        (fun D n => ProbComp.eval (game keyGen encrypt D false n))
        (fun D n => ProbComp.eval (game keyGen encrypt D true n))
        (WithinStageControl encBool) ε₁ →
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A false n))
        (fun A n => ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) A true n))
        (WithinStageControl encBits)
        fun n B =>
          (maxLen n : ℝ≥0) * ε₁ n (ov.controlProfile B) + ((2 : ℝ≥0) ^ attempts n)⁻¹ := by
  obtain ⟨ov, hlift⟩ :=
    exists_withinStageControl_bitwiseToSingleInterval (encrypt := encrypt)
      hvalid hencrypt hmax hattempts
  refine ⟨ov, fun {ε₁} hCPA => Game.IndistinguishableWithin.of_reduction hCPA
    (bitwiseToSingleInterval valid encrypt maxLen attempts) (fun _ B => ov.controlProfile B)
    (fun n _ => (maxLen n : ℝ≥0)) (fun n _ => ((2 : ℝ≥0) ^ attempts n)⁻¹)
    (fun n B A hA => hlift n A B hA)
    (fun n _ A _ => advantage_bitwiseEncrypt_interval_le valid keyGen encrypt maxLen attempts
      A n (hlen n))⟩

/-! ### Asymptotic recovery from finite-control single-bit security -/

private theorem indcpa_of_stageControlWithin
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (game keyGen encrypt D false n))
      (fun D n => ProbComp.eval (game keyGen encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b) :
    INDCPA keyGen encrypt := by
  intro D hD
  obtain ⟨B, hBc, hBg, hwB⟩ := hD.exists_withinStageControl
  exact negligible_of_le (hneg B hBc hBg) fun n => hCPA n B D (hwB n)

/-- Recover bounded-word `INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)` from
finite-control single-bit IND-CPA (`WithinStageControl encBool`) for any `PolynomiallyBounded`
length cap `maxLen` (not required to be computable). -/
theorem indcpaOn_bitwiseEncrypt_of_controlWithin
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (game keyGen encrypt D false n))
      (fun D n => ProbComp.eval (game keyGen encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b))
    (hmax : PolynomiallyBounded maxLen)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt) := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hmax
  have hcap : ComputableInPolyTime (fun n => c * (n + 1) ^ d) encUnary encUnary := by fun_prop
  exact (indcpa_of_stageControlWithin hCPA hneg).indcpaOn_bitwiseEncrypt hvalid hencrypt hcap
    (fun n keys hkeys m₀ m₁ hv =>
      ⟨(hlen n keys hkeys m₀ m₁ hv).1, (hlen n keys hkeys m₀ m₁ hv).2.trans (hle n)⟩)

/-- Recover full equal-length `WordINDCPA keyGen (bitwiseEncrypt encrypt)` from finite-control
single-bit IND-CPA (`WithinStageControl encBool`) when `keyGen` produces public keys of
polynomially bounded length. -/
theorem wordINDCPA_bitwiseEncrypt_of_controlWithin
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {pkBound : ℕ → ℕ} {ε₁ : ℕ → StageControlProfile → ℝ≥0}
    (hpkBound : PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ pkBound n)
    (hCPA : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (game keyGen encrypt D false n))
      (fun D n => ProbComp.eval (game keyGen encrypt D true n))
      (WithinStageControl encBool) ε₁)
    (hneg : ∀ b : StageControlProfile,
      PolynomiallyBounded b.choose.profile → PolynomiallyBounded b.guess.profile →
        Negligible fun n => ε₁ n b)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b)) :
    WordINDCPA keyGen (bitwiseEncrypt encrypt) :=
  (indcpa_of_stageControlWithin hCPA hneg).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    hpkBound hpkLen hencrypt

/-! ### Equal-length admissibility necessity refutation -/

/-- Two-stage word adversary submitting `([], [false])` and checking `(frames ct).length == 0`,
refuting unrestricted `INDCPAOf encBits` for `bitwiseEncrypt encrypt` on every `(keyGen, encrypt)`
regardless of single-bit hiding. -/
@[expose] def lengthDiffWordAdversary : WordAdversary where
  choose _ _ := pure { msg₀ := [], msg₁ := [false], state := [] }
  guess _ _ ct := pure ((frames ct).length == 0)

/-- Uniform strict-PPT admissibility of `lengthDiffWordAdversary`. -/
theorem isPPT_lengthDiffWordAdversary : lengthDiffWordAdversary.IsPPT where
  choose := by realize_ppt [lengthDiffWordAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    realize_ppt [lengthDiffWordAdversary, encGuessInput]

/-- Exact advantage `1` of `lengthDiffWordAdversary` against unrestricted
`game keyGen (bitwiseEncrypt encrypt)` for every `(keyGen, encrypt)`. -/
theorem advantage_game_bitwiseEncrypt_lengthDiff_eq_one
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)) (n : ℕ) :
    advantage (game keyGen (bitwiseEncrypt encrypt) lengthDiffWordAdversary) n = 1 := by
  have h0 : ProbComp.eval (game keyGen (bitwiseEncrypt encrypt)
      lengthDiffWordAdversary false n) = PMF.pure true := by
    simp [game, gameOn, lengthDiffWordAdversary, bitwiseEncrypt,
      ProbComp.eval_map, frames_encList, PMF.map, Function.comp_def, PMF.bind_const]
  have h1 : ProbComp.eval (game keyGen (bitwiseEncrypt encrypt)
      lengthDiffWordAdversary true n) = PMF.pure false := by
    simp [game, gameOn, lengthDiffWordAdversary, bitwiseEncrypt,
      ProbComp.eval_map, frames_encList, PMF.map, Function.comp_def, PMF.bind_const]
  unfold advantage
  rw [h0, h1, Game.advantage_pure_of_ne (by decide)]

/-- Unrestricted `INDCPAOf encBits` fails for `bitwiseEncrypt encrypt` on every `(keyGen, encrypt)`
via the unequal-length pair `([], [false])`. -/
theorem not_indcpaOf_bitwiseEncrypt
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)) :
    ¬ INDCPAOf encBits keyGen (bitwiseEncrypt encrypt) := by
  intro h
  have hneg := h lengthDiffWordAdversary isPPT_lengthDiffWordAdversary
  simp_rw [advantage_game_bitwiseEncrypt_lengthDiff_eq_one keyGen encrypt] at hneg
  exact not_negligible_const one_ne_zero hneg

end Cslib.Crypto.Encryption

/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA.Concrete
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Checked witnesses for the Canetti–Halevi–Katz / Kiltz transform

Exercises `TagPKE`, `CHKCiphertext`, `TagPKE.cca2_correct`, and `TagPKE.cca2Advantage_le` across
non-degenerate schemes and boundary cases:

1. **Correctness and signature-tamper rejection**: `xorTagPKE` and `parityOTS` are both correct,
   `cca2_correct` recovers `some μ` on every honest ciphertext, and flipping the signature makes
   `cca2Decrypt` reject with `none`.
2. **Strong-vs-existential one-time forgery separation and live Phase-2 malleability**: against
   `malleableOTS` (which accepts both `false` and `true` as signatures on any message), a Phase-2
   adversary flipping `c.sig` achieves `cca2Advantage = 1 / 2`, and `cca2ToForger` achieves
   `oneTimeSufCmaExperiment.succProbability = 1` while its existential forgery probability
   `oneTimeEufCmaExperiment.succProbability = 0`.
3. **Live Phase-1 attack and zero-query Phase-1 forgery**: `leakTagPKE` reveals its secret key via
   a Phase-1 decryption query on tag `false`, giving `cca2Advantage = 1 / 2` and
   `selTagAdvantage (cca2ToSelTag ...) = 1 / 2` with zero Phase-2 queries; a Phase-1 adversary
   submitting a valid signature under `vk*` triggers `cca2ToForger`'s zero-signing-query branch
   with `oneTimeSufCmaExperiment.succProbability = 1`.
4. **Non-injective `encodeVK` counterexample and zero-advantage CHK bound**: a constant `encodeVK`
   breaks oracle simulation (`cca2Decrypt` answers where `restrictedDec` refuses), while on a
   hiding `TagPKE` with the correct `parityOTS`, `Game.uniform_bool_bind_map_beq_const` gives
   `selTagAdvantage = 0`, `oneTimeSufCmaExperiment.succProbability = 0`, and `cca2Advantage = 0`.
5. **Typed `PKE` CPA and CPA-oracle separation (absorbed from `PKEScheme`)**: `maskPKE` is correct
   and its challenge bits are separated with advantage `1` in both `PKE.cpaExperiment` (via
   `unmask`) and `PKE.cpaOracleExperiment` / `oracleUnmask.toTwoStage` (via
   `PKE.cpaOracleExperiment_eq_cpaExperiment`).
6. **Deterministic CPA-oracle breaks and `parityMask` separation**: exercises
   `Encryption.not_wordINDCPAOracleOn_of_deterministic` for an arbitrary unconstrained tag
   function `f : ℕ → List Bool → Bool` (no `IsPPTOn encrypt` or `PKE.Correct` hypothesis),
   the `parityMaskDecrypt` `some`/`none` length guard, and a concrete `n = 3` (`10 ≤ 3 * 3 + 1`)
   `pureAdv` non-vacuity witness for `Encryption.advantage_gameOn_parityMask_eq_zero_of_steps_le`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ ProbComp α) s = pure (a, s) := rfl

private theorem guessingAdvantage_pure_true :
    Game.guessingAdvantage (PMF.pure true) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  simp [Game.succProbability]
  norm_num

private abbrev xorTagPKE : TagPKE Bool Bool Bool Bool where
  keyGen := pure (true, true)
  encrypt pk tag μ := pure (μ ^^ pk ^^ tag)
  decrypt sk _ tag ct := some (ct ^^ sk ^^ tag)

private abbrev parityOTS : Signature.Scheme Bool Bool Bool Bool where
  keyGen := pure (true, true)
  sign sk m := pure (m ^^ sk)
  verify vk m σ := σ == (m ^^ vk)

private theorem xorTagPKE_correct : xorTagPKE.Correct := by
  intro keys hkeys tag μ ct hct
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hct
  subst hkeys hct
  cases tag <;> cases μ <;> decide

private theorem parityOTS_correct : parityOTS.Correct := by
  intro keys hkeys m σ hσ
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys hσ
  cases m <;> decide

/-- Honest CHK ciphertexts under `xorTagPKE` and `parityOTS` decrypt to `some μ` via
`TagPKE.cca2_correct`, and flipping the signature bit causes `cca2Decrypt` to reject (`none`). -/
example :
    (∀ μ, ∀ c ∈ (ProbComp.eval (xorTagPKE.cca2Encrypt (OTS := parityOTS) id true μ)).support,
      xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true c = some μ) ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true ⟨true, true, false⟩ = some true ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true ⟨true, true, true⟩ = none := by
  have hk : (true, true) ∈ (ProbComp.eval xorTagPKE.keyGen).support := by
    simp [ProbComp.eval_pure]
  exact ⟨fun μ _ hc => TagPKE.cca2_correct (S := xorTagPKE) (OTS := parityOTS) id
      xorTagPKE_correct parityOTS_correct hk μ hc,
    by simp [TagPKE.cca2Decrypt], by simp [TagPKE.cca2Decrypt]⟩

/-! ### Strong vs. existential OTS separation and Phase-2 malleability -/

private abbrev malleableOTS : Signature.Scheme Bool Unit Bool Bool where
  keyGen := pure (true, ())
  sign _ _ := pure false
  verify vk _ _ := vk

private def malleableAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := pure ()
  phase2 _ c := do
    let ans ← ProbOracleComp.query ⟨c.vk, c.ct, !c.sig⟩
    return ans.getD false

private theorem malleable_forge_eval (fresh : Bool → Bool → List (Bool × Bool) → Bool) (r : Bool)
    (hfresh : ∀ μ : Bool, fresh μ true [(μ, false)] = r) :
    ProbComp.eval (forgeExperiment malleableOTS.keyGen
      (Signer.ofSign malleableOTS.sign).oneTime (fun vk _ => malleableOTS.verify vk) fresh
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure r := by
  simp only [eval_forgeExperiment_eq, TagPKE.cca2ToForger, malleableAdv, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def]
  drop_uniform with μ
  cases μ
  · dsimp only [StateT.run]
    simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind, hfresh false]
  · dsimp only [StateT.run]
    simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind, hfresh true]

/-- Flipping `c.sig` breaks IND-CCA2 against `malleableOTS` (`cca2Advantage = 1 / 2`), and
`cca2ToForger` achieves strong forgery probability `1` while its existential forgery probability is
`0` (witnessing why strong OTS is required). -/
example :
    xorTagPKE.cca2Advantage (OTS := malleableOTS) id malleableAdv = 1 / 2 ∧
    (malleableOTS.oneTimeSufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)).succProbability = 1 ∧
    (malleableOTS.oneTimeEufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)).succProbability = 0 := by
  have hcca : ProbComp.eval (xorTagPKE.cca2Game (OTS := malleableOTS) id malleableAdv) =
      PMF.pure true := by
    simp only [TagPKE.cca2Game, TagPKE.cca2Encrypt, TagPKE.cca2Decrypt, malleableAdv,
      ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    drop_uniform with μ
    cases μ <;> simp
  have hsuf : ProbComp.eval (malleableOTS.oneTimeSufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure true :=
    malleable_forge_eval freshPair true (fun μ => by cases μ <;> simp [freshPair])
  have heuf : ProbComp.eval (malleableOTS.oneTimeEufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure false :=
    malleable_forge_eval freshMessage false (fun μ => by cases μ <;> simp [freshMessage])
  refine ⟨?_, ?_, ?_⟩
  · rw [TagPKE.cca2Advantage, hcca, guessingAdvantage_pure_true]
  · rw [Experiment.succProbability, hsuf]
    simp [Game.succProbability]
  · rw [Experiment.succProbability, heuf]
    simp [Game.succProbability]

/-! ### Live Phase-1 decryption query and zero-signing-query Phase-1 forgery -/

private noncomputable abbrev leakTagPKE : TagPKE Bool Bool Bool Bool where
  keyGen := (fun k => (k, k)) <$> ProbComp.uniform Bool
  encrypt pk _ μ := pure (μ ^^ pk)
  decrypt sk _ tag ct := if tag = false then some sk else some (ct ^^ sk)

private def phase1LeakAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Bool
  phase1 _ := do
    let ans ← ProbOracleComp.query ⟨false, false, false⟩
    return ans.getD false
  phase2 sk c := pure (c.ct ^^ sk)

private def phase1ForgeAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query ⟨true, false, true⟩
    return ()
  phase2 _ _ := pure false

/-- Phase 1 decryption queries are live in both `cca2Game` and `selTagGame`: `phase1LeakAdv` makes
one Phase-1 query on tag `false` and zero Phase-2 queries, achieving `cca2Advantage = 1 / 2` and
`selTagAdvantage (cca2ToSelTag ...) = 1 / 2`. In addition, `phase1ForgeAdv` submits a valid
signature under `vk* = true` in Phase 1, triggering `cca2ToForger`'s zero-signing-query branch with
strong forgery probability `1`. -/
example :
    leakTagPKE.cca2Advantage (OTS := parityOTS) id phase1LeakAdv = 1 / 2 ∧
    leakTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id phase1LeakAdv) = 1 / 2 ∧
    (parityOTS.oneTimeSufCmaExperiment
      (leakTagPKE.cca2ToForger (OTS := parityOTS) id phase1ForgeAdv)).succProbability = 1 := by
  have hcca : ProbComp.eval (leakTagPKE.cca2Game (OTS := parityOTS) id phase1LeakAdv) =
      PMF.pure true := by
    simp only [TagPKE.cca2Game, TagPKE.cca2Encrypt, TagPKE.cca2Decrypt, phase1LeakAdv,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, Function.comp_def]
    drop_uniform with k
    drop_uniform with μ
    cases k <;> cases μ <;> simp
  have hsel : ProbComp.eval
      (leakTagPKE.selTagGame (TagPKE.cca2ToSelTag (OTS := parityOTS) id phase1LeakAdv)) =
      PMF.pure true := by
    simp only [TagPKE.selTagGame, TagPKE.cca2ToSelTag, TagPKE.restrictedDec, phase1LeakAdv,
      ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbOracleComp.run_simulate,
      ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      pmf_norm, Function.comp_def]
    drop_uniform with k
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, beq_self_eq_true,
      ProbOracleComp.run_query, ProbComp.eval_pure, PMF.pure_bind]
    drop_uniform with μ
    cases k <;> cases μ <;> simp
  have hforge : ProbComp.eval (parityOTS.oneTimeSufCmaExperiment
      (leakTagPKE.cca2ToForger (OTS := parityOTS) id phase1ForgeAdv)) = PMF.pure true := by
    simp only [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
      TagPKE.cca2ToForger, phase1ForgeAdv, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def, freshPair]
    drop_uniform with k
    cases k
    · dsimp only [StateT.run]
      simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
    · dsimp only [StateT.run]
      simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · rw [TagPKE.cca2Advantage, hcca, guessingAdvantage_pure_true]
  · rw [TagPKE.selTagAdvantage, hsel, guessingAdvantage_pure_true]
  · rw [Experiment.succProbability, hforge]
    simp [Game.succProbability]

/-! ### Non-injective `encodeVK` counterexample and zero-advantage CHK bound -/

/-- When `encodeVK` is not injective (`fun _ => false`), `cca2Decrypt` answers a valid ciphertext
under `vk' = false ≠ true = vk*` while `restrictedDec` refuses tag `encodeVK false = encodeVK true`,
witnessing why `Function.Injective encodeVK` is required in `cca2Advantage_le`. -/
example :
    let enc : Bool → Bool := fun _ => false
    let c' : CHKCiphertext Bool Bool Bool := ⟨false, false, false⟩
    c'.vk ≠ true ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) enc true true c' = some true ∧
    xorTagPKE.restrictedDec true true (enc true) (enc c'.vk, c'.ct) = none :=
  ⟨by decide, by simp [TagPKE.cca2Decrypt], by simp [TagPKE.restrictedDec]⟩

private noncomputable abbrev hidingTagPKE : TagPKE Unit Unit Bool Bool where
  keyGen := pure ((), ())
  encrypt _ _ _ := ProbComp.uniform Bool
  decrypt _ _ _ _ := none

private abbrev benignAdv : BitCCA2Adversary Unit (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query ⟨false, false, false⟩
    return ()
  phase2 _ _ := do
    let _ ← ProbOracleComp.query ⟨false, true, true⟩
    return false

private theorem hidingTagPKE_selTagAdvantage_eq_zero (A : TagPKE.SelTagAdversary Unit Bool Bool) :
    hidingTagPKE.selTagAdvantage A = 0 := by
  simp only [TagPKE.selTagAdvantage, Game.guessingAdvantage, TagPKE.selTagGame,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  have hinner (st1 : A.St) (tag : Bool) :
      ((PMF.uniformOfFintype Bool).bind fun μ =>
        (PMF.uniformOfFintype Bool).bind fun ct =>
          (ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).bind fun μ' => PMF.pure (μ' == μ)) =
      PMF.uniformOfFintype Bool := by
    have hmap : ∀ μ : Bool,
        ((PMF.uniformOfFintype Bool).bind fun ct =>
          (ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).bind fun μ' => PMF.pure (μ' == μ)) =
        ((PMF.uniformOfFintype Bool).bind fun ct =>
          ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).map (· == μ) := by
      intro μ
      simp only [PMF.map, PMF.bind_bind]
      rfl
    simp_rw [hmap]
    exact Game.uniform_bool_bind_map_beq_const _
  simp only [hinner, PMF.bind_const, Game.advantage_self]

/-- On `hidingTagPKE` with the correct `parityOTS`, `benignAdv` queries only `vk' = false ≠ vk*`,
so `selTagAdvantage = 0` (via `Game.uniform_bool_bind_map_beq_const`), `cca2ToForger` achieves
forging probability `0`, and `cca2Advantage_le` yields `cca2Advantage = 0`. -/
example :
    hidingTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv) = 0 ∧
    (parityOTS.oneTimeSufCmaExperiment
      (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability = 0 ∧
    hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv = 0 := by
  have hsel := hidingTagPKE_selTagAdvantage_eq_zero
    (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv)
  have hforge : (parityOTS.oneTimeSufCmaExperiment
      (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability = 0 := by
    have heval : ProbComp.eval (parityOTS.oneTimeSufCmaExperiment
        (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)) = PMF.pure false := by
      have hstep (q : CHKCiphertext Bool Bool Bool)
          (O : CHKCiphertext Bool Bool Bool →
            StateT (Option (Bool × Bool)) ProbComp (Option Bool))
          (hO : O q none = pure (none, none)) :
          ProbComp.eval (((ProbOracleComp.query q).runState O).run none) =
            PMF.pure (none, none) := by
        rw [ProbOracleComp.runState_query]
        exact congrArg ProbComp.eval hO
      simp only [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
        TagPKE.cca2ToForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def, freshPair]
      rw [hstep _ _ (by simp)]
      simp only [PMF.pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
        StateT.run_bind, StateT.run_lift, ProbOracleComp.logOracle_run, Signer.oneTime_nil,
        Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map, pmf_norm]
      drop_uniform with μ
      drop_uniform with ct
      cases ct
      · dsimp only [StateT.run]
        simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
      · dsimp only [StateT.run]
        simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
    rw [Experiment.succProbability, heval]
    simp [Game.succProbability]
  have hle : hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv ≤ 0 := by
    calc hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv
        ≤ hidingTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv) +
            (parityOTS.oneTimeSufCmaExperiment
              (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability :=
          hidingTagPKE.cca2Advantage_le (OTS := parityOTS) id Function.injective_id benignAdv
      _ = 0 := by rw [hsel, hforge, add_zero]
  exact ⟨hsel, hforge, le_antisymm hle zero_le⟩

/-! ### Typed `PKE` CPA and CPA-oracle separation witness -/

private noncomputable def maskPKE : PKE Bool Bool Bool Bool where
  keyGen := do
    let key ← ProbComp.uniform Bool
    pure (key, key)
  encrypt pk m := pure (m ^^ pk)
  decrypt sk c := some (c ^^ sk)

example : maskPKE.Correct := by
  intro keys hkeys m c hc
  simp only [maskPKE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
  obtain ⟨key, -, rfl⟩ := hkeys
  simp [maskPKE, hc]

private def unmask : TwoStage Bool (MessagePair Bool) Bool Bool Bool where
  choose pk := pure (⟨false, true⟩, pk)
  guess pk c := pure (c ^^ pk)

private def oracleUnmask : PKE.CPAOracleAdversary Bool Bool Bool Bool where
  choose _ := do
    let mask ← ProbOracleComp.query false
    pure (⟨false, true⟩, mask)
  guess mask c := pure (c ^^ mask)

/-- `maskPKE` separates the two challenge bits with advantage `1` in both `cpaExperiment` and
`cpaOracleExperiment` (and via `oracleUnmask.toTwoStage`). -/
example :
    Experiment.advantage (maskPKE.cpaExperiment (fun _ _ _ => true) unmask false)
        (maskPKE.cpaExperiment (fun _ _ _ => true) unmask true) = 1 ∧
      Experiment.advantage
        (maskPKE.cpaExperiment (fun _ _ _ => true) (oracleUnmask.toTwoStage maskPKE) false)
        (maskPKE.cpaExperiment (fun _ _ _ => true) (oracleUnmask.toTwoStage maskPKE) true) = 1 := by
  have hconst (c : Bool) : (PMF.uniformOfFintype Bool).map (fun _ => c) = PMF.pure c :=
    PMF.map_const _ _
  have h1 (b : Bool) :
      ProbComp.eval (maskPKE.cpaExperiment (fun _ _ _ => true) unmask b) = PMF.pure b := by
    cases b <;> simp [PKE.cpaExperiment, lrExperiment, maskPKE, unmask, hconst]
  have h2 (b : Bool) :
      ProbComp.eval (maskPKE.cpaOracleExperiment (fun _ _ _ => true) oracleUnmask b) =
        PMF.pure b := by
    cases b <;> simp [PKE.cpaOracleExperiment, maskPKE, oracleUnmask, hconst]
  refine ⟨?_, ?_⟩
  · rw [Experiment.advantage, h1, h1]
    simp [Game.advantage, Game.succProbability]
  · rw [← PKE.cpaOracleExperiment_eq_cpaExperiment, ← PKE.cpaOracleExperiment_eq_cpaExperiment,
      Experiment.advantage, h2, h2]
    simp [Game.advantage, Game.succProbability]

/-! ### Word-level CHK non-vacuity and canonical-framing boundary witnesses -/

private def plaintextTagPKE : WordTagPKE where
  keyGen _ := pure ([], [])
  encrypt _ _ _ μ := pure [μ]
  decrypt _ _ _ _ ct := match ct with | [b] => some b | _ => none

private theorem plaintextTagPKE_correct : plaintextTagPKE.Correct := by
  intro n keys _ tag μ ct hct
  simp only [plaintextTagPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  rfl

private def trivialWordOTS : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := fun _ _ _ _ _ _ _ => rfl

private def leakSelTagAdv : WordSelTagAdversary where
  commit _ := pure ([], [])
  phase1 _ st _ := pure st
  phase2 _ _ ct := pure (ct.headD false)

private theorem isPPT_leakSelTagAdv : leakSelTagAdv.IsPPT where
  commit := by realize_ppt [leakSelTagAdv]
  phase1 := by realize_ppt [leakSelTagAdv]
  phase2 := by realize_ppt [leakSelTagAdv]

/-- Non-vacuity witness for `WordTagPKE.SelTagCCA`: the plaintext-exposing tag-based scheme
`plaintextTagPKE` fails `SelTagCCA` against the strict oracle-PPT adversary `leakSelTagAdv`
(guessing advantage `1 / 2` at every security parameter). -/
theorem not_selTagCCA_plaintextTagPKE : ¬ plaintextTagPKE.SelTagCCA := by
  intro h
  have hneg := h.negligible leakSelTagAdv isPPT_leakSelTagAdv
  have hval : (fun n => Game.guessingAdvantage (ProbComp.eval (plaintextTagPKE.selTagGame
      leakSelTagAdv n))) = fun _ => (1 : ℝ≥0) / 2 := funext fun n => by
    have heval : ProbComp.eval (plaintextTagPKE.selTagGame leakSelTagAdv n) = PMF.pure true := by
      simp only [WordTagPKE.selTagGame, plaintextTagPKE, leakSelTagAdv, OracleComp.interpret_pure,
        StateT.run_pure, pmf_norm, List.headD_cons, beq_self_eq_true]
      exact PMF.bind_const (ProbComp.eval (ProbComp.uniform Bool)) (PMF.pure true)
    apply NNReal.coe_injective
    rw [heval, Game.coe_guessingAdvantage]
    simp [Game.succProbability]
    norm_num
  rw [hval] at hneg
  exact not_negligible_const (by positivity) hneg

/-- Boundary witness: `TagPKE.wordDecrypt` recovers honestly encrypted bits via
`TagPKE.word_correct` on canonically framed ciphertexts and rejects malformed framing (`[]`,
lacking delimiters) even when the signature verifier always accepts (`trivialWordOTS`). -/
example :
    (∀ μ : Bool,
      ∀ cWord ∈ (ProbComp.eval
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0 [] μ)).support,
        TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0
          (Cslib.Encoding.delimit [] ++ []) cWord = some μ) ∧
    TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0
      (Cslib.Encoding.delimit [] ++ []) [] = none := by
  have hk : ([], Cslib.Encoding.delimit [] ++ []) ∈
      (ProbComp.eval (TagPKE.wordKeyGen plaintextTagPKE 0)).support := by
    simp [TagPKE.wordKeyGen, plaintextTagPKE, ProbComp.eval_pure]
  exact ⟨fun μ cWord hc => TagPKE.word_correct trivialWordOTS (fun _ vk => vk)
      plaintextTagPKE_correct 0 ([], Cslib.Encoding.delimit [] ++ []) hk μ cWord hc,
    by decide⟩

/-! ### Concrete CHK query bounds and `1`-query IND-CCA2 breaks -/

example :
    let q₁ := 1
    let q₂ := 1
    (∀ st pk,
      ((TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv).phase1 st pk).IsQueryBounded q₁) ∧
    (∀ st ct,
      ((TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv).phase2 st ct).IsQueryBounded q₂) ∧
    (∀ vk, (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv vk).IsQueryBounded 1) := by
  refine ⟨fun st pk => TagPKE.isQueryBounded_cca2ToSelTag_phase1 id benignAdv st pk
      ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0),
    fun st ct => TagPKE.isQueryBounded_cca2ToSelTag_phase2 id benignAdv st ct
      (fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0),
    fun vk => TagPKE.isQueryBounded_cca2ToForger hidingTagPKE id benignAdv vk⟩

/-- Concrete word-level query-budget and pointwise advantage check on `plaintextTagPKE` and
`trivialWordOTS` (`sigBound = 0`, `encodeVK 0 = id`; non-vacuity / API check only, since both
primitives are trivially insecure). -/
example :
    let adv := TagPKE.malleableOtsCca2Adv (fun _ _ sig => [!sig.headD false])
    (∀ st pk,
      ((TagPKE.wordCca2ToSelTag trivialWordOTS (fun _ vk => vk) adv).phase1 0 st pk).IsQueryBounded
        0) ∧
    (∀ st ct,
      ((TagPKE.wordCca2ToSelTag trivialWordOTS (fun _ vk => vk) adv).phase2 0 st ct).IsQueryBounded
        1) ∧
    (∀ vk,
      (TagPKE.wordCca2ToForger plaintextTagPKE trivialWordOTS (fun _ vk => vk) (fun _ _ => 0) adv 0
        vk).IsQueryBounded 1) ∧
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk))
          (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk)) adv false 0))
        (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk))
          (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk)) adv true 0)) ≤
      2 * (Game.guessingAdvantage
            (ProbComp.eval (plaintextTagPKE.selTagGame
              (TagPKE.wordCca2ToSelTag trivialWordOTS (fun _ vk => vk) adv) 0)) +
          Game.succProbability (ProbComp.eval (trivialWordOTS.sufOneTimeGame
            (TagPKE.wordCca2ToForger plaintextTagPKE trivialWordOTS (fun _ vk => vk)
              (fun _ _ => 0) adv) 0))) := by
  intro adv
  have hQ := TagPKE.isQueryBounded_malleableOtsCca2Adv (fun _ _ sig => [!sig.headD false])
  have hsigBound : ∀ keys ∈ (ProbComp.eval (trivialWordOTS.keyGen 0)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (trivialWordOTS.sign keys.2 msg)).support → sig.length ≤ 0 := by
    intro _ _ msg sig hsig
    simp only [trivialWordOTS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]
  refine ⟨fun _ _ =>
      TagPKE.isQueryBounded_wordCca2ToSelTag_phase1 trivialWordOTS _ adv (hQ.1 0 _),
    fun st ct =>
      TagPKE.isQueryBounded_wordCca2ToSelTag_phase2 trivialWordOTS _ adv st ct (hQ.2 0),
    fun _ => TagPKE.isQueryBounded_wordCca2ToForger plaintextTagPKE trivialWordOTS _ _ adv 0 _,
    TagPKE.advantage_cca2Game_word_le hsigBound (fun _ _ h => h) adv⟩

/-! Non-vacuity / API-usability breaks on `plaintextTagPKE` + `trivialWordOTS` (already insecure
primitives; not two-sided separations). -/
example :
    let tweak : ℕ → List Bool → List Bool → List Bool := fun _ _ sig => [!sig.headD false]
    let adv := TagPKE.malleableOtsCca2Adv tweak
    adv.IsQueryBounded (fun _ => 0) (fun _ => 1) ∧
      adv.IsPPT ∧
      Game.advantage
          (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
            (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk))
            (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk)) adv false 0))
          (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
            (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk))
            (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk)) adv true 0)) = 1 ∧
      ¬ Encryption.INDCCA2 (TagPKE.wordKeyGen plaintextTagPKE)
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk))
          (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk)) := by
  intro tweak adv
  have htweakPoly :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => tweak p.1 p.2.1 p.2.2)
        (Cslib.Crypto.encKeyedInput encBits) encBits := by realize_ppt
  have htweak : ∀ n, ∀ keys ∈ (ProbComp.eval (plaintextTagPKE.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (trivialWordOTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval
        (plaintextTagPKE.encrypt n keys.1 kOts.1 bit)).support,
      ∀ sig ∈ (ProbComp.eval (trivialWordOTS.sign kOts.2 ct)).support,
        tweak n kOts.1 sig ≠ sig ∧
          trivialWordOTS.verify kOts.1 ct (tweak n kOts.1 sig) = true := by
    intro n _ _ kOts hkOts _ _ _ sig hsig
    simp only [trivialWordOTS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkOts hsig
    subst hkOts hsig
    simp [trivialWordOTS, tweak]
  refine ⟨TagPKE.isQueryBounded_malleableOtsCca2Adv tweak,
    TagPKE.isPPT_malleableOtsCca2Adv htweakPoly,
    TagPKE.advantage_cca2Game_malleableOtsCca2Adv_eq_one plaintextTagPKE trivialWordOTS
      (fun _ vk => vk) tweak 0 (plaintextTagPKE_correct 0) (htweak 0),
    TagPKE.not_indcca2_word_of_malleableOTS plaintextTagPKE trivialWordOTS (fun _ vk => vk)
      plaintextTagPKE_correct htweakPoly (Filter.Frequently.of_forall htweak)⟩

example :
    let constVK : ℕ → List Bool → List Bool := fun _ _ => []
    let alt : ℕ → List Bool → List Bool → List Bool × List Bool :=
      fun _ vk _ => ([!vk.headD false], [])
    let adv := TagPKE.vkCollisionCca2Adv alt
    adv.IsQueryBounded (fun _ => 0) (fun _ => 1) ∧
      adv.IsPPT ∧
      Game.advantage
          (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
            (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS constVK)
            (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS constVK) adv false 0))
          (ProbComp.eval (Encryption.cca2Game encBool (TagPKE.wordKeyGen plaintextTagPKE)
            (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS constVK)
            (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS constVK) adv true 0)) = 1 ∧
      ¬ Encryption.INDCCA2 (TagPKE.wordKeyGen plaintextTagPKE)
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS constVK)
          (TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS constVK) := by
  intro constVK alt adv
  have haltPoly :
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => alt p.1 p.2.1 p.2.2)
        (Cslib.Crypto.encKeyedInput encBits) (encProd encBits encBits) := by realize_ppt
  have halt : ∀ n, ∀ keys ∈ (ProbComp.eval (plaintextTagPKE.keyGen n)).support,
      ∀ kOts ∈ (ProbComp.eval (trivialWordOTS.keyGen n)).support,
      ∀ bit : Bool, ∀ ct ∈ (ProbComp.eval
        (plaintextTagPKE.encrypt n keys.1 (constVK n kOts.1) bit)).support,
        (alt n kOts.1 ct).1 ≠ kOts.1 ∧
          constVK n (alt n kOts.1 ct).1 = constVK n kOts.1 ∧
          trivialWordOTS.verify (alt n kOts.1 ct).1 ct (alt n kOts.1 ct).2 = true := by
    intro n _ _ kOts hkOts _ _ _
    simp only [trivialWordOTS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkOts
    subst hkOts
    simp [trivialWordOTS, alt, constVK]
  refine ⟨TagPKE.isQueryBounded_vkCollisionCca2Adv alt,
    TagPKE.isPPT_vkCollisionCca2Adv haltPoly,
    TagPKE.advantage_cca2Game_vkCollisionCca2Adv_eq_one plaintextTagPKE trivialWordOTS constVK
      alt 0 (plaintextTagPKE_correct 0) (halt 0),
    TagPKE.not_indcca2_word_of_vkCollision plaintextTagPKE trivialWordOTS constVK
      plaintextTagPKE_correct haltPoly (Filter.Frequently.of_forall halt)⟩

/-! ### 6. Concrete Deterministic CPA-Oracle Break and `parityMask` Witnesses -/

section PublicKeyCPAConcreteTests

/-- Concrete non-vacuous `parityMask` witness at `n = 3` (`10 ≤ 3 * 3 + 1`):
- `parityMaskKeyGen 3` supports `[false, false, false, false]` with `parityMaskDecrypt` accepting
  `1`-bit ciphertexts (`[true]` via `parityMask_correct`) and rejecting `[]` and `[false, false]`
  (`none`), and
- `pureAdv` has a concrete `10`-step `choose` realization (`ComputesInTimeOn`) achieving exact
  equal-length `gameOn` advantage `0` via `advantage_gameOn_parityMask_eq_zero_of_steps_le`. -/
example :
    let validEq : ℕ → List Bool → List Bool → List Bool → Bool :=
      fun _ _ w₀ w₁ => w₀.length == w₁.length
    let w : Encryption.ChoiceOut (List Bool) := ⟨⟨[false], [true]⟩, []⟩
    let pureAdv : Encryption.WordAdversary :=
      { choose := fun _ _ => pure w
        guess := fun _ _ ct => pure (ct.headD false) }
    ([false, false, false, false], [false, false, false, false]) ∈
        (ProbComp.eval (Encryption.parityMaskKeyGen 3)).support ∧
    Encryption.parityMaskDecrypt 3 [false, false, false, false] [true] = some [true] ∧
    Encryption.parityMaskDecrypt 3 [false, false, false, false] [] = none ∧
    Encryption.parityMaskDecrypt 3 [false, false, false, false] [false, false] = none ∧
    ComputesInTimeOn (Encoding.encProd encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits) (fun _ => 10)
      (fun p => pureAdv.choose p.1 p.2) ∧
    Game.advantage
        (ProbComp.eval (Encryption.gameOn validEq
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt pureAdv false 3))
        (ProbComp.eval (Encryption.gameOn validEq
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt pureAdv true 3)) = 0 := by
  intro validEq w pureAdv
  have hkeys : ([false, false, false, false], [false, false, false, false]) ∈
      (ProbComp.eval (Encryption.parityMaskKeyGen 3)).support := by
    simp only [Encryption.parityMaskKeyGen, BitString.eval_sampleList, BitString.uniformList,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      PMF.mem_support_pure_iff]
    exact ⟨[false, false, false, false],
      ⟨fun _ => false, by simp [PMF.mem_support_iff], rfl⟩, rfl⟩
  have hwlen : (10 : ℕ) = (Encryption.encChoiceOut Encoding.encBits w).length + 1 := by decide
  have hpureComp : ComputesInTimeOn (Encoding.encProd encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits) (fun _ => 10)
      (fun p => pureAdv.choose p.1 p.2) := by
    rw [show (fun _ : ℕ × List Bool => (10 : ℕ)) =
        fun _ => (Encryption.encChoiceOut Encoding.encBits w).length + 1
      from funext fun _ => hwlen]
    exact (Internal.NativeCompiler.const (Encoding.encProd encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits) w).computableInTimeAndSpace.computesInTimeOn
  refine ⟨hkeys, ?_, by decide, by decide, hpureComp,
    Encryption.advantage_gameOn_parityMask_eq_zero_of_steps_le
      (fun _ w₀ w₁ => w₀.length == w₁.length) pureAdv 3 hpureComp (fun _ _ => by decide)⟩
  exact Encryption.parityMask_correct 3 _ hkeys true [true] (by
    simp [Encryption.parityMaskEncrypt, BitString.wordParity])

/-- Asymptotic `not_wordINDCPAOracleOn_of_deterministic` witness for an arbitrary unconstrained
tag function `f : ℕ → List Bool → Bool` (`encrypt n pk msg := pure (msg ++ [f n pk])`):
neither `IsPPTOn encrypt` nor `PKE.Correct` is required (so the refutation holds even when `f`
is noncomputable). -/
example (f : ℕ → List Bool → Bool) :
    let encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool) :=
      fun n pk msg => pure (msg ++ [f n pk])
    let valid : ℕ → List Bool → List Bool → List Bool → Bool :=
      fun _ _ w₀ w₁ => w₀.length == w₁.length
    ¬ Encryption.WordINDCPAOracleOn valid Encryption.parityMaskKeyGen encrypt := by
  intro encrypt valid
  refine Encryption.not_wordINDCPAOracleOn_of_deterministic valid Encryption.parityMaskKeyGen
    encrypt 0 (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])
    (fun _ _ _ _ => rfl)
    (fun n _ keys _ => ⟨[false, f n keys.1], by simp [encrypt]⟩)
    (fun n _ keys _ c₁ hc₁ hc₀ => by
      simp only [encrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc₁ hc₀
      subst hc₁
      simp at hc₀)

end PublicKeyCPAConcreteTests

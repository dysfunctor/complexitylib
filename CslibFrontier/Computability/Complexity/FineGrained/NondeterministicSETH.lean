/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nondeterministic extensions of ETH/SETH (`NETH`, `NSETH`) and fine-grained oracle simulation

This module formalizes the parameterized nondeterministic/co-nondeterministic time classes,
the hypotheses `NETH` and `NSETH` of Carmosino, Gao, Impagliazzo, Mihajlin, Paturi, and Schneider
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], and **unconditional** linear-time native
`MultiTapeTM` simulations of adaptive deterministic and zero-error (Las Vegas) fine-grained
oracle Turing reductions to targets in `NTIME ∩ coNTIME`:

1. **Parameterized nondeterministic and co-nondeterministic time:**
   `Cslib.Complexity.NondetDecidableInTimeO`, `CoNondetDecidableInTimeO`,
   `NondetDecidableInExpTime`, `CoNondetDecidableInExpTime`, and `CoNondetDecidableInSubexpTime`,
   stated on native multi-tape verifier machines (`Turing.MultiTapeTM.ComputableInOWithOutput`) and
   bridged
   to `Cslib.Complexity.NTIME`, `DecidableInTimeO`, and `SolvesWithErrorInTimeO`.
2. **Hypotheses and deterministic implications:** `NETH` and `NSETH`, with `ETH_of_NETH` and
   `SETH_of_NSETH`.
3. **Unconditional linear-time oracle-trace simulation (main headlines):**
   for any finite oracle machine `M : Turing.MultiTapePTM k Bool State Unit` deciding `A`
   deterministically or with zero-error randomness relative to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)`
   within step budget and aggregate query verification cost `∑_j T_B(y_j)` bounded by
   `O(2 ^ (δ * μA a) * poly(|encA a|))`, a dedicated linear-time native `MultiTapeTM` trace
   controller paired with `ComputableInTimeAndSpace.streamFold_sum` constructively places
   `A` (and `Aᶜ`) in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`) with zero
   polynomial blowup in `T_M` or `∑ T_B`.

**Refutation status.** On `main`, `Cslib.Complexity.CountingNativeEndpoint.not_ETH` and
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` refute `ETH` and `SETH`; combined with
`Cslib.Complexity.ETH_of_NETH` and `Cslib.Complexity.SETH_of_NSETH`, both `NETH` and `NSETH` are
refuted outright. Accordingly, this module does not export vacuous `¬NSETH` contrapositive
corollaries (matching `CslibFrontier/Computability/Complexity/FineGrained/OrthogonalVectors.lean`
and `CslibFrontier/Computability/Complexity/FineGrained/Reduction.lean`); its headlines are the
unconditional constructive simulation transfer theorems
`Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
`Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`,
`Cslib.Complexity.nondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`, and
`Cslib.Complexity.coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`.

**Oracle replay semantics.** `Cslib.Complexity.FineGrainedOracleReduction` is stated directly
through the canonical coin-fixed replay API in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`
(`Turing.MultiTapePTM.oracleReplies`, `replayConfig`, `replayPrefix`, `replayOutput`,
`pendingQuery`, `pendingRequest`, the same API used in
`CslibFrontier/Computability/Complexity/Classes/Oracle/Lowness.lean` for
`PWithOracle_subset_NP_inter_coNP`). Because
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` hardcodes
`false` coins at every step, `Cslib.Complexity.ZeroErrorFineGrainedOracleReduction` uses canonical
`Turing.MultiTapePTM.runConfigFromCoins`
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/CoinTape.lean`) for halting
and output together with `Cslib.Complexity.oracleQueryLog` to record the coin-indexed
`(query, answer)` log, bridged to
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` on
all-`false` coins by `Cslib.Complexity.oracleQueryLog_replicate_false`. Internally, the verifier
cannot reuse `replayConfig_pt` from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` because
polynomial replay overhead would destroy the exponential rate `δ`; it instead uses a linear-time
`MultiTapeTM` trace controller.
For the zero-error case (which is part of [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016],
ITCS 2016, Definition 2 and Theorem 3; cf. ECCC TR15-148, Section 3.2),
`ZeroErrorFineGrainedOracleReduction.exists_good_coins` requires a single halting coin sequence
within the step and aggregate query budgets rather than an expected-time bound (a strictly weaker
hypothesis via Markov's inequality, making the transfer theorems stronger).

**Source-to-Lean mapping.** In [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016,
pp. 261–270):
* `NETH` and `NSETH` (Section 1; Theorem 1 context) are stated for `3`-taut and `k`-taut (`k`-DNF
  tautologies) in `NTIME` on RAMs, here formalized equivalently as `CoNondetDecidableInExpTime` on
  `ThreeSAT` / `KSAT k` with `2 ^ (δ * n) * poly(L)` native `MultiTapeTM` verifiers.
* `FineGrainedOracleReduction` and `ZeroErrorFineGrainedOracleReduction` correspond to Definition 1
  (`≤_FGR`) and Definition 2 / Theorem 3 (randomized / zero-error fine-grained reductions; cf. ECCC
  TR15-148, Sections 3.1–3.2, Definitions 3.1–3.2), instantiated here for a single exponential-rate
  `MultiTapePTM` reduction at rate `δ` (`O(2 ^ (δ * μA a) * poly(|encA a|))`) against a target
  query-verification budget `T_B` rather than quantifying over all `ε > 0` for general RAM time
  bounds `(T_1, T_2)`.
* The four simulation headlines formalize the constructive `(N ∩ coN)TIME` transfer of Lemma 2
  (and its zero-error extension used for Theorems 2 and 3) unconditionally on native multi-tape
  Turing machines, transferring rate `δ` to every `δ' > δ` (`0 ≤ δ'`) given a polynomial-time
  unary parameter `μA`.

## Main definitions

* `Cslib.Complexity.NondetDecidableInTimeO`, `Cslib.Complexity.CoNondetDecidableInTimeO`,
  `Cslib.Complexity.NondetDecidableInExpTime`, `Cslib.Complexity.CoNondetDecidableInExpTime`,
  `Cslib.Complexity.CoNondetDecidableInSubexpTime`: native verifier-based parameterized
  nondeterministic and co-nondeterministic time.
* `Cslib.Complexity.NETH`, `Cslib.Complexity.NSETH`: nondeterministic exponential time hypotheses
  (both refuted on `main` via `CountingNativeEndpoint.not_ETH` / `not_SETH`).
* `Cslib.Complexity.oracleQueryLogFrom`, `Cslib.Complexity.oracleQueryLog`: coin-indexed
  `(query, answer)` log of a saved-coin `MultiTapePTM` execution, bridged to
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`.
* `Cslib.Complexity.FineGrainedOracleReduction`,
  `Cslib.Complexity.ZeroErrorFineGrainedOracleReduction`: adaptive deterministic (via
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`) and
  zero-error (via `runConfigFromCoins` and `oracleQueryLog`) fine-grained Turing reductions on
  canonical `Turing.MultiTapePTM`.

## Main results

* `Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.nondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction`:
  unconditional constructive native `MultiTapeTM` `NTIME` / `coNTIME` simulation of adaptive
  deterministic and zero-error fine-grained Turing reductions.
* `Cslib.Complexity.oracleQueryLog_replicate_false`: exact agreement of coin-indexed
  `oracleQueryLog` on all-`false` coins with `Turing.MultiTapePTM.oracleReplies` and
  `replayPrefix`.
* `Cslib.Complexity.NondetDecidableInTimeO.mem_NTIME`,
  `Cslib.Complexity.DecidableInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.DecidableInExpTime.nondetDecidableInExpTime`,
  `Cslib.Complexity.DecidableInExpTime.coNondetDecidableInExpTime`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.coNondetDecidableInTimeO`: parameterized class bridges.
* `Cslib.Complexity.ETH_of_NETH`, `Cslib.Complexity.SETH_of_NSETH`: hypothesis implications.

## References

* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, pp. 261–270.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  PromiseProblem

/-! ### Part 1: Parameterized nondeterministic and co-nondeterministic time -/

section ParameterizedClasses

variable {α : Type} {enc : α ↪ List Bool} {A : Set α} {T T' : α → ℝ}

/-- `A` is nondeterministically decidable within time `O(T a)` on native `MultiTapeTM` verifiers:
a unary witness-length map `ℓ` and a deterministic verifier `V` run jointly within `O(T a)` on
witnesses of length `ℓ a`, and `a ∈ A` iff some length-`ℓ a` witness is accepted. -/
@[expose] def NondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  ∃ (ℓ : α → ℕ) (V : α × List Bool → Bool) (Tℓ Sℓ : α → ℕ) (Tv Sv : α × List Bool → ℕ) (c : ℕ),
    ComputableInOWithOutput ℓ enc encUnary Tℓ Sℓ ∧
    ComputableInOWithOutput V (encProd enc encBits) encBool Tv Sv ∧
    (∀ a w, w.length = ℓ a → ((enc a).length + Tℓ a + Tv (a, w) : ℝ) ≤ c * T a + c) ∧
    (∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true)

/-- Co-nondeterministic parameterized time `coNTIME(O(T a))`: `Aᶜ` is nondeterministically
decidable in time `O(T a)`. -/
@[expose] def CoNondetDecidableInTimeO (A : Set α) (enc : α ↪ List Bool) (T : α → ℝ) : Prop :=
  NondetDecidableInTimeO Aᶜ enc T

/-- Nondeterministic exponential time `NTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def NondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  ∃ e : ℕ, NondetDecidableInTimeO A enc fun a => 2 ^ (δ * μ a) * ((enc a).length + 1) ^ e

/-- Co-nondeterministic exponential time `coNTIME(2 ^ (δ * μ a) * poly(|enc a|))`. -/
@[expose] def CoNondetDecidableInExpTime (A : Set α) (enc : α ↪ List Bool)
    (μ : α → ℕ) (δ : ℝ) : Prop :=
  NondetDecidableInExpTime Aᶜ enc μ δ

/-- Co-nondeterministic subexponential time in `μ`. -/
@[expose] def CoNondetDecidableInSubexpTime (A : Set α) (enc : α ↪ List Bool) (μ : α → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → CoNondetDecidableInExpTime A enc μ δ

/-- Weakening the time bound in `NondetDecidableInTimeO` up to constants. -/
theorem NondetDecidableInTimeO.mono (h : NondetDecidableInTimeO A enc T) (c : ℕ)
    (hT : ∀ a, T a ≤ c * T' a + c) (hT' : ∀ a, 0 ≤ T' a) :
    NondetDecidableInTimeO A enc T' := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀, hℓ, hV, ht, hA⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀ * c + c₀, hℓ, hV, fun a w hw => (ht a w hw).trans ?_, hA⟩
  have h1 := mul_le_mul_of_nonneg_left (hT a) (Nat.cast_nonneg c₀)
  have h2 := mul_nonneg (Nat.cast_nonneg c₀) (hT' a)
  cast_nlinarith

/-- Larger exponential rates allow more nondeterministically decidable problems. -/
theorem NondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : NondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    NondetDecidableInExpTime A enc μ δ' := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, h.mono 1 (fun a => (two_rpow_mul_pow_le_two_rpow_mul_pow
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) le_rfl).trans (by simp))
    fun _ => by positivity⟩

/-- Rescaling the parameter linearly rescales the nondeterministic exponential rate. -/
theorem NondetDecidableInExpTime.mono_measure {μ μ' : α → ℕ} {c : ℕ}
    (hμ : ∀ a, μ a ≤ c * μ' a + c) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : NondetDecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ' (c * δ) :=
  let ⟨e, h⟩ := h
  ⟨e, h.mono _ (fun a => two_rpow_mul_pow_le_natCeil_mul_add hδ (hμ a)) fun _ => by positivity⟩

/-- Larger exponential rates allow more co-nondeterministically decidable problems. -/
theorem CoNondetDecidableInExpTime.mono {μ : α → ℕ} {δ δ' : ℝ}
    (h : CoNondetDecidableInExpTime A enc μ δ) (hδ : δ ≤ δ') :
    CoNondetDecidableInExpTime A enc μ δ' :=
  NondetDecidableInExpTime.mono h hδ

/-- **Bridge to canonical `NTIME`**: a length-based `NondetDecidableInTimeO` verifier yields
membership in `Cslib.Complexity.NTIME enc t` via `setOf_exists_mem_NTIME`. -/
theorem NondetDecidableInTimeO.mem_NTIME {t : ℕ → ℕ}
    (h : NondetDecidableInTimeO A enc fun a => (t (enc a).length : ℝ)) :
    A ∈ NTIME enc t := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hA⟩ := h
  have heq : A = {a | ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true} := Set.ext hA
  rw [heq]
  exact setOf_exists_mem_NTIME hℓ hV (C := c) fun a w hw => by
    have h1 := ht a w hw
    dsimp only at h1
    exact_mod_cast h1

/-- Every one-sided `RP`-error solver (`noErr = 0`, `yesErr < 1`) yields a nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.nondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedRP ε h0 h1) T) :
    NondetDecidableInTimeO A enc T := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, hyes, hno⟩ := h
  refine ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c, hℓ, hV, ht, fun a => ⟨fun ha => ?_, fun ⟨w, hw, hVw⟩ => ?_⟩⟩
  · have hy := hyes a ha
    have hsum : (acceptCount V a (ℓ a) : ℝ) + acceptCount (fun p => !V p) a (ℓ a) =
        (2 : ℝ) ^ ℓ a := by exact_mod_cast acceptCount_add_acceptCount_not V a (ℓ a)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ℓ a := by positivity
    have hposR : (0 : ℝ) < (acceptCount V a (ℓ a) : ℝ) := by
      dsimp only [ErrorModel.oneSidedRP] at hy; nlinarith
    have hpos : 0 < acceptCount V a (ℓ a) := by exact_mod_cast hposR
    exact acceptCount_pos_iff.mp hpos
  · by_contra hna
    have hn := hno a hna
    dsimp only [ErrorModel.oneSidedRP] at hn
    rw [zero_mul] at hn
    have hzero : acceptCount V a (ℓ a) = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    have hpos : 0 < acceptCount V a (ℓ a) := acceptCount_pos_iff.mpr ⟨w, hw, hVw⟩
    omega

/-- Every one-sided `coRP`-error solver (`yesErr = 0`, `noErr < 1`) yields a co-nondeterministic
decider in the exact same time bound. -/
theorem SolvesWithErrorInTimeO.coNondetDecidableInTimeO {ε : ℝ} {h0 : 0 ≤ ε} {h1 : ε < 1}
    (h : SolvesWithErrorInTimeO (ofSet A) enc (ErrorModel.oneSidedCoRP ε h0 h1) T) :
    CoNondetDecidableInTimeO A enc T := by
  have hc := h.compl
  rw [ErrorModel.symm_oneSidedCoRP] at hc
  have hof : (ofSet A)ᶜ = ofSet Aᶜ := by ext a <;> simp [PromiseProblem.ofSet]
  rw [hof] at hc
  exact hc.nondetDecidableInTimeO

/-- Every deterministic decider within `O(T a)` (when `|enc a| ≤ T a`) is nondeterministic with
an empty witness `ℓ _ = 0`. -/
theorem DecidableInTimeO.nondetDecidableInTimeO (h : DecidableInTimeO A enc T)
    (hL : ∀ a, ((enc a).length : ℝ) ≤ T a) :
    NondetDecidableInTimeO A enc T :=
  (((solvesWithErrorInTimeO_deterministic_iff hL).mpr
    (solvesPromiseInTimeO_ofSet_iff.mpr h)).mono_error
      (ErrorModel.deterministic_le
        (ErrorModel.oneSidedRP 0 le_rfl (by norm_num)))).nondetDecidableInTimeO

/-- Deterministic exponential time implies nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.nondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    NondetDecidableInExpTime A enc μ δ :=
  let ⟨e, he⟩ := (solvesPromiseInExpTime_ofSet_iff.mpr h).solvesWithErrorInExpTime hδ
    (ErrorModel.oneSidedRP 0 le_rfl (by norm_num))
  ⟨e, he.nondetDecidableInTimeO⟩

/-- Deterministic exponential time implies co-nondeterministic exponential time (`δ ≥ 0`). -/
theorem DecidableInExpTime.coNondetDecidableInExpTime {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    CoNondetDecidableInExpTime A enc μ δ :=
  let ⟨e, he⟩ := (solvesPromiseInExpTime_ofSet_iff.mpr h).solvesWithErrorInExpTime hδ
    (ErrorModel.oneSidedCoRP 0 le_rfl (by norm_num))
  ⟨e, he.coNondetDecidableInTimeO⟩

end ParameterizedClasses

/-! ### Part 2: `NETH`, `NSETH`, and deterministic implications -/

/-- **Nondeterministic Exponential Time Hypothesis (`NETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Section 1; Theorem 1 context):
for some `δ > 0`, `3`-SAT cannot be refuted in nondeterministic time `2 ^ (δ * n) * poly(L)`.

In the source, `¬NETH` is stated on RAMs as `∀ ε > 0, 3-taut ∈ NTIME[2^(εn)]` for `3`-DNF
tautologies (`3`-taut, dual to `3`-SAT); here `NETH` is formulated equivalently as
`CoNondetDecidableInExpTime` on `ThreeSAT` with native `MultiTapeTM` verifiers and polynomial
input-length overhead `poly(L)`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_ETH` via
`Cslib.Complexity.ETH_of_NETH`. -/
@[expose] def NETH : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ¬CoNondetDecidableInExpTime ThreeSAT encCNF CNF.numVars δ

/-- **Nondeterministic Strong Exponential Time Hypothesis (`NSETH`)**
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Section 1): for every `ε > 0`,
some width `k` has `k`-SAT outside `coNTIME(2 ^ ((1 - ε) * n) * poly(L))`.

In the source, `NSETH` is stated on RAMs as `∀ ε > 0, ∃ k, k-taut ∉ NTIME[2^(n(1-ε))]` for `k`-DNF
tautologies (`k`-taut, the complement of `k`-SAT); here it is formulated equivalently via
`CoNondetDecidableInExpTime` on `KSAT k` with native `MultiTapeTM` verifiers and polynomial
input-length overhead `poly(L)`.

**Refutation status.** Refuted on `main` by `Cslib.Complexity.CountingNativeEndpoint.not_SETH` via
`Cslib.Complexity.SETH_of_NSETH`. -/
@[expose] def NSETH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ¬CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)

/-- `NETH` is the negation of co-nondeterministic subexponential-time `3`-SAT. -/
theorem NETH_iff_not_coNondetDecidableInSubexpTime :
    NETH ↔ ¬CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  simp only [NETH, CoNondetDecidableInSubexpTime, not_forall, exists_prop]

/-- **`NETH → ETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem ETH_of_NETH (h : NETH) : ETH := by
  obtain ⟨δ, hδ, hnot⟩ := h
  intro hsub
  exact hnot ((hsub δ hδ).coNondetDecidableInExpTime hδ.le)

/-- **`NSETH → SETH`**: deterministic algorithms are co-nondeterministic algorithms with empty
witness. -/
theorem SETH_of_NSETH (h : NSETH) : SETH := by
  intro ε hε
  by_cases h1 : ε ≤ 1
  · obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun hdec => hk (hdec.coNondetDecidableInExpTime (by linarith))⟩
  · obtain ⟨k, hk⟩ := h (1 / 2) (by norm_num)
    exact ⟨k, fun hdec => hk ((hdec.mono (by linarith)).coNondetDecidableInExpTime (by norm_num))⟩

/-! ### Part 3: Native linear-time oracle-trace simulation -/

section OracleTrace

/-- Internal step-by-step execution trace and final configuration of a `Unit`-oracle `MultiTapePTM`
on a saved coin list `coins` against one-bit oracle `g`. -/
private def oracleExecTrace {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input →
      List (Bool ⊕ (Bool × List Bool × Bool)) × Config k Bool State Unit input
  | [], cfg => ([], cfg)
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => ([], cfg)
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        let res := oracleExecTrace machine g coins (cfg.step action sym move)
        (.inl bit :: res.1, res.2)
      | .query () next =>
        let q := (cfg.channels ()).queryBuffer
        let ans := g q
        let res := oracleExecTrace machine g coins (cfg.receive () next [ans])
        (.inr (bit, q, ans) :: res.1, res.2)

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from configuration `cfg` against one-bit oracle `g`.

Unlike `Turing.MultiTapePTM.oracleReplies` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean` (which
fixes every coin to `false`), this records queries along arbitrary saved coin sequences `coins`
needed for zero-error (Las Vegas) oracle reductions. On all-`false` coins
`List.replicate fuel false`, it agrees with `Turing.MultiTapePTM.oracleReplies`
(`oracleQueryLog_replicate_false`). -/
@[expose] def oracleQueryLogFrom {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) :
    List Bool → Config k Bool State Unit input → List (List Bool × Bool)
  | [], _ => []
  | bit :: coins, cfg =>
    match cfg.tapes.state with
    | none => []
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | .step action sym move =>
        oracleQueryLogFrom machine g coins (cfg.step action sym move)
      | .query () next =>
        let q := (cfg.channels ()).queryBuffer
        let ans := g q
        (q, ans) :: oracleQueryLogFrom machine g coins (cfg.receive () next [ans])

/-- The sequence of `(query, answer)` pairs asked during a saved-coin execution of a `Unit`-oracle
`MultiTapePTM` from `machine.initialConfig input` against one-bit oracle `g`. -/
@[expose] def oracleQueryLog {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins input : List Bool) : List (List Bool × Bool) :=
  oracleQueryLogFrom machine g coins (machine.initialConfig input)

private theorem oracleExecTrace_filterMap_eq_oracleQueryLogFrom {k : ℕ} {State : Type}
    {input : List Bool} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    ((oracleExecTrace machine g coins cfg).1.filterMap fun
      | .inl _ => none
      | .inr (_, q, ans) => some (q, ans)) = oracleQueryLogFrom machine g coins cfg := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [oracleExecTrace, oracleQueryLogFrom]
    cases hs : cfg.tapes.state with
    | none => rfl
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.filterMap_cons]
        exact ih (cfg.step action sym move)
      | query op next =>
        cases op
        simp only [ht, List.filterMap_cons]
        congr 1
        exact ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])

private theorem oracleExecTrace_mem_props {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) {e}
    (he : e ∈ (oracleExecTrace machine g coins cfg).1) :
    Sum.elim id Prod.fst e ∈ coins ∧ ∀ c q ans, e = .inr (c, q, ans) → ans = g q := by
  induction coins generalizing cfg with
  | nil => exact nomatch he
  | cons b cs ih =>
    simp only [oracleExecTrace] at he
    rcases hs : cfg.tapes.state with _ | st
    · simp [hs] at he
    · simp only [hs] at he
      rcases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols b with ⟨action, sym, move⟩ | ⟨⟨⟩, next⟩ <;>
        simp only [ht, List.mem_cons] at he <;> rcases he with rfl | he'
      · exact ⟨List.mem_cons_self .., fun _ _ _ h => nomatch h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih _ he').1, (ih _ he').2⟩
      · exact ⟨List.mem_cons_self .., fun _ _ _ h => by cases h; rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (ih _ he').1, (ih _ he').2⟩

/-- `oracleExecTrace` matches `MultiTapePTM.runConfigFromCoins` interpreted against `g`. -/
private theorem oracleExecTrace_snd_eq_interpret_runConfigFromCoins {k : ℕ} {State : Type}
    {input : List Bool} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    (oracleExecTrace machine g coins cfg).2 =
      OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
        (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) coins cfg) := by
  induction coins generalizing cfg with
  | nil => rfl
  | cons bit coins ih =>
    simp only [oracleExecTrace, MultiTapePTM.runConfigFromCoins_cons, OracleComp.interpret_bind,
      MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [OracleComp.interpret_pure, pure_bind]
      have hconst : ∀ cs : List Bool,
          OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
            (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w)) cs cfg) = cfg := by
        intro cs
        induction cs with
        | nil => rfl
        | cons b cs ihc =>
          simp only [MultiTapePTM.runConfigFromCoins_cons,
            MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hs, pure_bind]
          exact ihc
      exact (hconst coins).symm
    | some state =>
      simp only [map_pure, pure_bind]
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [OracleComp.interpret_pure, pure_bind]
        exact ih (cfg.step action sym move)
      | query op next =>
        cases op
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_pure]
        exact ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])

private theorem answerStep_iterate_eq_oracleExecTrace_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (finite : FiniteConfig k Bool State Unit)
    (cfg : Config k Bool State Unit finite.tapes.input) (h : finite.Represents cfg) :
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.state =
      (oracleExecTrace machine g (List.replicate fuel false) cfg).2.tapes.state ∧
    ((machine.answerStep (fun q => [g q.2]))^[fuel] finite).tapes.output =
      (oracleExecTrace machine g (List.replicate fuel false) cfg).2.tapes.output ∧
    oracleQueryLogFrom machine g (List.replicate fuel false) cfg =
      (List.range fuel).filterMap fun i =>
        let cur := (machine.answerStep (fun q => [g q.2]))^[i] finite
        if (machine.pendingQuery cur).isSome then
          some (machine.pendingRequest cur, g (machine.pendingRequest cur))
        else none := by
  induction fuel generalizing finite cfg with
  | zero => exact ⟨h.tapes.state, h.tapes.output, rfl⟩
  | succ fuel ih =>
    simp only [List.replicate_succ, oracleExecTrace, oracleQueryLogFrom,
      List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    cases hs : cfg.tapes.state with
    | none =>
      have hfs : finite.tapes.state = none := h.tapes.state.trans hs
      have hstep : machine.answerStep (fun q => [g q.2]) finite = finite := by
        simp [MultiTapePTM.answerStep, hfs]
      have hpq : machine.pendingQuery finite = none := by simp [MultiTapePTM.pendingQuery, hfs]
      have hiter (m : ℕ) : (machine.answerStep (fun q => [g q.2]))^[m] finite = finite :=
        Function.iterate_fixed hstep m
      refine ⟨by simpa only [hiter] using h.tapes.state,
        by simpa only [hiter] using h.tapes.output, ?_⟩
      simp only [Function.iterate_zero_apply, hpq, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      exact (List.filterMap_eq_nil_iff.mpr fun i _ => by simp [hiter, hpq]).symm
    | some state =>
      have hfs : finite.tapes.state = some state := h.tapes.state.trans hs
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action sym move =>
        have hstep : machine.answerStep (fun q => [g q.2]) finite =
            finite.step action sym move := by
          simp [MultiTapePTM.answerStep, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        have hpq : machine.pendingQuery finite = none := by
          simp [MultiTapePTM.pendingQuery, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        obtain ⟨hst', hout', hlog'⟩ := ih _ _ (h.step action sym move)
        simp only [ht, Function.iterate_succ_apply, hstep, Function.iterate_zero_apply, hpq,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hst', hout', hlog'.trans (List.filterMap_congr rfl fun _ _ => by
          simp only [Function.comp_apply, Function.iterate_succ_apply, hstep])⟩
      | query op next =>
        cases op
        have hq : (finite.channels ()).1 = (cfg.channels ()).queryBuffer := h.queries ()
        have hstep : machine.answerStep (fun q => [g q.2]) finite =
            finite.receive () next [g (cfg.channels ()).queryBuffer] := by
          simp [MultiTapePTM.answerStep, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht, hq]
        have hpq : machine.pendingQuery finite = some ((), next) := by
          simp [MultiTapePTM.pendingQuery, hfs, h.tapes.inputSymbol, h.tapes.workTapeSymbols,
            h.answerSymbols, ht]
        have hpr : machine.pendingRequest finite = (cfg.channels ()).queryBuffer := by
          simp [MultiTapePTM.pendingRequest, hpq, hq]
        obtain ⟨hst', hout', hlog'⟩ := ih _ _ (h.receive () next [g (cfg.channels ()).queryBuffer])
        simp only [ht, Function.iterate_succ_apply, hstep, Function.iterate_zero_apply, hpq,
          Option.isSome_some, ↓reduceIte, hpr]
        exact ⟨hst', hout', congrArg _ (hlog'.trans (List.filterMap_congr rfl fun _ _ => by
          simp only [Function.comp_apply, Function.iterate_succ_apply, hstep]))⟩

private theorem replayConfig_oracleReplies_eq_oracleExecTrace_replicate_false
    {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    (machine.replayConfig input (machine.oracleReplies g fuel input)).tapes.state =
      (oracleExecTrace machine g (List.replicate fuel false)
        (machine.initialConfig input)).2.tapes.state ∧
    machine.replayOutput input (machine.oracleReplies g fuel input) =
      (oracleExecTrace machine g (List.replicate fuel false)
        (machine.initialConfig input)).2.tapes.output := by
  have h := answerStep_iterate_eq_oracleExecTrace_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)
  rw [MultiTapePTM.replayOutput, machine.replayConfig_oracleReplies]
  exact ⟨h.1, h.2.1⟩

/-- **Bridge to canonical deterministic oracle replay:**
on an all-`false` coin sequence of length `fuel`, `oracleQueryLog` records the exact
`(pendingRequest, reply)` pairs observed at query steps along `Turing.MultiTapePTM.oracleReplies`
and `Turing.MultiTapePTM.replayPrefix`. -/
theorem oracleQueryLog_replicate_false {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) :
    oracleQueryLog machine g (List.replicate fuel false) input =
      let answers := machine.oracleReplies g fuel input
      (List.range fuel).filterMap fun i =>
        let cfg := machine.replayPrefix input answers i
        if (machine.pendingQuery cfg).isSome then
          some (machine.pendingRequest cfg, answers.getD i false)
        else none := by
  have h := (answerStep_iterate_eq_oracleExecTrace_replicate_false machine g fuel
    (FiniteConfig.init machine.initial input) (machine.initialConfig input)
    (FiniteConfig.represents_init machine.initial input)).2.2
  refine Eq.trans h (List.filterMap_congr rfl fun i hi => ?_)
  have hi_lt : i < fuel := List.mem_range.mp hi
  have hpre : machine.replayPrefix input (machine.oracleReplies g fuel input) i =
      (machine.answerStep (fun q => [g q.2]))^[i] (FiniteConfig.init machine.initial input) := by
    rw [machine.replayPrefix_oracleReplies, Nat.min_eq_left hi_lt.le]
  have hget := machine.getD_oracleReplies g fuel input i hi_lt
  dsimp only at hget ⊢
  rw [hpre] at hget ⊢
  split_ifs with hq
  · simp only [hq, ↓reduceIte] at hget
    rw [hget]
  · rfl

private theorem length_oracleExecTrace_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    (oracleExecTrace machine g coins cfg).1.length ≤ coins.length := by
  induction coins generalizing cfg with
  | nil => simp [oracleExecTrace]
  | cons bit coins ih =>
    simp only [oracleExecTrace]
    cases hs : cfg.tapes.state with
    | none => simp
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.length_cons]
        exact Nat.succ_le_succ (ih (cfg.step action sym move))
      | query op next =>
        cases op
        simp only [ht, List.length_cons]
        exact Nat.succ_le_succ (ih (cfg.receive () next [g (cfg.channels ()).queryBuffer]))

private theorem sum_queryLength_oracleExecTrace_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (coins : List Bool) (cfg : Config k Bool State Unit input) :
    ((oracleExecTrace machine g coins cfg).1.map fun
      | .inl _ => 0
      | .inr (_, q, _) => q.length).sum ≤ (cfg.channels ()).queryBuffer.length + coins.length := by
  induction coins generalizing cfg with
  | nil => simp [oracleExecTrace]
  | cons bit coins ih =>
    simp only [oracleExecTrace]
    cases hs : cfg.tapes.state with
    | none => simp
    | some state =>
      cases ht : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, List.map_cons, List.sum_cons, zero_add, List.length_cons]
        have h := ih (cfg.step action sym move)
        have hbuf : ((cfg.step action sym move).channels ()).queryBuffer.length ≤
            (cfg.channels ()).queryBuffer.length + 1 := by
          simp only [Config.step, List.length_append]
          cases sym () <;> simp
        omega
      | query op next =>
        cases op
        simp only [ht, List.map_cons, List.sum_cons, List.length_cons]
        have h := ih (cfg.receive () next [g (cfg.channels ()).queryBuffer])
        have hq0 :
            ((cfg.receive () next [g (cfg.channels ()).queryBuffer]).channels ()).queryBuffer.length
              = 0 := by
          simp [Config.receive]
        rw [hq0, zero_add] at h
        omega

/-- Token of an interleaved oracle-execution trace: either a local coin step `.inl coin`, or a
query step `.inr (coin, q, ans, aux)` where `aux` carries the framed certificate and verifier
clocks. -/
private abbrev TraceToken := Bool ⊕ (Bool × List Bool × Bool × List Bool)

private def encTraceToken : TraceToken → List Bool
  | .inl coin => [false, coin]
  | .inr (coin, q, ans, aux) => [true, coin] ++ delimit q ++ [ans] ++ delimit aux

private theorem encTraceToken_ne_nil (t : TraceToken) : encTraceToken t ≠ [] := by
  cases t <;> simp [encTraceToken]

private theorem encTraceToken_append_inj {t₁ t₂ : TraceToken} {r₁ r₂ : List Bool}
    (h : encTraceToken t₁ ++ r₁ = encTraceToken t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  rcases t₁ with c₁ | ⟨c₁, q₁, a₁, u₁⟩ <;> rcases t₂ with c₂ | ⟨c₂, q₂, a₂, u₂⟩ <;>
    simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
      List.cons.injEq] at h
  · exact ⟨congrArg Sum.inl h.2.1, h.2.2⟩
  · exact Bool.noConfusion h.1
  · exact Bool.noConfusion h.1
  · rcases h with ⟨_, rfl, hrest⟩
    obtain ⟨rfl, hrest2⟩ := delimit_append_inj hrest
    simp only [List.cons.injEq] at hrest2
    rcases hrest2 with ⟨rfl, hrest3⟩
    obtain ⟨rfl, rfl⟩ := delimit_append_inj hrest3
    exact ⟨rfl, rfl⟩

private def encTraceTokenEmb : TraceToken ↪ List Bool :=
  ⟨encTraceToken, fun _ _ h =>
    (encTraceToken_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1⟩

private theorem encTraceTokenEmb_apply (t : TraceToken) : encTraceTokenEmb t = encTraceToken t :=
  rfl

private def encTraceList (ts : List TraceToken) : List Bool :=
  ts.flatMap encTraceToken

private theorem encTraceList_injective : Function.Injective encTraceList := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons t₂ l₂ =>
      simp only [encTraceList, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (encTraceToken_ne_nil t₂)
  | cons t₁ l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [encTraceList, List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (encTraceToken_ne_nil t₁)
    | cons t₂ l₂ =>
      simp only [encTraceList, List.flatMap_cons] at h
      obtain ⟨rfl, hrest⟩ := encTraceToken_append_inj h
      exact congrArg (t₁ :: ·) (ih hrest)

private def encTraceEmb : List TraceToken ↪ List Bool :=
  ⟨encTraceList, encTraceList_injective⟩

private theorem encTraceEmb_apply (ts : List TraceToken) : encTraceEmb ts = encTraceList ts := rfl

/-- Eight-state input reader parsing one `encTraceToken` verbatim from left to right. -/
private def traceTokenReader : InputReader Bool (Fin 8) where
  q₀ := 0
  step q b :=
    match q.val with
    | 0 => if b then (some 2, some true) else (some 1, some false)
    | 1 => (none, some b)
    | 2 => (some 3, some b)
    | 3 => if b then (some 4, some true) else (some 5, some false)
    | 4 => (some 3, some b)
    | 5 => (some 6, some b)
    | 6 => if b then (some 7, some true) else (none, some false)
    | _ => (some 6, some b)

private theorem traceTokenReader_read_frame3 (q rest : List Bool) :
    traceTokenReader.read 3 (delimit q ++ rest) =
      (delimit q ++ (traceTokenReader.read 5 rest).1,
        (delimit q).length + (traceTokenReader.read 5 rest).2) := by
  induction q with
  | nil =>
    rw [delimit_nil]
    simp only [List.cons_append, List.nil_append, List.length_singleton]
    rw [traceTokenReader.read_cons_of_some _ (q' := 5) rfl]
    simp [traceTokenReader, Nat.add_comm]
  | cons b q ih =>
    rw [delimit_cons]
    simp only [List.cons_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 4) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 3) rfl, ih]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

private theorem traceTokenReader_read_frame6 (u rest : List Bool) :
    traceTokenReader.read 6 (delimit u ++ rest) = (delimit u, (delimit u).length) := by
  induction u with
  | nil =>
    rw [delimit_nil]
    simp only [List.cons_append, List.nil_append, List.length_singleton]
    rw [traceTokenReader.read_cons_of_none _ rfl]
    rfl
  | cons b u ih =>
    rw [delimit_cons]
    simp only [List.cons_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 7) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 6) rfl, ih]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

private theorem traceTokenReader_read_encTraceToken (t : TraceToken) (rest : List Bool) :
    traceTokenReader.read traceTokenReader.q₀ (encTraceToken t ++ rest) =
      (encTraceToken t, (encTraceToken t).length) := by
  rcases t with coin | ⟨coin, q, ans, aux⟩
  · simp only [encTraceToken, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil]
    rw [traceTokenReader.read_cons_of_some _ (q' := 1) rfl,
      traceTokenReader.read_cons_of_none _ rfl]
    rfl
  · simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
      List.length_append, List.length_cons]
    rw [traceTokenReader.read_cons_of_some _ (q' := 2) rfl,
      traceTokenReader.read_cons_of_some _ (q' := 3) rfl,
      traceTokenReader_read_frame3,
      traceTokenReader.read_cons_of_some _ (q' := 6) rfl,
      traceTokenReader_read_frame6]
    simp only [traceTokenReader]
    exact Prod.ext rfl (by omega)

/-- Eight-state transducer deciding whether a raw bit string is a valid concatenation of
`encTraceToken` words (`state = 0` at end of input). -/
private def validTraceTransducer : Transducer Bool (Fin 8) where
  q₀ := 0
  step q b :=
    match q.val with
    | 0 => (if b then 2 else 1, [])
    | 1 => (0, [])
    | 2 => (3, [])
    | 3 => (if b then 4 else 5, [])
    | 4 => (3, [])
    | 5 => (6, [])
    | 6 => (if b then 7 else 0, [])
    | _ => (6, [])
  final q := [decide (q.val = 0)]
  length_step_le q b := by fin_cases q <;> cases b <;> decide
  length_final_le q := by fin_cases q <;> decide

private def validTraceStep (q : Fin 8) (w : List Bool) : Fin 8 :=
  w.foldl (fun s b => (validTraceTransducer.step s b).1) q

private theorem validTraceTransducer_run (q : Fin 8) (w : List Bool) :
    validTraceTransducer.run q w = [decide ((validTraceStep q w).val = 0)] := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    have hemit : (validTraceTransducer.step q b).2 = [] := by
      fin_cases q <;> cases b <;> rfl
    simp only [Transducer.run, hemit, List.nil_append, validTraceStep, List.foldl_cons]
    exact ih _

private def validTraceBool (w : List Bool) : Bool :=
  decide ((validTraceStep 0 w).val = 0)

private theorem validTraceStep_frame3 (u rest : List Bool) :
    validTraceStep 3 (delimit u ++ rest) = validTraceStep 5 rest := by
  induction u with
  | nil => rw [delimit_nil]; rfl
  | cons b u ih =>
    rw [delimit_cons]
    change validTraceStep 3 (delimit u ++ rest) = _
    exact ih

private theorem validTraceStep_frame6 (u rest : List Bool) :
    validTraceStep 6 (delimit u ++ rest) = validTraceStep 0 rest := by
  induction u with
  | nil => rw [delimit_nil]; rfl
  | cons b u ih =>
    rw [delimit_cons]
    change validTraceStep 6 (delimit u ++ rest) = _
    exact ih

private theorem validTraceStep_encTraceToken (t : TraceToken) (rest : List Bool) :
    validTraceStep 0 (encTraceToken t ++ rest) = validTraceStep 0 rest := by
  rcases t with coin | ⟨coin, q, ans, aux⟩
  · rfl
  · simp only [encTraceToken, List.append_assoc, List.cons_append, List.nil_append]
    change validTraceStep 3 (delimit q ++ (ans :: (delimit aux ++ rest))) = _
    rw [validTraceStep_frame3]
    change validTraceStep 6 (delimit aux ++ rest) = _
    exact validTraceStep_frame6 aux rest

private theorem validTraceBool_encTraceList (ts : List TraceToken) :
    validTraceBool (encTraceList ts) = true := by
  unfold validTraceBool
  suffices validTraceStep 0 (encTraceList ts) = 0 by simp [this]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change validTraceStep 0 (encTraceToken t ++ encTraceList ts) = 0
    rw [validTraceStep_encTraceToken, ih]

private theorem exists_encTraceList_of_validTraceStep (w : List Bool) :
    (validTraceStep 0 w = 0 → ∃ ts : List TraceToken, encTraceList ts = w) ∧
    (validTraceStep 1 w = 0 → ∃ c ts, w = c :: encTraceList ts) ∧
    (validTraceStep 2 w = 0 → ∃ c q a u ts,
      w = c :: (delimit q ++ (a :: (delimit u ++ encTraceList ts)))) ∧
    (validTraceStep 3 w = 0 → ∃ q a u ts,
      w = delimit q ++ (a :: (delimit u ++ encTraceList ts))) ∧
    (validTraceStep 4 w = 0 → ∃ b q a u ts,
      w = b :: (delimit q ++ (a :: (delimit u ++ encTraceList ts)))) ∧
    (validTraceStep 5 w = 0 → ∃ a u ts, w = a :: (delimit u ++ encTraceList ts)) ∧
    (validTraceStep 6 w = 0 → ∃ u ts, w = delimit u ++ encTraceList ts) ∧
    (validTraceStep 7 w = 0 → ∃ b u ts, w = b :: (delimit u ++ encTraceList ts)) := by
  induction w with
  | nil =>
    refine ⟨fun _ => ⟨[], rfl⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  | cons x w ih =>
    rcases ih with ⟨ih0, ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases x
      · obtain ⟨c, ts, rfl⟩ := ih1 h
        exact ⟨.inl c :: ts, rfl⟩
      · obtain ⟨c, q, a, u, ts, rfl⟩ := ih2 h
        exact ⟨.inr (c, q, a, u) :: ts, by simp [encTraceList, encTraceToken]⟩
    · obtain ⟨ts, rfl⟩ := ih0 h
      exact ⟨x, ts, rfl⟩
    · obtain ⟨q, a, u, ts, rfl⟩ := ih3 h
      exact ⟨x, q, a, u, ts, rfl⟩
    · cases x
      · obtain ⟨a, u, ts, rfl⟩ := ih5 h
        exact ⟨[], a, u, ts, by rw [delimit_nil]; rfl⟩
      · obtain ⟨b, q, a, u, ts, rfl⟩ := ih4 h
        exact ⟨b :: q, a, u, ts, by rw [delimit_cons]; rfl⟩
    · obtain ⟨q, a, u, ts, rfl⟩ := ih3 h
      exact ⟨x, q, a, u, ts, rfl⟩
    · obtain ⟨u, ts, rfl⟩ := ih6 h
      exact ⟨x, u, ts, rfl⟩
    · cases x
      · obtain ⟨ts, rfl⟩ := ih0 h
        exact ⟨[], ts, by rw [delimit_nil]; rfl⟩
      · obtain ⟨b, u, ts, rfl⟩ := ih7 h
        exact ⟨b :: u, ts, by rw [delimit_cons]; rfl⟩
    · obtain ⟨u, ts, rfl⟩ := ih6 h
      exact ⟨x, u, ts, rfl⟩

private theorem validTraceBool_iff (w : List Bool) :
    validTraceBool w = true ↔ ∃ ts : List TraceToken, encTraceList ts = w := by
  refine ⟨fun h => ?_, fun ⟨ts, hts⟩ => hts ▸ validTraceBool_encTraceList ts⟩
  have h0 : validTraceStep 0 w = 0 := Fin.ext (of_decide_eq_true h)
  exact (exists_encTraceList_of_validTraceStep w).1 h0

private theorem computableInO_validTraceBool :
    ComputableInOWithOutput validTraceBool encBits encBool
      (fun w => w.length) (fun w => w.length) := by
  have ht := validTraceTransducer.computableInTimeAndSpace (encIn := encBits) (encOut := encBool)
    (f := validTraceBool) fun w => by
      rw [validTraceTransducer_run]; rfl
  exact ComputableInOWithOutput.of_bounds ht 8 (fun w => by simp; omega) (fun _ => by omega)
    (fun _ => by simp; omega)

/-- Linear-time total decoding of a raw bit string into a `List TraceToken` (`[]` if invalid). -/
private noncomputable def parseTrace (w : List Bool) : List TraceToken :=
  Function.extend encTraceList id (fun _ => []) w

private theorem encTraceList_parseTrace (w : List Bool) :
    encTraceList (parseTrace w) = if validTraceBool w then w else [] := by
  by_cases hv : validTraceBool w = true
  · obtain ⟨ts, rfl⟩ := (validTraceBool_iff w).mp hv
    simp only [parseTrace, hv, ↓reduceIte,
      Function.Injective.extend_apply encTraceList_injective, id_eq]
  · have hnex : ¬ ∃ ts, encTraceList ts = w := fun hex => hv ((validTraceBool_iff w).mpr hex)
    simp only [parseTrace, hv, Bool.false_eq_true, ↓reduceIte,
      Function.extend_apply' _ _ _ hnex]
    rfl

private theorem parseTrace_encTraceList (ts : List TraceToken) :
    parseTrace (encTraceList ts) = ts :=
  encTraceList_injective (by rw [encTraceList_parseTrace, validTraceBool_encTraceList]; rfl)

private theorem computableInO_parseTrace :
    ComputableInOWithOutput parseTrace encBits encTraceEmb
      (fun w => w.length) (fun w => w.length) := by
  have hclean : ComputableInOWithOutput (fun w : List Bool => if validTraceBool w then w else [])
      encBits encBits (fun w => w.length + if validTraceBool w then w.length else w.length)
      (fun w => w.length + if validTraceBool w then w.length else w.length) :=
    computableInO_validTraceBool.ite (ComputableInOWithOutput.id')
      (ComputableInOWithOutput.const (encMid := encBits) [])
  refine (hclean.mono 4 (fun w => by split_ifs <;> omega)
    (fun w => by split_ifs <;> omega)).of_enc_eq fun w => ?_
  simpa only [encTraceEmb, Function.Embedding.coeFn_mk, encBits_apply] using
    encTraceList_parseTrace w

/-! #### Clocked linear-time execution of any `MultiTapeTM` via `MultiTapePTM.ofDeterministic` -/

private theorem runClosedCoins_ofDeterministic_eq_true_imp {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input : List Bool} {b : Bool} {t s : ℕ}
    (htm : tm.ComputesInTimeAndSpace input [b] t s) (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input = [true]) :
    b = true := by
  have hpre := htm.output_runFrom_prefix coins.length
  rw [← MultiTapePTM.runClosedCoins_ofDeterministic tm coins input, hres] at hpre
  exact (List.singleton_inj.mp (hpre.eq_of_length (by simp))).symm

private theorem runClosedCoins_ofDeterministic_eq_unary_false_imp {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input : List Bool} {m m' t s : ℕ}
    (htm : tm.ComputesInTimeAndSpace input (List.replicate m true ++ [false]) t s)
    (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input =
      List.replicate m' true ++ [false]) :
    m' = m := by
  have hpre := htm.output_runFrom_prefix coins.length
  rw [← MultiTapePTM.runClosedCoins_ofDeterministic tm coins input, hres] at hpre
  have hlen := hpre.length_le
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  by_contra hne
  have hlt : m' < m := by omega
  have hget := hpre.getElem (i := m') (by simp)
  simp only [List.getElem_append_right (by simp : (List.replicate m' true).length ≤ m'),
    List.length_replicate, Nat.sub_self, List.getElem_singleton,
    List.getElem_append_left (by simp [hlt] : m' < (List.replicate m true).length),
    List.getElem_replicate] at hget
  exact Bool.false_ne_true hget

/-! #### Linear-time trace-certificate checker via `streamFold_sum` -/

/-- Check one `TraceToken`: local steps check `requireDet → coin = false`; query steps unpack
`aux = frame cert ++ frame ticksL ++ ticksV`, check `cert.length = ℓ_{ans}(q)` via the terminated
clocked unary machine `tmL_{ans}`, and check `V_{ans}(q, cert) = true` via clocked `tmV_{ans}`. -/
private noncomputable def verifyOneToken {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)
    (tok : TraceToken) : Bool :=
  match tok with
  | .inl coin => (!requireDet) || (!coin)
  | .inr (coin, q, ans, aux) =>
    let cert := undelimit aux
    let rest1 := dropDelimited aux
    let ticksL := undelimit rest1
    let ticksV := dropDelimited rest1
    let lenWord := List.replicate cert.length true ++ [false]
    ((!requireDet) || (!coin)) &&
      if ans then
        decide ((MultiTapePTM.ofDeterministic tmLy).runClosedCoins ticksL q = lenWord) &&
        decide ((MultiTapePTM.ofDeterministic tmVy).runClosedCoins ticksV (delimit q ++ cert) =
          [true])
      else
        decide ((MultiTapePTM.ofDeterministic tmLn).runClosedCoins ticksL q = lenWord) &&
        decide ((MultiTapePTM.ofDeterministic tmVn).runClosedCoins ticksV (delimit q ++ cert) =
          [true])

private theorem computableInO_verifyOneToken {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInOWithOutput (verifyOneToken requireDet tmLy tmVy tmLn tmVn) encTraceTokenEmb encBool
      (fun t => (encTraceToken t).length) (fun t => (encTraceToken t).length) := by
  have comp1 {γ₁ γ₂ : Type} {enc₁ : γ₁ ↪ List Bool} {enc₂ : γ₂ ↪ List Bool}
      {f : γ₁ → γ₂} {g : TraceToken → γ₁}
      (hf : ComputableInDegree f enc₁ enc₂ 1 1)
      (hg : ComputableInDegree g encTraceTokenEmb enc₁ 1 1) :
      ComputableInDegree (fun t => f (g t)) encTraceTokenEmb enc₂ 1 1 :=
    (hf.comp hg).mono (d' := 1) (e' := 1)
  have hhd {g : TraceToken → List Bool} (hg : ComputableInDegree g encTraceTokenEmb encBits 1 1) :=
    comp1 (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false) hg
  have htl {g : TraceToken → List Bool} (hg : ComputableInDegree g encTraceTokenEmb encBits 1 1) :=
    comp1 (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)) hg
  have hund {g : TraceToken → List Bool} (hg : ComputableInDegree g encTraceTokenEmb encBits 1 1) :=
    comp1 Internal.DecoderWords.undelimit_degree hg
  have hdrp {g : TraceToken → List Bool} (hg : ComputableInDegree g encTraceTokenEmb encBits 1 1) :=
    comp1 Internal.DecoderWords.dropDelimited_degree hg
  have hraw : ComputableInDegree encTraceToken encTraceTokenEmb encBits 1 1 := .of_eq fun _ => rfl
  have hisQ := hhd hraw
  have ht1 := htl hraw
  have hcoin := hhd ht1
  have ht2 := htl ht1
  have hq := hund ht2
  have hdfq := hdrp ht2
  have hans := hhd hdfq
  have haux := hund (htl hdfq)
  have hcert := hund haux
  have hr1 := hdrp haux
  have hticksL := hund hr1
  have hticksV := hdrp hr1
  have hlenBits : ComputableInDegree List.length encBits encUnary 1 1 :=
    ComputableInDegree.of_bounds ⟨8, fun _ => by simp only [encBits_apply, pow_one]; omega⟩
      ⟨0, fun _ => by simp⟩ ComputableInTimeAndSpace.length_bits
  have hunaryTerm :
      ComputableInDegree (fun w : List Bool => List.replicate w.length true ++ [false])
        encBits encBits 1 1 :=
    ComputableInDegree.bitsAppend (hlenBits.of_enc_eq fun _ => rfl)
      (ComputableInDegree.const ([false] : List Bool)) le_rfl le_rfl
  have hlenW := comp1 hunaryTerm hcert
  have hpairQC :=
    ((hq.prod hcert).of_enc_eq (encOut := encBits) fun _ => rfl).mono (d' := 1) (e' := 1)
  have ofFin {γ₁ γ₂ : Type} {enc₁ : γ₁ ↪ List Bool} {enc₂ : γ₂ ↪ List Bool} [Finite γ₁]
      (f : γ₁ → γ₂) : ComputableInDegree f enc₁ enc₂ 1 1 :=
    (ComputableInDegree.of_finite f).mono (d' := 1) (e' := 1)
  have hcheck {kL kV : ℕ} {SL SV : Type} [Finite SL] [Finite SV]
      (tmL : MultiTapeTM kL Bool SL) (tmV : MultiTapeTM kV Bool SV) :=
    comp1 (ofFin (enc₁ := encProd encBool encBool) (enc₂ := encBool)
      fun p : Bool × Bool => p.1 && p.2)
      ((comp1 ComputableInDegree.bitsEq
        ((comp1 (MultiTapePTM.computableInDegree_runClosedCoins (.ofDeterministic tmL))
          (hticksL.prod hq)).prod hlenW)).prod
       (comp1 ComputableInDegree.bitsEq
        ((comp1 (MultiTapePTM.computableInDegree_runClosedCoins (.ofDeterministic tmV))
          (hticksV.prod hpairQC)).prod
          ((ComputableInDegree.const ([true] : List Bool)).mono (d' := 1) (e' := 1)))))
  have hite {fc f₁ f₂ : TraceToken → Bool}
      (hc : ComputableInDegree fc encTraceTokenEmb encBool 1 1)
      (h₁ : ComputableInDegree f₁ encTraceTokenEmb encBool 1 1)
      (h₂ : ComputableInDegree f₂ encTraceTokenEmb encBool 1 1) :=
    comp1 (ofFin (enc₁ := encProd encBool (encProd encBool encBool))
      (enc₂ := encBool) fun (c, x, y) => if c then x else y)
      (hc.prod (h₁.prod h₂))
  have hcoinOk := comp1 (ofFin (enc₁ := encBool) (enc₂ := encBool)
    fun b => (!requireDet) || (!b)) hcoin
  have hQOk := comp1 (ofFin (enc₁ := encProd encBool encBool)
    (enc₂ := encBool) fun p : Bool × Bool => p.1 && p.2)
    (hcoinOk.prod (hite hans (hcheck tmLy tmVy) (hcheck tmLn tmVn)))
  have hAll : ComputableInDegree (verifyOneToken requireDet tmLy tmVy tmLn tmVn)
      encTraceTokenEmb encBool 1 1 :=
    (hite hisQ hQOk hcoinOk).of_enc_eq fun t => by
      congr 1
      rcases t with coin | ⟨coin, q, ans, aux⟩
      · simp [encTraceToken, verifyOneToken]
      · simp only [encTraceToken, List.cons_append, List.nil_append, List.append_assoc,
          List.headD_cons, List.tail_cons, undelimit_delimit_append, dropDelimited_delimit_append,
          ↓reduceIte, verifyOneToken]
        cases ans <;> simp
  exact hAll.inO_one.mono 1 (fun _ => by simp only [encTraceTokenEmb_apply]; omega)
    (fun _ => by simp only [encTraceTokenEmb_apply]; omega)

private theorem sum_length_encTraceToken (ts : List TraceToken) :
    (∑ j ∈ Finset.range ts.length, (encTraceToken (ts[j]?.getD (.inl false))).length) =
      (encTraceList ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons, Finset.sum_range_succ', encTraceList, List.flatMap_cons,
      List.length_append]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [← encTraceList, ← ih, Nat.add_comm]

private theorem two_le_length_encTraceToken (t : TraceToken) : 2 ≤ (encTraceToken t).length := by
  rcases t with _ | ⟨_, _, _, _⟩ <;> simp [encTraceToken]

private theorem length_le_encTraceList (ts : List TraceToken) :
    ts.length ≤ (encTraceList ts).length := by
  induction ts with
  | nil => simp [encTraceList]
  | cons t ts ih =>
    simp only [encTraceList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := two_le_length_encTraceToken t
    omega

private theorem computableInO_verifyTokens {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
    [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (requireDet : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInOWithOutput
      (fun ts : List TraceToken => ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      encTraceEmb encBool
      (fun ts => (encTraceList ts).length) (fun ts => (encTraceList ts).length) := by
  let v := verifyOneToken requireDet tmLy tmVy tmLn tmVn
  have hnextO : ComputableInOWithOutput (fun p : Bool × TraceToken => p.1 && v p.2)
      (encProd encBool encTraceTokenEmb) encBool
      (fun p => (encProd encBool encTraceTokenEmb p).length)
      (fun p => (encProd encBool encTraceTokenEmb p).length) := by
    have h := (ComputableInOWithOutput.fst encBool encTraceTokenEmb).and'
      ((computableInO_verifyOneToken requireDet tmLy tmVy tmLn tmVn).comp_linear
        (ComputableInOWithOutput.snd encBool encTraceTokenEmb))
    exact h.mono 8 (fun _ => by enc_len) (fun _ => by enc_len)
  obtain ⟨cN, hN_ts, -⟩ := hnextO
  obtain ⟨cI0, hI_ts, -⟩ :=
    (ComputableInOWithOutput.const (encIn := encTraceEmb) (encMid := encBool) true)
  obtain ⟨cE0, hE_ts, -⟩ :=
    (ComputableInOWithOutput.const (encIn := encProd encBool encTraceTokenEmb) (encMid := encUnit)
      ())
  obtain ⟨cF0, hF_ts, -⟩ := (@ComputableInOWithOutput.id' Bool encBool)
  have hlen_p (b : Bool) (t : TraceToken) :
      (encProd encBool encTraceTokenEmb (b, t)).length = 3 + (encTraceToken t).length := by
    rw [length_encProd, encBool_apply, List.length_singleton]
    rfl
  have htok_le (ts : List TraceToken) {j : ℕ} (hj : j < ts.length) :
      (encTraceToken ts[j]).length ≤ (encTraceList ts).length := by
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.getElem_mem hj)
    have hflat : (encTraceList ts).length =
        (encTraceList l₁).length + (encTraceToken ts[j]).length + (encTraceList l₂).length := by
      conv_lhs => rw [hl]
      simp [encTraceList, Nat.add_assoc]
    omega
  let M : ℕ := cN + cE0 + 8
  let K : ℕ := 24 * M
  obtain ⟨cS, hS⟩ := ComputableInTimeAndSpace.streamFold_sum (encA := encTraceTokenEmb)
    (encS := encBool) (encE := encUnit) (encF := encBool) (encIn := encTraceEmb)
    (encOut := encBool) traceTokenReader encTraceToken encTraceToken_ne_nil
    traceTokenReader_read_encTraceToken id (fun _ => rfl)
    (init := fun _ => true) (next := fun p => p.1 && v p.2) (emit := fun _ => ())
    (finish := id) (g := fun ts => ts.all v) hI_ts hN_ts hE_ts hF_ts
    (fun ts => by
      simp only [encUnit_apply, streamEmit_const_nil, List.nil_append, id_eq]
      congr 1
      have hfold_all : ∀ (b : Bool) (l : List TraceToken),
          l.foldl (fun s a => s && v a) b = (b && l.all v) := fun b l => by
        induction l generalizing b with
        | nil => simp
        | cons a l ih => simp [ih, Bool.and_assoc]
      simpa only [streamState, List.take_length, Bool.true_and] using (hfold_all true ts).symm)
    (roundCost := fun ts j => K * ((encTraceToken (ts[j]?.getD (.inl false))).length + 1))
    (sMax := fun ts => 16 * M * ((encTraceList ts).length + 4))
    (lMax := fun ts => (encTraceList ts).length + 1)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      rw [List.getElem?_eq_getElem hj, Option.getD_some, hlen_p]
      simp only [encBool_apply, List.length_singleton, encTraceTokenEmb_apply]
      dsimp only [K, M]
      nlinarith)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      rw [hlen_p]
      have := htok_le ts hj
      dsimp only [M]
      nlinarith)
    (fun _ _ _ => by simp only [encBool_apply, List.length_singleton]; omega)
    (fun ts j hj => by
      dsimp only [id_eq] at hj ⊢
      exact (htok_le ts hj).trans (Nat.le_succ _))
  let B_m : ℕ := 16 * (cI0 + cF0 + K + 8 * M + 8)
  have hmul_bound (x L : ℕ) (hx : x ≤ B_m * (L + 1)) :
      cS * x ≤ (cS * B_m + 1) * (L + 1) := by
    nlinarith [Nat.mul_le_mul_left cS hx]
  refine ComputableInOWithOutput.of_bounds hS (cS * B_m + 1) (fun ts => hmul_bound _ _ ?_)
    (fun ts => hmul_bound _ _ ?_)
    (fun _ => by
      simp only [encBool_apply, List.length_singleton]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  · have hsum : (∑ j ∈ Finset.range ts.length,
        K * ((encTraceToken (ts[j]?.getD (.inl false))).length + 1)) ≤
        2 * K * (encTraceList ts).length := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_length_encTraceToken,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have := length_le_encTraceList ts
      nlinarith
    simp only [id_eq, encBool_apply, List.length_singleton, encTraceEmb_apply]
    dsimp only [B_m]
    nlinarith
  · simp only [encBool_apply, List.length_singleton, encTraceEmb_apply]
    dsimp only [B_m]
    nlinarith

/-! #### Native linear-time oracle-trace simulation controller (`oracleTraceSim`) -/

/-- Pure specification of whether a `List TraceToken` is a valid execution trace of `machine` on
`input` terminating in a halted configuration with output `[target]`. -/
private def traceMatchesFrom {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    List TraceToken → Config k Bool State Unit input → Bool
  | [], cfg => decide (cfg.tapes.state = none ∧ cfg.tapes.output = [target])
  | .inl coin :: ts, cfg =>
    match cfg.tapes.state with
    | none => false
    | some st =>
      match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with
      | .step action sym move =>
        traceMatchesFrom machine target ts (cfg.step action sym move)
      | .query _ _ => false
  | .inr (coin, q, ans, _) :: ts, cfg =>
    match cfg.tapes.state with
    | none => false
    | some st =>
      match machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin with
      | .step _ _ _ => false
      | .query () next =>
        decide ((cfg.channels ()).queryBuffer = q) &&
          traceMatchesFrom machine target ts (cfg.receive () next [ans])

private def traceMatchesMachine {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (input : List Bool) (ts : List TraceToken) : Bool :=
  traceMatchesFrom machine target ts (machine.initialConfig input)

private def liftTraceWithAux (auxOf : List Bool → Bool → List Bool)
    (l : List (Bool ⊕ (Bool × List Bool × Bool))) : List TraceToken :=
  l.map fun
    | .inl c => .inl c
    | .inr (c, q, a) => .inr (c, q, a, auxOf q a)

private theorem traceMatchesFrom_complete {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool) (target : Bool)
    (auxOf : List Bool → Bool → List Bool) (coins : List Bool)
    (cfg : Config k Bool State Unit input)
    (hhalt : (oracleExecTrace machine g coins cfg).2.tapes.state = none)
    (hout : (oracleExecTrace machine g coins cfg).2.tapes.output = [target]) :
    traceMatchesFrom machine target
      (liftTraceWithAux auxOf (oracleExecTrace machine g coins cfg).1) cfg = true := by
  induction coins generalizing cfg with
  | nil =>
    simp only [oracleExecTrace, liftTraceWithAux, List.map_nil, traceMatchesFrom,
      decide_eq_true_eq] at hhalt hout ⊢
    exact ⟨hhalt, hout⟩
  | cons bit coins ih =>
    simp only [oracleExecTrace] at hhalt hout ⊢
    cases hs : cfg.tapes.state with
    | none =>
      simp only [hs, liftTraceWithAux, List.map_nil, traceMatchesFrom,
        decide_eq_true_eq] at hhalt hout ⊢
      exact ⟨hhalt, hout⟩
    | some st =>
      simp only [hs] at hhalt hout ⊢
      cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action sym move =>
        simp only [ht, liftTraceWithAux, List.map_cons, traceMatchesFrom, hs] at hhalt hout ⊢
        exact ih _ hhalt hout
      | query op next =>
        cases op
        simp only [ht, liftTraceWithAux, List.map_cons, traceMatchesFrom, hs, decide_true,
          Bool.true_and] at hhalt hout ⊢
        exact ih _ hhalt hout

namespace OracleTraceSim

/-- Finite control states of the direct linear-time oracle-trace simulation machine. -/
private inductive SimState (State : Type) where
  | init
  | dispatch (st : Option State) (out : OutView) (ansSign : SignType)
  | localCoin (st : Option State) (out : OutView) (ansSign : SignType)
  | queryCoin (st : Option State) (out : OutView) (ansSign : SignType)
  | rewindAns (next : State) (out : OutView) (ansSign : SignType)
  | rewindQueryStep (next : State) (out : OutView)
  | rewindQueryLoop (next : State) (out : OutView)
  | matchTag (next : State) (out : OutView)
  | matchBit (next : State) (out : OutView)
  | readAns (next : State) (out : OutView)
  | clearQueryStep (next : State) (out : OutView)
  | clearQueryLoop (next : State) (out : OutView)
  | skipCertTag (next : State) (out : OutView)
  | skipCertBit (next : State) (out : OutView)

private instance instFiniteSimState {State : Type} [Finite State] : Finite (SimState State) := by
  let S := Unit ⊕ (Fin 3 × Option State × OutView × SignType) ⊕
    (State × OutView × SignType) ⊕ (Fin 9 × State × OutView)
  have : Finite S := inferInstance
  refine Finite.of_surjective (f := fun s : S =>
    match s with
    | .inl () => .init
    | .inr (.inl (i, st, o, sg)) =>
      match i.val with
      | 0 => .dispatch st o sg
      | 1 => .localCoin st o sg
      | _ => .queryCoin st o sg
    | .inr (.inr (.inl (nx, o, sg))) => .rewindAns nx o sg
    | .inr (.inr (.inr (j, nx, o))) =>
      match j.val with
      | 0 => .rewindQueryStep nx o
      | 1 => .rewindQueryLoop nx o
      | 2 => .matchTag nx o
      | 3 => .matchBit nx o
      | 4 => .readAns nx o
      | 5 => .clearQueryStep nx o
      | 6 => .clearQueryLoop nx o
      | 7 => .skipCertTag nx o
      | _ => .skipCertBit nx o) fun x => by
    cases x with
    | init => exact ⟨.inl (), rfl⟩
    | dispatch st o sg => exact ⟨.inr (.inl (0, st, o, sg)), rfl⟩
    | localCoin st o sg => exact ⟨.inr (.inl (1, st, o, sg)), rfl⟩
    | queryCoin st o sg => exact ⟨.inr (.inl (2, st, o, sg)), rfl⟩
    | rewindAns nx o sg => exact ⟨.inr (.inr (.inl (nx, o, sg))), rfl⟩
    | rewindQueryStep nx o => exact ⟨.inr (.inr (.inr (0, nx, o))), rfl⟩
    | rewindQueryLoop nx o => exact ⟨.inr (.inr (.inr (1, nx, o))), rfl⟩
    | matchTag nx o => exact ⟨.inr (.inr (.inr (2, nx, o))), rfl⟩
    | matchBit nx o => exact ⟨.inr (.inr (.inr (3, nx, o))), rfl⟩
    | readAns nx o => exact ⟨.inr (.inr (.inr (4, nx, o))), rfl⟩
    | clearQueryStep nx o => exact ⟨.inr (.inr (.inr (5, nx, o))), rfl⟩
    | clearQueryLoop nx o => exact ⟨.inr (.inr (.inr (6, nx, o))), rfl⟩
    | skipCertTag nx o => exact ⟨.inr (.inr (.inr (7, nx, o))), rfl⟩
    | skipCertBit nx o => exact ⟨.inr (.inr (.inr (8, nx, o))), rfl⟩

/-- Construct an action on `k + 4` work tapes from the `k` source actions and 4 auxiliary actions
`(queryTape, answerTape, anchorTape, traceTape)`. -/
private def mkAct {k : ℕ} {State : Type} (inpMove : SignType)
    (src : Fin k → Option (Option Bool) × SignType)
    (qAct aAct ancAct trAct : Option (Option Bool) × SignType)
    (out : Option Bool) (next : Option (SimState State)) :
    Turing.Action (k + 4) Bool (SimState State) where
  inputTape := inpMove
  workTapes i :=
    if h : i.val < k then src ⟨i.val, h⟩
    else if i.val = k then qAct
    else if i.val = k + 1 then aAct
    else if i.val = k + 2 then ancAct
    else trAct
  output := out
  state := next

private def idleAct {k : ℕ} {State : Type}
    (qAct aAct ancAct trAct : Option (Option Bool) × SignType)
    (out : Option Bool) (next : Option (SimState State)) :
    Turing.Action (k + 4) Bool (SimState State) :=
  mkAct 0 (fun _ => (none, 0)) qAct aAct ancAct trAct out next

private abbrev nop : Option (Option Bool) × SignType := (none, 0)

private abbrev rejectAct {k : ℕ} {State : Type} :
    Turing.Action (k + 4) Bool (SimState State) :=
  idleAct nop nop nop nop (some false) none

private theorem rejectAct_apply {k : ℕ} {State : Type} {input : List Bool}
    (c : Cfg (k + 4) Bool (SimState State) input) (hc : c.output = []) :
    (rejectAct.apply c).state = none ∧ (rejectAct.apply c).output = [false] := by
  simp [rejectAct, Action.apply, idleAct, mkAct, hc]

/-- Transition function of `simTM`. -/
private def simTMTr {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (st : SimState State) (inpSym : Option Bool) (work : Fin (k + 4) → Option Bool) :
    Turing.Action (k + 4) Bool (SimState State) :=
  let qSym := work ⟨k, by omega⟩
  let aSym := work ⟨k + 1, by omega⟩
  let ancSym := work ⟨k + 2, by omega⟩
  let trSym := work (Fin.last (k + 3))
  let srcWork (i : Fin k) := work ⟨i.val, by omega⟩
  match st with
  | .init =>
    idleAct nop nop (some (some true), 0) nop none
      (some (.dispatch (some machine.initial) .empty 0))
  | .dispatch ms out sg =>
    match trSym with
    | none =>
      idleAct nop nop nop nop
        (some (decide (ms = none ∧ out = .one target))) none
    | some false =>
      idleAct nop nop nop (none, 1) none (some (.localCoin ms out sg))
    | some true =>
      idleAct nop nop nop (none, 1) none (some (.queryCoin ms out sg))
  | .localCoin ms out sg =>
    match ms, trSym with
    | some s, some bit =>
      match machine.tr s inpSym srcWork (fun () => aSym) bit with
      | .step action sym move =>
        let d := move ()
        let qAct := match sym () with | none => nop | some b => (some (some b), 1)
        let sg' := if ancSym = some true then d else sg
        mkAct action.inputTape action.workTapes qAct (none, d) (none, d) (none, 1) none
          (some (.dispatch action.state (out.push action.output) sg'))
      | .query _ _ => rejectAct
    | _, _ => rejectAct
  | .queryCoin ms out sg =>
    match ms, trSym with
    | some s, some bit =>
      match machine.tr s inpSym srcWork (fun () => aSym) bit with
      | .step _ _ _ => rejectAct
      | .query () next =>
        idleAct nop nop nop (none, 1) none (some (.rewindAns next out sg))
    | _, _ => rejectAct
  | .rewindAns next out sg =>
    if ancSym = some true then
      idleAct nop (some none, 0) nop nop none (some (.rewindQueryStep next out))
    else
      let d : SignType := -sg
      idleAct nop (none, d) (none, d) nop none (some (.rewindAns next out sg))
  | .rewindQueryStep next out =>
    idleAct (none, -1) nop nop nop none (some (.rewindQueryLoop next out))
  | .rewindQueryLoop next out =>
    match qSym with
    | some _ => idleAct (none, -1) nop nop nop none (some (.rewindQueryLoop next out))
    | none => idleAct (none, 1) nop nop nop none (some (.matchTag next out))
  | .matchTag next out =>
    match trSym with
    | some true => idleAct nop nop nop (none, 1) none (some (.matchBit next out))
    | some false =>
      match qSym with
      | none => idleAct nop nop nop (none, 1) none (some (.readAns next out))
      | some _ => rejectAct
    | none => rejectAct
  | .matchBit next out =>
    match trSym, qSym with
    | some b, some qb =>
      if b = qb then idleAct (none, 1) nop nop (none, 1) none (some (.matchTag next out))
      else rejectAct
    | _, _ => rejectAct
  | .readAns next out =>
    match trSym with
    | some ans =>
      idleAct nop (some (some ans), 0) nop (none, 1) none (some (.clearQueryStep next out))
    | none => rejectAct
  | .clearQueryStep next out =>
    idleAct (none, -1) nop nop nop none (some (.clearQueryLoop next out))
  | .clearQueryLoop next out =>
    match qSym with
    | some _ => idleAct (some none, -1) nop nop nop none (some (.clearQueryLoop next out))
    | none => idleAct (none, 1) nop nop nop none (some (.skipCertTag next out))
  | .skipCertTag next out =>
    match trSym with
    | some true => idleAct nop nop nop (none, 1) none (some (.skipCertBit next out))
    | some false =>
      idleAct nop nop nop (none, 1) none (some (.dispatch (some next) out 0))
    | none => rejectAct
  | .skipCertBit next out =>
    match trSym with
    | some _ => idleAct nop nop nop (none, 1) none (some (.skipCertTag next out))
    | none => rejectAct

/-- Direct linear-time `MultiTapeTM` controller simulating `machine` along a preloaded `traceTape`
(`Fin.last (k + 3)`) and deciding `traceMatchesMachine machine target input`. -/
private def simTM {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    MultiTapeTM (k + 4) Bool (SimState State) :=
  MultiTapeTM.ofTr SimState.init (simTMTr machine target)

private theorem simTM_tr {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (q : SimState State) (inp : Option Bool) (work : Fin (k + 4) → Option Bool) :
    (simTM machine target).tr q inp work = simTMTr machine target q inp work :=
  MultiTapeTM.tr_ofTr _ _ q inp work

/-- Configuration builder relating a native oracle configuration `cfg` to `simTM`. -/
private def simCfg {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape : ℤ → Option Bool) (ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool) :
    Cfg (k + 4) Bool (SimState State) input where
  state := st
  inputPos := cfg.tapes.inputPos
  workTapes i :=
    if h : i.val < k then cfg.tapes.workTapes ⟨i.val, h⟩
    else if i.val = k then qTape
    else if i.val = k + 1 then aTape
    else if i.val = k + 2 then ancTape
    else trTape
  workTapePos i :=
    if h : i.val < k then cfg.tapes.workTapePos ⟨i.val, h⟩
    else if i.val = k then qPos
    else if i.val = k + 1 then aPos
    else if i.val = k + 2 then aPos
    else trPos
  output := out

private def anchorTapeFn (z : ℤ) : Option Bool :=
  if z = 0 then some true else none

/-- Canonical `simTM` configuration synchronizing all auxiliary tapes with `cfg`. -/
private abbrev simStateCfg {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : SimState State)
    (trTape : ℤ → Option Bool) (trPos : ℤ) : Cfg (k + 4) Bool (SimState State) input :=
  simCfg cfg (some st)
    (tapeOfList (cfg.channels ()).queryBuffer) (cfg.channels ()).queryBuffer.length
    (tapeOfList (cfg.channels ()).answer) anchorTapeFn (cfg.channels ()).answerPos
    trTape trPos []

private def SignOK (pos : ℤ) (sg : SignType) : Prop :=
  (0 < pos → sg = 1) ∧ (pos < 0 → sg = -1)

private theorem signOK_zero : SignOK 0 0 := by
  simp [SignOK]

private theorem signOK_update (pos : ℤ) (sg d : SignType) (h : SignOK pos sg) :
    SignOK (pos + d) (if pos = 0 then d else sg) := by
  by_cases hp : pos = 0
  · subst hp
    simp only [↓reduceIte, zero_add]
    cases d <;> exact ⟨by decide, by decide⟩
  · simp only [hp, ↓reduceIte]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hsg : sg = -1 := h.2 hlt
      subst hsg
      refine ⟨fun hpos => ?_, fun _ => rfl⟩
      cases d <;> simp at hpos <;> omega
    · have hsg : sg = 1 := h.1 hgt
      subst hsg
      refine ⟨fun _ => rfl, fun hneg => ?_⟩
      cases d <;> simp at hneg <;> omega

private theorem tapeOfList_erase_last (l : List Bool) (b : Bool) :
    Function.update (tapeOfList (l ++ [b])) (l.length : ℤ) none = tapeOfList l := by
  rw [Turing.tapeOfList_append_single, Function.update_idem,
    Function.update_eq_self_iff.mpr (by simp [tapeOfList_ofNat])]

private theorem tapeOfList_singleton (b : Bool) :
    Function.update (fun _ : ℤ => (none : Option Bool)) 0 (some b) = tapeOfList [b] := by
  simpa [tapeOfList_nil] using (Turing.tapeOfList_append_single [] b).symm

private theorem tapeOfList_answerSymbol (ch : Channel Bool) :
    tapeOfList ch.answer ch.answerPos = ch.answerSymbol := by
  rcases ch with ⟨q, a, p⟩
  rcases p with n | n <;> simp [tapeOfList, Channel.answerSymbol]

private theorem simCfg_step_idle {k : ℕ} {State : Type} {input : List Bool}
    (cfg : Config k Bool State Unit input) (st : Option (SimState State))
    (qTape : ℤ → Option Bool) (qPos : ℤ)
    (aTape ancTape : ℤ → Option Bool) (aPos : ℤ)
    (trTape : ℤ → Option Bool) (trPos : ℤ) (out : List Bool)
    (qW aW ancW trW : Option (Option Bool)) (qM aM trM : SignType)
    (em : Option Bool) (st' : Option (SimState State)) :
    (idleAct (qW, qM) (aW, aM) (ancW, aM) (trW, trM) em st').apply
      (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out) =
    simCfg cfg st'
      (qW.elim qTape (Function.update qTape qPos)) (qPos + qM)
      (aW.elim aTape (Function.update aTape aPos))
      (ancW.elim ancTape (Function.update ancTape aPos))
      (aPos + aM)
      (trW.elim trTape (Function.update trTape trPos)) (trPos + trM)
      (out ++ em.toList) := by
  refine Cfg.ext rfl (by simp [Action.apply, idleAct, mkAct, simCfg]) ?_ ?_ rfl
  · funext i
    simp only [Action.apply, idleAct, mkAct, simCfg]
    split_ifs
    · rfl
    · cases qW <;> rfl
    · cases aW <;> rfl
    · cases ancW <;> rfl
    · cases trW <;> rfl
  · funext i
    simp only [Action.apply, idleAct, mkAct, simCfg]
    split_ifs <;> simp

private theorem simStateCfg_step_local {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : SimState State}
    {trTape : ℤ → Option Bool} {trPos : ℤ}
    (action : Turing.Action k Bool State) (sym : Unit → Option Bool) (move : Unit → SignType)
    (st' : SimState State) :
    let qAct := match sym () with | none => nop | some b => (some (some b), 1)
    (mkAct action.inputTape action.workTapes qAct (none, move ()) (none, move ()) (none, 1)
      none (some st')).apply (simStateCfg cfg st trTape trPos) =
    simStateCfg (cfg.step action sym move) st' trTape (trPos + 1) := by
  refine Cfg.ext rfl (by simp [Action.apply, mkAct, simCfg, Config.step]) ?_ ?_
    (by simp [Action.apply, mkAct, simCfg])
  · funext i
    simp only [Action.apply, mkAct, simStateCfg, simCfg, Config.step, nop]
    split_ifs
    · rfl
    · cases sym () <;> simp [Turing.tapeOfList_append_single]
    · rfl
    · rfl
    · rfl
  · funext i
    simp only [Action.apply, mkAct, simStateCfg, simCfg, Config.step, nop]
    split_ifs
    · rfl
    · cases sym () <;> simp
    · rfl
    · rfl
    · rfl

private theorem simCfg_qSym {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols ⟨k, by omega⟩ =
      qTape qPos := by
  simp [Cfg.workTapeSymbols, simCfg]

private theorem simCfg_aSym {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols
      ⟨k + 1, by omega⟩ = aTape aPos := by
  simp [Cfg.workTapeSymbols, simCfg]

private theorem simCfg_ancSym {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols
      ⟨k + 2, by omega⟩ = ancTape aPos := by
  simp [Cfg.workTapeSymbols, simCfg]

private theorem simCfg_trSym {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols
      (Fin.last (k + 3)) = trTape trPos := by
  simp [Cfg.workTapeSymbols, simCfg, Fin.last]

private theorem simCfg_srcWork {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (fun i : Fin k =>
      (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols
        ⟨i.val, by omega⟩) = cfg.tapes.workTapeSymbols := by
  funext i
  simp [Cfg.workTapeSymbols, simCfg, i.isLt]

private theorem simCfg_inputSymbol {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : Option (SimState State)}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simCfg cfg st qTape qPos aTape ancTape aPos trTape trPos out).inputSymbol =
      cfg.tapes.inputSymbol := rfl

private theorem simStateCfg_answerSymbols {k : ℕ} {State : Type} {input : List Bool}
    {cfg : Config k Bool State Unit input} {st : SimState State}
    {trTape : ℤ → Option Bool} {trPos : ℤ} :
    (fun () => (simStateCfg cfg st trTape trPos).workTapeSymbols ⟨k + 1, by omega⟩) =
      cfg.answerSymbols := by
  funext ⟨⟩
  exact simCfg_aSym.trans (tapeOfList_answerSymbol (cfg.channels ()))

/-- One transition step of `simTM` evaluated on `simCfg`. -/
private theorem simTM_step_eq {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {st : SimState State}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {out : List Bool} :
    (simTM machine target).step
      (simCfg cfg (some st) qTape qPos aTape ancTape aPos trTape trPos out) =
    (simTMTr machine target st cfg.tapes.inputSymbol
      (simCfg cfg (some st) qTape qPos aTape ancTape aPos trTape trPos out).workTapeSymbols).apply
      (simCfg cfg (some st) qTape qPos aTape ancTape aPos trTape trPos out) := by
  rw [MultiTapeTM.step_of_state rfl, simTM_tr, simCfg_inputSymbol]

/-- One rejecting transition step of `simTM` halts with output `[false]`. -/
private theorem simTM_step_reject {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {st : SimState State}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ}
    (htr : simTMTr machine target st cfg.tapes.inputSymbol
      (simCfg cfg (some st) qTape qPos aTape ancTape aPos trTape trPos []).workTapeSymbols =
      rejectAct) :
    let c := (simTM machine target).step
      (simCfg cfg (some st) qTape qPos aTape ancTape aPos trTape trPos [])
    c.state = none ∧ c.output = [false] := by
  rw [MultiTapeTM.step_of_state rfl, simTM_tr, simCfg_inputSymbol, htr]
  exact rejectAct_apply _ rfl

/-- Extracting a contiguous subslice `mid` of a tape-slice invariant for `pre ++ mid ++ suf`. -/
private theorem tape_slice_mid {trTape : ℤ → Option Bool} {p p' : ℤ} {l pre mid suf : List Bool}
    (htr : ∀ i < l.length, trTape (p + i) = l[i]?) (hl : l = pre ++ mid ++ suf)
    (hp : p' = p + pre.length) :
    ∀ i < mid.length, trTape (p' + i) = mid[i]? := by
  subst hl hp
  intro i hi
  have heq : p + ((pre.length + i : ℕ) : ℤ) = (p + pre.length) + (i : ℤ) := by omega
  rw [← heq, htr (pre.length + i) (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem runFrom_rewindAns {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {next : State} {outV : OutView}
    {qTape : ℤ → Option Bool} {qPos : ℤ} {aTape : ℤ → Option Bool} {aPos : ℤ}
    {sg : SignType} (hsg : SignOK aPos sg) {trTape : ℤ → Option Bool} {trPos : ℤ}
    (haTape : ∀ z, z ≠ 0 → aTape z = none) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.rewindAns next outV sg)) qTape qPos aTape anchorTapeFn aPos
        trTape trPos []) (aPos.natAbs + 1) =
    simCfg cfg (some (.rewindQueryStep next outV)) qTape qPos (fun _ => none) anchorTapeFn 0
      trTape trPos [] := by
  induction hn : aPos.natAbs generalizing aPos with
  | zero =>
    have ha0 : aPos = 0 := Int.natAbs_eq_zero.mp hn
    subst ha0
    rw [zero_add, MultiTapeTM.runFrom_one, simTM_step_eq]
    simp only [simTMTr, simCfg_ancSym, anchorTapeFn, ↓reduceIte, nop, simCfg_step_idle,
      Option.elim, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil]
    congr 1
    funext z
    by_cases hz : z = 0 <;> simp [hz, haTape]
  | succ m ih =>
    have hne : aPos ≠ 0 := fun h0 => by simp [h0] at hn
    rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
    simp only [simTMTr, simCfg_ancSym, anchorTapeFn, ite_eq_right hne, reduceCtorEq, ↓reduceIte,
      nop, simCfg_step_idle, Option.elim, SignType.coe_zero, add_zero, Option.toList_none,
      List.append_nil]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsg' : sg = -1 := hsg.2 hlt
      subst hsg'
      exact ih (aPos := aPos + ((-(-1 : SignType) : SignType) : ℤ))
        ⟨fun hp => by change 0 < aPos + 1 at hp; omega, fun _ => rfl⟩
        (by change (aPos + 1).natAbs = m; omega)
    · have hsg' : sg = 1 := hsg.1 hgt
      subst hsg'
      exact ih (aPos := aPos + ((-(1 : SignType) : SignType) : ℤ))
        ⟨fun _ => rfl, fun hp => by change aPos + -1 < 0 at hp; omega⟩
        (by change (aPos + -1).natAbs = m; omega)

private theorem runFrom_rewindQueryLoop {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {next : State} {outV : OutView}
    {q : List Bool} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {idx : ℕ} (hidx : idx ≤ q.length) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.rewindQueryLoop next outV)) (tapeOfList q) ((idx : ℤ) - 1)
        aTape ancTape aPos trTape trPos []) (idx + 1) =
    simCfg cfg (some (.matchTag next outV)) (tapeOfList q) 0 aTape ancTape aPos
      trTape trPos [] := by
  induction idx with
  | zero =>
    have hqnone : tapeOfList q (-1) = none := rfl
    rw [zero_add, MultiTapeTM.runFrom_one, simTM_step_eq]
    simp [simTMTr, simCfg_qSym, hqnone, nop, simCfg_step_idle]
  | succ j ih =>
    have hqsome : tapeOfList q (((j + 1 : ℕ) : ℤ) - 1) = some q[j] := by
      have hj : j < q.length := by omega
      rw [show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by omega, tapeOfList_ofNat,
        List.getElem?_eq_getElem hj]
    rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
    simp only [simTMTr, simCfg_qSym, hqsome, nop, simCfg_step_idle, Option.elim,
      SignType.coe_zero, add_zero, Option.toList_none, List.append_nil]
    rw [show (((j + 1 : ℕ) : ℤ) - 1) + ((-1 : SignType) : ℤ) = (j : ℤ) - 1 by
      change (((j + 1 : ℕ) : ℤ) - 1) + (-1) = (j : ℤ) - 1; omega]
    exact ih (by omega)

private theorem runFrom_clearQueryLoop {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {next : State} {outV : OutView}
    {q : List Bool} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} :
    (simTM machine target).runFrom
      (simCfg cfg (some (.clearQueryLoop next outV)) (tapeOfList q) ((q.length : ℤ) - 1)
        aTape ancTape aPos trTape trPos []) (q.length + 1) =
    simCfg cfg (some (.skipCertTag next outV)) (fun _ => none) 0
      aTape ancTape aPos trTape trPos [] := by
  induction q using List.reverseRecOn with
  | nil =>
    rw [List.length_nil, zero_add, MultiTapeTM.runFrom_one, simTM_step_eq]
    simp [simTMTr, simCfg_qSym, nop, simCfg_step_idle, tapeOfList_nil]
  | append_singleton q b ih =>
    have heq : (((q.length + 1 : ℕ) : ℤ) - 1) = (q.length : ℤ) := by omega
    have hqsome : tapeOfList (q ++ [b]) (((q.length + 1 : ℕ) : ℤ) - 1) = some b := by
      rw [heq, tapeOfList_ofNat]
      simp
    simp only [List.length_append, List.length_singleton]
    rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
    simp only [simTMTr, simCfg_qSym, hqsome, nop, simCfg_step_idle, Option.elim,
      SignType.coe_zero, add_zero, Option.toList_none, List.append_nil]
    rw [heq, tapeOfList_erase_last]
    exact ih

private theorem runFrom_skipCert {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {next : State} {outV : OutView}
    {qTape aTape ancTape : ℤ → Option Bool} {qPos aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {aux : List Bool}
    (haux : ∀ i < (delimit aux).length, trTape (trPos + i) = (delimit aux)[i]?) :
    (simTM machine target).runFrom
      (simCfg cfg (some (.skipCertTag next outV)) qTape qPos aTape ancTape aPos trTape trPos [])
      (delimit aux).length =
    simCfg cfg (some (.dispatch (some next) outV 0)) qTape qPos aTape ancTape aPos
      trTape (trPos + (delimit aux).length) [] := by
  induction aux generalizing trPos with
  | nil =>
    rw [delimit_nil] at haux ⊢
    have htr : trTape trPos = some false := by simpa using haux 0 (by simp)
    rw [List.length_singleton, MultiTapeTM.runFrom_one, simTM_step_eq]
    simp [simTMTr, simCfg_trSym, htr, nop, simCfg_step_idle]
  | cons b aux ih =>
    rw [delimit_cons] at haux ⊢
    have htr0 : trTape trPos = some true := by simpa using haux 0 (by simp)
    have htr1 : trTape (trPos + 1) = some b := by simpa using haux 1 (by simp)
    simp only [List.length_cons]
    rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
    simp only [simTMTr, simCfg_trSym, htr0, nop, simCfg_step_idle, Option.elim,
      SignType.coe_zero, SignType.coe_one, Option.toList_none, List.append_nil, add_zero]
    rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
    simp only [simTMTr, simCfg_trSym, htr1, nop, simCfg_step_idle, Option.elim,
      SignType.coe_zero, SignType.coe_one, Option.toList_none, List.append_nil, add_zero]
    have htail := tape_slice_mid haux (pre := [true, b]) (mid := delimit aux) (suf := [])
      (by simp) (p' := trPos + 1 + 1) (by simp; omega)
    exact (ih htail).trans (by congr 1; omega)

private theorem runFrom_matchQuery {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {next : State} {outV : OutView}
    {qBuf qExp : List Bool} {aTape ancTape : ℤ → Option Bool} {aPos : ℤ}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {idx : ℕ} (hidx : idx ≤ qBuf.length)
    (hframe : ∀ i < (delimit qExp).length, trTape (trPos + i) = (delimit qExp)[i]?) :
    if qBuf.drop idx = qExp then
      (simTM machine target).runFrom
        (simCfg cfg (some (.matchTag next outV)) (tapeOfList qBuf) idx aTape ancTape aPos
          trTape trPos []) (delimit qExp).length =
      simCfg cfg (some (.readAns next outV)) (tapeOfList qBuf) qBuf.length aTape ancTape aPos
        trTape (trPos + (delimit qExp).length) []
    else
      ∃ t ≤ (delimit qExp).length,
        let f := (simTM machine target).runFrom
          (simCfg cfg (some (.matchTag next outV)) (tapeOfList qBuf) idx aTape ancTape aPos
            trTape trPos []) t
        f.state = none ∧ f.output = [false] := by
  induction qExp generalizing idx trPos with
  | nil =>
    rw [delimit_nil] at hframe ⊢
    simp only [List.length_singleton]
    have htr0 : trTape trPos = some false := by simpa using hframe 0 (by simp)
    by_cases hdrop : qBuf.drop idx = []
    · have hlen : idx = qBuf.length := Nat.le_antisymm hidx (List.drop_eq_nil_iff.mp hdrop)
      simp only [hdrop, ↓reduceIte]
      rw [MultiTapeTM.runFrom_one, simTM_step_eq]
      simp [simTMTr, simCfg_trSym, simCfg_qSym, htr0, nop, simCfg_step_idle, hlen]
    · have hlt : idx < qBuf.length :=
        Nat.lt_of_not_ge fun hge => hdrop (List.drop_eq_nil_of_le hge)
      have hqsome : tapeOfList qBuf idx = some qBuf[idx] := by
        rw [tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
      simp only [hdrop, ↓reduceIte]
      refine ⟨1, le_rfl, ?_⟩
      rw [MultiTapeTM.runFrom_one]
      exact simTM_step_reject (by simp [simTMTr, simCfg_trSym, simCfg_qSym, htr0, hqsome])
  | cons b qExp ih =>
    rw [delimit_cons] at hframe ⊢
    have htr0 : trTape trPos = some true := by simpa using hframe 0 (by simp)
    have htr1 : trTape (trPos + 1) = some b := by simpa using hframe 1 (by simp)
    simp only [List.length_cons]
    have hstep1 : (simTM machine target).step
        (simCfg cfg (some (.matchTag next outV)) (tapeOfList qBuf) idx aTape ancTape aPos
          trTape trPos []) =
      simCfg cfg (some (.matchBit next outV)) (tapeOfList qBuf) idx aTape ancTape aPos
        trTape (trPos + 1) [] := by
      rw [simTM_step_eq]
      simp [simTMTr, simCfg_trSym, htr0, nop, simCfg_step_idle]
    cases hq : qBuf[idx]? with
    | none =>
      have hdrop : qBuf.drop idx = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hq)
      have hqnone : tapeOfList qBuf idx = none := by rw [tapeOfList_ofNat, hq]
      simp only [hdrop, reduceCtorEq, ↓reduceIte]
      refine ⟨2, by omega, ?_⟩
      rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_one]
      exact simTM_step_reject (by simp [simTMTr, simCfg_trSym, simCfg_qSym, htr1, hqnone])
    | some c =>
      obtain ⟨hlt, hcq⟩ := List.getElem?_eq_some_iff.mp hq
      have hqsome : tapeOfList qBuf idx = some c := by rw [tapeOfList_ofNat, hq]
      rw [List.drop_eq_getElem_cons hlt, hcq]
      by_cases hbc : b = c
      · subst hbc
        have hstep2 : (simTM machine target).runFrom
            (simCfg cfg (some (.matchTag next outV)) (tapeOfList qBuf) idx aTape ancTape aPos
              trTape trPos []) 2 =
          simCfg cfg (some (.matchTag next outV)) (tapeOfList qBuf) (idx + 1 : ℕ) aTape ancTape
            aPos trTape (trPos + (2 : ℕ)) [] := by
          rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_one, simTM_step_eq]
          simp only [simTMTr, simCfg_trSym, simCfg_qSym, htr1, hqsome, ↓reduceIte, nop,
            simCfg_step_idle, Option.elim, SignType.coe_zero, SignType.coe_one, Option.toList_none,
            List.append_nil, add_zero, Nat.cast_add, Nat.cast_one]
          congr 1
          omega
        have hrec := ih (trPos := trPos + (2 : ℕ)) (idx := idx + 1) (by omega)
          (tape_slice_mid hframe (pre := [true, b]) (mid := delimit qExp) (suf := [])
            (by simp) (by simp))
        simp only [List.cons.injEq, true_and]
        split_ifs at hrec ⊢ with htail_eq
        · rw [show (delimit qExp).length + 1 + 1 = 2 + (delimit qExp).length by omega,
            MultiTapeTM.runFrom_add, hstep2, hrec]
          congr 1
          omega
        · obtain ⟨t, ht, hst, hout⟩ := hrec
          refine ⟨2 + t, by omega, ?_⟩
          rw [MultiTapeTM.runFrom_add, hstep2]
          exact ⟨hst, hout⟩
      · have hne : c :: qBuf.drop (idx + 1) ≠ b :: qExp := fun h => hbc (List.cons.inj h).1.symm
        simp only [hne, ↓reduceIte]
        refine ⟨2, by omega, ?_⟩
        rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_one]
        exact simTM_step_reject (by simp [simTMTr, simCfg_trSym, simCfg_qSym, htr1, hqsome, hbc])

/-- One step from `.dispatch` reading tag `b` moves to `.localCoin` (`false`) or `.queryCoin`
(`true`) while advancing `trPos` by `1`. -/
private theorem step_dispatch_tag {k : ℕ} {State : Type} {input : List Bool}
    {machine : MultiTapePTM k Bool State Unit} {target : Bool}
    {cfg : Config k Bool State Unit input} {sg : SignType}
    {trTape : ℤ → Option Bool} {trPos : ℤ} {b : Bool} (htr0 : trTape trPos = some b) :
    (simTM machine target).step
      (simStateCfg cfg (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg)
        trTape trPos) =
    simStateCfg cfg
      (if b then .queryCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg
        else .localCoin cfg.tapes.state (OutView.ofList cfg.tapes.output) sg)
      trTape (trPos + 1) := by
  cases b <;>
    simp [simTM_step_eq, simTMTr, simCfg_trSym, htr0, nop, simCfg_step_idle]

/-- Main amortized linear-time correctness theorem for `simTM` on any valid token list `ts`. -/
private theorem runFrom_dispatch {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (ts : List TraceToken) (cfg : Config k Bool State Unit input) (sg : SignType)
    (hsg : SignOK (cfg.channels ()).answerPos sg)
    (hansLen : (cfg.channels ()).answer.length ≤ 1)
    (trTape : ℤ → Option Bool) (trPos : ℤ)
    (htr : ∀ i < (encTraceList ts).length, trTape (trPos + i) = (encTraceList ts)[i]?)
    (hstop : trTape (trPos + (encTraceList ts).length) = none) :
    ∃ t ≤ 4 * (encTraceList ts).length + (cfg.channels ()).answerPos.natAbs +
        (cfg.channels ()).queryBuffer.length + 2,
      let f := (simTM machine target).runFrom
        (simStateCfg cfg (.dispatch cfg.tapes.state (OutView.ofList cfg.tapes.output) sg)
          trTape trPos) t
      f.state = none ∧ f.output = [traceMatchesFrom machine target ts cfg] := by
  induction ts generalizing cfg sg trPos with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    have hnone : trTape trPos = none := by simpa [encTraceList] using hstop
    rw [MultiTapeTM.runFrom_one, simTM_step_eq]
    simp only [simTMTr, simCfg_trSym, hnone, nop, simCfg_step_idle]
    simp [simCfg, traceMatchesFrom, OutView.ofList_eq_one_iff]
  | cons tok ts ih =>
    have hlen_cons : (encTraceList (tok :: ts)).length =
        (encTraceToken tok).length + (encTraceList ts).length := by simp [encTraceList]
    have htail_rest := tape_slice_mid htr (pre := encTraceToken tok) (mid := encTraceList ts)
      (suf := []) (by simp [encTraceList]) rfl
    have hstop_rest : trTape ((trPos + (encTraceToken tok).length) + (encTraceList ts).length) =
        none := by
      convert hstop using 2
      omega
    let tag : Bool := match tok with | .inl _ => false | .inr _ => true
    let coin : Bool := match tok with | .inl c => c | .inr (c, _, _, _) => c
    have htok_ge : 2 ≤ (encTraceToken tok).length := two_le_length_encTraceToken tok
    have htr0 : trTape trPos = some tag := by
      have h := htr 0 (by omega)
      rcases tok with _ | ⟨_, _, _, _⟩ <;> simpa [tag, encTraceList, encTraceToken] using h
    have htr1 : trTape (trPos + 1) = some coin := by
      have h := htr 1 (by omega)
      rcases tok with _ | ⟨_, _, _, _⟩ <;> simpa [coin, encTraceList, encTraceToken] using h
    have hstep1 := step_dispatch_tag (machine := machine) (target := target) (cfg := cfg)
      (sg := sg) htr0
    cases hs : cfg.tapes.state with
    | none =>
      rw [hs] at hstep1
      refine ⟨2, by omega, ?_⟩
      rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_one]
      rcases tok with _ | ⟨_, _, _, _⟩ <;>
        simpa only [traceMatchesFrom, hs] using simTM_step_reject (by simp [tag, simTMTr])
    | some st =>
      rw [hs] at hstep1
      cases htrM : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols coin <;> cases tok
      case step.inl action sym move coin' =>
        simp only [tag, coin, Bool.false_eq_true, ↓reduceIte] at hstep1 htr1 htrM
        simp only [encTraceToken, List.length_cons, List.length_nil] at htail_rest hstop_rest
        obtain ⟨t', ht', hst', hout'⟩ := ih (cfg.step action sym move)
          (if (cfg.channels ()).answerPos = 0 then move () else sg)
          (signOK_update _ sg (move ()) hsg) hansLen (trPos + 2) htail_rest hstop_rest
        have hpos_le : ((cfg.step action sym move).channels ()).answerPos.natAbs ≤
            (cfg.channels ()).answerPos.natAbs + 1 := by
          cases hm : move () <;> simp [Config.step, hm] <;> omega
        have hq_le : ((cfg.step action sym move).channels ()).queryBuffer.length ≤
            (cfg.channels ()).queryBuffer.length + 1 := by
          cases sym () <;> simp [Config.step]
        refine ⟨t' + 1 + 1, by omega, ?_⟩
        dsimp only
        rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_succ_eq_step,
          simTM_step_eq]
        simp only [simTMTr, simCfg_trSym, htr1, simCfg_srcWork, simStateCfg_answerSymbols,
          simCfg_ancSym, htrM]
        rw [simStateCfg_step_local,
          if_congr (by simp [anchorTapeFn] :
            (anchorTapeFn (cfg.channels ()).answerPos = some true) ↔
            (cfg.channels ()).answerPos = 0) rfl rfl,
          ← OutView.ofList_append_toList cfg.tapes.output action.output,
          show trPos + 1 + 1 = trPos + 2 by omega]
        simp only [traceMatchesFrom, hs, htrM]
        exact ⟨hst', hout'⟩
      case query.inr op next p =>
        rcases op with ⟨⟩
        rcases p with ⟨coin', q, ans, aux⟩
        simp only [tag, coin, ↓reduceIte] at hstep1 htr1 htrM
        have htok_len : (encTraceToken (.inr (coin', q, ans, aux))).length =
            2 + (delimit q).length + 1 + (delimit aux).length := by simp [encTraceToken]; omega
        have haTape_zero (z : ℤ) (hz : z ≠ 0) :
            tapeOfList (cfg.channels ()).answer z = none := by
          rcases z with (_ | m) | _
          · exact absurd rfl hz
          · exact (tapeOfList_ofNat ..).trans (List.getElem?_eq_none (by omega))
          · rfl
        set tPre := ((cfg.channels ()).answerPos.natAbs + 1 +
          ((cfg.channels ()).queryBuffer.length + 1 + 1)) + 1 + 1
        have hpre : (simTM machine target).runFrom
            (simStateCfg cfg (.dispatch (some st) (OutView.ofList cfg.tapes.output) sg)
              trTape trPos) tPre =
          simCfg cfg (some (.matchTag next (OutView.ofList cfg.tapes.output)))
            (tapeOfList (cfg.channels ()).queryBuffer) 0 (fun _ => none) anchorTapeFn 0
            trTape (trPos + 2) [] := by
          dsimp only [tPre]
          rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_succ_eq_step,
            simTM_step_eq]
          simp only [simTMTr, simCfg_trSym, htr1, simCfg_srcWork, simStateCfg_answerSymbols, htrM,
            nop, simCfg_step_idle, Option.elim, SignType.coe_zero, SignType.coe_one,
            Option.toList_none, List.append_nil, add_zero, show trPos + 1 + 1 = trPos + 2 by omega]
          rw [MultiTapeTM.runFrom_add, runFrom_rewindAns hsg haTape_zero,
            MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
          simp only [simTMTr, nop, simCfg_step_idle, Option.elim, SignType.coe_neg,
            SignType.coe_one, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil,
            ← sub_eq_add_neg]
          exact runFrom_rewindQueryLoop le_rfl
        have hframe_q := tape_slice_mid htr (pre := [true, coin']) (mid := delimit q)
          (suf := [ans] ++ delimit aux ++ encTraceList ts)
          (by simp [encTraceList, encTraceToken, List.append_assoc]) (p' := trPos + 2) (by simp)
        have hmatch := runFrom_matchQuery (machine := machine) (target := target) (cfg := cfg)
          (next := next) (outV := OutView.ofList cfg.tapes.output)
          (aTape := fun _ => none) (ancTape := anchorTapeFn) (aPos := 0)
          (Nat.zero_le (cfg.channels ()).queryBuffer.length) hframe_q
        simp only [List.drop_zero, Nat.cast_zero] at hmatch
        have hfq := length_delimit q
        have hfaux := length_delimit aux
        by_cases hqeq : (cfg.channels ()).queryBuffer = q
        · simp only [hqeq, ↓reduceIte] at hmatch
          have htr_ans : trTape (trPos + 2 + (delimit q).length) = some ans := by
            simpa using tape_slice_mid htr (pre := [true, coin'] ++ delimit q) (mid := [ans])
              (suf := delimit aux ++ encTraceList ts)
              (by simp [encTraceList, encTraceToken, List.append_assoc])
              (p' := trPos + 2 + (delimit q).length) (by simp; omega) 0 (by simp)
          have hframe_aux := tape_slice_mid htr (pre := [true, coin'] ++ delimit q ++ [ans])
            (mid := delimit aux) (suf := encTraceList ts)
            (by simp [encTraceList, encTraceToken, List.append_assoc])
            (p' := trPos + 2 + (delimit q).length + 1) (by simp; omega)
          set trPos' := trPos + 2 + (delimit q).length + 1 + (delimit aux).length
          rw [show trPos + (encTraceToken (.inr (coin', q, ans, aux))).length = trPos' by
            dsimp only [trPos']; omega] at htail_rest hstop_rest
          let cfg' := cfg.receive () next [ans]
          obtain ⟨t', ht', hst', hout'⟩ := ih cfg' 0
            (by simpa [cfg', Config.receive] using signOK_zero)
            (by simp [cfg', Config.receive]) trPos' htail_rest hstop_rest
          simp only [cfg', Config.receive, Function.update_self, Int.natAbs_zero, List.length_nil,
            add_zero] at ht'
          refine ⟨tPre + (delimit q).length + ((q.length + 1) + (delimit aux).length + 1 + 1) + t',
            by dsimp only [tPre]; omega, ?_⟩
          dsimp only
          rw [MultiTapeTM.runFrom_add _ (tPre + _ + _), MultiTapeTM.runFrom_add _ (tPre + _),
            MultiTapeTM.runFrom_add _ tPre, hpre, hqeq, hmatch,
            MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
          simp only [simTMTr, simCfg_trSym, htr_ans, nop, simCfg_step_idle, Option.elim,
            SignType.coe_zero, SignType.coe_one, add_zero, tapeOfList_singleton,
            Option.toList_none, List.append_nil]
          rw [MultiTapeTM.runFrom_succ_eq_step, simTM_step_eq]
          simp only [simTMTr, nop, simCfg_step_idle, Option.elim, SignType.coe_neg,
            SignType.coe_one, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil,
            ← sub_eq_add_neg]
          rw [MultiTapeTM.runFrom_add, runFrom_clearQueryLoop, runFrom_skipCert hframe_aux]
          simp only [traceMatchesFrom, hs, htrM, hqeq, decide_true, Bool.true_and]
          convert And.intro hst' hout' using 4 <;>
            simp [cfg', Config.receive, simCfg, tapeOfList_nil, trPos']
        · simp only [hqeq, ↓reduceIte] at hmatch
          obtain ⟨tm, htm, hst, hout⟩ := hmatch
          refine ⟨tPre + tm, by dsimp only [tPre]; omega, ?_⟩
          rw [MultiTapeTM.runFrom_add _ tPre tm, hpre]
          simpa only [traceMatchesFrom, hs, htrM, decide_eq_false hqeq, Bool.false_and] using
            And.intro hst hout
      all_goals
        dsimp only [coin] at htr1 htrM
        refine ⟨2, by omega, ?_⟩
        rw [MultiTapeTM.runFrom_succ_eq_step, hstep1, MultiTapeTM.runFrom_one]
        simp only [traceMatchesFrom, hs, htrM]
        exact simTM_step_reject (by
          simp [tag, simTMTr, simCfg_trSym, htr1, simCfg_srcWork, simStateCfg_answerSymbols, htrM])

private theorem runFrom_simTM {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (target : Bool)
    (ts : List TraceToken) (input : List Bool) :
    ∃ t ≤ 4 * (encTraceList ts).length + 3,
      let f := (simTM machine target).runFrom
        (wordsCfg input (some (SimState.init : SimState State))
          (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList ts)) []) t
      f.state = none ∧ f.output = [traceMatchesMachine machine target input ts] := by
  have hinit : (simTM machine target).runFrom
      (wordsCfg input (some (SimState.init : SimState State))
        (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList ts)) []) 1 =
    simStateCfg (machine.initialConfig input)
      (.dispatch (some machine.initial) .empty 0) (tapeOfList (encTraceList ts)) 0 := by
    rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state rfl]
    simp only [simTM_tr, simTMTr]
    refine Cfg.ext rfl (by simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg,
        MultiTapeMachine.initialConfig, Cfg.init]) ?_ ?_
      (by simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg])
    · funext i
      induction i using Fin.lastCases with
      | last =>
        simp [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
          Cfg.init, nop, Fin.snoc_last]
      | cast j =>
        simp only [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
          Cfg.init, nop, Fin.snoc_castSucc, Fin.val_castSucc, tapeOfList_nil]
        split_ifs
        · rfl
        · rfl
        · rfl
        · funext z
          by_cases hz : z = 0 <;> simp [hz, anchorTapeFn]
        · omega
    · funext i
      simp only [Action.apply, idleAct, mkAct, wordsCfg, simCfg, MultiTapeMachine.initialConfig,
        Cfg.init, nop]
      split_ifs <;> simp
  obtain ⟨t, ht, hst, hout⟩ := runFrom_dispatch machine target ts (machine.initialConfig input) 0
    (by simpa [MultiTapeMachine.initialConfig] using signOK_zero)
    (by simp [MultiTapeMachine.initialConfig]) (tapeOfList (encTraceList ts)) 0
    (fun i hi => by simp [tapeOfList, hi]) (by simp [tapeOfList])
  have h0 : ((machine.initialConfig input).channels ()).answerPos.natAbs = 0 ∧
      ((machine.initialConfig input).channels ()).queryBuffer.length = 0 := by
    simp [MultiTapeMachine.initialConfig]
  refine ⟨1 + t, by omega, ?_⟩
  dsimp only
  rw [MultiTapeTM.runFrom_add, hinit]
  exact ⟨hst, hout⟩

private theorem computableInDegree_traceMatchesMachine {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State Unit) (target : Bool) :
    ComputableInDegree
      (fun p : List TraceToken × List Bool => traceMatchesMachine machine target p.2 p.1)
      (encProd encTraceEmb encBits) encBool 1 1 := by
  obtain ⟨r, PrepareState, _, prepare, c, hp⟩ :=
    PairEncoding.exists_prepare encTraceEmb encBits (encProd encTraceEmb encBits)
  let tEmb : Fin (k + 4) ↪ Fin ((k + 3) + r + 1) :=
    Fin.Embedding.snoc ((Fin.castAddEmb r).trans Fin.castSuccEmb)
      (a := Fin.last ((k + 3) + r)) (by
        rintro ⟨i, h⟩; have : (i : ℕ) = (k + 3) + r := congrArg Fin.val h; omega)
  let sim := simTM machine target
  let compTM : MultiTapeTM ((k + 3) + r + 3) Bool
      (PrepareState ⊕ MarkWorkState ⊕ SimState State) :=
    (prepare.extendTapes (MultiTapeTM.ReplayInput.prepareTapes (k + 3) r)).seq
      ((MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
        (sim.extendTapes tEmb).inputFromTape)
  let size (p : List TraceToken × List Bool) := (encProd encTraceEmb encBits p).length + 1
  let n := (k + 3) + r + 3
  let b := n * (c + 6)
  rw [ComputableInDegree.one_one_iff]
  refine ⟨b, n, PrepareState ⊕ MarkWorkState ⊕ SimState State, inferInstance, compTM, fun p => ?_⟩
  obtain ⟨tSim, htSim, hstSim, houtSim⟩ := runFrom_simTM machine target p.1 p.2
  let tTot := c * size p + (2 + tSim)
  let initSim := wordsCfg p.2 (some (SimState.init : SimState State))
    (Fin.snoc (fun _ : Fin (k + 3) => []) (encTraceList p.1)) []
  let initR := MultiTapeTM.ReplayInput.initial (k + 3) r (encTraceList p.1) p.2
    (some (SimState.init : SimState State))
  have hembed : MultiTapeTM.embed tEmb initSim (fun _ _ => none) (fun _ => 0) = initR := by
    simpa only [initSim, initR, MultiTapeTM.ReplayInput.initial, tapeOfList_nil] using
      MultiTapeTM.embed_wordsCfg (input := p.2) tEmb (ws := fun _ => [])
        (q := some (SimState.init : SimState State)) (out := [])
        (v := Fin.snoc (fun _ => []) (encTraceList p.1))
        (ws' := Fin.snoc (fun _ => []) (encTraceList p.1))
        (fun j => by induction j using Fin.lastCases <;>
          simp [tEmb, Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc,
            Function.Embedding.trans_apply, Fin.castAddEmb_apply])
        (fun i hi => by induction i using Fin.lastCases with
          | last => exact (hi ⟨Fin.last (k + 3), by simp [tEmb, Fin.Embedding.snoc_last]⟩).elim
          | cast => simp)
  have hrun_ext : (sim.extendTapes tEmb).runFrom initR tSim =
      MultiTapeTM.embed tEmb (sim.runFrom initSim tSim) (fun _ _ => none) (fun _ => 0) := by
    rw [← hembed, ← MultiTapeTM.embedHom_apply sim, MultiTapeTM.runFrom_map,
      MultiTapeTM.embedHom_apply]
  have hrun_in := MultiTapeTM.runFrom_map
    ((sim.extendTapes tEmb).inCfgHom true (encProd encTraceEmb encBits p)) initR tSim
  simp only [MultiTapeTM.inCfgHom_apply, hrun_ext] at hrun_in
  have hq_in : (sim.extendTapes tEmb).inputFromTape.q₀ = .init := by
    simp [MultiTapeTM.inputFromTape, MultiTapeTM.adapt, MultiTapeTM.q₀_ofTr, sim, simTM]
  have hs := MultiTapeTM.runFrom_seq (tm₁ := (sim.extendTapes tEmb).inputFromTape)
    (MultiTapeTM.ReplayInput.runFrom_mark (k := k + 3) (r := r)
      (encTraceList p.1) p.2 (encProd encTraceEmb encBits p)) rfl
    (by simpa only [hq_in, Cfg.withState, initR, MultiTapeTM.ReplayInput.initial, wordsCfg,
      MultiTapeTM.inCfg] using hrun_in)
    hstSim
  have hqseq : ((MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
      (sim.extendTapes tEmb).inputFromTape).q₀ =
        Sum.inl (MultiTapeTM.markWork Bool (some true)).q₀ := by
    simp [MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.q₀_ofTr, MultiTapeTM.markFlag]
  have hcomp := MultiTapeTM.runFrom_seq
    (tm₁ := (MultiTapeTM.markFlag ((k + 3) + r + 1) (some true)).seq
      (sim.extendTapes tEmb).inputFromTape)
    (MultiTapeTM.ReplayInput.runFrom_prepare (k := k + 3) prepare
      (encTraceList p.1) p.2 (encProd encTraceEmb encBits p)
      (c * size p) (c * size p) (hp p)) rfl
    (by simpa [hqseq, Cfg.withState, Cfg.mapState, wordsCfg] using hs)
    (by
      simp only [Cfg.Halted, Option.map_eq_none_iff]
      exact hstSim)
  have hrun_fin : compTM.runFrom (compTM.initCfg (encProd encTraceEmb encBits p)) tTot =
      ((MultiTapeTM.inCfg true (MultiTapeTM.embed tEmb (sim.runFrom initSim tSim)
        (fun _ _ => none) (fun _ => 0)) (encProd encTraceEmb encBits p)).mapState
        (Option.map .inr)).mapState (Option.map .inr) := by
    simpa [compTM, tTot, initSim, sim, MultiTapeTM.initCfg_eq_wordsCfg, Cfg.mapState, wordsCfg,
      MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.q₀_ofTr, MultiTapeTM.inCfg] using hcomp
  have hhalted :
      (compTM.runFrom (compTM.initCfg (encProd encTraceEmb encBits p)) tTot).Halted := by
    rw [hrun_fin]
    simp [Cfg.Halted, Cfg.mapState, MultiTapeTM.inCfg, MultiTapeTM.embed, sim, initSim, hstSim]
  have hlen : (encTraceList p.1).length ≤ (encProd encTraceEmb encBits p).length :=
    length_le_encProd_left encTraceEmb encBits p
  have ht₀ : tTot + 1 ≤ (c + 6) * size p := by
    dsimp only [tTot, size]
    rw [Nat.add_mul]
    omega
  have hs_bd : n * (tTot + 1) ≤ b * size p :=
    (Nat.mul_le_mul_left n ht₀).trans_eq (Nat.mul_assoc ..).symm
  refine ⟨⟨tTot, hhalted, ?_⟩, (runsInTime_of_halted hhalted).mono ?_,
    runsInSpace_of_halted hhalted ?_⟩
  · rw [hrun_fin]
    simpa [Cfg.mapState, MultiTapeTM.inCfg, MultiTapeTM.embed, encBool_apply, sim, initSim] using
      houtSim
  · exact (Nat.le_succ _).trans (ht₀.trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left (c + 6) (by omega : 0 < n))))
  · exact (MultiTapeNTM.RunPath.ofDeterministic compTM
      (compTM.initCfg (encProd encTraceEmb encBits p)) tTot).space_le_mul_time_add_one.trans hs_bd

end OracleTraceSim

/-! #### Adaptive deterministic & zero-error fine-grained Turing reductions and transfer theorems -/

private theorem sum_oracleQueryLog_replicate_false {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (fuel : ℕ) (input : List Bool) (f : List Bool → ℝ) :
    ((oracleQueryLog machine g (List.replicate fuel false) input).map fun qa => f qa.1).sum =
      ((List.range fuel).map fun i =>
        if (machine.pendingQuery (machine.replayPrefix input
            (machine.oracleReplies g fuel input) i)).isSome then
          f (machine.pendingRequest (machine.replayPrefix input
            (machine.oracleReplies g fuel input) i))
        else 0).sum := by
  rw [oracleQueryLog_replicate_false, List.sum_map_filterMap]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  dsimp only
  split_ifs <;> rfl

open Classical in
/-- An adaptive deterministic fine-grained Turing reduction from `(A, encA, μA)` to `(B, encB)` at
exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Definition 1, `≤_FGR`; cf. ECCC
TR15-148, Section 3.1 / Definition 3.1), stated directly through the canonical coin-fixed oracle
replay API (`Turing.MultiTapePTM.oracleReplies`, `replayConfig`, `replayPrefix`, `replayOutput`,
`pendingQuery`, `pendingRequest` in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`).

**Formal differences from Definition 1.** The source defines `(L_1, T_1) ≤_FGR (L_2, T_2)` on RAMs
by quantifying over every `ε > 0` to obtain `δ > 0` and a deterministic oracle machine running in
time `T_1(n)^{1-δ}` with query bound `∑_q (T_2(|q|))^{1-ε} ≤ T_1(n)^{1-δ}`. Here we fix a single
multi-tape oracle machine at exponential rate `δ` (`O(2 ^ (δ * μA a) * poly(|encA a|))`) against a
target query-verification budget `T_B` (already encoding any `1 - ε` savings in `B`). -/
structure FineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive `Unit`-oracle Turing machine (executed deterministically with `false` coins). -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Against `B`'s language oracle, the canonical `oracleReplies` run halts within `stepBound a`
  steps with `replayOutput` equal to `[indicator A a]`. -/
  halts_and_decides : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (machine.replayConfig (encA a) answers).tapes.state = none ∧
      machine.replayOutput (encA a) answers = [MultiTapeTM.indicator A a]
  /-- Every query submitted along the canonical `oracleReplies` run on `encA a` is a valid
  `encB`-encoding of some instance of `B`. -/
  queries_valid : ∀ a i, i < stepBound a →
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    let cfg := machine.replayPrefix (encA a) answers i
    (machine.pendingQuery cfg).isSome →
    ∃ y : β, encB y = machine.pendingRequest cfg
  /-- Aggregate verification budget `∑_j T_B(y_j)` across all adaptive queries made on `a`. -/
  aggregate_cost_le : ∀ a,
    let answers := machine.oracleReplies (fun w => decide (w ∈ encB '' B)) (stepBound a) (encA a)
    (((List.range (stepBound a)).map fun i =>
      let cfg := machine.replayPrefix (encA a) answers i
      if (machine.pendingQuery cfg).isSome then
        Function.extend encB T_B (fun _ => (0 : ℝ)) (machine.pendingRequest cfg)
      else 0).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

open Classical in
/-- An adaptive **zero-error** (Las Vegas) fine-grained Turing reduction from `(A, encA, μA)` to
`(B, encB)` at exponential rate `δ` with aggregate query verification budget `T_B`
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Definition 2, `≤_rFGR^s`, and
Theorem 3 discussion of deterministic and zero-error probabilistic fine-grained reductions; cf.
ECCC TR15-148, Section 3.2 / Definition 3.2), stated on canonical `Turing.MultiTapePTM` via
`Turing.MultiTapePTM.runConfigFromCoins` and `oracleQueryLog`: every halted coin run against `B`'s
oracle outputs the exact indicator of `A` (zero error), every query asked along any coin run is a
valid `encB`-encoding, and every instance `a` admits a single halting coin sequence
(`exists_good_coins`) of length at most `stepBound a` with aggregate `T_B`-cost within
`O(2 ^ (δ * μA a) * poly(|encA a|))`.

**Formal differences from Definition 2 / Theorem 3.** The source states probabilistic fine-grained
reductions on RAMs across all `ε > 0` for general time bounds `(T_1, T_2)`. Here we fix a single
multi-tape `MultiTapePTM` at exponential rate `δ`, and `exists_good_coins` requires only one good
halting coin sequence within budget rather than an expected-time bound (strictly weaker as a
hypothesis by Markov's inequality, making the transfer theorems stronger). -/
structure ZeroErrorFineGrainedOracleReduction {α β : Type} (A : Set α) (encA : α ↪ List Bool)
    (μA : α → ℕ) (B : Set β) (encB : β ↪ List Bool) (T_B : β → ℝ) (δ : ℝ) where
  /-- Number of work tapes of the oracle machine. -/
  k : ℕ
  /-- Finite control state type. -/
  State : Type
  /-- Finiteness of the control state type. -/
  finite_state : Finite State
  /-- The adaptive zero-error `Unit`-oracle probabilistic Turing machine. -/
  machine : MultiTapePTM k Bool State Unit
  /-- Per-instance step budget. -/
  stepBound : α → ℕ
  /-- Constant factor in the runtime and aggregate query budget. -/
  c : ℕ
  /-- Polynomial degree in `|encA a| + 1`. -/
  e : ℕ
  /-- The step budget is bounded by `O(2 ^ (δ * μA a) * (|encA a| + 1) ^ e)`. -/
  stepBound_le : ∀ a,
    (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c
  /-- Zero-error soundness: every halted coin run against `B`'s oracle outputs `[indicator A a]`. -/
  zero_error_sound : ∀ a (coins : List Bool),
    let final := OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w))
        coins (machine.initialConfig (encA a)))
    final.tapes.state = none → final.tapes.output = [MultiTapeTM.indicator A a]
  /-- Every query submitted on any coin sequence against `B`'s oracle is a valid `encB`-encoding. -/
  queries_valid_all : ∀ a (coins : List Bool) q,
    q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
    ∃ y : β, encB y = q
  /-- Existence of one good coin sequence: on every instance `a`, some coin sequence of length at
  most `stepBound a` halts with bounded aggregate `T_B`-cost (not an expected-time bound). -/
  exists_good_coins : ∀ a, ∃ coins : List Bool, coins.length ≤ stepBound a ∧
    (OracleComp.interpret (m := Id)
      (fun q : Unit × List Bool => [decide (q.2 ∈ encB '' B)])
      (machine.runConfigFromCoins (fun op w => OracleComp.query (op, w))
        coins (machine.initialConfig (encA a)))).tapes.state = none ∧
    (((oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map fun qa =>
      Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum : ℝ) ≤
      c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c

/-! ##### Non-vacuity witnesses for `FineGrainedOracleReduction` and
`ZeroErrorFineGrainedOracleReduction` -/

/-- Input-reading, query-making zero-work-tape `Unit`-oracle machine that copies its entire input
tape onto the query buffer, asks the oracle once, outputs the reply bit, and halts. -/
private def oracleForwarderPTM : MultiTapePTM 0 Bool Bool Unit where
  initial := false
  tr
    | false, some b, _, _, _ =>
      .step ⟨1, Fin.elim0, none, some false⟩ (fun () => some b) (fun () => 0)
    | false, none, _, _, _ => .query () true
    | true, _, _, ans, _ =>
      .step ⟨0, Fin.elim0, some ((ans ()).getD false), none⟩ (fun () => none) (fun () => 0)

private def oracleForwarderCfg (input : List Bool) (i : ℕ) (hi : i ≤ input.length) :
    Config 0 Bool Bool Unit input where
  tapes := { Cfg.init false input with inputPos := ⟨i + 1, by omega⟩ }
  channels _ := { queryBuffer := input.take i }

private theorem oracleForwarderCfg_zero (input : List Bool) :
    oracleForwarderCfg input 0 (Nat.zero_le _) = oracleForwarderPTM.initialConfig input := by
  refine Config.ext (Cfg.ext_zero_tapes rfl (Fin.ext ?_) rfl) (funext fun () => rfl)
  simp [oracleForwarderCfg, MultiTapeMachine.initialConfig, Cfg.init]

private theorem oracleForwarderPTM_exec (g : List Bool → Bool) (input coins : List Bool)
    (i : ℕ) (hi : i ≤ input.length) :
    let res := oracleExecTrace oracleForwarderPTM g coins (oracleForwarderCfg input i hi)
    (res.2.tapes.state = none ↔ input.length - i + 2 ≤ coins.length) ∧
    (res.2.tapes.state = none → res.2.tapes.output = [g input]) ∧
    oracleQueryLogFrom oracleForwarderPTM g coins (oracleForwarderCfg input i hi) =
      if input.length - i + 1 ≤ coins.length then [(input, g input)] else [] := by
  induction coins generalizing i with
  | nil => simp [oracleExecTrace, oracleQueryLogFrom, oracleForwarderCfg, Cfg.init]
  | cons bit cs ih =>
    by_cases hlt : i < input.length
    · have hinp : (oracleForwarderCfg input i hi).tapes.inputSymbol = some input[i] :=
        inputSymbolInner i (by simp [oracleForwarderCfg]; omega) hlt
      have hstep_cfg :
          (oracleForwarderCfg input i hi).step ⟨1, Fin.elim0, none, some false⟩
            (fun () => some input[i]) (fun () => 0) = oracleForwarderCfg input (i + 1) hlt := by
        refine Config.ext (Cfg.ext_zero_tapes rfl ?_ rfl)
          (funext fun () => Channel.ext ?_ rfl (by simp [Config.step, oracleForwarderCfg]))
        · simp only [Config.step, Action.apply, oracleForwarderCfg]
          exact moveInputPos_pos_of_ne_right _ (by simp; omega)
        · simp [Config.step, oracleForwarderCfg]
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) hlt
      have hst : (oracleForwarderCfg input i hi).tapes.state = some false := rfl
      simp only [oracleExecTrace, oracleQueryLogFrom, hst, hinp, oracleForwarderPTM,
        List.length_cons]
      rw [hstep_cfg]
      refine ⟨h1.trans (by omega), h2, h3.trans ?_⟩
      simp only [show input.length - (i + 1) + 1 ≤ cs.length ↔
        input.length - i + 1 ≤ cs.length + 1 by omega]
    · have hi_eq : i = input.length := by omega
      subst hi_eq
      have hinp : (oracleForwarderCfg input input.length hi).tapes.inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr rfl)
      have hbuf : ((oracleForwarderCfg input input.length hi).channels ()).queryBuffer = input := by
        simp [oracleForwarderCfg]
      have hst : (oracleForwarderCfg input input.length hi).tapes.state = some false := rfl
      cases cs with
      | nil =>
        simp [oracleExecTrace, oracleQueryLogFrom, hst, hinp, hbuf, oracleForwarderPTM,
          Config.receive]
      | cons bit2 cs2 =>
        set cfg1 := (oracleForwarderCfg input input.length hi).receive () true [g input]
        have hst1 : cfg1.tapes.state = some true := rfl
        have hans1 : cfg1.answerSymbols () = some (g input) := by
          simp [cfg1, Config.receive, Config.answerSymbols, Channel.answerSymbol]
        set cfg2 := cfg1.step ⟨0, Fin.elim0, some (g input), none⟩ (fun () => none) (fun () => 0)
        have hcfg2 : cfg2.tapes.state = none ∧ cfg2.tapes.output = [g input] := by
          simp [cfg2, cfg1, Config.step, Config.receive, oracleForwarderCfg, Cfg.init, Action.apply]
        cases cs2 <;>
          simp [oracleExecTrace, oracleQueryLogFrom, hst, hinp, hbuf, oracleForwarderPTM,
            ← show cfg1 = (oracleForwarderCfg input input.length hi).receive () true [g input]
              from rfl,
            hst1, hans1,
            ← show cfg2 = cfg1.step ⟨0, Fin.elim0, some (g input), none⟩ (fun () => none)
              (fun () => 0) from rfl,
            hcfg2.1, hcfg2.2]

-- Concrete non-vacuity witness for `FineGrainedOracleReduction`: `oracleForwarderPTM` reads the
-- full unary input `encUnary n`, submits it to the parity oracle `{n : ℕ | n % 2 = 0}`, and outputs
-- the reply within `n + 2` steps and aggregate query cost `T_B n = n`.
private example :
    Nonempty (FineGrainedOracleReduction {n : ℕ | n % 2 = 0} encUnary (fun _ => 0)
      {n : ℕ | n % 2 = 0} encUnary (fun n => ((encUnary n).length : ℝ)) 0) := by
  classical
  let A : Set ℕ := {n | n % 2 = 0}
  let g : List Bool → Bool := fun w => decide (w ∈ encUnary '' A)
  have hg (n : ℕ) : g (encUnary n) = MultiTapeTM.indicator A n := by
    by_cases hn : n ∈ A <;> simp [g, MultiTapeTM.indicator, hn, Set.mem_image]
  have hlog' (n : ℕ) : oracleQueryLog oracleForwarderPTM g
      (List.replicate ((encUnary n).length + 2) false) (encUnary n) =
      [(encUnary n, g (encUnary n))] := by
    rw [oracleQueryLog, ← oracleForwarderCfg_zero]
    have h := (oracleForwarderPTM_exec g (encUnary n)
      (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)).2.2
    simpa only [Nat.sub_zero, List.length_replicate,
      show (encUnary n).length + 1 ≤ (encUnary n).length + 2 by omega, ↓reduceIte] using h
  refine ⟨⟨0, Bool, inferInstance, oracleForwarderPTM, fun n => (encUnary n).length + 2, 2, 1,
    fun n => by
      simp only [zero_mul, Real.rpow_zero, one_mul, pow_one]
      cast_linarith,
    fun n => ?_, fun n i hi hq => ?_, fun n => ?_⟩⟩
  · have hrep := replayConfig_oracleReplies_eq_oracleExecTrace_replicate_false
      oracleForwarderPTM g ((encUnary n).length + 2) (encUnary n)
    obtain ⟨h1, h2, _⟩ := oracleForwarderPTM_exec g (encUnary n)
      (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)
    rw [oracleForwarderCfg_zero] at h1 h2
    have hhalt : (oracleExecTrace oracleForwarderPTM g
        (List.replicate ((encUnary n).length + 2) false)
        (oracleForwarderPTM.initialConfig (encUnary n))).2.tapes.state = none :=
      h1.mpr (by simp)
    exact ⟨hrep.1.trans hhalt, hrep.2.trans ((h2 hhalt).trans (by rw [hg]))⟩
  · change (oracleForwarderPTM.pendingQuery (oracleForwarderPTM.replayPrefix (encUnary n)
      (oracleForwarderPTM.oracleReplies g ((encUnary n).length + 2) (encUnary n)) i)).isSome =
      true at hq
    have hmem : (oracleForwarderPTM.pendingRequest (oracleForwarderPTM.replayPrefix (encUnary n)
        (oracleForwarderPTM.oracleReplies g ((encUnary n).length + 2) (encUnary n)) i),
        (oracleForwarderPTM.oracleReplies g ((encUnary n).length + 2) (encUnary n)).getD i false) ∈
        oracleQueryLog oracleForwarderPTM g (List.replicate ((encUnary n).length + 2) false)
          (encUnary n) := by
      rw [oracleQueryLog_replicate_false]
      exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, by
        dsimp only
        simp only [hq, ↓reduceIte]⟩
    rw [hlog' n, List.mem_singleton] at hmem
    exact ⟨n, (congrArg Prod.fst hmem).symm⟩
  · dsimp only
    rw [← sum_oracleQueryLog_replicate_false, hlog' n]
    simp only [List.map_singleton, List.sum_singleton, encUnary.injective.extend_apply,
      zero_mul, Real.rpow_zero, one_mul, pow_one]
    cast_linarith

-- Concrete non-vacuity witness for `ZeroErrorFineGrainedOracleReduction`: `oracleForwarderPTM`
-- reads `encUnary n`, submits it to the parity oracle `{n : ℕ | n % 2 = 0}` on every sufficiently
-- long coin tape, never errs on any halted coin run, and halts in `n + 2` steps with cost `n`.
private example :
    Nonempty (ZeroErrorFineGrainedOracleReduction {n : ℕ | n % 2 = 0} encUnary (fun _ => 0)
      {n : ℕ | n % 2 = 0} encUnary (fun n => ((encUnary n).length : ℝ)) 0) := by
  classical
  let A : Set ℕ := {n | n % 2 = 0}
  let g : List Bool → Bool := fun w => decide (w ∈ encUnary '' A)
  have hg (n : ℕ) : g (encUnary n) = MultiTapeTM.indicator A n := by
    by_cases hn : n ∈ A <;> simp [g, MultiTapeTM.indicator, hn, Set.mem_image]
  refine ⟨⟨0, Bool, inferInstance, oracleForwarderPTM, fun n => (encUnary n).length + 2, 2, 1,
    fun n => by
      simp only [zero_mul, Real.rpow_zero, one_mul, pow_one]
      cast_linarith,
    fun n coins => ?_, fun n coins q hq => ?_, fun n => ?_⟩⟩
  · dsimp only
    intro hhalt
    rw [← oracleExecTrace_snd_eq_interpret_runConfigFromCoins (g := g)] at hhalt ⊢
    obtain ⟨_, h2, _⟩ := oracleForwarderPTM_exec g (encUnary n) coins 0 (Nat.zero_le _)
    rw [oracleForwarderCfg_zero] at h2
    exact (h2 hhalt).trans (by rw [hg])
  · obtain ⟨_, _, hlog⟩ := oracleForwarderPTM_exec g (encUnary n) coins 0 (Nat.zero_le _)
    rw [oracleForwarderCfg_zero] at hlog
    rw [oracleQueryLog, hlog] at hq
    split_ifs at hq
    · simp only [List.map_singleton, List.mem_singleton] at hq
      exact ⟨n, hq.symm⟩
    · simp at hq
  · refine ⟨List.replicate ((encUnary n).length + 2) false, by simp, ?_, ?_⟩
    · rw [← oracleExecTrace_snd_eq_interpret_runConfigFromCoins (g := g)]
      have h1 := (oracleForwarderPTM_exec g (encUnary n)
        (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)).1
      rw [oracleForwarderCfg_zero] at h1
      exact h1.mpr (by simp)
    · have hlog := (oracleForwarderPTM_exec g (encUnary n)
        (List.replicate ((encUnary n).length + 2) false) 0 (Nat.zero_le _)).2.2
      rw [oracleForwarderCfg_zero] at hlog
      rw [oracleQueryLog, hlog]
      simp only [Nat.sub_zero, List.length_replicate,
        show (encUnary n).length + 1 ≤ (encUnary n).length + 2 by omega, ↓reduceIte,
        List.map_singleton, List.sum_singleton, encUnary.injective.extend_apply,
        zero_mul, Real.rpow_zero, one_mul, pow_one]
      cast_linarith

private theorem traceMatchesFrom_sound_of_validQueries {k : ℕ} {State β : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (encB : β ↪ List Bool) (g : List Bool → Bool)
    (target : Bool) (ts : List TraceToken) (cfg : Config k Bool State Unit input)
    (hmatch : traceMatchesFrom machine target ts cfg = true)
    (hvalid : ∀ q, q ∈ ((oracleExecTrace machine g
        (ts.map fun | .inl c => c | .inr (c, _, _, _) => c) cfg).1.filterMap fun
          | .inl _ => none | .inr (_, q, ans) => some (q, ans)).map Prod.fst →
      ∃ y : β, encB y = q)
    (hans : ∀ coin q ans aux, Sum.inr (coin, q, ans, aux) ∈ ts →
      (∃ y : β, encB y = q) → ans = g q) :
    let coins := ts.map fun | .inl c => c | .inr (c, _, _, _) => c
    let final := (oracleExecTrace machine g coins cfg).2
    final.tapes.state = none ∧ final.tapes.output = [target] := by
  induction ts generalizing cfg with
  | nil =>
    simpa only [traceMatchesFrom, decide_eq_true_eq, List.map_nil, oracleExecTrace] using hmatch
  | cons tok ts ih =>
    rcases tok with coin | ⟨coin, q, ans, aux⟩
    · simp only [traceMatchesFrom] at hmatch
      cases hs : cfg.tapes.state with
      | none => simp [hs] at hmatch
      | some st =>
        rw [hs] at hmatch; dsimp only at hmatch
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | query op next => simp [ht] at hmatch
        | step action sym move =>
          rw [ht] at hmatch
          simp only [List.map_cons, oracleExecTrace, hs, ht] at hvalid ⊢
          exact ih (cfg.step action sym move) hmatch
            (fun q' hq' => hvalid q' (by simpa [List.filterMap_cons] using hq'))
            (fun c' q' a' u' hm hv => hans c' q' a' u' (List.mem_cons_of_mem _ hm) hv)
    · simp only [traceMatchesFrom] at hmatch
      cases hs : cfg.tapes.state with
      | none => simp [hs] at hmatch
      | some st =>
        rw [hs] at hmatch; dsimp only at hmatch
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols coin with
        | step action sym move => simp [ht] at hmatch
        | query op next =>
          cases op
          rw [ht, Bool.and_eq_true, decide_eq_true_eq] at hmatch
          simp only [List.map_cons, oracleExecTrace, hs, ht] at hvalid ⊢
          have hq_mem : (cfg.channels ()).queryBuffer ∈
              (List.filterMap (fun | .inl _ => none | .inr (_, q, ans) => some (q, ans))
                (.inr (coin, (cfg.channels ()).queryBuffer, g (cfg.channels ()).queryBuffer) ::
                  (oracleExecTrace machine g
                    (ts.map fun | .inl c => c | .inr (c, _, _, _) => c)
                    (cfg.receive () next [g (cfg.channels ()).queryBuffer])).1)).map Prod.fst := by
            simp
          have hq_valid : ∃ y : β, encB y = q := hmatch.1 ▸ hvalid _ hq_mem
          have ha_eq : ans = g (cfg.channels ()).queryBuffer := by
            rw [hmatch.1]
            exact hans coin q ans aux (List.mem_cons_self ..) hq_valid
          rw [← ha_eq]
          exact ih (cfg.receive () next [ans]) hmatch.2
            (fun q' hq' => hvalid q' (by
              rw [← ha_eq]; simp [hq']))
            (fun c' q' a' u' hm hv => hans c' q' a' u' (List.mem_cons_of_mem _ hm) hv)

private theorem oracleExecTrace_replicate_of_halted {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State Unit) (g : List Bool → Bool)
    (t₁ t₂ : ℕ) (cfg : Config k Bool State Unit input)
    (h₂ : (oracleExecTrace machine g (List.replicate t₂ false) cfg).2.tapes.state = none) :
    (oracleExecTrace machine g (List.replicate t₁ false) cfg).1 <+:
      (oracleExecTrace machine g (List.replicate t₂ false) cfg).1 ∧
    ((oracleExecTrace machine g (List.replicate t₁ false) cfg).2.tapes.state = none →
      (oracleExecTrace machine g (List.replicate t₁ false) cfg).2 =
        (oracleExecTrace machine g (List.replicate t₂ false) cfg).2) := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
    refine ⟨List.nil_prefix, fun h₁ => ?_⟩
    simp only [List.replicate_zero, oracleExecTrace] at h₁ ⊢
    cases t₂ with
    | zero => rfl
    | succ t₂ => simp [List.replicate_succ, oracleExecTrace, h₁]
  | succ t₁ ih =>
    cases t₂ with
    | zero =>
      simp only [List.replicate_zero, oracleExecTrace] at h₂ ⊢
      simp [List.replicate_succ, oracleExecTrace, h₂]
    | succ t₂ =>
      simp only [List.replicate_succ, oracleExecTrace] at h₂ ⊢
      cases hs : cfg.tapes.state with
      | none => simp
      | some st =>
        simp only [hs] at h₂ ⊢
        cases ht : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols false with
        | step action sym move =>
          simp only [ht] at h₂ ⊢
          obtain ⟨hp, heq⟩ := ih t₂ _ h₂
          exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, heq⟩
        | query op next =>
          cases op
          simp only [ht] at h₂ ⊢
          obtain ⟨hp, heq⟩ := ih t₂ _ h₂
          exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, heq⟩

private theorem length_encTraceList_liftTraceWithAux_le {β : Type} (encB : β ↪ List Bool)
    (T_B : β → ℝ) (auxOf : List Bool → Bool → List Bool) (C_agg C_q : ℕ)
    (haux : ∀ q ans,
      (2 * (auxOf q ans).length + 6 : ℝ) ≤
        (C_agg : ℝ) * Function.extend encB T_B (fun _ => (0 : ℝ)) q + (2 * C_q : ℝ))
    (l : List (Bool ⊕ (Bool × List Bool × Bool))) :
    ((encTraceList (liftTraceWithAux auxOf l)).length : ℝ) ≤
      (C_agg : ℝ) * (((l.filterMap fun | .inl _ => none | .inr (_, q, a) => some (q, a)).map
        fun qa => Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum) +
      ((2 * C_q + 2 : ℕ) : ℝ) * l.length +
      2 * ((l.map fun | .inl _ => 0 | .inr (_, q, _) => q.length).sum : ℕ) := by
  induction l with
  | nil => simp [liftTraceWithAux, encTraceList]
  | cons x l ih =>
    rcases x with c₀ | ⟨c₀, q₀, a₀⟩
    · simp only [liftTraceWithAux, List.map_cons, encTraceList, List.flatMap_cons, encTraceToken,
        List.length_append, List.length_cons, List.length_nil, List.filterMap_cons,
        List.sum_cons, zero_add] at ih ⊢
      cast_linarith
    · simp only [liftTraceWithAux, List.map_cons, encTraceList, List.flatMap_cons, encTraceToken,
        List.length_append, List.length_cons, List.length_nil, length_delimit,
        List.filterMap_cons, List.sum_cons] at ih ⊢
      have h1 := haux q₀ a₀
      cast_linarith

private theorem computableInO_traceVerifier {α : Type} {encA : α ↪ List Bool}
    {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    [Finite State] [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn]
    (machine : MultiTapePTM k Bool State Unit) (requireDet target : Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn) :
    ComputableInOWithOutput
      (fun p : α × List Bool =>
        let tr := undelimit p.2
        let ts := parseTrace tr
        validTraceBool tr &&
          traceMatchesMachine machine target (encA p.1) ts &&
          ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      (encProd encA encBits) encBool
      (fun p => (encProd encA encBits p).length) (fun p => (encProd encA encBits p).length) := by
  let encP := encProd encA encBits
  have hts_len (p : α × List Bool) :
      (encTraceList (parseTrace (undelimit p.2))).length ≤ (undelimit p.2).length := by
    rw [encTraceList_parseTrace]
    split_ifs <;> simp
  have htr : ComputableInOWithOutput (fun p : α × List Bool => undelimit p.2) encP encBits
      (fun p => (encP p).length) (fun p => (encP p).length) := by
    refine ((ComputableInOWithOutput.of_linear Internal.DecoderWords.undelimit_degree).comp_linear
      (ComputableInOWithOutput.snd encA encBits)).mono 4 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      enc_len
  have compHtr {γ : Type} {encC : γ ↪ List Bool} {f : List Bool → γ}
      (hf : ComputableInOWithOutput f encBits encC (fun w => w.length) (fun w => w.length)) :
      ComputableInOWithOutput (fun p : α × List Bool => f (undelimit p.2)) encP encC
        (fun p => (encP p).length) (fun p => (encP p).length) := by
    refine (hf.comp_linear htr).mono 4 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      have := length_undelimit_le p.2
      enc_len
  have hts := compHtr computableInO_parseTrace
  have hval := compHtr computableInO_validTraceBool
  have hencA : ComputableInOWithOutput (fun p : α × List Bool => encA p.1) encP encBits
      (fun p => (encP p).length) (fun p => (encP p).length) := by
    refine ((ComputableInOWithOutput.fst encA encBits).of_enc_eq fun _ => rfl).mono 2
      (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      enc_len
  have hmatch : ComputableInOWithOutput
      (fun p : α × List Bool => traceMatchesMachine machine target (encA p.1)
        (parseTrace (undelimit p.2)))
      encP encBool (fun p => (encP p).length) (fun p => (encP p).length) := by
    refine ((ComputableInOWithOutput.of_linear
      (OracleTraceSim.computableInDegree_traceMatchesMachine machine target)).comp_linear
      (hts.prod hencA)).mono 8 (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      have h1 : (encTraceEmb (parseTrace (undelimit p.2))).length ≤ (undelimit p.2).length :=
        hts_len p
      have h2 := length_undelimit_le p.2
      enc_len
  have htoks : ComputableInOWithOutput
      (fun p : α × List Bool =>
        (parseTrace (undelimit p.2)).all (verifyOneToken requireDet tmLy tmVy tmLn tmVn))
      encP encBool (fun p => (encP p).length) (fun p => (encP p).length) := by
    refine ((computableInO_verifyTokens requireDet tmLy tmVy tmLn tmVn).comp_linear hts).mono 8
      (fun p => ?_) (fun p => ?_)
    all_goals
      dsimp only [encP]
      have h1 := hts_len p
      have h2 := length_undelimit_le p.2
      enc_len
  refine ((hval.and' hmatch).and' htoks).mono 3 (fun _ => ?_) (fun _ => ?_)
  all_goals
    dsimp only [encP]
    omega

private theorem exists_rat_exp_approx {δ δ' : ℝ} (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ') :
    ∃ pRat qRat : ℕ, 0 < qRat ∧
      (∀ n : ℕ, (2 : ℝ) ^ (δ * n) ≤ (2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ∧
      (∀ n : ℕ, ((2 : ℝ) ^ (pRat * n / qRat + 1 : ℕ)) ≤ 2 * (2 : ℝ) ^ (δ' * n)) := by
  by_cases hδ0 : δ ≤ 0
  · refine ⟨0, 1, by omega, fun n => ?_, fun n => ?_⟩
    · rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : δ * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ0 (Nat.cast_nonneg n)
      cast_linarith
    · simp only [zero_mul, Nat.zero_div, zero_add, pow_one]
      exact le_mul_of_one_le_right (by norm_num)
        (Real.one_le_rpow (by norm_num) (mul_nonneg hδ'_nn (Nat.cast_nonneg n)))
  · push Not at hδ0
    let qRat : ℕ := ⌈2 / (δ' - δ)⌉₊ + 1
    let pRat : ℕ := ⌈δ * qRat⌉₊
    have hq_pos : 0 < qRat := Nat.succ_pos _
    have hqR : (0 : ℝ) < qRat := by exact_mod_cast hq_pos
    have hp_ge : δ * qRat ≤ pRat := Nat.le_ceil _
    have hq_ge : 2 / (δ' - δ) < qRat := by
      have := Nat.le_ceil (2 / (δ' - δ))
      dsimp only [qRat]
      cast_linarith
    have hp_lt : (pRat : ℝ) < δ * qRat + 1 := Nat.ceil_lt_add_one (mul_nonneg hδ0.le hqR.le)
    have hpq_le : (pRat : ℝ) / qRat ≤ δ' := by
      rw [div_le_iff₀ hqR]
      have hinv := (div_lt_iff₀ (sub_pos.mpr hδ_lt)).mp hq_ge
      linarith
    refine ⟨pRat, qRat, hq_pos, fun n => ?_, fun n => ?_⟩
    · rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : ((pRat * n : ℕ) : ℝ) / qRat < (pRat * n / qRat + 1 : ℕ) := by
        have hlt := Nat.lt_div_mul_add hq_pos (a := pRat * n)
        rw [div_lt_iff₀ hqR]
        cast_nlinarith
      have hmul : δ * n ≤ ((pRat * n : ℕ) : ℝ) / qRat := by
        rw [le_div_iff₀ hqR, Nat.cast_mul]
        have := mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg n)
        linarith
      linarith
    · rw [pow_succ, mul_comm _ (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hnat_div : ((pRat * n / qRat : ℕ) : ℝ) ≤ (pRat : ℝ) / qRat * n := by
        rw [← mul_div_right_comm, le_div_iff₀ hqR]
        exact_mod_cast Nat.div_mul_le_self (pRat * n) qRat
      exact hnat_div.trans (mul_le_mul_of_nonneg_right hpq_le (Nat.cast_nonneg n))

open Classical in
private theorem traceVerifier_sound {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {k kLy kVy kLn kVn : ℕ} {State SLy SVy SLn SVn : Type}
    (machine : MultiTapePTM k Bool State Unit) (requireDet target : Bool)
    (ℓy ℓn : β → ℕ) (Vy Vn : β × List Bool → Bool)
    (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
    (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)
    {Tℓy Sℓy Tℓn Sℓn : β → ℕ} {Tvy Svy Tvn Svn : β × List Bool → ℕ}
    (htmLy : ∀ y, tmLy.ComputesInTimeAndSpace (encB y) (List.replicate (ℓy y) true ++ [false])
      (Tℓy y) (Sℓy y))
    (htmVy : ∀ p, tmVy.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (Vy p))
      (Tvy p) (Svy p))
    (htmLn : ∀ y, tmLn.ComputesInTimeAndSpace (encB y) (List.replicate (ℓn y) true ++ [false])
      (Tℓn y) (Sℓn y))
    (htmVn : ∀ p, tmVn.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (Vn p))
      (Tvn p) (Svn p))
    (hBy : ∀ y, y ∈ B ↔ ∃ w, w.length = ℓy y ∧ Vy (y, w) = true)
    (hBn : ∀ y, y ∉ B ↔ ∃ w, w.length = ℓn y ∧ Vn (y, w) = true)
    (hsound : ∀ a (coins : List Bool),
      (requireDet = true → ∀ b ∈ coins, b = false) →
      let final := (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
        coins (machine.initialConfig (encA a))).2
      final.tapes.state = none → final.tapes.output = [target] →
      MultiTapeTM.indicator A a = target)
    (hvalid_all : ∀ a (coins : List Bool) q,
      (requireDet = true → ∀ b ∈ coins, b = false) →
      q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
      ∃ y : β, encB y = q)
    (a : α) (w : List Bool)
    (hVw : (validTraceBool (undelimit w) &&
      traceMatchesMachine machine target (encA a) (parseTrace (undelimit w)) &&
      (parseTrace (undelimit w)).all (verifyOneToken requireDet tmLy tmVy tmLn tmVn)) = true) :
    MultiTapeTM.indicator A a = target := by
  simp only [Bool.and_eq_true] at hVw
  rcases hVw with ⟨⟨_, hmatch⟩, hall⟩
  set ts := parseTrace (undelimit w)
  have hdet : requireDet = true →
      ∀ b ∈ ts.map (fun | .inl c => c | .inr (c, _, _, _) => c), b = false := by
    intro hreq b hb
    obtain ⟨tok, htok, rfl⟩ := List.mem_map.mp hb
    have htok_ok := List.all_eq_true.mp hall tok htok
    rcases tok with c | ⟨c, q, ans, aux⟩
    · simp only [verifyOneToken, hreq, Bool.not_true, Bool.false_or] at htok_ok
      cases c <;> simp_all
    · simp only [verifyOneToken, hreq, Bool.not_true, Bool.false_or, Bool.and_eq_true] at htok_ok
      cases c <;> simp_all
  have hfin := traceMatchesFrom_sound_of_validQueries machine encB
    (fun w => decide (w ∈ encB '' B)) target ts (machine.initialConfig (encA a)) hmatch
    (fun q hq => hvalid_all a _ q hdet (by
      rwa [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]))
    (fun coin q ans aux hmem ⟨y, hy⟩ => by
      have htok_ok := List.all_eq_true.mp hall _ hmem
      subst hy
      simp only [verifyOneToken, Bool.and_eq_true] at htok_ok
      rcases htok_ok with ⟨_, hcheck⟩
      cases ans
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        have hy_not : y ∉ B := (hBn y).mpr ⟨undelimit aux,
          runClosedCoins_ofDeterministic_eq_unary_false_imp (htmLn y) _ hcheck.1,
          runClosedCoins_ofDeterministic_eq_true_imp (htmVn (y, undelimit aux)) _ hcheck.2⟩
        simp [encB.injective.mem_set_image, hy_not]
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcheck
        have hy_mem : y ∈ B := (hBy y).mpr ⟨undelimit aux,
          runClosedCoins_ofDeterministic_eq_unary_false_imp (htmLy y) _ hcheck.1,
          runClosedCoins_ofDeterministic_eq_true_imp (htmVy (y, undelimit aux)) _ hcheck.2⟩
        simp [encB.injective.mem_set_image, hy_mem])
  exact hsound a _ hdet hfin.1 hfin.2

/-- Packaged query certificate `(cert, ticksL, ticksV)` for a single oracle query `y`, formatted
as `delimit cert ++ delimit ticksL ++ ticksV`. -/
private def packCert {β : Type} (encB : β ↪ List Bool) (cL cV : ℕ) (Tℓ : β → ℕ)
    (Tv : β × List Bool → ℕ) (y : β) (cert : List Bool) : List Bool :=
  delimit cert ++ delimit (List.replicate (cL * ((encB y).length + Tℓ y + 1)) false) ++
    List.replicate (cV * (Tv (y, cert) + 1)) false

/-- Per-query length multiplier for `packCert` under witness-length/verifier constants. -/
private def queryCoeff (cL_len cL cV cB : ℕ) : ℕ :=
  (4 * cL_len + 4 * cL + 2 * cV + 4) * (cB + 1) + (4 * cL_len + 4 * cL + 2 * cV + 14)

/-- Soundness of `packCert`: clocked `tmL` and `tmV` accept a valid `(y, cert)` certificate. -/
private theorem packCert_ok {β : Type} {encB : β ↪ List Bool}
    {kL kV : ℕ} {SL SV : Type} {cL cV : ℕ} {ℓ₀ Tℓ Sℓ : β → ℕ}
    {V₀ : β × List Bool → Bool} {Tv Sv : β × List Bool → ℕ}
    {tmL : MultiTapeTM kL Bool SL} {tmV : MultiTapeTM kV Bool SV}
    (htmL : ∀ y, tmL.ComputesInTimeAndSpace (encB y) (List.replicate (ℓ₀ y) true ++ [false])
      (cL * ((encB y).length + Tℓ y + 1)) (cL * ((encB y).length + Sℓ y + 1)))
    (htmV : ∀ p, tmV.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (V₀ p))
      (cV * (Tv p + 1)) (cV * (Sv p + 1)))
    (y : β) (cert : List Bool) (hcert : cert.length = ℓ₀ y ∧ V₀ (y, cert) = true) :
    let aux := packCert encB cL cV Tℓ Tv y cert
    (MultiTapePTM.ofDeterministic tmL).runClosedCoins (undelimit (dropDelimited aux))
        (encB y) = List.replicate (undelimit aux).length true ++ [false] ∧
    (MultiTapePTM.ofDeterministic tmV).runClosedCoins (dropDelimited (dropDelimited aux))
        (delimit (encB y) ++ undelimit aux) = [true] := by
  simp only [packCert, List.append_assoc, undelimit_delimit_append,
    dropDelimited_delimit_append, MultiTapePTM.runClosedCoins_ofDeterministic,
    List.length_replicate]
  refine ⟨((htmL y).runFrom_of_le le_rfl).2.trans (by rw [hcert.1]), ?_⟩
  simpa only [encProd_apply, encBits_apply, encBool_apply, hcert.2] using
    ((htmV (y, cert)).runFrom_of_le le_rfl).2

/-- Length bound for `packCert` in terms of `T_B y`, covering both `cB = 0` (`C_agg = 0`) and
positive-constant (`-1 ≤ T_B y`) regimes without requiring `0 ≤ T_B y`. -/
private theorem packCert_len_le {β : Type} {encB : β ↪ List Bool} {T_B : β → ℝ}
    {cL_len cL cV cB C_agg C_q : ℕ} {ℓ₀ Tℓ : β → ℕ} {Tv : β × List Bool → ℕ}
    (hLen : ∀ y, (encUnary (ℓ₀ y)).length ≤ cL_len * (Tℓ y + 1))
    (htB : ∀ y w, w.length = ℓ₀ y → ((encB y).length + Tℓ y + Tv (y, w) : ℝ) ≤ cB * T_B y + cB)
    (hCq : queryCoeff cL_len cL cV cB ≤ C_q)
    (hmode : (C_agg = 0 ∧ cB = 0) ∨ (C_agg = C_q ∧ ∀ y, -1 ≤ T_B y))
    (y : β) (cert : List Bool) (hcl : cert.length = ℓ₀ y) :
    (2 * (packCert encB cL cV Tℓ Tv y cert).length + 6 : ℝ) ≤
      (C_agg : ℝ) * T_B y + (2 * C_q : ℝ) := by
  have hclen : cert.length ≤ cL_len * (Tℓ y + 1) := by
    simpa only [hcl, encUnary_apply, List.length_replicate] using hLen y
  have h1 : 2 * (packCert encB cL cV Tℓ Tv y cert).length + 6 ≤
      (4 * cL_len + 4 * cL + 2 * cV + 4) * ((encB y).length + Tℓ y + Tv (y, cert)) +
        (4 * cL_len + 4 * cL + 2 * cV + 14) := by
    simp only [packCert, List.length_append, length_delimit, List.length_replicate]
    nlinarith
  have ht := htB y cert hcl
  dsimp only [queryCoeff] at hCq
  rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, hTB⟩
  · cast_nlinarith
  · have hTB_y := hTB y
    cast_nlinarith

private theorem trace_frame_len_bound {tsLen rawLen qSum stepB C_agg C_q c e lenA expV C_tr : ℕ}
    {δ agg : ℝ}
    (hCagg : C_agg ≤ C_q)
    (hts : (tsLen : ℝ) ≤ (C_agg : ℝ) * agg + ((2 * C_q + 2 : ℕ) : ℝ) * rawLen + 2 * (qSum : ℝ))
    (hagg : agg ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hstep : (stepB : ℝ) ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c)
    (hraw : rawLen ≤ stepB) (hq : qSum ≤ stepB)
    (hexp : (2 : ℝ) ^ δ ≤ (2 : ℝ) ^ expV)
    (hCtr : 2 * (3 * C_q + 4) * (2 * c) + 2 ≤ C_tr) :
    2 * tsLen + 1 ≤ C_tr * 2 ^ expV * (lenA + 1) ^ e := by
  have hdom : (2 : ℝ) ^ δ * ((lenA : ℝ) + 1) ^ e ≤ (2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ e :=
    mul_le_mul_of_nonneg_right hexp (by positivity)
  have h1dom : (1 : ℝ) ≤ (2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ e := by
    simpa only [Real.rpow_natCast] using one_le_two_rpow_mul_pow (L := lenA) (e := e)
      (Nat.cast_nonneg expV)
  have hS_nn : (0 : ℝ) ≤ c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c := by positivity
  have hS2 : c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c ≤
      2 * c * ((2 : ℝ) ^ expV * ((lenA : ℝ) + 1) ^ e) :=
    le_two_mul_mul_of_le_mul_add le_rfl hdom h1dom
  have hlen1 : (tsLen : ℝ) ≤ (3 * C_q + 4) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) := by
    have hagg' : (C_agg : ℝ) * agg ≤ (C_q : ℝ) * (c * (2 ^ δ * ((lenA : ℝ) + 1) ^ e) + c) :=
      (mul_le_mul_of_nonneg_left hagg (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCagg) hS_nn)
    cast_nlinarith
  have hR : ((2 * tsLen + 1 : ℕ) : ℝ) ≤
      ((C_tr * 2 ^ expV * (lenA + 1) ^ e : ℕ) : ℝ) := by
    cast_nlinarith
  exact_mod_cast hR

private theorem simulate_oracle_time_bound
    {lenA TexpV expFullV ℓV Cexp dexp cExpLen dExpLen e M_ℓ : ℕ}
    {δ' : ℝ} {μV : ℕ} (hδ'_nn : 0 ≤ δ')
    (hTexp_a : TexpV ≤ Cexp * (lenA + 1) ^ dexp)
    (hExpLen_a : expFullV ≤ cExpLen * (lenA + 1) ^ dExpLen)
    (hℓR : (ℓV : ℝ) ≤ (M_ℓ : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ e)) :
    let E_tot := max dexp (dExpLen + e) + 1
    let K_tot := Cexp + (cExpLen + 2) * M_ℓ + 8
    ((lenA + (TexpV + (expFullV + 1) * ℓV) + (2 * lenA + 1 + ℓV) : ℕ) : ℝ) ≤
      (K_tot : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ E_tot) + K_tot := by
  intro E_tot K_tot
  have hx : 0 ≤ δ' * μV := mul_nonneg hδ'_nn (Nat.cast_nonneg _)
  set Z : ℝ := (2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ E_tot
  have hTexp_Z : (TexpV : ℝ) ≤ Cexp * Z := by
    have h1 := pow_le_two_rpow_mul_pow (L := lenA) hx (e := E_tot)
      ((le_max_left _ _).trans (Nat.le_succ _))
    cast_nlinarith
  have hlen_Z : (lenA : ℝ) ≤ Z := by
    have h1 := pow_le_two_rpow_mul_pow (L := lenA) hx (d := 1) (e := E_tot) (by omega)
    rw [pow_one] at h1
    linarith
  have hℓ_Z : (ℓV : ℝ) ≤ (M_ℓ : ℝ) * Z :=
    hℓR.trans (mul_le_mul_of_nonneg_left
      (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl
        (by dsimp only [E_tot]; have := le_max_right dexp (dExpLen + e); omega))
      (Nat.cast_nonneg _))
  have hmul_Z : ((expFullV : ℝ) + 1) * (ℓV : ℝ) ≤ ((cExpLen : ℝ) + 1) * M_ℓ * Z := by
    have hd1 : (1 : ℝ) ≤ ((lenA : ℝ) + 1) ^ dExpLen := one_le_pow₀ (by cast_linarith)
    have h1 : ((expFullV : ℝ) + 1) ≤ ((cExpLen : ℝ) + 1) * ((lenA : ℝ) + 1) ^ dExpLen := by
      cast_linarith
    have hprod := (mul_le_mul h1 hℓR (Nat.cast_nonneg _) (by positivity)).trans_eq (by
      rw [pow_add]
      ring :
        ((cExpLen : ℝ) + 1) * ((lenA : ℝ) + 1) ^ dExpLen *
          ((M_ℓ : ℝ) * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ e)) =
        ((cExpLen : ℝ) + 1) * M_ℓ * ((2 : ℝ) ^ (δ' * μV) * ((lenA : ℝ) + 1) ^ (dExpLen + e)))
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (two_rpow_mul_pow_le_two_rpow_mul_pow le_rfl
        (by dsimp only [E_tot]; have := le_max_right dexp (dExpLen + e); omega))
      (by positivity))
  dsimp only [K_tot]
  cast_nlinarith

open Classical in
private theorem simulate_oracle_reduction_core {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B)
    (hB_no : CoNondetDecidableInTimeO B encB T_B)
    {k : ℕ} {State : Type} [Finite State] (machine : MultiTapePTM k Bool State Unit)
    (requireDet : Bool) (target : Bool)
    {stepBound : α → ℕ} {c e : ℕ}
    (hstep : ∀ a, (stepBound a : ℝ) ≤ c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c)
    (hsound : ∀ a (coins : List Bool),
      (requireDet = true → ∀ b ∈ coins, b = false) →
      let final := (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
        coins (machine.initialConfig (encA a))).2
      final.tapes.state = none → final.tapes.output = [target] →
      MultiTapeTM.indicator A a = target)
    (hvalid_all : ∀ a (coins : List Bool) q,
      (requireDet = true → ∀ b ∈ coins, b = false) →
      q ∈ (oracleQueryLog machine (fun w => decide (w ∈ encB '' B)) coins (encA a)).map Prod.fst →
      ∃ y : β, encB y = q)
    (hcomplete : ∀ a, MultiTapeTM.indicator A a = target →
      ∃ coins : List Bool, coins.length ≤ stepBound a ∧
        (requireDet = true → ∀ b ∈ coins, b = false) ∧
        (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
          coins (machine.initialConfig (encA a))).2.tapes.state = none ∧
        (oracleExecTrace machine (fun w => decide (w ∈ encB '' B))
          coins (machine.initialConfig (encA a))).2.tapes.output = [target] ∧
        (((oracleQueryLog machine (fun w => decide (w ∈ encB '' B))
            coins (encA a)).map fun qa =>
          Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum : ℝ) ≤
          c * (2 ^ (δ * μA a) * ((encA a).length + 1) ^ e) + c) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  obtain ⟨ℓy, Vy, Tℓy, Sℓy, Tvy, Svy, cy, hℓy, hVy, hty, hBy⟩ := hB_yes
  obtain ⟨ℓn, Vn, Tℓn, Sℓn, Tvn, Svn, cn, hℓn, hVn, htn, hBn⟩ := hB_no
  obtain ⟨cLy_len, hLy_len⟩ := hℓy.length_le_time
  obtain ⟨cLn_len, hLn_len⟩ := hℓn.length_le_time
  have hterm {ℓ₀ : β → ℕ} {T₀ S₀ : β → ℕ} (hℓ₀ : ComputableInOWithOutput ℓ₀ encB encUnary T₀ S₀) :
      ComputableInOWithOutput (fun y : β => List.replicate (ℓ₀ y) true ++ [false]) encB encBits
        (fun y => (encB y).length + T₀ y) (fun y => (encB y).length + S₀ y) :=
    ((hℓ₀.of_enc_eq (encC := encBits) fun _ => rfl).append
      (ComputableInOWithOutput.const (encMid := encBits) ([false] : List Bool)) fun _ => rfl).mono 4
      (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cLy, ⟨kLy, SLy, _, tmLy, htmLy⟩, -⟩ := hterm hℓy
  obtain ⟨cVy, ⟨kVy, SVy, _, tmVy, htmVy⟩, -⟩ := hVy
  obtain ⟨cLn, ⟨kLn, SLn, _, tmLn, htmLn⟩, -⟩ := hterm hℓn
  obtain ⟨cVn, ⟨kVn, SVn, _, tmVn, htmVn⟩, -⟩ := hVn
  let V : α × List Bool → Bool := fun p =>
    let tr := undelimit p.2
    let ts := parseTrace tr
    validTraceBool tr &&
      traceMatchesMachine machine target (encA p.1) ts &&
      ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn)
  obtain ⟨pRat, qRat, _, hexp_ge, hexp_le⟩ := exists_rat_exp_approx hδ_lt hδ'_nn
  let C_q := queryCoeff cLy_len cLy cVy cy + queryCoeff cLn_len cLn cVn cn + 6
  let C_agg := if cy = 0 ∧ cn = 0 then 0 else C_q
  let C_tr := 2 * (3 * C_q + 4) * (2 * c) + 2
  let expFn : α → ℕ := fun a => pRat * μA a / qRat + 1
  let expFull : α → ℕ := fun a => expFn a + e * Nat.size ((encA a).length + 1) + Nat.size C_tr
  let ℓ : α → ℕ := fun a => 2 ^ expFull a
  have hTB_ge : ¬(cy = 0 ∧ cn = 0) → ∀ y, -1 ≤ T_B y := fun hne y => by
    by_cases hcy : 0 < cy
    · have h := hty y (List.replicate (ℓy y) false) (List.length_replicate ..)
      have : (0 : ℝ) < cy := by exact_mod_cast hcy
      cast_nlinarith
    · have hcn : 0 < cn := by omega
      have h := htn y (List.replicate (ℓn y) false) (List.length_replicate ..)
      have : (0 : ℝ) < cn := by exact_mod_cast hcn
      cast_nlinarith
  have hExpFull_pt : ComputableInPolyTime expFull encA encUnary := by
    have hdiv : ComputableInPolyTime (fun a => pRat * μA a / qRat) encA encUnary :=
      (ComputableInPolyTime.unary_div_const qRat).comp (by polytime)
    have hsz : ComputableInPolyTime (fun a => Nat.size ((encA a).length + 1)) encA encUnary :=
      ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))
    polytime [expFull, expFn]
  obtain ⟨Texp, Sexp, hTexp_poly, _, hExpFullO⟩ := hExpFull_pt.exists_computableInO
  obtain ⟨Cexp, dexp, hTexp_le⟩ := hTexp_poly.exists_le
  obtain ⟨cExpLen, dExpLen, hExpLen_le⟩ := hExpFull_pt.polyBounded_length.exists_le
  have hℓ_split (a : α) :
      ℓ a = 2 ^ expFn a * 2 ^ (e * Nat.size ((encA a).length + 1)) * 2 ^ Nat.size C_tr := by
    simp [ℓ, expFull, pow_add]
  have hℓ_ge (a : α) : C_tr * 2 ^ expFn a * ((encA a).length + 1) ^ e ≤ ℓ a := by
    have hL : ((encA a).length + 1) ^ e ≤ 2 ^ (e * Nat.size ((encA a).length + 1)) := by
      rw [mul_comm e, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    rw [hℓ_split, mul_comm C_tr, mul_assoc, mul_comm C_tr, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hL (Nat.lt_size_self C_tr).le)
  have hℓ_le (a : α) :
      (ℓ a : ℝ) ≤ (2 * (2 * C_tr + 1) * 3 ^ e : ℕ) *
        (2 ^ (δ' * μA a) * ((encA a).length + 1) ^ e) := by
    have hL : 2 ^ (e * Nat.size ((encA a).length + 1)) ≤ 3 ^ e * ((encA a).length + 1) ^ e := by
      rw [mul_comm e, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left
        (by have := Nat.two_pow_size_le ((encA a).length + 1); omega) _
    have hnat : ℓ a ≤ ((2 * C_tr + 1) * 3 ^ e) * (2 ^ expFn a * ((encA a).length + 1) ^ e) := by
      rw [hℓ_split]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL) (Nat.two_pow_size_le C_tr)).trans_eq
        (by ring)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hexp_le (μA a))
        (by positivity : (0 : ℝ) ≤ (((encA a).length : ℝ) + 1) ^ e))
      (Nat.cast_nonneg ((2 * C_tr + 1) * 3 ^ e))
    cast_linarith
  have hV_complete : ∀ a, MultiTapeTM.indicator A a = target →
      ∃ w : List Bool, w.length = ℓ a ∧ V (a, w) = true := by
    intro a ha
    obtain ⟨coins, hcoins_le, hcoins_det, hhalt, hout, hagg⟩ := hcomplete a ha
    let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
    let raw := (oracleExecTrace machine g coins (machine.initialConfig (encA a))).1
    let auxOf (q : List Bool) (_ : Bool) : List Bool :=
      if hq : ∃ y : β, encB y = q then
        let y := hq.choose
        if hy : y ∈ B then packCert encB cLy cVy Tℓy Tvy y (Classical.choose ((hBy y).mp hy))
        else packCert encB cLn cVn Tℓn Tvn y (Classical.choose ((hBn y).mp hy))
      else []
    let ts := liftTraceWithAux auxOf raw
    have htok_all : ts.all (verifyOneToken requireDet tmLy tmVy tmLn tmVn) = true := by
      rw [List.all_eq_true]
      intro tok htok
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp htok
      have hprop :=
        oracleExecTrace_mem_props machine g coins (machine.initialConfig (encA a)) he_mem
      have hcoinOk : ((!requireDet) || !(Sum.elim id Prod.fst e)) = true := by
        have hc : requireDet = true → Sum.elim id Prod.fst e = false :=
          fun hr => hcoins_det hr _ hprop.1
        cases requireDet <;> simp [hc]
      rcases e with c | ⟨c, q, ans⟩
      · exact hcoinOk
      · have hq_ex : ∃ y : β, encB y = q := hvalid_all a coins q hcoins_det (by
          rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]
          exact List.mem_map.mpr ⟨(q, ans),
            List.mem_filterMap.mpr ⟨.inr (c, q, ans), he_mem, rfl⟩, rfl⟩)
        set y := hq_ex.choose with hy_def
        have hy_eq : encB y = q := hq_ex.choose_spec
        have hans_eq : ans = decide (y ∈ B) := by
          rw [hprop.2 c q ans rfl]
          simp only [g, ← hy_eq]
          exact decide_eq_decide.mpr encB.injective.mem_set_image
        simp only [Sum.elim_inr] at hcoinOk
        simp only [verifyOneToken, hcoinOk, Bool.true_and, auxOf, hq_ex, ↓reduceDIte, ← hy_def]
        by_cases hyB : y ∈ B <;>
          simp only [hyB, hans_eq, decide_true, decide_false, ↓reduceDIte, Bool.false_eq_true,
            ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ← hy_eq]
        · exact packCert_ok htmLy htmVy y _ (Classical.choose_spec ((hBy y).mp hyB))
        · exact packCert_ok htmLn htmVn y _ (Classical.choose_spec ((hBn y).mp hyB))
    have haux_len_le (q : List Bool) (ans : Bool) :
        (2 * (auxOf q ans).length + 6 : ℝ) ≤
          (C_agg : ℝ) * Function.extend encB T_B (fun _ => (0 : ℝ)) q + (2 * C_q : ℝ) := by
      by_cases hq : ∃ y : β, encB y = q
      · set y := hq.choose with hy_def
        have hy_eq : encB y = q := hq.choose_spec
        have hq_ext : Function.extend encB T_B (fun _ => (0 : ℝ)) q = T_B y := by
          rw [← hy_eq, encB.injective.extend_apply]
        simp only [auxOf, hq, ↓reduceDIte, ← hy_def, hq_ext]
        by_cases hzero : cy = 0 ∧ cn = 0
        · have hCagg0 : C_agg = 0 := by simp [C_agg, hzero]
          by_cases hyB : y ∈ B <;> simp only [hyB, ↓reduceDIte]
          · exact packCert_len_le hLy_len hty (by omega)
              (Or.inl ⟨hCagg0, hzero.1⟩) y _ (Classical.choose_spec ((hBy y).mp hyB)).1
          · exact packCert_len_le hLn_len htn (by omega)
              (Or.inl ⟨hCagg0, hzero.2⟩) y _ (Classical.choose_spec ((hBn y).mp hyB)).1
        · have hCagg1 : C_agg = C_q := by simp [C_agg, hzero]
          by_cases hyB : y ∈ B <;> simp only [hyB, ↓reduceDIte]
          · exact packCert_len_le hLy_len hty (by omega)
              (Or.inr ⟨hCagg1, hTB_ge hzero⟩) y _ (Classical.choose_spec ((hBy y).mp hyB)).1
          · exact packCert_len_le hLn_len htn (by omega)
              (Or.inr ⟨hCagg1, hTB_ge hzero⟩) y _ (Classical.choose_spec ((hBn y).mp hyB)).1
      · simp only [auxOf, hq, ↓reduceDIte, List.length_nil, Nat.cast_zero, mul_zero, zero_add,
          Function.extend_apply' _ _ _ hq]
        have : 6 ≤ C_q := by omega
        cast_linarith
    have hts_len_R :=
      length_encTraceList_liftTraceWithAux_le encB T_B auxOf C_agg C_q haux_len_le raw
    rw [oracleExecTrace_filterMap_eq_oracleQueryLogFrom] at hts_len_R
    have hq_sum : (raw.map fun | .inl _ => 0 | .inr (_, q, _) => q.length).sum ≤ stepBound a := by
      have h := sum_queryLength_oracleExecTrace_le machine g coins (machine.initialConfig (encA a))
      simp only [MultiTapeMachine.initialConfig, List.length_nil, zero_add] at h
      exact h.trans hcoins_le
    have hframe_le : (delimit (encTraceList ts)).length ≤ ℓ a := by
      rw [length_delimit]
      exact (trace_frame_len_bound (by dsimp only [C_agg]; split_ifs <;> omega) hts_len_R hagg
        (hstep a) ((length_oracleExecTrace_le machine g coins
          (machine.initialConfig (encA a))).trans hcoins_le)
        hq_sum (hexp_ge (μA a)) le_rfl).trans (hℓ_ge a)
    let w := delimit (encTraceList ts) ++
      List.replicate (ℓ a - (delimit (encTraceList ts)).length) false
    refine ⟨w, by simp only [w, List.length_append, List.length_replicate]; omega, ?_⟩
    simp only [V, w, undelimit_delimit_append, validTraceBool_encTraceList,
      parseTrace_encTraceList, Bool.true_and]
    rw [traceMatchesMachine, traceMatchesFrom_complete machine g target auxOf coins
      (machine.initialConfig (encA a)) hhalt hout, htok_all]
    rfl
  let M_ℓ := 2 * (2 * C_tr + 1) * 3 ^ e
  refine ⟨max dexp (dExpLen + e) + 1, ℓ, V, _, _, _, _, Cexp + (cExpLen + 2) * M_ℓ + 8,
    ComputableInOWithOutput.unary_two_pow.comp hExpFullO,
    computableInO_traceVerifier machine requireDet target tmLy tmVy tmLn tmVn,
    fun a w hw => ?_, fun a => ⟨hV_complete a, fun ⟨w, _, hVw⟩ =>
      traceVerifier_sound machine requireDet target ℓy ℓn Vy Vn tmLy tmVy tmLn tmVn
        htmLy htmVy htmLn htmVn hBy hBn hsound hvalid_all a w hVw⟩⟩
  have hExpLen_a : expFull a ≤ cExpLen * ((encA a).length + 1) ^ dExpLen := by
    simpa only [encUnary_apply, List.length_replicate] using hExpLen_le a
  rw [show (encProd encA encBits (a, w)).length = 2 * (encA a).length + 1 + ℓ a by
    rw [length_encProd, encBits_apply, hw]]
  simpa only [Nat.cast_add, M_ℓ, ℓ] using
    simulate_oracle_time_bound hδ'_nn (hTexp_le a) hExpLen_a (hℓ_le a)

open Classical in
private theorem simulate_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) (target : Bool) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  have := R.finite_state
  let g : List Bool → Bool := fun w => decide (w ∈ encB '' B)
  have hhalt_det (a : α) :
      (oracleExecTrace R.machine g (List.replicate (R.stepBound a) false)
        (R.machine.initialConfig (encA a))).2.tapes.state = none ∧
      (oracleExecTrace R.machine g (List.replicate (R.stepBound a) false)
        (R.machine.initialConfig (encA a))).2.tapes.output =
        [MultiTapeTM.indicator A a] :=
    let hrep := replayConfig_oracleReplies_eq_oracleExecTrace_replicate_false
      R.machine g (R.stepBound a) (encA a)
    ⟨hrep.1.symm.trans (R.halts_and_decides a).1, hrep.2.symm.trans (R.halts_and_decides a).2⟩
  refine simulate_oracle_reduction_core hμ_pt hδ_lt hδ'_nn hB_yes hB_no
    R.machine true target R.stepBound_le ?_ ?_ ?_
  · intro a coins hdet
    dsimp only
    intro hhalt hout
    have hrep : coins = List.replicate coins.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, hdet rfl⟩
    rw [hrep] at hhalt hout
    have heq := (oracleExecTrace_replicate_of_halted R.machine g
      coins.length (R.stepBound a) (R.machine.initialConfig (encA a)) (hhalt_det a).1).2 hhalt
    rw [heq, (hhalt_det a).2] at hout
    exact List.singleton_inj.mp hout
  · intro a coins q hdet hq
    rw [List.eq_replicate_iff.mpr ⟨rfl, hdet rfl⟩,
      oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom] at hq
    have hpre := (oracleExecTrace_replicate_of_halted R.machine g
      coins.length (R.stepBound a) (R.machine.initialConfig (encA a)) (hhalt_det a).1).1
    obtain ⟨pair, hp_mem, rfl⟩ := List.mem_map.mp hq
    obtain ⟨e, he_mem, he_eq⟩ := List.mem_filterMap.mp hp_mem
    have hmem_log : pair ∈ oracleQueryLog R.machine g (List.replicate (R.stepBound a) false)
        (encA a) := by
      rw [oracleQueryLog, ← oracleExecTrace_filterMap_eq_oracleQueryLogFrom]
      exact List.mem_filterMap.mpr ⟨e, hpre.subset he_mem, he_eq⟩
    rw [oracleQueryLog_replicate_false] at hmem_log
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hmem_log
    dsimp only at hi_eq
    split_ifs at hi_eq with hq_isSome
    rw [← congrArg Prod.fst (Option.some.inj hi_eq)]
    exact R.queries_valid a i (List.mem_range.mp hi_mem) hq_isSome
  · intro a ha
    refine ⟨List.replicate (R.stepBound a) false, by simp,
      fun _ b hb => List.eq_of_mem_replicate hb, (hhalt_det a).1,
      by rw [(hhalt_det a).2, ha], ?_⟩
    rw [sum_oracleQueryLog_replicate_false]
    exact R.aggregate_cost_le a

open Classical in
private theorem simulate_zeroErrorFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : ZeroErrorFineGrainedOracleReduction A encA μA B encB T_B δ) (target : Bool) :
    NondetDecidableInExpTime {a | MultiTapeTM.indicator A a = target} encA μA δ' := by
  have := R.finite_state
  refine simulate_oracle_reduction_core hμ_pt hδ_lt hδ'_nn hB_yes hB_no
    R.machine false target R.stepBound_le ?_
    (fun a coins q _ hq => R.queries_valid_all a coins q hq) ?_
  · intro a coins _
    dsimp only
    intro hhalt hout
    rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins] at hhalt hout
    rw [R.zero_error_sound a coins hhalt] at hout
    exact List.singleton_inj.mp hout
  · intro a ha
    obtain ⟨coins, hlen, hhalt, hagg⟩ := R.exists_good_coins a
    exact ⟨coins, hlen, fun h => False.elim (Bool.false_ne_true h),
      by rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins]; exact hhalt,
      by rw [oracleExecTrace_snd_eq_interpret_runConfigFromCoins,
        R.zero_error_sound a coins hhalt, ha], hagg⟩

/-- **Unconditional constructive `NTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Lemma 2, "Fine-grained
reductions transfer savings for `(N ∩ coN)TIME`", used in Theorem 2): if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`, then
`A` is in `NondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the constructive `NTIME` half of Lemma 2 directly on native
multi-tape Turing machines (`MultiTapeTM`/`MultiTapePTM`) for a single exponential-rate reduction
`δ → δ'` (given a polynomial-time unary parameter `μA`) rather than general RAM time bounds
`(T_1, T_2)`, with zero polynomial blowup in the step or aggregate query budget. -/
theorem nondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    NondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = true} = A := by ext a; simp [MultiTapeTM.indicator]
  exact hset ▸ simulate_fineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn hB_yes hB_no R true

/-- **Unconditional constructive `coNTIME` simulation of adaptive deterministic fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, Lemma 2, "Fine-grained
reductions transfer savings for `(N ∩ coN)TIME`", used in Theorem 2): if `A` has an adaptive
deterministic fine-grained Turing reduction to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ`, then
`A` is in `CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the constructive `coNTIME` half of Lemma 2 directly on native
multi-tape Turing machines (`MultiTapeTM`/`MultiTapePTM`) for a single exponential-rate reduction
`δ → δ'` (given a polynomial-time unary parameter `μA`) rather than general RAM time bounds
`(T_1, T_2)`, with zero polynomial blowup in the step or aggregate query budget. -/
theorem coNondetDecidableInExpTime_of_fineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : FineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = false} = Aᶜ := by ext a; simp [MultiTapeTM.indicator]
  change NondetDecidableInExpTime Aᶜ encA μA δ'
  exact hset ▸ simulate_fineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn hB_yes hB_no R false

/-- **Unconditional constructive `NTIME` simulation of adaptive zero-error fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, zero-error extension
of Lemma 2 underlying Theorem 3): if `A` has an adaptive zero-error fine-grained Turing reduction
to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ` (with one good halting coin sequence per instance,
`ZeroErrorFineGrainedOracleReduction.exists_good_coins`), then `A` is in `NondetDecidableInExpTime`
at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the zero-error `NTIME` transfer on native `MultiTapeTM` /
`MultiTapePTM` for a single exponential-rate reduction `δ → δ'` (given a polynomial-time unary
parameter `μA`), using the strictly weaker single-good-run hypothesis `exists_good_coins` in place
of an expected-time Las Vegas bound on RAMs. -/
theorem nondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : ZeroErrorFineGrainedOracleReduction A encA μA B encB T_B δ) :
    NondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = true} = A := by ext a; simp [MultiTapeTM.indicator]
  exact hset ▸
    simulate_zeroErrorFineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn hB_yes hB_no R true

/-- **Unconditional constructive `coNTIME` simulation of adaptive zero-error fine-grained Turing
reductions** [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (ITCS 2016, zero-error extension
of Lemma 2 underlying Theorem 3): if `A` has an adaptive zero-error fine-grained Turing reduction
to `B ∈ NTIME(T_B) ∩ coNTIME(T_B)` at rate `δ` (with one good halting coin sequence per instance,
`ZeroErrorFineGrainedOracleReduction.exists_good_coins`), then `A` is in
`CoNondetDecidableInExpTime` at every rate `δ' > δ` (`0 ≤ δ'`).

**Formal differences.** Formalizes the zero-error `coNTIME` transfer on native `MultiTapeTM` /
`MultiTapePTM` for a single exponential-rate reduction `δ → δ'` (given a polynomial-time unary
parameter `μA`), using the strictly weaker single-good-run hypothesis `exists_good_coins` in place
of an expected-time Las Vegas bound on RAMs. -/
theorem coNondetDecidableInExpTime_of_zeroErrorFineGrainedOracleReduction {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {μA : α → ℕ} {T_B : β → ℝ} {δ δ' : ℝ}
    (hμ_pt : ComputableInPolyTime μA encA encUnary)
    (hδ_lt : δ < δ') (hδ'_nn : 0 ≤ δ')
    (hB_yes : NondetDecidableInTimeO B encB T_B) (hB_no : CoNondetDecidableInTimeO B encB T_B)
    (R : ZeroErrorFineGrainedOracleReduction A encA μA B encB T_B δ) :
    CoNondetDecidableInExpTime A encA μA δ' := by
  classical
  have hset : {a | MultiTapeTM.indicator A a = false} = Aᶜ := by ext a; simp [MultiTapeTM.indicator]
  change NondetDecidableInExpTime Aᶜ encA μA δ'
  exact hset ▸
    simulate_zeroErrorFineGrainedOracleReduction hμ_pt hδ_lt hδ'_nn hB_yes hB_no R false

end OracleTrace

end Cslib.Complexity

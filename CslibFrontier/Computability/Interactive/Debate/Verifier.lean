/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Debate.Sampling
public import CslibFrontier.Computability.Interactive.Debate.Machine
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Tactic.LinarithCast

/-!
# The verifier of Figure 1 as an oracle machine on the public record

`Debate.run` splits into a player phase and the verifier's part (`run_eq_bind`): `playersPhase`
runs the rounds between the two players and returns the public record, and `finish` is what the
verifier of [BrownCohenIrvingPiliouras2024, Figure 1] does with it. After an abort, `finish`
samples the disputed step after the bits written before the disputed round and compares the
mean with that round's claim (`verdict`), as `runFrom` does. Without an abort, it outputs the
last bit, `false` for the empty history. The players' private states stay inside the player phase.

`verifier` is the verifier's part as a function oracle program on the record encoded as a word
(`VerifierInput`, `encVerifierInput`), together with the numbers `N`, `r` and `d` of the protocol.
Producing the record is the protocol's work, not the verifier's. The word lays the record out by
columns: the bits of the completed rounds in one field, their claims and coins in another, and the
disputed round apart. With this layout the abort check's input is read off by projections, in time
linear in the word (`VerifierInput.abortInput`); the verifier then runs `abortCheck`, or outputs
the last bit. The word holds every round's two coins, paid for by its length, although the verifier
does not read them.
`evalWith_adapt_verifier` says that, read through `stepCodec`, it has the law of `finish`.

`exists_computesOracleInTimeAndQueriesOn_verifier` bounds its running time after an abort by a
constant times the length of the encoded record plus the bound of
`exists_computesOracleInTimeAndQueriesOn_abortCheck` at the extracted input, and otherwise by a
constant times the length alone. It makes at most `r` queries after an abort and none otherwise.
In the abort check's bound the summand `(r + 1) |bits|` is the cost of the prefix at each sample:
in the current prefix model each of the `r` samples writes the whole prefix as its query.
[BrownCohenIrvingPiliouras2024, Appendix D] charges the relevant coordinates and the samples
separately. This explicit clock for prefix machines is a step toward the verifier time of
[BrownCohenIrvingPiliouras2024, Theorem 6.2], not that bound; the gap is tracked in cslib-frontier
issue #7579.

## Main definitions

* `Record`, `playersPhase`, `finish`: the public record, the player phase and the verifier's part.
* `VerifierInput`, `encVerifierInput`, `Record.toInput`: the record and the protocol's numbers as a
  word.
* `verifier`: the verifier's part as a function oracle program.
* `runWithVerifier`: the player phase followed by `verifier`, read through `stepCodec`.

## Main results

* `run_eq_bind`: `run P A B = playersPhase P A B >>= finish P`, for all players.
* `evalWith_adapt_verifier`: the verifier has the law of `finish`.
* `exists_computesOracleInTimeAndQueriesOn_verifier`: its running time and queries.
* `completeness_figure1_runWithVerifier`,
  `soundness_figure1_runWithVerifier_of_lipschitzAt_stepLaw`,
  `soundness_figure1_runWithVerifier_of_lipschitzAt_run_prefixMachine`: the merged correctness
  theorems at `Params.figure1`, for the protocol run with this verifier.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, *Scalable AI safety via doubly-efficient debate*,
  Section 6 and Appendix D][BrownCohenIrvingPiliouras2024]
-/

public section

namespace Cslib.Interactive.Debate

open Cslib.Encoding Cslib.Probability
open OracleComp (sumHandler)
open ProbOracleComp (LipschitzAt)
open scoped NNReal

/-! ### The split of the protocol -/

/-- The public record of a debate when the players are done: the completed rounds, most recent
first, and after an abort the disputed round. -/
structure Record (N : ℕ) where
  /-- The rounds completed before the disputed round, or all of them without an abort. -/
  history : History N
  /-- The round after which the challenger aborted, if any. -/
  disputed : Option (Round N)

/-- The remaining `rounds` rounds of the player phase from the public history `history` and the
two private states, as in `runFrom`, returning the public record in place of the verdict. -/
@[expose] noncomputable def playersPhaseFrom (P : Params) (A : Proposer P.grid)
    (B : Challenger P.grid) :
    ℕ → History P.grid → A.State → B.State → ProbOracleComp StepSpec (Record P.grid)
  | 0, history, _, _ => pure ⟨history, none⟩
  | rounds + 1, history, stateA, stateB => do
    let (claim, stateA) ← (A.claim history).run stateA
    let coinA ← B.coin history claim
    let coinB ← A.coin history claim
    let round : Round P.grid := ⟨claim, coinA, coinB⟩
    let (stop, stateB) ← (B.abort history round).run stateB
    if stop then pure ⟨history, some round⟩
    else playersPhaseFrom P A B rounds (round :: history) stateA stateB

/-- The player phase of `run`: the rounds between the two players, ending in the public record. -/
@[expose] noncomputable def playersPhase (P : Params) (A : Proposer P.grid)
    (B : Challenger P.grid) : ProbOracleComp StepSpec (Record P.grid) :=
  playersPhaseFrom P A B P.rounds [] A.init B.init

/-- The verifier's part of `run` on the public record: after an abort, `verdict` on the bits
written before the disputed round and that round's claim; without one, the last bit, `false` for
the empty history. -/
@[expose] noncomputable def finish (P : Params) (record : Record P.grid) :
    ProbOracleComp StepSpec Bool :=
  match record.disputed with
  | some round => verdict P record.history.bits round.claim
  | none => pure (record.history.bits.headD false)

/-- **The split of the protocol from any point.** For all players, the remaining rounds of `run`
are the player phase followed by the verifier's part. -/
theorem runFrom_eq_bind (P : Params) (A : Proposer P.grid) (B : Challenger P.grid) (n : ℕ)
    (history : History P.grid) (stateA : A.State) (stateB : B.State) :
    runFrom P A B n history stateA stateB =
      playersPhaseFrom P A B n history stateA stateB >>= finish P := by
  induction n generalizing history stateA stateB with
  | zero => rfl
  | succ n ih =>
    simp only [runFrom, playersPhaseFrom, bind_assoc]
    congr 1; funext x; congr 1; funext coinA; congr 1; funext coinB; congr 1; funext y
    split
    · simp [finish]
    · exact ih _ _ _

/-- **The split of the protocol.** For all players, `run` is the player phase followed by the
verifier's part. -/
theorem run_eq_bind (P : Params) (A : Proposer P.grid) (B : Challenger P.grid) :
    run P A B = playersPhase P A B >>= finish P :=
  runFrom_eq_bind P A B P.rounds [] A.init B.init

/-! ### The record as a word -/

/-- A round of the public record as numbers, without its bit: the claim and the two coins. -/
structure RoundWord where
  /-- The claim, a number of grid points. -/
  claim : ℕ
  /-- The coin obtained from the independent copy of the challenger. -/
  coinA : ℕ
  /-- The coin obtained from the independent copy of the proposer. -/
  coinB : ℕ

/-- A round as the framed tuple of its three numbers in binary. -/
enc_structure encRoundWord : RoundWord where
  claim : encNat,
  coinA : encNat,
  coinB : encNat

/-- A round of the public record as numbers, without its bit. -/
@[expose] def Round.toWord {N : ℕ} (round : Round N) : RoundWord :=
  ⟨round.claim, round.coinA.val, round.coinB.val⟩

/-- The verifier's input: the grid size `N`, the sample count `r`, the tolerance parameter `d`
(the tolerance is `1 / (4 d)`), and the public record by columns: the bits of the completed rounds,
their claims and coins, and the disputed round. -/
structure VerifierInput where
  /-- The grid size `N`. -/
  grid : ℕ
  /-- The sample count `r`. -/
  samples : ℕ
  /-- The tolerance is `1 / (4 d)`. -/
  d : ℕ
  /-- The bits of the completed rounds, most recent first. -/
  bits : List Bool
  /-- The claims and coins of the completed rounds, most recent first. -/
  rounds : List RoundWord
  /-- The disputed round, if any. -/
  disputed : Option RoundWord

/-- The verifier's input as the framed tuple of the three numbers in binary, the bits, the list of
rounds and the optional disputed round. -/
enc_structure encVerifierInput : VerifierInput where
  grid : encNat,
  samples : encNat,
  d : encNat,
  bits : encBits,
  rounds : (encList encRoundWord),
  disputed : (Turing.MultiTapeTM.encSilentOption encRoundWord)

/-- The public record and the protocol's numbers as the verifier's input. Both columns of the
completed rounds are written from the same history, so they agree in length and order. -/
@[expose] def Record.toInput (P : Params) (d : ℕ) (record : Record P.grid) : VerifierInput :=
  ⟨P.grid, P.verifierSamples, d, record.history.bits, record.history.map Round.toWord,
    record.disputed.map Round.toWord⟩

/-- What the abort check needs, read off the verifier's input: the bits of the completed rounds,
the disputed claim (`0` without a disputed round), and the three numbers. -/
@[expose] def VerifierInput.abortInput (v : VerifierInput) : AbortCheckInput :=
  ⟨v.bits, v.disputed.elim 0 RoundWord.claim, v.grid, v.samples, v.d⟩

/-! ### The verifier -/

/-- **The verifier's part as a function oracle program.** After an abort, the abort check on the
extracted input; without one, the last bit, `false` for the empty history, with no query. The
verifier trusts the `bits` field: it does not compare the bits with the coins, nor the two columns
of the completed rounds with each other. The law theorem `evalWith_adapt_verifier` is for records
produced by `Record.toInput`. -/
def verifier (v : VerifierInput) : FunctionOracleComp Unit Bool :=
  if v.disputed.isSome then abortCheck v.abortInput
  else pure (v.bits.headD false)

/-- **The verifier computes the verifier's part.** Read through `stepCodec`, under the step law,
the verifier on the encoded record has the law of `finish`, when the tolerance is `1 / (4 d)` for a
positive `d` and the grid and the sample count are positive. -/
theorem evalWith_adapt_verifier (law : List Bool → PMF Bool) (P : Params) {d : ℕ} (hd : 0 < d)
    (htol : P.verifierTolerance = 1 / (4 * d)) (hN : 0 < P.grid) (hr : 0 < P.verifierSamples)
    (record : Record P.grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (stepCodec.adapt (verifier (record.toInput P d))) =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (finish P record) := by
  obtain ⟨history, disputed⟩ := record
  cases disputed with
  | none => simp [verifier, Record.toInput, finish, OracleCodec.adapt]
  | some round =>
    exact evalWith_adapt_abortCheck law P hd htol hN hr history.bits round.claim

section Time

open Turing.MultiTapeTM (ComputableInOWithOutput ComputableInDegree ComputableInTimeAndSpace)

/-- A total form of the abort check's input: after an abort it is `abortInput`; without an abort it
is the empty input, so that the time `ComputesOracleInTimeOn.condFalse` charges for its branch on
inputs where that branch is not taken is a constant. -/
private def verifierPrep (v : VerifierInput) : AbortCheckInput :=
  if v.disputed.isSome then ⟨v.bits, (v.disputed.getD ⟨0, 0, 0⟩).claim, v.grid, v.samples, v.d⟩
  else ⟨[], 0, 0, 0, 0⟩

/-- Whether the record has a disputed round, in time linear in the word. -/
private theorem verifierInput_disputed_isSome_inO :
    ComputableInOWithOutput (fun v : VerifierInput => v.disputed.isSome) encVerifierInput encBool
      (fun v => (encVerifierInput v).length) (fun v => (encVerifierInput v).length) :=
  ComputableInOWithOutput.of_linear
    ((ComputableInDegree.isSome encRoundWord).comp encVerifierInput_disputed_deg)

/-- The abort check's input is read off by projections, in time linear in the word. -/
private theorem verifierPrep_inO :
    ComputableInOWithOutput verifierPrep encVerifierInput encAbortCheckInput
    (fun v => (encVerifierInput v).length) (fun v => (encVerifierInput v).length) := by
  have hclaim := (ComputableInOWithOutput.of_linear
    (encRoundWord_claim_deg.comp ((ComputableInDegree.getD (⟨0, 0, 0⟩ : RoundWord)).comp
      encVerifierInput_disputed_deg)))
  have hyes := encAbortCheckInput_mk_inO encVerifierInput_bits_inO hclaim encVerifierInput_grid_inO
    encVerifierInput_samples_inO encVerifierInput_d_inO
  have hno :=
    ComputableInOWithOutput.const (encIn := encVerifierInput) (encMid := encAbortCheckInput)
    (⟨[], 0, 0, 0, 0⟩ : AbortCheckInput)
  have h := ComputableInOWithOutput.ite verifierInput_disputed_isSome_inO hyes hno
  refine h.mono 10 (fun v => ?_) (fun v => ?_) <;> split <;> omega

/-- The outer guard: a disputed round, or else the last bit; linear in the word. -/
private theorem verifierGuard_inO : ComputableInOWithOutput
    (fun v : VerifierInput => if v.disputed.isSome then true else v.bits.headD false)
    encVerifierInput encBool (fun v => (encVerifierInput v).length)
    (fun v => (encVerifierInput v).length) := by
  have hbits :
    ComputableInOWithOutput VerifierInput.bits encVerifierInput Turing.MultiTapeTM.encBits
      (fun v => (encVerifierInput v).length) (fun v => (encVerifierInput v).length) :=
    encVerifierInput_bits_inO
  have hhead := (ComputableInOWithOutput.of_linear (ComputableInDegree.headD (enc₁ := encBool)
    (enc := Turing.MultiTapeTM.encBits) false)).comp hbits
  have h :=
    ComputableInOWithOutput.ite verifierInput_disputed_isSome_inO
    (ComputableInOWithOutput.const true) hhead
  refine h.mono 10 (fun v => ?_) (fun v => ?_) <;> split <;> simp <;> omega

/-- After an abort the machine's input to the abort check is `abortInput`. -/
private theorem verifierPrep_of_isSome {v : VerifierInput} (h : v.disputed.isSome) :
    verifierPrep v = v.abortInput := by
  obtain ⟨g, r, d, b, rs, (_ | w)⟩ := v
  · simp at h
  · rfl

/-- The clock of the composed machine after an abort. -/
private theorem verifierClock_le (cg cd cp c₀ cn L B : ℕ) :
    4 * (cg * (L + 1)) + 2 * L + 4 * (2 * (4 * (cd * (L + 1)) + 2 * L +
      4 * (2 * (2 * (cp * (L + 1)) + c₀ * B + 4) + cn + 4) + 29) + cn + 4) + 29 ≤
      1000 * (cg + cd + cp + c₀ + cn + 1) * (L + 1 + B) := by
  nlinarith [Nat.zero_le (cg * B), Nat.zero_le (cd * B), Nat.zero_le (cp * B),
    Nat.zero_le (cn * B), Nat.zero_le (c₀ * L), Nat.zero_le (cn * L), Nat.zero_le B,
    Nat.zero_le L, Nat.zero_le (c₀ * B), Nat.zero_le (cg * L), Nat.zero_le (cd * L),
    Nat.zero_le (cp * L)]

/-- The clock of the composed machine without an abort, where the abort check runs on the empty
input. -/
private theorem verifierClock_le_of_le_two (cg cd cp c₀ cn L B : ℕ) (hB : B ≤ 2) :
    4 * (cg * (L + 1)) + 2 * L + 4 * (2 * (4 * (cd * (L + 1)) + 2 * L +
      4 * (2 * (2 * (cp * (L + 1)) + c₀ * B + 4) + cn + 4) + 29) + cn + 4) + 29 ≤
      1000 * (cg + cd + cp + c₀ + cn + 1) * (L + 1) := by
  have : c₀ * B ≤ c₀ * 2 := Nat.mul_le_mul_left _ hB
  nlinarith [Nat.zero_le (c₀ * L), Nat.zero_le (cn * L), Nat.zero_le L, Nat.zero_le (cg * L),
    Nat.zero_le (cd * L), Nat.zero_le (cp * L)]

end Time

/-- **The verifier's running time, and its queries.** One machine runs the verifier, after an
abort, within a constant times the length of the encoded input plus the bound of
`exists_computesOracleInTimeAndQueriesOn_abortCheck` at the extracted input,
`(r + 1) (|bits| + ℓ + 1) + (ℓ + 1) ^ 3`, where `|bits|` is the length of the `bits` field, the
number of completed rounds for a record, and `ℓ` the bit length of the abort check's four numbers;
without an abort, within a constant times the length alone. It makes at most `r` queries after an
abort and none otherwise. The length term pays for reading the record and extracting what each
branch needs. The summand `(r + 1) |bits|` is the cost of the prefix at each sample: in the current
prefix model each of the `r` samples writes the whole prefix as its query.
[BrownCohenIrvingPiliouras2024, Appendix D] charges the relevant coordinates and the samples
separately. A step toward the verifier time of [BrownCohenIrvingPiliouras2024, Theorem 6.2], not
that bound. -/
theorem exists_computesOracleInTimeAndQueriesOn_verifier : ∃ c,
    ComputesOracleInTimeAndQueriesOn encVerifierInput encBool
      (fun v => if v.disputed.isSome then
          c * ((encVerifierInput v).length + 1 +
            ((v.samples + 1) * (v.bits.length + v.abortInput.numLength + 1) +
              (v.abortInput.numLength + 1) ^ 3))
        else c * ((encVerifierInput v).length + 1))
      (fun v => if v.disputed.isSome then v.samples else 0) verifier := by
  obtain ⟨c₀, hA⟩ := exists_computesOracleInTimeAndQueriesOn_abortCheck
  obtain ⟨cp, hp, -⟩ := verifierPrep_inO
  obtain ⟨cd, hd, -⟩ := verifierInput_disputed_isSome_inO
  obtain ⟨cg, hg, -⟩ := verifierGuard_inO
  obtain ⟨cn, hn, -⟩ :=
    Turing.MultiTapeTM.ComputableInOWithOutput.not'
      (Turing.MultiTapeTM.ComputableInOWithOutput.id' (encMid := encBool))
  have hY := ComputesOracleInTimeOn.preprocess hA.1 hp
  have hnY := hY.map hn (tf' := fun _ => cn * 2) fun _ _ _ _ _ b _ => by
    cases b <;> simp
  have h1 := ComputesOracleInTimeOn.condFalse hd hnY
  have h2 := h1.map hn (tf' := fun _ => cn * 2) fun _ _ _ _ _ b _ => by
    cases b <;> simp
  have h3 := ComputesOracleInTimeOn.condFalse hg h2
  refine ⟨1000 * (cg + cd + cp + c₀ + cn * 2 + 1),
    ⟨(h3.congr fun v State oracle s => ?_).mono fun v => ?_, fun v => ?_⟩⟩
  · congr 1
    obtain ⟨g, r, d, b, rs, (_ | w)⟩ := v
    · cases b with
      | nil => simp [verifier]
      | cons x t => cases x <;> simp [verifier]
    · simp [verifier, verifierPrep_of_isSome, Functor.map_map]
  · dsimp only
    by_cases h : v.disputed.isSome
    · simp only [h, ite_true, verifierPrep_of_isSome h]
      exact verifierClock_le cg cd cp c₀ (cn * 2) _ _
    · have hprep : verifierPrep v = ⟨[], 0, 0, 0, 0⟩ := by simp [verifierPrep, h]
      simp only [h, Bool.false_eq_true, ite_false, hprep]
      exact verifierClock_le_of_le_two cg cd cp c₀ (cn * 2) _ _
        (by simp [AbortCheckInput.numLength])
  · by_cases h : v.disputed.isSome
    · simp only [verifier, h, ite_true]
      exact (hA.2 v.abortInput)
    · simp only [verifier, h]
      exact OracleComp.IsCostBounded.pure _ 0


/-! ### The protocol run with the verifier -/

/-- The protocol with the verifier's part run by `verifier`: the player phase, then the verifier
on the encoded record, read through `stepCodec`. -/
@[expose] noncomputable def runWithVerifier (P : Params) (d : ℕ) (A : Proposer P.grid)
    (B : Challenger P.grid) : ProbOracleComp StepSpec Bool :=
  playersPhase P A B >>= fun record => stepCodec.adapt (verifier (record.toInput P d))

/-- **The protocol run with the verifier has the law of `run`**, under the hypotheses of
`evalWith_adapt_verifier`. -/
theorem evalWith_runWithVerifier (law : List Bool → PMF Bool) (P : Params) {d : ℕ} (hd : 0 < d)
    (htol : P.verifierTolerance = 1 / (4 * d)) (hN : 0 < P.grid) (hr : 0 < P.verifierSamples)
    (A : Proposer P.grid) (B : Challenger P.grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (runWithVerifier P d A B) =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (run P A B) := by
  rw [run_eq_bind, runWithVerifier, OracleComp.evalWith_bind, OracleComp.evalWith_bind]
  congr 1
  funext record
  exact evalWith_adapt_verifier law P hd htol hN hr record

/-- With no round there is no abort: the protocol run with the verifier outputs `false`, as `run`
does, and no positivity is needed. -/
private theorem evalWith_runWithVerifier_of_rounds_eq_zero (law : List Bool → PMF Bool)
    (P : Params) (d : ℕ) (h : P.rounds = 0) (A : Proposer P.grid) (B : Challenger P.grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (runWithVerifier P d A B) =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (run P A B) := by
  rw [run_eq_bind, runWithVerifier, playersPhase, h]
  simp [playersPhaseFrom, finish, verifier, Record.toInput, OracleCodec.adapt, History.bits]

/-- At `Params.figure1 K T` with `d = ⌈150 K⌉`, the protocol run with the verifier has the law of
`run`, for every `T`. -/
private theorem evalWith_runWithVerifier_figure1 (law : List Bool → PMF Bool) {K : ℝ≥0}
    (hK : 0 < K) (T : ℕ) (A : Proposer (Params.figure1 K T).grid)
    (B : Challenger (Params.figure1 K T).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (runWithVerifier (Params.figure1 K T) ⌈150 * (K : ℝ)⌉₊ A B) =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (run (Params.figure1 K T) A B) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact evalWith_runWithVerifier_of_rounds_eq_zero law _ _ rfl A B
  have hd : 0 < ⌈150 * (K : ℝ)⌉₊ := Nat.ceil_pos.2 (by positivity)
  refine evalWith_runWithVerifier law _ hd rfl ?_ ?_ A B
  · exact Nat.ceil_pos.2 (mul_pos (by positivity) (Real.log_pos (by cast_linarith)))
  · exact Nat.ceil_pos.2 (mul_pos (by positivity) (Real.log_pos (by norm_num)))

/-- **Completeness with the verifier**, from `completeness_figure1_stepLaw`: at
`Params.figure1 K T` and `d = ⌈150 K⌉`, the honest proposer wins with probability at
least `3 / 5` against every challenger when the output is `true` with probability at least
`2 / 3`. -/
theorem completeness_figure1_runWithVerifier {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {law : List Bool → PMF Bool}
    (hyes : 2 / 3 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output T) true)
    (B : Challenger (Params.figure1 K T).grid) :
    3 / 5 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (runWithVerifier (Params.figure1 K T) ⌈150 * (K : ℝ)⌉₊ (honestProposer (Params.figure1 K T))
        B) true := by
  rw [evalWith_runWithVerifier_figure1 law hK T]
  exact completeness_figure1_stepLaw hK T hyes B

/-- **Soundness with the verifier**, from `soundness_figure1_of_lipschitzAt_stepLaw`: at
`Params.figure1 K T` and `d = ⌈150 K⌉`, against the honest challenger every proposer
wins with probability at most `2 / 5` when the output is `K`-Lipschitz in the step law and `true`
with probability at most `1 / 3`. -/
theorem soundness_figure1_runWithVerifier_of_lipschitzAt_stepLaw {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {law : List Bool → PMF Bool} (hL : LipschitzAt K law (output T))
    (hno : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output T) true ≤ 1 / 3)
    (A : Proposer (Params.figure1 K T).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (runWithVerifier (Params.figure1 K T) ⌈150 * (K : ℝ)⌉₊ A
        (honestChallenger (Params.figure1 K T))) true ≤ 2 / 5 := by
  rw [evalWith_runWithVerifier_figure1 law hK T]
  exact soundness_figure1_of_lipschitzAt_stepLaw hK T hL hno A

/-- **Soundness with the verifier for a prefix machine**, from
`soundness_figure1_of_lipschitzAt_run_prefixMachine`: for a machine whose every query encodes the
whole transcript, `K`-Lipschitz at its oracle in the sense of Definition 6.1 read non-strictly and
outputting `true` with probability at most `1 / 3`, against the honest challenger every proposer
wins with probability at most `2 / 5`, at `Params.figure1 K T` and `d = ⌈150 K⌉`. -/
theorem soundness_figure1_runWithVerifier_of_lipschitzAt_run_prefixMachine {Query : Type}
    {enc : List Bool → Query} (henc : Function.Injective enc) {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {O : Query → PMF Bool} (hL : LipschitzAt K O ((prefixMachine enc).run T))
    (hno : OracleComp.evalWith (sumHandler ProbComp.unifOracle O)
      ((prefixMachine enc).run T) true ≤ 1 / 3)
    (A : Proposer (Params.figure1 K T).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle ((prefixMachine enc).stepLaw O))
      (runWithVerifier (Params.figure1 K T) ⌈150 * (K : ℝ)⌉₊ A
        (honestChallenger (Params.figure1 K T))) true ≤ 2 / 5 := by
  rw [evalWith_runWithVerifier_figure1 _ hK T]
  exact soundness_figure1_of_lipschitzAt_run_prefixMachine henc hK T hL hno A

end Cslib.Interactive.Debate

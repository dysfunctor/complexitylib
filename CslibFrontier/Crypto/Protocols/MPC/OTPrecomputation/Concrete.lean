/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation.Family
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Crypto.Protocols.MPC.RandomOTConcrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security, World Perturbation, Composition, and Breaks for OT Precomputation

This module establishes the concrete-security theory, world-perturbation stability with exact
sharpness, hybrid composition, biased-world family bound, and protocol/correlation failure
separations for `OTPrecomputation`:

1. **Schedule budget, output error, and online-view unpredictability:**
   * `isCostBounded_otPrecompProtocol_run` and `isQueryBounded_run_otPrecompProtocol`:
     `otPrecompProtocol` executes `1` `randomOTSpec` oracle call, draws `0` private coins
     (`isCostBounded_otPrecompProtocol_run`), and closes against `randomOTWorld` within `2` uniform
     samples (reusing `evalWith_otPrecompProtocol_of_world` from `OTPrecomputation`).
   * `otPrecompOutputErrorGame` and `otPrecompOutputError_succWithin_of_oracleCloseTo`: exact `0`
     output error in `randomOTWorld` and `≤ δ n` output error in any `δ n`-`CloseTo` world.
   * `otPrecompChoiceGuess_succWithin`, `otPrecompChoiceCoordGuess_succWithin`, and
     `otPrecompPayloadCoordGuess_succWithin`: exact `2 ^ (-k n)`, `1 / 2`, and `(|R n|)⁻¹`
     `Game.SuccWithin` unpredictability bounds given the *full online protocol views* (extending
     `RandomOTConcrete` from offline oracle answers to online `d`, `u` transcripts).
2. **World perturbation, biased-choice Random-OT, and exact `1 * δ` sharpness:**
   * `otPrecomp_indistinguishableWithin_of_oracleCloseTo` and
     `otPrecomp_inputIndistinguishableWithin`: `δ n` security under any `δ n`-close world and
     `0`-error input privacy in `randomOTWorld`.
   * `biasedChoiceRandomOTWorld`: biased-choice Random-OT drawing coordinate `j₀`'s choice bit
     `b j₀` as `decide (idx.val < a)` from `Fin b` (probability `min a b / b` of `true`), `CloseTo`
     upper bound `|min a b / b - 1 / 2|` matching the tight advantage
     `advantage_otPrecomp_biasedChoice_eq` against `otPrecompChoiceMaskDistinguisher`, while
     preserving exact `0` output error (`otPrecompOutputError_succWithin_biasedChoice`).
3. **Hybrid composition and Random-OT / Chosen-OT equivalence (`Composition.Concrete`):**
   * `otPrecomp_compose_indistinguishableWithin_of_statistical`: `0`-loss composition over
     statistical Random-OT subprotocols.
   * `batchOTToRandomOTProtocol`, `batchOTToRandomOTSim`, and
     `perfectSemiHonestPrivate_batchOTToRandomOT`: exact converse reduction realizing
     `randomOTWorld` from `1` call to `batchOTWorld`, plus composed roundtrip stability under noisy
     `batchOTWorld` (`otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo`).
4. **Biased Random-OT `ProtocolFamily.SemiHonestWithin` bound (`OTPrecomputation.Family`):**
   * `otPrecompFamily_biasedChoice_semiHonestWithin`: combines `isPPT_otPrecompSim` (over
     `BitString (w n)`, from `OTPrecomputation.Family`) with
     `otPrecomp_indistinguishableWithin_biasedChoice` to yield exact
     `|min (a n) (b n) / b n - 1 / 2|` static semi-honest security over
     `biasedChoiceRandomOTWorld`.
5. **Concrete protocol and correlation breaks (`Game.IndistinguishableWithin` / `SuccWithin`):**
   * `otPrecompNoChoiceMaskProtocol` (`d = c`): universal `{0}` simulator impossibility strictly
     below `1 - ((2 : ℝ) ^ k n)⁻¹`.
   * `samePadRandomOTWorld` (`r j false = r j true`): universal `{1}` simulator impossibility
     strictly below `1 - ((Fintype.card (R n) : ℝ) ^ k n)⁻¹`.
   * `fixedChoiceRandomOTWorld` (`b = b₀`): universal `{0}` simulator impossibility strictly below
     `1 - ((2 : ℝ) ^ k n)⁻¹`.
   * `otPrecompNoSwapProtocol` (`u j bit = m j bit + r j bit`): correctness failure at coordinate
     `j₀` with probability at least `(1 - (Fintype.card (R n) : ℝ)⁻¹) / 2`.
   * `shiftedPadRandomOTWorld` (`rb j = Δ j + r j (b j)`): probability-`1` correctness collapse
     whenever `Δ n j₀ ≠ 0`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otPrecompOutputErrorGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceGuessGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceCoordGuessGame`,
  `Cslib.Crypto.Protocols.MPC.otPrecompPayloadCoordGuessGame`: online output-correctness and
  full-view unpredictability games.
* `Cslib.Crypto.Protocols.MPC.biasedChoiceRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceMaskDistinguisher`: biased-choice Random-OT world and
  tight `{0}` distinguisher.
* `Cslib.Crypto.Protocols.MPC.batchOTToRandomOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.batchOTToRandomOTSim`: chosen-OT-to-Random-OT converse protocol and
  4-coalition simulator.
* `Cslib.Crypto.Protocols.MPC.otPrecompNoChoiceMaskProtocol`,
  `Cslib.Crypto.Protocols.MPC.samePadRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.fixedChoiceRandomOTWorld`,
  `Cslib.Crypto.Protocols.MPC.otPrecompNoSwapProtocol`,
  `Cslib.Crypto.Protocols.MPC.shiftedPadRandomOTWorld`: broken protocols and compromised Random-OT
  worlds.

## Main results

* `Cslib.Crypto.Protocols.MPC.isCostBounded_otPrecompProtocol_run`,
  `Cslib.Crypto.Protocols.MPC.isQueryBounded_run_otPrecompProtocol`,
  `Cslib.Crypto.Protocols.MPC.otPrecompOutputError_succWithin_of_oracleCloseTo`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.otPrecompChoiceCoordGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.otPrecompPayloadCoordGuess_succWithin`.
* `Cslib.Crypto.Protocols.MPC.otPrecomp_indistinguishableWithin_of_oracleCloseTo`,
  `Cslib.Crypto.Protocols.MPC.otPrecomp_inputIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.closeTo_randomOTWorld_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecomp_indistinguishableWithin_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.otPrecompOutputError_succWithin_biasedChoice`,
  `Cslib.Crypto.Protocols.MPC.advantage_otPrecomp_biasedChoice_eq`.
* `Cslib.Crypto.Protocols.MPC.otPrecomp_compose_indistinguishableWithin_of_statistical`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_batchOTToRandomOT`,
  `Cslib.Crypto.Protocols.MPC.otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo`.
* `Cslib.Crypto.Protocols.MPC.otPrecompFamily_biasedChoice_semiHonestWithin`.
* `Cslib.Crypto.Protocols.MPC.not_otPrecompNoChoiceMask_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_samePad_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_fixedChoice_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.succProbability_otPrecompNoSwapOutputError_ge`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecompNoSwap_outputError_succWithin_of_lt`,
  `Cslib.Crypto.Protocols.MPC.succProbability_otPrecomp_shiftedPad_outputError_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_otPrecomp_shiftedPad_outputError_succWithin_of_lt`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Schedule budget, output correctness, and online-view unpredictability -/

section Core

/-- `otPrecompSchedule k R` performs exactly one offline oracle round (`randomOTSpec k R`). -/
@[simp] theorem oracleRounds_otPrecompSchedule (k : ℕ) (R : Type) :
    (otPrecompSchedule k R).oracleRounds = 1 := rfl

private theorem oracleCost_otPrecompSchedule (k : ℕ) (R : Type) (cost : Unit → ℕ) :
    (otPrecompSchedule k R).oracleCost cost = cost () := by
  simp [Schedule.oracleCost]

/-- `otPrecompProtocol k R` incurs `0` private-coin samples and `cost ()` oracle cost on every
input `x`. -/
theorem isCostBounded_otPrecompProtocol_run (k : ℕ) (R : Type) [AddGroup R]
    (coinCost : ℕ → ℕ) (cost : Unit → ℕ)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    OracleComp.IsCostBounded (Sum.elim coinCost fun r => cost r.1)
      ((otPrecompProtocol k R).run x) (cost ()) := by
  have hc : ∀ i : Fin 2,
      OracleComp.IsCostBounded coinCost ((otPrecompProtocol k R).sampleCoins i) 0 := fun i => by
    rw [otPrecompProtocol_sampleCoins]
    exact .pure _ 0
  have h := (otPrecompProtocol k R).isCostBounded_run coinCost hc x cost
  simpa only [oracleCost_otPrecompSchedule, MulZeroClass.mul_zero, zero_add] using h

/-- Closing `(otPrecompProtocol k R).run x` against `randomOTWorld k R` uses at most `2`
uniform-sampling draws (coming solely from the single offline `randomOTWorld` query). -/
theorem isQueryBounded_run_otPrecompProtocol (k : ℕ) (R : Type) [AddGroup R]
    [Fintype R] (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (ProbOracleComp.run ((otPrecompProtocol k R).run x)
      fun r => randomOTWorld k R r.1 r.2).IsQueryBounded 2 := by
  have : Nonempty R := ⟨0⟩
  have hpriv : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
      ((otPrecompProtocol k R).run x) 0 :=
    isCostBounded_otPrecompProtocol_run k R (fun _ => 1) (fun _ => 0) x
  have hq1 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      ((otPrecompProtocol k R).run x) 1 :=
    isCostBounded_otPrecompProtocol_run k R (fun _ => 0) (fun _ => 1) x
  exact isQueryBounded_run_randomOTWorld hpriv hq1

/-- Output-correctness failure game for `otPrecompProtocol`: succeeds iff the protocol outputs
differ from `batchOTAnswer (x n)`. -/
@[expose] noncomputable def otPrecompOutputErrorGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (_adv : Unit) (n : ℕ) : Game :=
  open scoped Classical in
  ((otPrecompProtocol (k n) (R n)).evalWith (W n) (x n)).map fun res =>
    decide (res.2 ≠ batchOTAnswer (x n))

/-- In the ideal `randomOTWorld`, `otPrecompOutputErrorGame` succeeds with probability `0`. -/
theorem succProbability_otPrecompOutputErrorGame_ideal (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) (n : ℕ) :
    Game.succProbability (otPrecompOutputErrorGame k R
      (fun m => randomOTWorld (k m) (R m)) x adv n) = 0 := by
  rw [Game.succProbability_eq_zero_iff, otPrecompOutputErrorGame, Probability.PMF.map_eq_pure_iff]
  intro res hres
  rw [decide_eq_false_iff_not, not_not]
  exact output_otPrecompProtocol_of_mem_support (k n) (R n) (x n) hres

/-- **Perturbed-world output-correctness bound (`Game.SuccWithin`)**: if `W n` is `δ n`-`CloseTo`
`randomOTWorld (k n) (R n)` on every query, `otPrecompOutputErrorGame` errs with probability at
most `δ n` (since `oracleRounds = 1`). -/
theorem otPrecompOutputError_succWithin_of_oracleCloseTo {Resource : Type*} (k : ℕ → ℕ)
    (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (otPrecompOutputErrorGame k R W x) Within (fun n _ => δ n) := by
  intro n _ adv _
  have heval : CloseTo ((otPrecompProtocol (k n) (R n)).evalWith (randomOTWorld (k n) (R n)) (x n))
      ((otPrecompProtocol (k n) (R n)).evalWith (W n) (x n)) (δ n : ℝ≥0∞) := by
    simpa [oracleRounds_otPrecompSchedule] using
      closeTo_evalWith_of_oracle (otPrecompProtocol (k n) (R n))
        (randomOTWorld (k n) (R n)) (W n) (δ n) (hclose n) (x n)
  have hgame : CloseTo
      (otPrecompOutputErrorGame k R (fun m => randomOTWorld (k m) (R m)) x adv n)
      (otPrecompOutputErrorGame k R W x adv n) (δ n : ℝ≥0∞) := by
    open scoped Classical in
    exact heval.map fun res => decide (res.2 ≠ batchOTAnswer (x n))
  have hadv := (Game.closeTo_iff_advantage_le).mp hgame
  rw [Game.advantage_comm] at hadv
  have hle := Game.succProbability_le_add_of_advantage_le hadv
  rwa [succProbability_otPrecompOutputErrorGame_ideal, zero_add] at hle

/-- Online-view choice guessing game against a corrupted sender (`{0}`): receiver draws a uniform
`Fin (k n) → Bool` choice string `c`, and the adversary `A n` receives party `0`'s full online
`PartyView` (`m, (), (r, d, ())`) and attempts to output `c`. -/
@[expose] noncomputable def otPrecompChoiceGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (m : ∀ n, Fin (k n) → Bool → R n)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool))
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun c =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases (m n) (fun _ => c))).bind fun res =>
      (ProbComp.eval (A n (res.1 0))).map fun c' => decide (c' = c)

/-- Single-coordinate online-view choice guessing game against a corrupted sender (`{0}`). -/
@[expose] noncomputable def otPrecompChoiceCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (m : ∀ n, Fin (k n) → Bool → R n)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n))) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool)
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun c =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases (m n) (fun _ => c))).bind fun res =>
      (ProbComp.eval (A n (res.1 0))).map fun b' => decide (b' = c (j n))

private theorem otPrecompSenderOnline_eq_ideal {k : ℕ} {R : Type} [AddGroup R] [Fintype R]
    {α : Type} (x : (i : Fin 2) → (batchOTSpec k R).Query () i)
    (f : PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 0 →
      PMF α) :
    ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind (fun res => f (res.1 0)) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun d => f (otPrecompView0 (x 0) r d) := by
  have hreal : ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind
        (fun res => f (res.1 0)) =
      ((otPrecompProtocol k R).realJoint (randomOTWorld k R) {0} x).bind
        fun res => f (res.1 ⟨0, Finset.mem_singleton_self 0⟩) := by
    dsimp only [Protocol.realJoint]
    rw [PMF.bind_map]
    rfl
  rw [hreal, ← perfectSemiHonestPrivate_otPrecomp k R {0} x, eval_idealJoint]
  simp only [otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
    batchOTFunctionality, Functionality.ofDeterministic, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    PMF.bind_bind, Finset.restrict]

private theorem succProbability_uniformChoice_senderOnline {k : ℕ} {R β : Type}
    [AddGroup R] [Fintype R] [Fintype β] [Nonempty β] [DecidableEq β]
    (m : Fin k → Bool → R) (proj : (Fin k → Bool) → β)
    (hproj : PMF.map proj (PMF.uniformOfFintype (Fin k → Bool)) = PMF.uniformOfFintype β)
    (A : PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit)
      (otPrecompSchedule k R) 0 → ProbComp β) :
    Game.succProbability ((PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
      ((otPrecompProtocol k R).evalWith (randomOTWorld k R) (Fin.cases m fun _ => c)).bind
        fun res => (ProbComp.eval (A (res.1 0))).map fun b' => decide (b' = proj c)) =
      (Fintype.card β : ℝ≥0)⁻¹ := by
  have h1 :
      ((PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
        ((otPrecompProtocol k R).evalWith (randomOTWorld k R) (Fin.cases m fun _ => c)).bind
          fun res => (ProbComp.eval (A (res.1 0))).map fun b' => decide (b' = proj c)) =
      (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun d =>
          (PMF.uniformOfFintype β).bind fun bit =>
            (ProbComp.eval (A (otPrecompView0 m r d))).map fun b' => decide (b' = bit) := by
    trans (PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
        (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype (Fin k → Bool)).bind fun d =>
            (ProbComp.eval (A (otPrecompView0 m r d))).map fun b' => decide (b' = proj c)
    · refine congrArg (PMF.bind _) (funext fun c => ?_)
      exact otPrecompSenderOnline_eq_ideal (Fin.cases m (fun _ => c))
        fun v => (ProbComp.eval (A v)).map fun b' => decide (b' = proj c)
    · trans (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype (Fin k → Bool)).bind fun d =>
            (PMF.uniformOfFintype (Fin k → Bool)).bind fun c =>
              (ProbComp.eval (A (otPrecompView0 m r d))).map fun b' => decide (b' = proj c)
      · pmf_swap
      · simp_rw [← hproj, PMF.bind_map]
        rfl
  rw [h1]
  refine Game.succProbability_bind_eq_of_support _ fun r _ =>
    Game.succProbability_bind_eq_of_support _ fun d _ => ?_
  simpa [PMF.pure_bind] using
    Game.succProbability_bind_uniformOfFintype_decide_eq (PMF.pure ())
      (fun _ : Unit => ProbComp.eval (A (otPrecompView0 m r d)))

/-- Under `randomOTWorld`, party `0`'s full online view `(m, r, d)` is uniform and independent of
`c`, so `otPrecompChoiceGuessGame` equals guessing a fresh uniform `Fin (k n) → Bool`. -/
theorem succProbability_otPrecompChoiceGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool))
    (n : ℕ) :
    Game.succProbability (otPrecompChoiceGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) A n) = ((2 : ℝ≥0) ^ k n)⁻¹ := by
  simpa [otPrecompChoiceGuessGame, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    succProbability_uniformChoice_senderOnline (m n) id (PMF.map_id _) (A n)

/-- **Concrete online-view choice unpredictability (`Game.SuccWithin`)**: every corrupted sender
given `(m, r, d)` guesses the uniform receiver choice `c` with probability at most `2 ^ (-k n)`
over arbitrary `{Resource, Within}`. -/
theorem otPrecompChoiceGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp (Fin (k n) → Bool)) → Prop) :
    Game.SuccWithin (otPrecompChoiceGuessGame k R m (fun l => randomOTWorld (k l) (R l)))
      Within (fun n _ => ((2 : ℝ≥0) ^ k n)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompChoiceGuessGame m A n)

/-- Exact single-coordinate choice guessing probability `1 / 2` from party `0`'s full online view
under `randomOTWorld`. -/
theorem succProbability_otPrecompChoiceCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool)
    (n : ℕ) :
    Game.succProbability (otPrecompChoiceCoordGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) j A n) = (1 / 2 : ℝ≥0) := by
  simpa [otPrecompChoiceCoordGuessGame, Fintype.card_bool, one_div] using
    succProbability_uniformChoice_senderOnline (m n) (fun c => c (j n))
      (Probability.PMF.uniformOfFintype_pi_map_eval (j n)) (A n)

/-- **Concrete single-coordinate online-view choice unpredictability (`Game.SuccWithin`)**: every
corrupted sender guesses `c (j n)` with probability at most `1 / 2`. -/
theorem otPrecompChoiceCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 0 → ProbComp Bool) → Prop) :
    Game.SuccWithin (otPrecompChoiceCoordGuessGame k R m
      (fun l => randomOTWorld (k l) (R l)) j) Within (fun _ _ => 1 / 2) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompChoiceCoordGuessGame m j A n)

/-- Online-view unselected-payload guessing game against a corrupted receiver (`{1}`): sender
draws uniform messages `m ← uniform (Fin (k n) → Bool → R n)`, and `A n` receives party `1`'s
full online `PartyView` (`c n, (), ((b, rb), u)`) and tries to predict `m (j n) (!(c n (j n)))`. -/
@[expose] noncomputable def otPrecompPayloadCoordGuessGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool)
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n))) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n))
    (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun m =>
    ((otPrecompProtocol (k n) (R n)).evalWith (W n)
      (Fin.cases m (fun _ => c n))).bind fun res =>
      (ProbComp.eval (A n (res.1 1))).map fun v' => decide (v' = m (j n) (!(c n (j n))))

private theorem otPrecompReceiverOnline_eq_ideal {k : ℕ} {R : Type} [AddGroup R] [Fintype R]
    {α : Type} (x : (i : Fin 2) → (batchOTSpec k R).Query () i)
    (f : PartyView ((batchOTSpec k R).Query ()) (fun _ => Unit) (otPrecompSchedule k R) 1 →
      PMF α) :
    ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind (fun res => f (res.1 1)) =
      (PMF.uniformOfFintype (Fin k → Bool)).bind fun b =>
        (PMF.uniformOfFintype (Fin k → R)).bind fun rb =>
          (PMF.uniformOfFintype (Fin k → R)).bind fun rnot =>
            f (otPrecompView1 (x 1) b rb fun i bit =>
              if bit = x 1 i then x 0 i (x 1 i) + rb i else rnot i) := by
  have hreal : ((otPrecompProtocol k R).evalWith (randomOTWorld k R) x).bind
        (fun res => f (res.1 1)) =
      ((otPrecompProtocol k R).realJoint (randomOTWorld k R) {1} x).bind
        fun res => f (res.1 ⟨1, Finset.mem_singleton_self 1⟩) := by
    dsimp only [Protocol.realJoint]
    rw [PMF.bind_map]
    rfl
  rw [hreal, ← perfectSemiHonestPrivate_otPrecomp k R {1} x, eval_idealJoint]
  simp only [otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
    batchOTFunctionality, Functionality.ofDeterministic, batchOTAnswer, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    PMF.bind_bind, Finset.restrict]
  rfl

/-- Under `randomOTWorld`, party `1`'s full online view `(c, (b, rb), u)` is completely independent
of the unselected sender messages `m j (!(c j))`, so every receiver guesses `m (j n) (!(c n (j n)))`
with exact probability `(|R n|)⁻¹`. -/
theorem succProbability_otPrecompPayloadCoordGuessGame {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool) (j : ∀ n, Fin (k n))
    (A : ∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n))
    (n : ℕ) :
    Game.succProbability (otPrecompPayloadCoordGuessGame k R c
      (fun l => randomOTWorld (k l) (R l)) j A n) = (Fintype.card (R n) : ℝ≥0)⁻¹ := by
  have : Nonempty (R n) := ⟨0⟩
  let e : ({p : Fin (k n) × Bool // p ≠ (j n, !(c n (j n)))} → R n) × R n ≃
      (Fin (k n) → Bool → R n) :=
    ((Equiv.prodComm _ _).trans (Equiv.funSplitAt (j n, !(c n (j n))) (R n)).symm).trans
      (Equiv.curry (Fin (k n)) Bool (R n))
  have heq : otPrecompPayloadCoordGuessGame k R c (fun l => randomOTWorld (k l) (R l)) j A n =
      (PMF.uniformOfFintype ({p : Fin (k n) × Bool // p ≠ (j n, !(c n (j n)))} → R n)).bind
        fun rest => (PMF.uniformOfFintype (R n)).bind fun val =>
          (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
              (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
                (ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
                  if bit = c n i then
                    rest ⟨(i, c n i), fun h => by
                      have := congrArg Prod.snd h
                      cases c n (j n) <;> simp_all⟩ + rb i
                  else rnot i))).map fun v' => decide (v' = val) := by
    have hrelabel : (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).map id =
        (PMF.uniformOfFintype ({p : Fin (k n) × Bool // p ≠ (j n, !(c n (j n)))} → R n)).bind
          fun rest => (PMF.uniformOfFintype (R n)).map fun val => e (rest, val) := by
      relabel_uniform e.symm
      exact (e.apply_symm_apply _).symm
    dsimp only [otPrecompPayloadCoordGuessGame]
    trans (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun m =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
          (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
            (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
              (ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
                if bit = c n i then m i (c n i) + rb i else rnot i))).map fun v' =>
                  decide (v' = m (j n) (!(c n (j n))))
    · exact congrArg (PMF.bind _) (funext fun m =>
        otPrecompReceiverOnline_eq_ideal (Fin.cases m fun _ => c n) fun v =>
          (ProbComp.eval (A n v)).map fun v' => decide (v' = m (j n) (!(c n (j n)))))
    rw [← PMF.map_id (PMF.uniformOfFintype (Fin (k n) → Bool → R n)), hrelabel, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun rest => congrArg (PMF.bind _) (funext fun val =>
      congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun rb =>
        congrArg (PMF.bind _) (funext fun rnot => ?_)))))
    have hval : e (rest, val) (j n) (!(c n (j n))) = val := by simp [e]
    have hsel : ∀ i, e (rest, val) i (c n i) =
        rest ⟨(i, c n i), fun h => by
          have := congrArg Prod.snd h
          cases c n (j n) <;> simp_all⟩ := fun i => by
      have hne : (i, c n i) ≠ (j n, !(c n (j n))) := fun h => by
        have := congrArg Prod.snd h
        cases c n (j n) <;> simp_all
      simp [e, hne]
    simp only [hval, hsel]
  rw [heq]
  refine Game.succProbability_bind_eq_of_support _ fun rest _ => ?_
  have hswap : ((PMF.uniformOfFintype (R n)).bind fun val =>
      (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
        (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
          (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
            (ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
              if bit = c n i then
                rest ⟨(i, c n i), fun h => by
                  have := congrArg Prod.snd h
                  cases c n (j n) <;> simp_all⟩ + rb i
              else rnot i))).map fun v' => decide (v' = val)) =
      (PMF.uniformOfFintype (Fin (k n) → Bool)).bind fun b =>
        (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rb =>
          (PMF.uniformOfFintype (Fin (k n) → R n)).bind fun rnot =>
            (PMF.uniformOfFintype (R n)).bind fun val =>
              (ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
                if bit = c n i then
                  rest ⟨(i, c n i), fun h => by
                    have := congrArg Prod.snd h
                    cases c n (j n) <;> simp_all⟩ + rb i
                else rnot i))).map fun v' => decide (v' = val) := by
    pmf_swap
  rw [hswap]
  refine Game.succProbability_bind_eq_of_support _ fun b _ =>
    Game.succProbability_bind_eq_of_support _ fun rb _ =>
      Game.succProbability_bind_eq_of_support _ fun rnot _ => ?_
  simpa [PMF.pure_bind] using Game.succProbability_bind_uniformOfFintype_decide_eq (PMF.pure ())
    (fun _ : Unit => ProbComp.eval (A n (otPrecompView1 (c n) b rb fun i bit =>
      if bit = c n i then
        rest ⟨(i, c n i), fun h => by
          have := congrArg Prod.snd h
          cases c n (j n) <;> simp_all⟩ + rb i
      else rnot i)))

/-- **Concrete online-view unselected-payload unpredictability (`Game.SuccWithin`)**: every
corrupted receiver given `(c, (b, rb), u)` guesses any unselected payload `m (j n) (!(c n (j n)))`
with probability at most `(|R n|)⁻¹` over arbitrary `{Resource, Within}`. -/
theorem otPrecompPayloadCoordGuess_succWithin {Resource : Type*} (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    (c : ∀ n, Fin (k n) → Bool) (j : ∀ n, Fin (k n))
    (Within : ℕ → Resource →
      (∀ n, PartyView ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n) (R n)) 1 → ProbComp (R n)) → Prop) :
    Game.SuccWithin (otPrecompPayloadCoordGuessGame k R c
      (fun l => randomOTWorld (k l) (R l)) j) Within
      (fun n _ => (Fintype.card (R n) : ℝ≥0)⁻¹) :=
  fun n _ A _ => le_of_eq (succProbability_otPrecompPayloadCoordGuessGame c j A n)

end Core

/-! ### 2. World perturbation, biased Random-OT, and exact `1 * δ` sharpness -/

section Perturbation

/-- **Perturbed Random-OT concrete privacy (`WorldPerturbation`)**: replacing `randomOTWorld` by
any `δ n`-`CloseTo` world `W n` preserves `otPrecompProtocol` security with additive error at most
`1 * δ n = δ n` across all four coalitions `I` and arbitrary `{Resource, Within}`. -/
theorem otPrecomp_indistinguishableWithin_of_oracleCloseTo {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (I : Finset (Fin 2)) (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (randomOTWorld (k n) (R n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) I
        (otPrecompSim (k n) (R n) I) (x n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n)) (W n) I (x n) (D n) n)
      Within (fun n _ => δ n) := by
  intro n _ D _
  have hadv := semiHonestAdvantage_le_add_mul_of_oracleCloseTo
    (otPrecompProtocol (k n) (R n)) (randomOTWorld (k n) (R n)) (W n)
    (batchOTFunctionality (k n) (R n)) I (otPrecompSim (k n) (R n) I) (x n) (D n) (hclose n)
  rw [(perfectSemiHonestPrivate_otPrecomp (k n) (R n)).semiHonestAdvantage_eq_zero,
    zero_add, oracleRounds_otPrecompSchedule, Nat.cast_one, one_mul] at hadv
  exact hadv

/-- Equal-coalition-input and equal-output input indistinguishability (`0`-error) for
`otPrecompProtocol` in `randomOTWorld`. -/
theorem otPrecomp_inputIndistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (I : Finset (Fin 2))
    (x₀ x₁ : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (hxI : ∀ n, I.restrict (x₀ n) = I.restrict (x₁ n))
    (hy : ∀ n, batchOTAnswer (x₀ n) = batchOTAnswer (x₁ n))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (randomOTWorld (k n) (R n)) I (x₀ n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (randomOTWorld (k n) (R n)) I (x₁ n) (D n) n)
      Within (fun _ _ => 0) := by
  intro n _ D _
  exact inputIndistinguishableWithin_of_perfectSemiHonestPrivate
    (perfectSemiHonestPrivate_otPrecomp (k n) (R n)) I
    (fun _ (_ : Unit) _ => True) (hxI n)
    (by simp [batchOTFunctionality, Functionality.ofDeterministic, hy n]) n () (D n) trivial

/-- Biased-choice Random-OT world in which coordinate `j₀`'s random choice bit `b j₀` is drawn
as `decide (idx.val < a)` from `Fin b` (equal to `true` with probability `min a b / b`), while all
other bits and all sender pads remain uniformly random. Matches `randomOTWorld k R` when
`a = 1, b = 2`. -/
@[expose] noncomputable def biasedChoiceRandomOTWorld (k : ℕ) (R : Type)
    [Fintype R] [Nonempty R] (j₀ : Fin k) (a b : ℕ) [NeZero b] :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let r ← ProbComp.uniform (Fin k → Bool → R)
  let bTail ← ProbComp.uniform ({j : Fin k // j ≠ j₀} → Bool)
  let idx ← ProbComp.uniform (Fin b)
  let bit : Bool := decide (idx.val < a)
  return randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail))

private theorem advantage_uniformBool_uniformFin_decide_lt (a b : ℕ) [NeZero b] :
    Game.advantage (PMF.uniformOfFintype Bool)
        ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b => decide (i.val < a)) =
      ⟨|((min a b : ℕ) : ℝ) / b - 1 / 2|, abs_nonneg _⟩ := by
  apply NNReal.coe_injective
  rw [Game.coe_advantage]
  have hfair : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.succProbability, ENNReal.toNNReal_ofNat]
  have hbias : (Game.succProbability ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b =>
      decide (i.val < a)) : ℝ) = ((min a b : ℕ) : ℝ) / b := by
    rw [Game.coe_succProbability, Probability.uniformFin_decide_lt, Nat.min_comm,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hfair, hbias, abs_sub_comm]
  rfl

/-- `CloseTo` upper bound `|((min a b : ℕ) : ℝ) / b - 1 / 2|` between `randomOTWorld k R` and
`biasedChoiceRandomOTWorld k R j₀ a b` (proved tight by `advantage_otPrecomp_biasedChoice_eq`). -/
theorem closeTo_randomOTWorld_biasedChoice (k : ℕ) (R : Type)
    [Fintype R] [Nonempty R] (j₀ : Fin k) (a b : ℕ) [NeZero b]
    (q : (s : Fin 2) → (randomOTSpec k R).Query () s) :
    CloseTo (ProbComp.eval (randomOTWorld k R () q))
      (ProbComp.eval (biasedChoiceRandomOTWorld k R j₀ a b () q))
      (ENNReal.ofReal |((min a b : ℕ) : ℝ) / b - 1 / 2|) := by
  have h1 : ProbComp.eval (randomOTWorld k R () q) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).map fun bTail =>
            randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail)) := by
    rw [eval_randomOTWorld, randomOTDist, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    trans (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
        (PMF.uniformOfFintype Bool).bind fun bit =>
          (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).map fun bTail =>
            randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail))
    · refine congrArg (PMF.bind _) (funext fun r => ?_)
      relabel_uniform ← (Equiv.funSplitAt j₀ Bool).symm
    · pmf_swap
  have h2 : ProbComp.eval (biasedChoiceRandomOTWorld k R j₀ a b () q) =
      ((PMF.uniformOfFintype (Fin b)).map fun i : Fin b => decide (i.val < a)).bind fun bit =>
        (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).map fun bTail =>
            randomOTAnswer r ((Equiv.funSplitAt j₀ Bool).symm (bit, bTail)) := by
    dsimp only [biasedChoiceRandomOTWorld]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    pmf_swap
  rw [h1, h2]
  refine CloseTo.bind_left ?_ _
  rw [Game.closeTo_iff_coe_advantage_le, advantage_uniformBool_uniformFin_decide_lt,
    ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)]
  rfl

/-- Unconditional concrete security of `otPrecompProtocol` over `biasedChoiceRandomOTWorld`:
distinguishing advantage is at most `|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|` across all
coalitions `I`, inputs `x`, and `{Resource, Within}`. -/
theorem otPrecomp_indistinguishableWithin_biasedChoice {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (I : Finset (Fin 2)) (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) I
        (otPrecompSim (k n) (R n) I) (x n) (D n) n)
      (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
        (biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) I (x n) (D n) n)
      Within (fun n _ => ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) := by
  refine otPrecomp_indistinguishableWithin_of_oracleCloseTo k R
    (fun n => biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) I x _
    (fun n op q => by
      have : Nonempty (R n) := ⟨0⟩
      obtain rfl := PUnit.ext op ()
      have hc := closeTo_randomOTWorld_biasedChoice (k n) (R n) (j₀ n) (a n) (b n) q
      rwa [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)] at hc)
    Within

/-- Biasing the offline random choice bit `b j₀` in `biasedChoiceRandomOTWorld` preserves exact
`0`-error online output correctness (`otPrecompOutputError_succWithin_biasedChoice`). -/
theorem otPrecompOutputError_succWithin_biasedChoice {Resource : Type*} (k : ℕ → ℕ)
    (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (otPrecompOutputErrorGame k R
      (fun n => biasedChoiceRandomOTWorld (k n) (R n) (j₀ n) (a n) (b n)) x)
      Within (fun _ _ => 0) := by
  intro n _ adv _
  have : Nonempty (R n) := ⟨0⟩
  refine le_of_eq ?_
  rw [Game.succProbability_eq_zero_iff, otPrecompOutputErrorGame,
    evalWith_otPrecompProtocol_of_world, Probability.PMF.map_eq_pure_iff]
  intro res hres
  supp_cases hres with ⟨ans, hans, rfl⟩
  simp only [biasedChoiceRandomOTWorld] at hans
  supp_cases hans with ⟨r, bTail, idx, rfl⟩
  open scoped Classical in rw [decide_eq_false_iff_not, not_not]
  funext i
  fin_cases i
  · rfl
  · exact otPrecompRecover_eq (x n 0) r (x n 1)
      ((Equiv.funSplitAt (j₀ n) Bool).symm (decide (idx.val < a n), bTail))

/-- Sender-coalition (`{0}`) online distinguisher reading the masked choice bit `d j₀` from party
`0`'s `otPrecompSchedule` view. -/
@[expose] def otPrecompChoiceMaskDistinguisher {k : ℕ} {R : Type} (j₀ : Fin k) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (dRecv rfl j₀)

/-- **Exact sharpness of `WorldPerturbation` (`1 * δ`)**: on `c = fun _ => false`, the single-bit
sender distinguisher `otPrecompChoiceMaskDistinguisher j₀` attains exact advantage
`|((min a b : ℕ) : ℝ) / b - 1 / 2|` against `otPrecompSim` in `biasedChoiceRandomOTWorld`. -/
theorem advantage_otPrecomp_biasedChoice_eq (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R] (j₀ : Fin k) (a b : ℕ) [NeZero b]
    (m : Fin k → Bool → R) :
    Game.advantage
      (jointIdealGame (batchOTFunctionality k R) {0} (otPrecompSim k R {0})
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0)
      (jointRealGame (otPrecompProtocol k R) (biasedChoiceRandomOTWorld k R j₀ a b) {0}
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0) =
      ⟨|((min a b : ℕ) : ℝ) / b - 1 / 2|, abs_nonneg _⟩ := by
  have : Nonempty R := ⟨0⟩
  have hideal :
      jointIdealGame (batchOTFunctionality k R) {0} (otPrecompSim k R {0})
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0 =
        PMF.uniformOfFintype Bool := by
    dsimp only [jointIdealGame]
    rw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
      PMF.pure_bind, otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm,
      otPrecompChoiceMaskDistinguisher, otPrecompView0, PMF.bind_const]
    exact Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin k => Bool) j₀
  have hreal :
      jointRealGame (otPrecompProtocol k R) (biasedChoiceRandomOTWorld k R j₀ a b) {0}
        (Fin.cases m fun _ _ => false) (otPrecompChoiceMaskDistinguisher j₀) 0 =
        ((PMF.uniformOfFintype (Fin b)).map fun idx : Fin b => decide (idx.val < a)) := by
    dsimp only [jointRealGame, Protocol.realJoint]
    rw [evalWith_otPrecompProtocol_of_world]
    dsimp only [biasedChoiceRandomOTWorld]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm,
      Prod.map, id_eq, Finset.restrict, otPrecompChoiceMaskDistinguisher, otPrecompView0,
      otPrecompMaskChoice, Round.deliverMessage, randomOTAnswer]
    trans (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun _ =>
        (PMF.uniformOfFintype ({j : Fin k // j ≠ j₀} → Bool)).bind fun _ =>
          (PMF.uniformOfFintype (Fin b)).bind fun a_3 => PMF.pure (decide (a_3.val < a))
    · refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun a_2 =>
        congrArg (PMF.bind _) (funext fun a_3 => congrArg PMF.pure ?_)))
      rw [show Fin.cases (motive := (batchOTSpec k R).Query ()) m (fun _ _ => false) 1 j₀ =
        false from rfl, Bool.false_xor]
      change ((Equiv.funSplitAt j₀ Bool).symm (decide (a_3.val < a), a_2) j₀) =
        decide (a_3.val < a)
      simp
    · simp only [PMF.bind_const]
      rfl
  rw [hideal, hreal, advantage_uniformBool_uniformFin_decide_lt]

end Perturbation

/-! ### 3. Hybrid composition and Random-OT / Chosen-OT equivalence -/

section Composition

/-- **Statistical composition for `otPrecompProtocol`**: substituting any subprotocol family
`Sub n` realizing `randomOTWorld (k n) (R n)` with uniform statistical error `≤ εSub n` yields
`Game.IndistinguishableWithin` advantage at most `εSub n` (since `oracleRounds = 1` and outer error
is `0`). -/
theorem otPrecomp_compose_indistinguishableWithin_of_statistical {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    {spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) ((randomOTSpec (k n) (R n)).Query ())
      (Coins₂ n) ((randomOTSpec (k n) (R n)).Answer ()))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) → CoalitionSimulator (sc₂ n)
      ((randomOTSpec (k n) (R n)).Query ()) (Coins₂ n)
      ((randomOTSpec (k n) (R n)).Answer ()) J)
    (I : Finset (Fin 2))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (εSub : ℕ → ℝ≥0)
    (hSub : ∀ n J q d,
      semiHonestAdvantage (Sub n) (W₂ n) (randomOTWorld (k n) (R n) ()) J (S₂ n J) q d ≤ εSub n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher
        (Schedule.compose (fun _ => sc₂ n) (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂ n) (fun _ => Unit)
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
        (fun n => otPrecompSim (k n) (R n)) (fun n _ => S₂ n) x)
      (composeRealGame (fun n => otPrecompProtocol (k n) (R n)) W₂ (fun n _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => εSub n) := by
  have hOuter : Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
        (fun n => otPrecompSim (k n) (R n) I) x)
      (composeOuterRealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => randomOTWorld (k n) (R n)) (fun _ => I) x)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
    fun n _ D _ =>
      (perfectSemiHonestPrivate_otPrecomp (k n) (R n)).semiHonestAdvantage_eq_zero I (x n) (D n)
        |>.le
  have hcomp := compose_indistinguishableWithin_of_outer_and_sub_le
    (fun n => otPrecompProtocol (k n) (R n)) (fun n => randomOTWorld (k n) (R n)) W₂
    (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
    (fun n => otPrecompSim (k n) (R n)) (fun n _ => Sub n) (fun n _ => S₂ n) x
    (fun (_ : ℕ) (_ : Unit) _ => True) Within (fun _ _ => 0) εSub hOuter
    (fun n _ J q d => hSub n J q d) (fun _ _ => ()) (fun _ _ _ _ => trivial)
  simpa only [zero_add, oracleRounds_otPrecompSchedule, Nat.cast_one, one_mul] using hcomp

/-- Converse schedule: one call to chosen-input `batchOTSpec k R` along `Function.Embedding.refl`
realizes `randomOTWorld k R`. -/
@[expose, reducible] def batchOTToRandomOTSchedule (k : ℕ) (R : Type) :
    Schedule 2 (batchOTSpec k R) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Private coins of `batchOTToRandomOTProtocol`: sender draws uniform `Fin k → Bool → R`, receiver
draws uniform `Fin k → Bool`. -/
@[expose, reducible] def batchOTToRandomOTCoins (k : ℕ) (R : Type) : Fin 2 → Type
  | ⟨0, _⟩ => Fin k → Bool → R
  | ⟨1, _⟩ => Fin k → Bool

/-- Converse protocol realizing `randomOTWorld k R` from one chosen-input `batchOTSpec k R` call. -/
noncomputable def batchOTToRandomOTProtocol (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    Protocol 2 (batchOTSpec k R) (batchOTToRandomOTSchedule k R)
      ((randomOTSpec k R).Query ()) (batchOTToRandomOTCoins k R)
      ((randomOTSpec k R).Answer ()) where
  sampleCoins i := match i with
    | ⟨0, _⟩ => ProbComp.uniform (Fin k → Bool → R)
    | ⟨1, _⟩ => ProbComp.uniform (Fin k → Bool)
  steps :=
    .oracle (fun s => match s with
        | ⟨0, _⟩ => fun (_, c) => c
        | ⟨1, _⟩ => fun (_, c) => c) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun ((_, r), _) => r
      | ⟨1, _⟩ => fun ((_, b), oracleRecv) => (b, oracleRecv 1 rfl)

/-- Exact 4-coalition static simulator for `batchOTToRandomOTProtocol k R`: copies the party's
portion of the `randomOTSpec k R` output directly into its private coins and oracle receipt. -/
@[expose] def batchOTToRandomOTSim (k : ℕ) (R : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (batchOTToRandomOTSchedule k R)
      ((randomOTSpec k R).Query ()) (batchOTToRandomOTCoins k R)
      ((randomOTSpec k R).Answer ()) I :=
  fun xI yI => pure fun i => match i with
    | ⟨⟨0, _⟩, h0⟩ =>
      { input := xI ⟨0, h0⟩
        coins := yI ⟨0, h0⟩
        received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 0 (), ()) }
    | ⟨⟨1, _⟩, h1⟩ =>
      { input := xI ⟨1, h1⟩
        coins := (yI ⟨1, h1⟩).1
        received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 1
          (yI ⟨1, h1⟩).2, ()) }

/-- `batchOTToRandomOTProtocol k R` realizes `randomOTWorld k R` with `0`-error perfect semi-honest
privacy across all four static coalitions `I` in `batchOTWorld k R`. -/
theorem perfectSemiHonestPrivate_batchOTToRandomOT (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    PerfectSemiHonestPrivate (batchOTToRandomOTProtocol k R) (batchOTWorld k R)
      (randomOTWorld k R ()) (batchOTToRandomOTSim k R) := by
  have heval : ∀ x,
      (batchOTToRandomOTProtocol k R).evalWith (batchOTWorld k R) x =
        (randomOTDist k R).map fun ans =>
          ((fun i => match i with
            | ⟨0, _⟩ =>
              ({ input := x 0
                 coins := ans 0
                 received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 0 (),
                   ()) } : PartyView ((randomOTSpec k R).Query ()) (batchOTToRandomOTCoins k R)
                   (batchOTToRandomOTSchedule k R) 0)
            | ⟨1, _⟩ =>
              ({ input := x 1
                 coins := (ans 1).1
                 received := (Round.receivedOracleRefl (spec := batchOTSpec k R) (op := ()) 1
                   (ans 1).2, ()) } : PartyView ((randomOTSpec k R).Query ())
                   (batchOTToRandomOTCoins k R) (batchOTToRandomOTSchedule k R) 1)),
           ans) := fun x => by
    rw [Protocol.evalWith_eq]
    have hpi : ProbComp.eval (OracleComp.pi (batchOTToRandomOTProtocol k R).sampleCoins) =
        (PMF.uniformOfFintype (Fin k → Bool → R)).bind fun r =>
          (PMF.uniformOfFintype (Fin k → Bool)).map fun b =>
            fun i : Fin 2 => match i with | ⟨0, _⟩ => r | ⟨1, _⟩ => b := by
      rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
      have h0 : (batchOTToRandomOTProtocol k R).sampleCoins 0 =
          ProbComp.uniform (Fin k → Bool → R) := rfl
      have h1 : (batchOTToRandomOTProtocol k R).sampleCoins (Fin.succ 0) =
          ProbComp.uniform (Fin k → Bool) := rfl
      rw [h0, h1]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm]
      erw [ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      erw [ProbComp.eval_uniform]
      refine congrArg (fun x => PMF.map x (PMF.uniformOfFintype (Fin k → Bool))) ?_
      funext b i
      rcases i with ⟨_ | _ | v, hv⟩ <;> [rfl; rfl; omega]
    rw [hpi, PMF.bind_bind, randomOTDist, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.bind_map, batchOTToRandomOTProtocol, Steps.evalWith_oracle,
      Steps.evalWith_done, batchOTWorld, ProbComp.eval_pure, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun b =>
      congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))))
    · fin_cases i <;> refine PartyView.ext rfl rfl ?_ <;>
        exact Prod.ext (Round.deliverOracle_refl_eq (spec := batchOTSpec k R) (op := ()) _ _) rfl
    · fin_cases i <;> rfl
  intro I x
  rw [eval_idealJoint, eval_randomOTWorld, Protocol.realJoint, heval, PMF.map_comp]
  simp only [batchOTToRandomOTSim, ProbComp.eval_pure, PMF.pure_map]
  rw [← PMF.bind_pure_comp _ (randomOTDist k R)]
  exact congrArg (PMF.bind (randomOTDist k R)) (funext fun ans =>
    congrArg PMF.pure (Prod.ext (funext fun ⟨v, hv⟩ => by fin_cases v <;> rfl) rfl))

/-- Roundtrip stability of `otPrecompProtocol` composed with `batchOTToRandomOTProtocol` under any
`δ n`-close perturbation `W₂ n` of `batchOTWorld (k n) (R n)`: total advantage is at most `δ n`. -/
theorem otPrecompViaBatchOT_indistinguishableWithin_of_oracleCloseTo {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (W₂ : ∀ n, MultiOracleWorld (batchOTSpec (k n) (R n)))
    (I : Finset (Fin 2))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (batchOTWorld (k n) (R n) op q))
      (ProbComp.eval (W₂ n op q)) (δ n : ℝ≥0∞))
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher
        (Schedule.compose (fun _ => batchOTToRandomOTSchedule (k n) (R n))
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Query ())
        (Schedule.ComposedCoins (fun _ => batchOTToRandomOTCoins (k n) (R n)) (fun _ => Unit)
          (otPrecompSchedule (k n) (R n)))
        ((batchOTSpec (k n) (R n)).Answer ()) I) → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => otPrecompProtocol (k n) (R n))
        (fun n => batchOTFunctionality (k n) (R n)) (fun _ => I)
        (fun n => otPrecompSim (k n) (R n)) (fun n _ => batchOTToRandomOTSim (k n) (R n)) x)
      (composeRealGame (fun n => otPrecompProtocol (k n) (R n)) W₂
        (fun n _ => haveI : Nonempty (R n) := ⟨0⟩; batchOTToRandomOTProtocol (k n) (R n))
        (fun _ => I) x)
      Within (fun n _ => δ n) := by
  refine otPrecomp_compose_indistinguishableWithin_of_statistical k R W₂
    (fun n => haveI : Nonempty (R n) := ⟨0⟩; batchOTToRandomOTProtocol (k n) (R n))
    (fun n => batchOTToRandomOTSim (k n) (R n)) I x δ (fun n J q d => ?_) Within
  have : Nonempty (R n) := ⟨0⟩
  have hadv := semiHonestAdvantage_le_add_mul_of_oracleCloseTo
    (batchOTToRandomOTProtocol (k n) (R n)) (batchOTWorld (k n) (R n)) (W₂ n)
    (randomOTWorld (k n) (R n) ()) J (batchOTToRandomOTSim (k n) (R n) J) q d (hclose n)
  rw [(perfectSemiHonestPrivate_batchOTToRandomOT (k n) (R n)).semiHonestAdvantage_eq_zero,
    zero_add] at hadv
  have hor : (batchOTToRandomOTSchedule (k n) (R n)).oracleRounds = 1 := rfl
  rwa [hor, Nat.cast_one, one_mul] at hadv

end Composition

/-! ### 4. Biased Random-OT `ProtocolFamily.SemiHonestWithin` bound -/

section Family

/-- **Concrete static `ProtocolFamily.SemiHonestWithin`** for `otPrecompFamily k w` over
`biasedChoiceRandomOTWorld`, combining `isPPT_otPrecompSim` (over `BitString (w n)`, from
`OTPrecomputation.Family`) with `otPrecomp_indistinguishableWithin_biasedChoice`. -/
theorem otPrecompFamily_biasedChoice_semiHonestWithin {Resource : Type*}
    (k w : ℕ → ℕ) (j₀ : ∀ n, Fin (k n)) (a b : ℕ → ℕ) [∀ n, NeZero (b n)]
    (setup : ℕ → PMF Unit) (I : Finset (Fin 2))
    (Within : ℕ → Resource → Environment (otPrecompFamily k w) I → Prop) :
    (otPrecompFamily k w).SemiHonestWithin
      (fun n _ => biasedChoiceRandomOTWorld (k n) (BitString (w n)) (j₀ n) (a n) (b n))
      (fun n _ => batchOTFunctionality (k n) (BitString (w n))) setup I
      (otPrecompEncoding k w) Within
      (fun n _ => ⟨|((min (a n) (b n) : ℕ) : ℝ) / b n - 1 / 2|, abs_nonneg _⟩) := by
  refine ⟨fun n _ => otPrecompSim (k n) (BitString (w n)) I, isPPT_otPrecompSim k w I,
    fun n _ Z _ => ?_⟩
  simp only [ProtocolFamily.realGame, ProtocolFamily.idealGame, PMF.monad_bind_eq_bind]
  peel_binds
  obtain rfl := PUnit.ext d ()
  rw [Game.advantage_comm]
  simpa only [jointIdealGame, jointRealGame, ProbComp.eval_bind] using
    otPrecomp_indistinguishableWithin_biasedChoice (fun _ => k n) (fun _ => BitString (w n))
      (fun _ => j₀ n) (fun _ => a n) (fun _ => b n) I (fun _ => c.inputs)
      (fun (_ : ℕ) (_ : Unit) _ => True) n () (fun _ => Z.guess n () c.state) trivial

end Family

/-! ### 5. Concrete protocol and correlation breaks (`IndistinguishableWithin` & `SuccWithin`) -/

section Breaks

private theorem advantage_extract_ge_one_sub_inv_card {α : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] {In Out : Fin 2 → Type} {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (P : Protocol 2 spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality 2 In Out) (I : Finset (Fin 2))
    (S : CoalitionSimulator sc In Coins Out I) (inp : α → (i : Fin 2) → In i)
    (extract : (((i : I) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)) → α)
    (simDist : PMF α)
    (hsim : ∀ a : α, ((ProbComp.eval (idealJoint f I S (inp a))).map extract) = simDist)
    (hreal : ∀ a : α, ((P.realJoint W I (inp a)).map extract) = PMF.pure a) :
    ∃ a₀ : α, (1 - (Fintype.card α : ℝ)⁻¹) ≤
      (Game.advantage
        (jointIdealGame f I S (inp a₀) (fun r => pure (decide (extract r = a₀))) 0)
        (jointRealGame P W I (inp a₀) (fun r => pure (decide (extract r = a₀))) 0) : ℝ) := by
  have hsum : ∑ a : α, (simDist a).toReal = 1 := Probability.PMF.sum_toReal simDist
  obtain ⟨a₀, ha₀⟩ : ∃ a : α, (simDist a).toReal ≤ (Fintype.card α : ℝ)⁻¹ := by
    by_contra hnot
    push Not at hnot
    have hgt : 1 < ∑ a : α, (simDist a).toReal := by
      calc (1 : ℝ)
          = ∑ _ : α, (Fintype.card α : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr Fintype.card_ne_zero)]
        _ < ∑ a : α, (simDist a).toReal :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hnot a
    linarith [hsum]
  refine ⟨a₀, ?_⟩
  have hrg : jointRealGame P W I (inp a₀) (fun r => pure (decide (extract r = a₀))) 0 =
      PMF.pure true := by
    dsimp only [jointRealGame]
    simp only [ProbComp.eval_pure]
    change (P.realJoint W I (inp a₀)).map ((fun x => decide (x = a₀)) ∘ extract) = _
    rw [← PMF.map_comp, hreal a₀]
    simp
  have hig : (jointIdealGame f I S (inp a₀) (fun r => pure (decide (extract r = a₀))) 0) true =
      simDist a₀ := by
    dsimp only [jointIdealGame]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    have hmap : (ProbComp.eval (idealJoint f I S (inp a₀))).map
        (fun r => decide (extract r = a₀)) = ((ProbComp.eval (idealJoint f I S (inp a₀))).map
        extract).map fun x => decide (x = a₀) := by
      rw [PMF.map_comp]
      rfl
    change ((ProbComp.eval (idealJoint f I S (inp a₀))).map
      (fun r => decide (extract r = a₀))) true = _
    rw [hmap, hsim a₀, Probability.PMF.map_decide_eq_apply_true]
  rw [Game.advantage_comm, hrg, Game.coe_advantage_pure_true_left, hig]
  exact sub_le_sub_left ha₀ 1

/-- Broken OT-precomputation variant in which party `1` sends its choice string `c` directly
in the clear (`d = c`) instead of masking it with `b`. -/
def otPrecompNoChoiceMaskProtocol (k : ℕ) (R : Type) [AddGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st₁ j => let ((c, _), _) := st₁; c j) <|
    .message (fun st₀ =>
      let (((m, _), r₀Recv), dRecv) := st₀
      otPrecompMaskPayload m (r₀Recv 0 rfl) (dRecv rfl)) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun _ => ()
      | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        otPrecompRecover (uRecv rfl) c (r₀Recv 1 rfl).2

/-- Distinguisher checking whether party `0`'s received choice-mask transcript equals `c`. -/
@[expose] def otPrecompSenderMaskEqDistinguisher {k : ℕ} {R : Type} (c : Fin k → Bool) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (decide (dRecv rfl = c))

private theorem not_otPrecompSender_indistinguishableWithin_of_extract {Resource : Type*}
    {k : ℕ → ℕ} {R : ℕ → Type}
    (P : ∀ n, Protocol 2 (randomOTSpec (k n) (R n)) (otPrecompSchedule (k n) (R n))
      ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit) ((batchOTSpec (k n) (R n)).Answer ()))
    (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (m : ∀ n, Fin (k n) → Bool → R n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (D : (Fin (k n₀) → Bool) → ∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
      ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
      ((batchOTSpec (k n) (R n)).Answer ()) {0})
    (extractV : ((i : ({0} : Finset (Fin 2))) →
        PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
          (otPrecompSchedule (k n₀) (R n₀)) i) → Fin (k n₀) → Bool)
    (hD : ∀ c, D c n₀ = fun r => pure (decide (extractV r.1 = c)))
    (hadm : ∀ c, Within n₀ r₀ (D c))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((2 : ℝ) ^ k n₀)⁻¹)
    (hreal : ∀ c, ((P n₀).realJoint (W n₀) {0}
        (fun i => match i with | ⟨0, _⟩ => m n₀ | ⟨1, _⟩ => c :
          (i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Query () i)).map (fun r => extractV r.1) =
        PMF.pure c) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}),
      ∀ c : Fin (k n₀) → Bool, Game.IndistinguishableWithin
        (fun D' n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0} (S n)
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D' n) n)
        (fun D' n => jointRealGame (P n) (W n) {0}
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D' n) n)
        Within ε := by
  rintro ⟨S, hS⟩
  let inp : (Fin (k n₀) → Bool) → (i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Query () i :=
    fun c i => match i with | ⟨0, _⟩ => m n₀ | ⟨1, _⟩ => c
  let simDist : PMF (Fin (k n₀) → Bool) :=
    (ProbComp.eval (S n₀ (({0} : Finset (Fin 2)).restrict (inp fun _ => false))
      (({0} : Finset (Fin 2)).restrict (batchOTAnswer (inp fun _ => false))))).map extractV
  obtain ⟨c₀, hc₀⟩ := advantage_extract_ge_one_sub_inv_card (P n₀) (W n₀)
    (batchOTFunctionality (k n₀) (R n₀)) {0} (S n₀) inp (fun r => extractV r.1) simDist
    (fun c => by
      have hin : ({0} : Finset (Fin 2)).restrict (inp c) =
          ({0} : Finset (Fin 2)).restrict (inp fun _ => false) := by
        ext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        rfl
      have hout : ({0} : Finset (Fin 2)).restrict (batchOTAnswer (inp c)) =
          ({0} : Finset (Fin 2)).restrict (batchOTAnswer (inp fun _ => false)) := by
        ext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        rfl
      rw [eval_idealJoint]
      simp only [simDist, batchOTFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
        PMF.pure_bind, hin, hout, PMF.map_comp]
      rfl)
    hreal
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hc₀
  have hadv := hS c₀ n₀ r₀ (D c₀) (hadm c₀)
  dsimp only at hadv
  rw [hD c₀] at hadv
  simp only [↓reduceDIte] at hadv
  have hq : (Fin.cases (m n₀) fun _ => c₀ :
      (i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Query () i) = inp c₀ :=
    funext fun i => by fin_cases i <;> rfl
  rw [hq] at hadv
  exact not_le_of_gt hε (hc₀.trans (NNReal.coe_le_coe.mpr hadv))

/-- **Omitting the choice mask breaks `{0}` security (`otPrecompNoChoiceMaskProtocol`)**: for every
simulator family `S`, no `Game.IndistinguishableWithin` bound holds uniformly over receiver choice
inputs `c` at error strictly below `1 - ((2 : ℝ) ^ k n₀)⁻¹` when `Within` admits
`otPrecompSenderMaskEqDistinguisher`. -/
theorem not_otPrecompNoChoiceMask_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ c : Fin (k n₀) → Bool, Within n₀ r₀ fun n =>
      otPrecompSenderMaskEqDistinguisher (if h : n = n₀ then h ▸ c else fun _ => false))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((2 : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}),
      ∀ c : Fin (k n₀) → Bool, Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0} (S n)
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        (fun D n => jointRealGame (otPrecompNoChoiceMaskProtocol (k n) (R n))
          (randomOTWorld (k n) (R n)) {0}
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        Within ε := by
  let extractV := fun (v : (i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n₀) (R n₀)) i) =>
    match (v ⟨0, Finset.mem_singleton_self 0⟩).received with | (_, dRecv, _) => dRecv rfl
  refine not_otPrecompSender_indistinguishableWithin_of_extract
    (fun n => otPrecompNoChoiceMaskProtocol (k n) (R n)) (fun n => randomOTWorld (k n) (R n)) m
    Within (fun c n =>
      otPrecompSenderMaskEqDistinguisher (if h : n = n₀ then h ▸ c else fun _ => false))
    extractV
    (fun c => by
      funext r
      simp [otPrecompSenderMaskEqDistinguisher, extractV])
    hadm hε fun c => ?_
  dsimp only [Protocol.realJoint, otPrecompNoChoiceMaskProtocol, extractV]
  rw [Protocol.evalWith_eq, ProbComp.eval_pi_pure, PMF.pure_bind, Steps.evalWith_oracle]
  simp only [Steps.evalWith_message, Steps.evalWith_done, PMF.map_bind, PMF.pure_map]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => rfl

/-- Compromised same-pad Random-OT world in which both branches of every coordinate receive the
exact same random pad `s j` (`r j false = r j true = s j`). -/
@[expose] noncomputable def samePadRandomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R] :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let s ← ProbComp.uniform (Fin k → R)
  let b ← ProbComp.uniform (Fin k → Bool)
  return randomOTAnswer (fun j _ => s j) b

/-- Receiver-coalition (`{1}`) distinguisher extracting the *unselected* payload vector
`fun j => u j (!(c j)) - rb j` at fixed choice `c` and testing equality with `u₀ : Fin k → R`. -/
@[expose] def otPrecompReceiverUnselectedEqDistinguisher {k : ℕ} {R : Type} [Sub R]
    [DecidableEq R] (c : Fin k → Bool) (u₀ : Fin k → R) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {1} :=
  fun (views, _) =>
    match (views ⟨1, Finset.mem_singleton_self 1⟩).received with
    | (oracleRecv, _, uRecv, _) =>
      match oracleRecv 1 rfl with
      | (_, rb) => pure (decide ((fun j => uRecv rfl j (!(c j)) - rb j) = u₀))

/-- **Compromised same-pad Random-OT (`samePadRandomOTWorld`) breaks `{1}` security**: no
simulator family `S` can achieve `Game.IndistinguishableWithin` error strictly below
`1 - ((Fintype.card (R n₀) : ℝ) ^ k n₀)⁻¹` when `Within` admits
`otPrecompReceiverUnselectedEqDistinguisher`. -/
theorem not_otPrecomp_samePad_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (R n)] (c : ∀ n, Fin (k n) → Bool) (mSel : ∀ n, Fin (k n) → R n)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {1}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ mUnsel : Fin (k n₀) → R n₀, Within n₀ r₀ fun n =>
      otPrecompReceiverUnselectedEqDistinguisher (c n)
        (if h : n = n₀ then h ▸ mUnsel else 0))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((Fintype.card (R n₀) : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {1}),
      ∀ mUnsel : Fin (k n₀) → R n₀,
        let mFun : ∀ n, Fin (k n) → Bool → R n := fun n j bit =>
          if bit = c n j then mSel n j
          else (if h : n = n₀ then h ▸ mUnsel else 0) j
        Game.IndistinguishableWithin
          (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {1} (S n)
            (Fin.cases (mFun n) fun _ => c n) (D n) n)
          (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
            (haveI : Nonempty (R n) := ⟨0⟩; samePadRandomOTWorld (k n) (R n)) {1}
            (Fin.cases (mFun n) fun _ => c n) (D n) n)
          Within ε := by
  rintro ⟨S, hS⟩
  have : Nonempty (R n₀) := ⟨0⟩
  let inp : (Fin (k n₀) → R n₀) → (i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Query () i :=
    fun mUnsel i => match i with
      | ⟨0, _⟩ => fun j bit => if bit = c n₀ j then mSel n₀ j else mUnsel j
      | ⟨1, _⟩ => c n₀
  let extract := fun
      (r : ((i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec (k n₀) (R n₀)).Query ())
        (fun _ => Unit) (otPrecompSchedule (k n₀) (R n₀)) i) ×
        ((i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Answer () i)) =>
    let (oracleRecv, _, uRecv, _) := (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received
    let (_, rb) := oracleRecv 1 rfl
    fun j => uRecv rfl j (!(c n₀ j)) - rb j
  let simDist : PMF (Fin (k n₀) → R n₀) :=
    (ProbComp.eval (S n₀ (({1} : Finset (Fin 2)).restrict (inp 0))
      (({1} : Finset (Fin 2)).restrict (batchOTAnswer (inp 0))))).map fun v =>
      let (oracleRecv, _, uRecv, _) := (v ⟨1, Finset.mem_singleton_self 1⟩).received
      let (_, rb) := oracleRecv 1 rfl
      fun j => uRecv rfl j (!(c n₀ j)) - rb j
  obtain ⟨u₀, hu₀⟩ := advantage_extract_ge_one_sub_inv_card
    (otPrecompProtocol (k n₀) (R n₀)) (samePadRandomOTWorld (k n₀) (R n₀))
    (batchOTFunctionality (k n₀) (R n₀)) {1} (S n₀) inp extract simDist
    (fun mUnsel => by
      have hin : ({1} : Finset (Fin 2)).restrict (inp mUnsel) =
          ({1} : Finset (Fin 2)).restrict (inp 0) := by
        ext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        rfl
      have hout : ({1} : Finset (Fin 2)).restrict (batchOTAnswer (inp mUnsel)) =
          ({1} : Finset (Fin 2)).restrict (batchOTAnswer (inp 0)) := by
        ext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        exact funext fun j => by simp [batchOTAnswer, inp]
      rw [eval_idealJoint]
      simp only [simDist, batchOTFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
        PMF.pure_bind, hin, hout, PMF.map_comp]
      rfl)
    (fun mUnsel => by
      dsimp only [Protocol.realJoint, extract, inp]
      rw [evalWith_otPrecompProtocol_of_world, PMF.map_comp]
      simp only [samePadRandomOTWorld, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
        Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ =>
          congrArg PMF.pure (funext fun j => ?_)
      have hnot : ((!c n₀ j) = c n₀ j) = False := by cases c n₀ j <;> decide
      dsimp only [Function.comp_def, Prod.map, Finset.restrict, otPrecompViews, otPrecompView1,
        otPrecompMaskPayload, otPrecompMaskChoice, randomOTAnswer, Round.deliverMessage,
        Round.receivedOracleRefl]
      simp only [hnot, ↓reduceIte]
      exact add_sub_cancel_right _ _)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hu₀
  have hadv := hS u₀ n₀ r₀ (fun n => otPrecompReceiverUnselectedEqDistinguisher (c n)
    (if h : n = n₀ then h ▸ u₀ else 0)) (hadm u₀)
  simp only [↓reduceDIte] at hadv
  have hq : (Fin.cases (fun j bit => if bit = c n₀ j then mSel n₀ j else u₀ j)
      fun _ => c n₀ : (i : Fin 2) → (batchOTSpec (k n₀) (R n₀)).Query () i) =
      inp u₀ := funext fun i => by fin_cases i <;> rfl
  rw [hq] at hadv
  exact not_le_of_gt hε (hu₀.trans (NNReal.coe_le_coe.mpr hadv))

/-- Compromised fixed-choice Random-OT world in which the receiver's offline choice vector is
fixed deterministically to `b₀ : Fin k → Bool`. -/
@[expose] noncomputable def fixedChoiceRandomOTWorld (k : ℕ) (R : Type) [Fintype R] [Nonempty R]
    (b₀ : Fin k → Bool) : MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  let r ← ProbComp.uniform (Fin k → Bool → R)
  return randomOTAnswer r b₀

/-- Sender-coalition (`{0}`) distinguisher extracting `d ^^ b₀` from party `0`'s view and testing
equality with `c : Fin k → Bool`. -/
@[expose] def otPrecompFixedChoiceExtractDistinguisher {k : ℕ} {R : Type}
    (b₀ c : Fin k → Bool) :
    JointDistinguisher (otPrecompSchedule k R) ((batchOTSpec k R).Query ())
      (fun _ => Unit) ((batchOTSpec k R).Answer ()) {0} :=
  fun (views, _) =>
    match (views ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => pure (decide ((fun j => dRecv rfl j ^^ b₀ j) = c))

/-- **Compromised fixed-choice Random-OT (`fixedChoiceRandomOTWorld`) breaks `{0}` security**: no
simulator family `S` can achieve error strictly below `1 - ((2 : ℝ) ^ k n₀)⁻¹` when `Within`
admits `otPrecompFixedChoiceExtractDistinguisher`. -/
theorem not_otPrecomp_fixedChoice_indistinguishableWithin {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (m : ∀ n, Fin (k n) → Bool → R n) (b₀ : ∀ n, Fin (k n) → Bool)
    (Within : ℕ → Resource →
      (∀ n, JointDistinguisher (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : ∀ c : Fin (k n₀) → Bool, Within n₀ r₀ fun n =>
      otPrecompFixedChoiceExtractDistinguisher (b₀ n)
        (if h : n = n₀ then h ▸ c else fun _ => false))
    (hε : (ε n₀ r₀ : ℝ) < 1 - ((2 : ℝ) ^ k n₀)⁻¹) :
    ¬ ∃ (S : ∀ n, CoalitionSimulator (otPrecompSchedule (k n) (R n))
        ((batchOTSpec (k n) (R n)).Query ()) (fun _ => Unit)
        ((batchOTSpec (k n) (R n)).Answer ()) {0}),
      ∀ c : Fin (k n₀) → Bool, Game.IndistinguishableWithin
        (fun D n => jointIdealGame (batchOTFunctionality (k n) (R n)) {0} (S n)
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        (fun D n => jointRealGame (otPrecompProtocol (k n) (R n))
          (haveI : Nonempty (R n) := ⟨0⟩; fixedChoiceRandomOTWorld (k n) (R n) (b₀ n)) {0}
          (Fin.cases (m n) fun _ => if h : n = n₀ then h ▸ c else fun _ => false) (D n) n)
        Within ε := by
  let extractV := fun (v : (i : ({0} : Finset (Fin 2))) →
      PartyView ((batchOTSpec (k n₀) (R n₀)).Query ()) (fun _ => Unit)
        (otPrecompSchedule (k n₀) (R n₀)) i) j =>
    match (v ⟨0, Finset.mem_singleton_self 0⟩).received with
    | (_, dRecv, _) => dRecv rfl j ^^ b₀ n₀ j
  refine not_otPrecompSender_indistinguishableWithin_of_extract
    (fun n => otPrecompProtocol (k n) (R n))
    (fun n => haveI : Nonempty (R n) := ⟨0⟩; fixedChoiceRandomOTWorld (k n) (R n) (b₀ n))
    m Within
    (fun c n => otPrecompFixedChoiceExtractDistinguisher (b₀ n)
      (if h : n = n₀ then h ▸ c else fun _ => false))
    extractV
    (fun c => by
      funext r
      simp [otPrecompFixedChoiceExtractDistinguisher, extractV])
    hadm hε fun c => ?_
  have : Nonempty (R n₀) := ⟨0⟩
  dsimp only [Protocol.realJoint, extractV]
  rw [evalWith_otPrecompProtocol_of_world, PMF.map_comp]
  simp only [fixedChoiceRandomOTWorld, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    congrArg PMF.pure (funext fun j => ?_)
  dsimp only [Function.comp_def, Prod.map, Finset.restrict, otPrecompViews, otPrecompView0,
    otPrecompMaskChoice, randomOTAnswer, Round.deliverMessage]
  change (c j ^^ b₀ n₀ j ^^ b₀ n₀ j) = c j
  cases c j <;> cases b₀ n₀ j <;> rfl

/-- Broken OT-precomputation variant in which the sender omits the `d` swap (`u j bit = m j bit +
r j bit` instead of `m j bit + r j (bit ^^ d j)`). -/
def otPrecompNoSwapProtocol (k : ℕ) (R : Type) [AddGroup R] :
    Protocol 2 (randomOTSpec k R) (otPrecompSchedule k R)
      ((batchOTSpec k R).Query ()) (fun _ => Unit) ((batchOTSpec k R).Answer ()) where
  sampleCoins _ := pure ()
  steps :=
    .oracle (fun _ _ => ()) <|
    .message (fun st₁ =>
      let ((c, _), r₀Recv) := st₁
      let (b, _) := r₀Recv 1 rfl
      otPrecompMaskChoice c b) <|
    .message (fun st₀ =>
      let (((m, _), r₀Recv), _) := st₀
      fun j bit => m j bit + (r₀Recv 0 rfl) j bit) <|
    .done fun i =>
      match i with
      | ⟨0, _⟩ => fun _ => ()
      | ⟨1, _⟩ => fun st₁ =>
        let ((((c, _), r₀Recv), _), uRecv) := st₁
        otPrecompRecover (uRecv rfl) c (r₀Recv 1 rfl).2

/-- Output-correctness failure game for `otPrecompNoSwapProtocol`. -/
@[expose] noncomputable def otPrecompNoSwapOutputErrorGame (k : ℕ → ℕ) (R : ℕ → Type)
    [∀ n, AddGroup (R n)] (W : ∀ n, MultiOracleWorld (randomOTSpec (k n) (R n)))
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (_adv : Unit) (n : ℕ) : Game :=
  open scoped Classical in
  ((otPrecompNoSwapProtocol (k n) (R n)).evalWith (W n) (x n)).map fun res =>
    decide (res.2 ≠ batchOTAnswer (x n))

private theorem succProbability_noSwapEvent (R : Type) [Fintype R] [Nonempty R]
    (c0 : Bool) :
    open scoped Classical in
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
      (PMF.uniformOfFintype R).bind fun rF => (PMF.uniformOfFintype R).map fun rT =>
        decide (bit = !c0) && decide (rF ≠ rT)) : ℝ) =
      (1 - (Fintype.card R : ℝ)⁻¹) / 2 := by
  classical
  have hsplit :
      ((PMF.uniformOfFintype Bool).bind fun bit => (PMF.uniformOfFintype R).bind fun rF =>
        (PMF.uniformOfFintype R).map fun rT => decide (bit = !c0) && decide (rF ≠ rT)) true =
      ((PMF.uniformOfFintype Bool).map fun bit => decide (bit = !c0)) true *
        ((PMF.uniformOfFintype R).bind fun rF =>
          (PMF.uniformOfFintype R).map fun rT => decide (rF ≠ rT)) true := by
    cases c0 <;> simp [PMF.bind_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum, mul_left_comm]
  let q : PMF Bool := (PMF.uniformOfFintype R).bind fun rF =>
    (PMF.uniformOfFintype R).map fun rT => decide (rF = rT)
  have hq : q true = (Fintype.card R : ℝ≥0∞)⁻¹ := by
    simpa [q, PMF.bind_map] using Probability.PMF.bind_apply_of_forall (PMF.uniformOfFintype R)
      fun rF => Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (α := R) rF
  have hpq : ((PMF.uniformOfFintype R).bind fun rF =>
      (PMF.uniformOfFintype R).map fun rT => decide (rF ≠ rT)) true = q false := by
    simp only [q, PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun rF => congrArg _ (tsum_congr fun rT => ?_)
    by_cases h : rF = rT <;> simp [h]
  have h1 : (((PMF.uniformOfFintype Bool).map fun bit => decide (bit = !c0)) true).toReal =
      1 / 2 := by
    rw [Probability.PMF.map_decide_eq_apply_true]
    simp [ENNReal.toReal_inv]
  have h2 : (((PMF.uniformOfFintype R).bind fun rF =>
      (PMF.uniformOfFintype R).map fun rT => decide (rF ≠ rT)) true).toReal =
      1 - (Fintype.card R : ℝ)⁻¹ := by
    rw [hpq, Probability.PMF.toReal_false_eq_one_sub, hq, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  rw [Game.coe_succProbability, hsplit, ENNReal.toReal_mul, h1, h2]
  ring

private theorem evalWith_otPrecompNoSwapProtocol {k : ℕ} {R : Type} [AddGroup R]
    [Fintype R] (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    (otPrecompNoSwapProtocol k R).evalWith (randomOTWorld k R) x =
      (randomOTDist k R).map fun ans =>
        (fun i => match i with
          | ⟨0, _⟩ => otPrecompView0 (x 0) (ans 0) (otPrecompMaskChoice (x 1) (ans 1).1)
          | ⟨1, _⟩ => otPrecompView1 (x 1) (ans 1).1 (ans 1).2
              (fun j bit => x 0 j bit + ans 0 j bit),
         fun i => match i with
          | ⟨0, _⟩ => ()
          | ⟨1, _⟩ => otPrecompRecover (fun j bit => x 0 j bit + ans 0 j bit)
              (x 1) (ans 1).2) := by
  have : Nonempty R := ⟨0⟩
  rw [Protocol.evalWith_eq]
  dsimp only [otPrecompNoSwapProtocol]
  rw [ProbComp.eval_pi_pure (fun _ => ()), PMF.pure_bind, Steps.evalWith_oracle,
    eval_randomOTWorld]
  simp only [Steps.evalWith_message, Steps.evalWith_done, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun ans => congrArg PMF.pure (Prod.ext ?_ ?_))
  · refine funext fun i => ?_
    fin_cases i <;> refine PartyView.ext rfl rfl ?_
    · exact Prod.ext (Round.deliverOracle_refl_eq (spec := randomOTSpec k R) (op := ())
          ans 0) (Prod.ext rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl))
    · exact Prod.ext (Round.deliverOracle_refl_eq (spec := randomOTSpec k R) (op := ())
          ans 1) (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (Prod.ext rfl rfl))
  · refine funext fun i => ?_
    fin_cases i <;> rfl

private theorem noSwapEvent_le_outputError {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    {n : ℕ} (j₀ : Fin (k n)) (adv : Unit) :
    open scoped Classical in
    (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
      (PMF.uniformOfFintype (R n)).bind fun rF =>
        (PMF.uniformOfFintype (R n)).map fun rT =>
          decide (bit = !(x n 1 j₀)) && decide (rF ≠ rT)) : ℝ) ≤
      (Game.succProbability (otPrecompNoSwapOutputErrorGame k R
        (fun m => randomOTWorld (k m) (R m)) x adv n) : ℝ) := by
  classical
  have : Nonempty (R n) := ⟨0⟩
  have hevent :
      ((PMF.uniformOfFintype Bool).bind fun bit => (PMF.uniformOfFintype (R n)).bind fun rF =>
        (PMF.uniformOfFintype (R n)).map fun rT =>
          decide (bit = !(x n 1 j₀)) && decide (rF ≠ rT)) =
      (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun r =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).map fun b =>
          decide (b j₀ = !(x n 1 j₀)) && decide (r j₀ false ≠ r j₀ true) := by
    have hr (bit : Bool) :
        ((PMF.uniformOfFintype (R n)).bind fun rF => (PMF.uniformOfFintype (R n)).map fun rT =>
          decide (bit = !(x n 1 j₀)) && decide (rF ≠ rT)) =
        (PMF.uniformOfFintype (Bool → R n)).map fun r₀ =>
          decide (bit = !(x n 1 j₀)) && decide (r₀ false ≠ r₀ true) := by
      simp only [← PMF.bind_pure_comp]
      exact (Probability.PMF.bind_uniformOfFintype_pi_pair (ι := Bool) (α := R n)
        (by decide : false ≠ true) (fun rF rT =>
          PMF.pure (decide (bit = !(x n 1 j₀)) && decide (rF ≠ rT)))).symm
    simp_rw [hr]
    rw [← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (k n) => Bool) j₀,
      ← Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (k n) => Bool → R n) j₀]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    pmf_swap
  have hsplit : otPrecompNoSwapOutputErrorGame k R (fun m => randomOTWorld (k m) (R m)) x adv n =
      (PMF.uniformOfFintype (Fin (k n) → Bool → R n)).bind fun r =>
        (PMF.uniformOfFintype (Fin (k n) → Bool)).map fun b =>
          decide ((fun j => (x n 0 j (x n 1 j) + r j (x n 1 j)) - r j (b j)) ≠
            fun j => x n 0 j (x n 1 j)) := by
    simp only [otPrecompNoSwapOutputErrorGame, evalWith_otPrecompNoSwapProtocol, randomOTDist,
      ← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, Function.comp_def, randomOTAnswer]
    refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun b =>
      congrArg PMF.pure ?_))
    rw [decide_eq_decide, ne_eq, ne_eq, not_iff_not, funext_iff, Fin.forall_fin_two]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  rw [Game.coe_succProbability, Game.coe_succProbability, hevent, hsplit]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Probability.PMF.bind_apply_mono_on_support _ _
    fun r _ => Probability.PMF.map_true_mono _ fun b _ hb => ?_)
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hb
  rw [decide_eq_true_iff]
  intro heq
  have hneq := congrFun heq j₀
  rw [add_sub_assoc, add_eq_left, sub_eq_zero, hb.1] at hneq
  cases hx : x n 1 j₀ <;> simp only [hx, Bool.not_false, Bool.not_true] at hneq <;>
    [exact hb.2 hneq; exact hb.2 hneq.symm]

/-- **Omitting the `d` swap breaks output correctness (`otPrecompNoSwapProtocol`)**: for every
coordinate `j₀ : Fin (k n)` and every input `x n`, `otPrecompNoSwapOutputErrorGame` succeeds with
probability at least `(1 - (Fintype.card (R n) : ℝ)⁻¹) / 2`. -/
theorem succProbability_otPrecompNoSwapOutputError_ge {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) {n : ℕ} (j₀ : Fin (k n)) :
    (1 - (Fintype.card (R n) : ℝ)⁻¹) / 2 ≤
      (Game.succProbability (otPrecompNoSwapOutputErrorGame k R
        (fun m => randomOTWorld (k m) (R m)) x adv n) : ℝ) := by
  have : Nonempty (R n) := ⟨0⟩
  exact (succProbability_noSwapEvent (R n) (x n 1 j₀)).ge.trans
    (noSwapEvent_le_outputError x j₀ adv)

/-- Refuting concrete output correctness of `otPrecompNoSwapProtocol` for any `Game.SuccWithin`
bound strictly below `(1 - (Fintype.card (R n₀) : ℝ)⁻¹) / 2`. -/
theorem not_otPrecompNoSwap_outputError_succWithin_of_lt {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (j₀ : Fin (k n₀))
    (hadm : Within n₀ r₀ ())
    (hε : (ε n₀ r₀ : ℝ) < (1 - (Fintype.card (R n₀) : ℝ)⁻¹) / 2) :
    ¬ Game.SuccWithin (otPrecompNoSwapOutputErrorGame k R
      (fun m => randomOTWorld (k m) (R m)) x) Within ε := fun hs =>
  not_le_of_gt hε <| (succProbability_otPrecompNoSwapOutputError_ge x () j₀).trans
    (NNReal.coe_le_coe.mpr (hs n₀ r₀ () hadm))

/-- Compromised shifted-pad Random-OT world delivering `Δ j + r j (b j)` to the receiver in
place of `r j (b j)`. -/
@[expose] noncomputable def shiftedPadRandomOTWorld (k : ℕ) (R : Type)
    [AddGroup R] [Fintype R] (Δ : Fin k → R) :
    MultiOracleWorld (randomOTSpec k R) := fun _ _ => do
  have : Nonempty R := ⟨0⟩
  let r ← ProbComp.uniform (Fin k → Bool → R)
  let b ← ProbComp.uniform (Fin k → Bool)
  return fun s => match s with
    | ⟨0, _⟩ => r
    | ⟨1, _⟩ => (b, fun j => Δ j + r j (b j))

/-- Under `shiftedPadRandomOTWorld`, whenever `Δ n j₀ ≠ 0`, `otPrecompOutputErrorGame`
succeeds with probability `1`. -/
theorem succProbability_otPrecomp_shiftedPad_outputError_eq_one {k : ℕ → ℕ} {R : ℕ → Type}
    [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (Δ : ∀ n, Fin (k n) → R n)
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (adv : Unit) {n : ℕ} (j₀ : Fin (k n)) (hne : Δ n j₀ ≠ 0) :
    Game.succProbability (otPrecompOutputErrorGame k R
      (fun m => shiftedPadRandomOTWorld (k m) (R m) (Δ m)) x adv n) = 1 := by
  have : Nonempty (R n) := ⟨0⟩
  rw [Game.succProbability_eq_one_iff, otPrecompOutputErrorGame,
    evalWith_otPrecompProtocol_of_world, PMF.map_comp]
  dsimp only [shiftedPadRandomOTWorld, Function.comp_def]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
    PMF.pure_map]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun b _ => ?_
  open scoped Classical in refine congrArg PMF.pure (decide_eq_true ?_)
  intro heq
  have hj := congrFun (congrFun heq 1) j₀
  change x n 0 j₀ (x n 1 j₀) + r j₀ (x n 1 j₀ ^^ (x n 1 j₀ ^^ b j₀)) -
      (Δ n j₀ + r j₀ (b j₀)) = x n 0 j₀ (x n 1 j₀) at hj
  have hxor : (x n 1 j₀ ^^ (x n 1 j₀ ^^ b j₀)) = b j₀ := by
    cases x n 1 j₀ <;> cases b j₀ <;> rfl
  rw [hxor, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_assoc (x n 0 j₀ (x n 1 j₀)),
    add_neg_cancel, add_zero, add_eq_left, neg_eq_zero] at hj
  exact hne hj

/-- Refuting concrete output correctness of `otPrecompProtocol` in `shiftedPadRandomOTWorld` for
any `Game.SuccWithin` bound `< 1` whenever `Δ n₀ j₀ ≠ 0`. -/
theorem not_otPrecomp_shiftedPad_outputError_succWithin_of_lt {Resource : Type*}
    (k : ℕ → ℕ) (R : ℕ → Type) [∀ n, AddGroup (R n)] [∀ n, Fintype (R n)]
    (Δ : ∀ n, Fin (k n) → R n)
    (x : ∀ n, (i : Fin 2) → (batchOTSpec (k n) (R n)).Query () i)
    (Within : ℕ → Resource → Unit → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource} (j₀ : Fin (k n₀))
    (hne : Δ n₀ j₀ ≠ 0) (hadm : Within n₀ r₀ ()) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (otPrecompOutputErrorGame k R
      (fun m => shiftedPadRandomOTWorld (k m) (R m) (Δ m)) x) Within ε := fun hs =>
  not_le_of_gt hε <|
    (succProbability_otPrecomp_shiftedPad_outputError_eq_one Δ x () j₀ hne) ▸ hs n₀ r₀ () hadm

end Breaks

end Cslib.Crypto.Protocols.MPC

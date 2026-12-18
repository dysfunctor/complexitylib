/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PushExecution
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PullAdvance
import CslibFrontier.Languages.Probabilistic.Iteration.Absorbing
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Fuel Monotonicity, Truncation Bounds, and Pull-to-Push Bridge for UC Execution

This module proves fuel-monotonicity, truncation-error, and halting-stability properties for the
single-token push runtime in `CslibFrontier/Crypto/Protocols/UC/PushExecution.lean` (instantiating
the generic absorbing-iteration laws in
`CslibFrontier/Languages/Probabilistic/Iteration/Absorbing.lean`), together with
a 3-node pull-to-push execution bridge from `Cslib.Crypto.Protocols.UC.exec` to `PushSystem`
(call-bounded, fixed 3-node set, non-PPT scheduler step; open typed-port push follow-up is
tracked in `#8377`, with `#6043` and `#8720` closed).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Push.UCMsg`: messages exchanged between environment, adversary, and
  corruption-routed protocol in the 3-node push embedding of `UC.exec`.
* `Cslib.Crypto.Protocols.UC.Push.ucPushControl`: 3-node control function permitting only the six
  directed `(sender, recipient, tape)` edges of the pull-to-push UC embedding.
* `Cslib.Crypto.Protocols.UC.Push.ucPushSystem`: explicit 3-node `PushSystem` (`0` = environment,
  `1` = adversary, `2` = `corruptRouter C (π κ C)`) realizing sequential `UC.exec` under
  `ucPushControl` and per-node `(sender, tape)` validation.

## Main results

* `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_some_mono`,
  `Cslib.Crypto.Protocols.UC.Push.support_pushRun_some_mono`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_none_antitone`: fuel monotonicity of halted output
  probabilities and supports, and antitonicity of the timeout probability `none`.
* `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_some_le_add_none`,
  `Cslib.Crypto.Protocols.UC.Push.abs_toReal_pushExec_sub_le`: two-fuel truncation error bound
  relating the `pushExec` difference to the earlier timeout probability `Pr[pushRun = none]`.
* `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_eq_of_none_eq_zero`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushExec_eq_of_none_eq_zero`: halting stability once all
  reachable traces terminate within `fuel₀` steps.
* `Cslib.Crypto.Protocols.UC.Push.ucPushSystem_control`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushSystem_node_2_handle_deliver_netQuery_of_ne`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushSystem_node_2_handle_deliver_partyQuery_of_ne`: control
  function characterization and direct payload-routing rejection at protocol node `2`.
* `Cslib.Crypto.Protocols.UC.Push.eval_pushRun_ucPushSystem`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushExec_ucPushSystem`,
  `Cslib.Crypto.Protocols.UC.Push.eval_pushExec_ucPushSystem_of_polyBounded`: exact output
  distribution equality between `ucPushSystem` and `UC.exec` when `fuel` exceeds the query bound.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Push

open Cslib.Probability
open scoped ENNReal

/-! ### Fuel Monotonicity, Truncation Bounds, and Halting Stability -/

section FuelProperties

variable {m : ℕ} {Msg : Type}

private def jointStep (S : PushSystem m Msg) (κ : ℕ)
    (x : TokenState m Msg × (SSP.parFin (S.node κ)).State) :
    ProbComp (TokenState m Msg × (SSP.parFin (S.node κ)).State) :=
  Machine.closeProgram ((SSP.parFin (S.node κ)).runFrom (step S x.1) x.2)

private theorem closeProgram_runFrom_iterate (S : PushSystem m Msg) (κ fuel : ℕ)
    (ts : TokenState m Msg) (s : (SSP.parFin (S.node κ)).State) :
    Machine.closeProgram
        ((SSP.parFin (S.node κ)).runFrom (OracleComp.iterate fuel (step S) ts) s) =
      OracleComp.iterate fuel (jointStep S κ) (ts, s) := by
  induction fuel with
  | zero => uc_norm [OracleComp.iterate_zero]
  | succ fuel ih => uc_norm [OracleComp.iterate_succ, ih]

private theorem pushRun_eq_map_iterate (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    (fuel : ℕ) :
    pushRun S κ z fuel =
      (TokenState.output ∘ Prod.fst) <$>
        (((TokenState.initialFor S.initial z, ·) <$> (SSP.parFin (S.node κ)).init) >>=
          OracleComp.iterate fuel (jointStep S κ)) := by
  uc_norm [pushRun, Machine.run, Machine.link, closeProgram_runFrom_iterate]

private theorem jointStep_absorb (S : PushSystem m Msg) (κ : ℕ)
    (x : TokenState m Msg × (SSP.parFin (S.node κ)).State) (b : Bool)
    (hx : (TokenState.output ∘ Prod.fst) x = some b) :
    jointStep S κ x = pure x := by
  have his : x.1.output.isSome := by
    simp only [Function.comp_apply] at hx
    simp only [hx, Option.isSome_some]
  uc_norm [jointStep, step_of_output_isSome S his]

/-- Fuel monotonicity for `pushRun`: once the initial node can halt with `some b`, increasing the
step budget never decreases the probability of `some b`. -/
theorem eval_pushRun_some_mono (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Bool) :
    (pushRun S κ z fuel₁).eval (some b) ≤ (pushRun S κ z fuel₂).eval (some b) := by
  simp only [pushRun_eq_map_iterate]
  exact ProbComp.eval_iterate_some_mono (jointStep_absorb S κ) _ h b

/-- Support monotonicity for `pushRun`: any concrete outcome `some b` in the support at `fuel₁`
remains in the support at every `fuel₂ ≥ fuel₁`. -/
theorem support_pushRun_some_mono (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) {b : Bool}
    (hb : some b ∈ (pushRun S κ z fuel₁).eval.support) :
    some b ∈ (pushRun S κ z fuel₂).eval.support := by
  rw [PMF.mem_support_iff] at hb ⊢
  intro hzero
  apply hb
  exact le_antisymm ((eval_pushRun_some_mono S κ z h b).trans_eq hzero) zero_le

/-- Antitonicity of timeout probability: the probability that `pushRun` returns `none` never
increases when additional fuel is supplied. -/
theorem eval_pushRun_none_antitone (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    (pushRun S κ z fuel₂).eval none ≤ (pushRun S κ z fuel₁).eval none := by
  simp only [pushRun_eq_map_iterate]
  exact ProbComp.eval_iterate_none_antitone (jointStep_absorb S κ) _ h

/-- Two-fuel upper bound on `some b`: extra fuel can shift at most the earlier timeout mass
`eval (pushRun S κ z fuel₁) none` into `some b`. -/
theorem eval_pushRun_some_le_add_none (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) (b : Bool) :
    (pushRun S κ z fuel₂).eval (some b) ≤
      (pushRun S κ z fuel₁).eval (some b) + (pushRun S κ z fuel₁).eval none := by
  simp only [pushRun_eq_map_iterate]
  exact ProbComp.eval_iterate_some_le_add_none (jointStep_absorb S κ) _ h b

/-- `pushExec` outputs `true` exactly when `pushRun` outputs `some true`. -/
@[simp] theorem eval_pushExec_true_eq (S : PushSystem m Msg) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (pushExec S κ z fuel).eval true = (pushRun S κ z fuel).eval (some true) := by
  rw [pushExec, ProbComp.eval_map]
  exact Cslib.Probability.PMF.map_apply_eq_of_unique _ rfl fun r _ h => by
    cases r with | none => simp at h | some b => cases b <;> simp_all

/-- Two-fuel truncation error bound for `pushExec`: when `fuel₁ ≤ fuel₂`, the difference in
acceptance probability is at most the probability that `pushRun` has not halted at `fuel₁`
steps. (By `Game.coe_advantage`, the left-hand side equals `(Game.advantage _ _ : ℝ)`.) -/
theorem abs_toReal_pushExec_sub_le (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂) :
    |((pushExec S κ z fuel₁).eval true).toReal - ((pushExec S κ z fuel₂).eval true).toReal| ≤
      ((pushRun S κ z fuel₁).eval none).toReal := by
  have h1 : (pushExec S κ z fuel₁).eval true ≤
      (pushExec S κ z fuel₂).eval true + (pushRun S κ z fuel₁).eval none := by
    rw [eval_pushExec_true_eq, eval_pushExec_true_eq]
    exact (eval_pushRun_some_mono S κ z h true).trans le_self_add
  have h2 : (pushExec S κ z fuel₂).eval true ≤
      (pushExec S κ z fuel₁).eval true + (pushRun S κ z fuel₁).eval none := by
    rw [eval_pushExec_true_eq, eval_pushExec_true_eq]
    exact eval_pushRun_some_le_add_none S κ z h true
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv

/-- Halting stability for `pushRun`: if the timeout probability at `fuel₀` is zero, then the
entire output distribution is invariant for all `fuel ≥ fuel₀`. -/
theorem eval_pushRun_eq_of_none_eq_zero (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₀ fuel : ℕ} (hzero : (pushRun S κ z fuel₀).eval none = 0) (hle : fuel₀ ≤ fuel) :
    (pushRun S κ z fuel).eval = (pushRun S κ z fuel₀).eval := by
  simp only [pushRun_eq_map_iterate] at hzero ⊢
  exact ProbComp.eval_iterate_eq_of_none_eq_zero (jointStep_absorb S κ) _ hzero hle

/-- Halting stability for `pushExec`: if the timeout probability at `fuel₀` is zero, then the
output distribution of `pushExec` is invariant for all `fuel ≥ fuel₀`. -/
theorem eval_pushExec_eq_of_none_eq_zero (S : PushSystem m Msg) (κ : ℕ) (z : List Bool)
    {fuel₀ fuel : ℕ} (hzero : (pushRun S κ z fuel₀).eval none = 0) (hle : fuel₀ ≤ fuel) :
    (pushExec S κ z fuel).eval = (pushExec S κ z fuel₀).eval := by
  simp only [pushExec, ProbComp.eval_map, eval_pushRun_eq_of_none_eq_zero S κ z hzero hle]

end FuelProperties

/-! ### Pull-to-Push Bridge for `UC.exec` -/

section PullToPush

/-- Messages exchanged in the 3-node push simulation of `UC.exec`:
- `0` (environment `Z`) sends `partyQuery` to `2` (`corruptRouter C π`) and `advQuery` to `1`
  (`A`);
- `1` (adversary `A`) sends `netQuery` to `2` and `advReply` back to `0`;
- `2` (routed protocol `corruptRouter C π`) sends `partyReply` back to `0` and `netReply` back to
  `1`. -/
inductive UCMsg (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type
  | partyQuery (i : Fin n) (x : In)
  | partyReply (o : Option Out)
  | advQuery (q : AdvQ)
  | advReply (r : AdvR)
  | netQuery (q : RoutedNetQ n In NetQ)
  | netReply (r : RoutedNetR Out NetR)

private abbrev EnvCont (n : ℕ) (In Out AdvQ AdvR : Type) : Type :=
  (q : (Fin n × In) ⊕ AdvQ) ×
    (execSpec n In Out AdvQ AdvR q → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)

private abbrev AdvCont (n : ℕ) (In Out NetQ NetR AdvR StateA : Type) : Type :=
  RoutedNetR Out NetR →
    ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (AdvR × StateA)

private inductive AdvState (n : ℕ) (In Out NetQ NetR AdvR StateA : Type) : Type
  | idle (sA : StateA)
  | waiting (cont : AdvCont n In Out NetQ NetR AdvR StateA)

private def envAction {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} :
    CompStep (execSpec n In Out AdvQ AdvR) Bool →
      Outcome 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) ×
        Option (EnvCont n In Out AdvQ AdvR)
  | .done b => (.halt b, none)
  | .wait (.inl (i, x)) cont =>
    (.write 2 .input (.partyQuery i x), some ⟨.inl (i, x), cont⟩)
  | .wait (.inr q) cont =>
    (.write 1 .backdoor (.advQuery q), some ⟨.inr q, cont⟩)

private def advAction {n : ℕ} {In Out NetQ NetR AdvQ AdvR StateA : Type} :
    CompStep (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) (AdvR × StateA) →
      Outcome 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) ×
        AdvState n In Out NetQ NetR AdvR StateA
  | .done (r, sA') => (.write 0 .subroutineOutput (.advReply r), .idle sA')
  | .wait rq cont => (.write 2 .backdoor (.netQuery rq), .waiting cont)

private def envNode {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) :
    ReactiveNode 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) where
  State := Option (EnvCont n In Out AdvQ AdvR)
  init := pure none
  handle d state := match d, state with
    | .start z, _ => envAction <$> ProbOracleComp.sample (advance (Z κ z))
    | .deliver e, some ⟨.inl _, cont⟩ =>
      match e.sender, e.tape, e.payload with
      | 2, .subroutineOutput, .partyReply o =>
        envAction <$> ProbOracleComp.sample (advance (cont o))
      | _, _, _ => pure (.yield, state)
    | .deliver e, some ⟨.inr _, cont⟩ =>
      match e.sender, e.tape, e.payload with
      | 1, .subroutineOutput, .advReply r =>
        envAction <$> ProbOracleComp.sample (advance (cont r))
      | _, _, _ => pure (.yield, state)
    | _, _ => pure (.halt false, state)

private def advNode {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) :
    ReactiveNode 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) where
  State := AdvState n In Out NetQ NetR AdvR (A κ C).State
  init := AdvState.idle <$> (A κ C).init
  handle d state := match d, state with
    | .deliver e, .idle sA =>
      match e.sender, e.tape, e.payload with
      | 0, .backdoor, .advQuery q =>
        advAction <$> ProbOracleComp.sample (advance (((A κ C).handle q).run sA))
      | _, _, _ => pure (.yield, state)
    | .deliver e, .waiting cont =>
      match e.sender, e.tape, e.payload with
      | 2, .backdoor, .netReply rr =>
        advAction <$> ProbOracleComp.sample (advance (cont rr))
      | _, _, _ => pure (.yield, state)
    | _, _ => pure (.yield, state)

private def protoNode {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n)) :
    ReactiveNode 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) where
  State := (π κ C).State
  init := (π κ C).init
  handle d sP := match d with
    | .deliver e =>
      match e.sender, e.tape, e.payload with
      | 0, .input, .partyQuery i x => do
        let (o, sP') ← ((corruptRouter C (π κ C)).handle (.inl (i, x))).run sP
        return (.write 0 .subroutineOutput (.partyReply o), sP')
      | 1, .backdoor, .netQuery rq => do
        let (rr, sP') ← ((corruptRouter C (π κ C)).handle (.inr rq)).run sP
        return (.write 1 .backdoor (.netReply rr), sP')
      | _, _, _ => pure (.yield, sP)
    | _ => pure (.yield, sP)

/-- Library construction (no cited definition): 3-node control function permitting only the six
directed `(sender, recipient, tape)` edges of `ucPushSystem` (`0` = environment `Z`,
`1` = adversary `A`, `2` = routed protocol `corruptRouter C (π κ C)`):
- `(0, 2, .input)` (environment party queries to the protocol);
- `(2, 0, .subroutineOutput)` (protocol party replies to the environment);
- `(0, 1, .backdoor)` (environment queries to the adversary);
- `(1, 0, .subroutineOutput)` (adversary replies to the environment);
- `(1, 2, .backdoor)` (adversary network queries to the protocol);
- `(2, 1, .backdoor)` (protocol network replies to the adversary). -/
@[expose] def ucPushControl {Msg : Type} : ControlFunction 3 Msg :=
  fun _ e =>
    match e.sender, e.recipient, e.tape with
    | 0, 2, .input => true
    | 2, 0, .subroutineOutput => true
    | 0, 1, .backdoor => true
    | 1, 0, .subroutineOutput => true
    | 1, 2, .backdoor => true
    | 2, 1, .backdoor => true
    | _, _, _ => false

/-- Library construction (no cited definition): explicit 3-node `PushSystem` embedding a
sequential `UC.exec` execution (`0` = environment `Z`, `1` = adversary `A`, `2` = routed protocol
`corruptRouter C (π κ C)`), with `ucPushControl` restricting external writes to the six allowed
edges and each node handler checking `(e.sender, e.tape)` before accepting a delivered payload.
Closed-world, call-bounded, fixed 3-node embedding with a non-PPT scheduler step (distinct from a
general typed-port push redesign tracked in `#8377`; `#6043` and `#8720` are closed). -/
def ucPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    PushSystem 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) where
  node κ
    | 0 => envNode Z κ
    | 1 => advNode A κ C
    | 2 => protoNode π κ C
  initial := 0
  control := ucPushControl

/-- The control function of `ucPushSystem` is `ucPushControl`. -/
@[simp] theorem ucPushSystem_control {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    (ucPushSystem π A C Z).control = ucPushControl := by rfl

/-- Even if `ucPushControl` is bypassed, delivering a `.netQuery` envelope to protocol node `2`
from any sender other than adversary `1` or on any tape other than `.backdoor` yields without
invoking `corruptRouter` or mutating protocol state. -/
theorem ucPushSystem_node_2_handle_deliver_netQuery_of_ne
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (s r : Fin 3) (t : TapeName) (rq : RoutedNetQ n In NetQ)
    (hbad : s ≠ 1 ∨ t ≠ .backdoor)
    (sP : ((ucPushSystem π A C Z).node κ 2).State) :
    (((ucPushSystem π A C Z).node κ 2).handle
      (.deliver ⟨s, r, t, .netQuery rq⟩)).run sP = pure (.yield, sP) := by
  fin_cases s <;> cases t <;> simp_all [ucPushSystem, protoNode, StateT.run]

/-- Even when `ucPushControl` permits an edge such as `(1, 2, .backdoor)`, delivering a
`.partyQuery` envelope to protocol node `2` from any sender other than environment `0` or on any
tape other than `.input` yields without invoking `corruptRouter` or mutating protocol state. -/
theorem ucPushSystem_node_2_handle_deliver_partyQuery_of_ne
    {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)
    (s r : Fin 3) (t : TapeName) (i : Fin n) (x : In)
    (hbad : s ≠ 0 ∨ t ≠ .input)
    (sP : ((ucPushSystem π A C Z).node κ 2).State) :
    (((ucPushSystem π A C Z).node κ 2).handle
      (.deliver ⟨s, r, t, .partyQuery i x⟩)).run sP = pure (.yield, sP) := by
  fin_cases s <;> cases t <;> simp_all [ucPushSystem, protoNode, StateT.run]

section BridgeProof

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
  (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ)

private def ucState3 (s₀ : Option (EnvCont n In Out AdvQ AdvR))
    (s₁ : AdvState n In Out NetQ NetR AdvR (A κ C).State) (s₂ : (π κ C).State) :
    (SSP.parFin ((ucPushSystem π A C Z).node κ)).State
  | 0 => s₀
  | 1 => s₁
  | 2 => s₂

private theorem ucState3_2 (s₀ : Option (EnvCont n In Out AdvQ AdvR))
    (s₁ : AdvState n In Out NetQ NetR AdvR (A κ C).State) (s₂ : (π κ C).State) :
    ucState3 π A C Z κ s₀ s₁ s₂ 2 = s₂ := rfl

private theorem update_ucState3_0 (s₀ s₀' : Option (EnvCont n In Out AdvQ AdvR))
    (s₁ : AdvState n In Out NetQ NetR AdvR (A κ C).State) (s₂ : (π κ C).State) :
    (Function.update (ucState3 π A C Z κ s₀ s₁ s₂) 0 s₀' :
      (SSP.parFin ((ucPushSystem π A C Z).node κ)).State) =
      ucState3 π A C Z κ s₀' s₁ s₂ := by
  funext j; fin_cases j <;> rfl

private theorem update_ucState3_1 (s₀ : Option (EnvCont n In Out AdvQ AdvR))
    (s₁ s₁' : AdvState n In Out NetQ NetR AdvR (A κ C).State) (s₂ : (π κ C).State) :
    (Function.update (ucState3 π A C Z κ s₀ s₁ s₂) 1 s₁' :
      (SSP.parFin ((ucPushSystem π A C Z).node κ)).State) =
      ucState3 π A C Z κ s₀ s₁' s₂ := by
  funext j; fin_cases j <;> rfl

private theorem update_ucState3_2 (s₀ : Option (EnvCont n In Out AdvQ AdvR))
    (s₁ : AdvState n In Out NetQ NetR AdvR (A κ C).State) (s₂ s₂' : (π κ C).State) :
    (Function.update (ucState3 π A C Z κ s₀ s₁ s₂) 2 s₂' :
      (SSP.parFin ((ucPushSystem π A C Z).node κ)).State) =
      ucState3 π A C Z κ s₀ s₁ s₂' := by
  funext j; fin_cases j <;> rfl

private theorem ucPushSystem_initial :
    (ucPushSystem π A C Z).initial = 0 := rfl

private theorem ucPushSystem_node_2 :
    (ucPushSystem π A C Z).node κ 2 = protoNode π κ C := rfl

private theorem next_write_2_1 (d : Delivery 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (l : List (Envelope 3 (UCMsg n In Out NetQ NetR AdvQ AdvR)))
    (h : Finset (Fin 3)) (o : Option Bool) (p : UCMsg n In Out NetQ NetR AdvQ AdvR) :
    TokenState.next (ucPushSystem π A C Z) ⟨2, d, l, h, o⟩ (.write 1 .backdoor p) =
      ⟨1, .deliver ⟨2, 1, .backdoor, p⟩, l ++ [⟨2, 1, .backdoor, p⟩], h, o⟩ := rfl

private theorem next_write_2_0 (d : Delivery 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (l : List (Envelope 3 (UCMsg n In Out NetQ NetR AdvQ AdvR)))
    (h : Finset (Fin 3)) (o : Option Bool) (p : UCMsg n In Out NetQ NetR AdvQ AdvR) :
    TokenState.next (ucPushSystem π A C Z) ⟨2, d, l, h, o⟩ (.write 0 .subroutineOutput p) =
      ⟨0, .deliver ⟨2, 0, .subroutineOutput, p⟩, l ++ [⟨2, 0, .subroutineOutput, p⟩], h, o⟩ :=
  rfl

private def runEnvStep (f : ℕ)
    (ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (s : (SSP.parFin ((ucPushSystem π A C Z).node κ)).State)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool) :
    ProbOracleComp OracleSpec.empty (Option Bool) :=
  (TokenState.output ∘ Prod.fst) <$>
    ((envAction <$> ProbOracleComp.sample (advance prog)) >>= fun x =>
      (SSP.parFin ((ucPushSystem π A C Z).node κ)).runFrom
        (OracleComp.iterate f (step (ucPushSystem π A C Z)) (ts.next (ucPushSystem π A C Z) x.1))
        (Function.update s 0 x.2))

private def runAdvStep (f : ℕ)
    (ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (s : (SSP.parFin ((ucPushSystem π A C Z).node κ)).State)
    (sub : ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (AdvR × (A κ C).State)) :
    ProbOracleComp OracleSpec.empty (Option Bool) :=
  (TokenState.output ∘ Prod.fst) <$>
    ((advAction <$> ProbOracleComp.sample (advance sub)) >>= fun x =>
      (SSP.parFin ((ucPushSystem π A C Z).node κ)).runFrom
        (OracleComp.iterate f (step (ucPushSystem π A C Z)) (ts.next (ucPushSystem π A C Z) x.1))
        (Function.update s 1 x.2))

private theorem runEnvStep_sample (f : ℕ)
    (ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (s : (SSP.parFin ((ucPushSystem π A C Z).node κ)).State) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool) :
    runEnvStep π A C Z κ f ts s (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
        runEnvStep π A C Z κ f ts s (cont a) := by
  simp only [runEnvStep, map_bind]
  rfl

private theorem runAdvStep_sample (f : ℕ)
    (ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
    (s : (SSP.parFin ((ucPushSystem π A C Z).node κ)).State) (k : ℕ)
    (cont : Fin (k + 1) →
      ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
        (AdvR × (A κ C).State)) :
    runAdvStep π A C Z κ f ts s (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
        runAdvStep π A C Z κ f ts s (cont a) := by
  simp only [runAdvStep, map_bind]
  rfl

private theorem runAdvStep_eq_runFrom
    (sub : ProbOracleComp (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR))
      (AdvR × (A κ C).State))
    {bA bZ_rem tA : ℕ} (hsub : ProbOracleComp.IsQueryBounded sub bA)
    (cont : AdvR → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)
    (houter : ∀ (r : AdvR) (f : ℕ) (ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR))
      (s₀ : Option (EnvCont n In Out AdvQ AdvR)) (sA : (A κ C).State) (sP : (π κ C).State),
      ts.target = 0 → ts.output = none → ts.halted = ∅ → 2 * bZ_rem * (tA + 1) ≤ f →
      runEnvStep π A C Z κ f ts (ucState3 π A C Z κ s₀ (.idle sA) sP) (cont r) =
        (some ∘ Prod.fst) <$> ((execMachine π A κ C).runFrom (cont r) (sA, sP)))
    {q : AdvQ} {f : ℕ} {ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR)}
    {s₁ : AdvState n In Out NetQ NetR AdvR (A κ C).State} {sP : (π κ C).State}
    (htarg : ts.target = 1) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bA + 1 + 2 * bZ_rem * (tA + 1) ≤ f) :
    runAdvStep π A C Z κ f ts (ucState3 π A C Z κ (some ⟨.inr q, cont⟩) s₁ sP) sub =
      (some ∘ Prod.fst) <$>
        ((corruptRouter C (π κ C)).runFrom
            (Machine.liftRightProgram (partySpec n In Out) sub) sP >>= fun ((r, sA'), sP') =>
          (execMachine π A κ C).runFrom (cont r) (sA', sP')) := by
  induction sub using OracleComp.induction generalizing bA f ts s₁ sP with
  | pure res =>
    rcases res with ⟨r, sA'⟩
    rcases ts with ⟨_, delivery, log, halted, output⟩; dsimp only at htarg ho hh; subst htarg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [runAdvStep, advance_pure, ProbOracleComp.sample_pure, map_pure, pure_bind]
    simp only [advAction, TokenState.next_write_of_control_eq_true (ucPushSystem π A C Z)
      ⟨1, delivery, log, halted, output⟩ 0 .subroutineOutput (.advReply r) rfl, update_ucState3_1]
    conv_lhs =>
      rw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ f'
        (by dsimp; exact ho) (by simp [hh])]
    let e : Envelope 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) :=
      ⟨1, 0, .subroutineOutput, .advReply r⟩
    let ts' : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) :=
      ⟨0, .deliver e, log ++ [e], halted, output⟩
    trans runEnvStep π A C Z κ f' ts'
      (ucState3 π A C Z κ (some ⟨.inr q, cont⟩) (.idle sA') sP) (cont r)
    · rfl
    · rw [houter r f' ts' (some ⟨.inr q, cont⟩) sA' sP rfl ho hh (by omega)]; rfl
  | query_bind u kA ih =>
    rcases u with k | rq
    · have hkA : ∀ a, ProbOracleComp.IsQueryBounded (kA a) bA :=
        (OracleComp.IsCostBounded.liftBind_iff.mp hsub).2
      rw [runAdvStep_sample]
      erw [liftRight_runFrom_sample]
      rw [bind_assoc, map_bind]
      exact bind_congr fun a => ih a (hkA a) htarg ho hh hf
    · obtain ⟨hle, hkA⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
      simp only [Sum.elim_inr] at hle hkA
      rcases ts with ⟨_, delivery, log, halted, output⟩; dsimp only at htarg ho hh; subst htarg
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      rw [runAdvStep, advance_query, ProbOracleComp.sample_pure, map_pure, pure_bind]
      simp only [advAction, TokenState.next_write_of_control_eq_true (ucPushSystem π A C Z)
        ⟨1, delivery, log, halted, output⟩ 2 .backdoor (.netQuery rq) rfl,
        update_ucState3_1]
      conv_lhs =>
        erw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ (f' + 1)
          (by dsimp; exact ho) (by simp [hh])]
      uc_norm [ucPushSystem_node_2, protoNode, StateT.run, ucState3_2, update_ucState3_2,
        next_write_2_1]
      erw [liftRight_runFrom_query]
      uc_norm
      conv_lhs =>
        erw [show (corruptRouter C (π κ C)).handle (Sum.inr rq) sP =
          ((corruptRouter C (π κ C)).handle (Sum.inr rq)).run sP from rfl]
      refine bind_congr fun y => ?_
      conv_lhs =>
        rw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ f'
          (by dsimp; exact ho) (by simp [hh])]
      trans runAdvStep π A C Z κ f' {
        target := 1
        delivery := .deliver ⟨2, 1, .backdoor, .netReply y.1⟩
        log := log ++ [⟨1, 2, .backdoor, .netQuery rq⟩] ++
          [⟨2, 1, .backdoor, .netReply y.1⟩]
        halted := halted
        output := output }
        (ucState3 π A C Z κ (some ⟨.inr q, cont⟩) (.waiting kA) y.2) (kA y.1)
      · conv_rhs => rw [runAdvStep]
        rfl
      · rw [← map_bind]
        refine ih y.1 (bA := bA - 1) (hkA y.1) (f := f') ?_ ?_ ?_ ?_
        · rfl
        · exact ho
        · exact hh
        · omega

private theorem runEnvStep_eq_runFrom
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)
    {bZ tA : ℕ} (hprog : ProbOracleComp.IsQueryBounded prog bZ)
    (hA : (A κ C).IsBounded tA)
    {f : ℕ} {ts : TokenState 3 (UCMsg n In Out NetQ NetR AdvQ AdvR)}
    {s₀ : Option (EnvCont n In Out AdvQ AdvR)} {sA : (A κ C).State} {sP : (π κ C).State}
    (htarg : ts.target = 0) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hf : 2 * bZ * (tA + 1) ≤ f) :
    runEnvStep π A C Z κ f ts (ucState3 π A C Z κ s₀ (.idle sA) sP) prog =
      (some ∘ Prod.fst) <$> ((execMachine π A κ C).runFrom prog (sA, sP)) := by
  induction prog using OracleComp.induction generalizing bZ f ts s₀ sA sP with
  | pure b =>
    rw [runEnvStep, advance_pure, ProbOracleComp.sample_pure, map_pure, pure_bind]
    simp only [envAction, TokenState.next_halt_of_target_eq _ _ _
      (htarg.trans (ucPushSystem_initial π A C Z).symm), update_ucState3_0]
    conv_lhs =>
      rw [runFrom_iterate_step_of_output_isSome (ucPushSystem π A C Z) κ f (by simp)]
    simp only [map_pure, Function.comp_apply]
    rfl
  | query_bind u cont ih =>
    rcases u with k | q
    · have hcont : ∀ a, ProbOracleComp.IsQueryBounded (cont a) bZ :=
        (OracleComp.IsCostBounded.liftBind_iff.mp hprog).2
      rw [runEnvStep_sample]
      conv_rhs => erw [machine_runFrom_sample]; rw [map_bind]
      exact bind_congr fun a => ih a (hcont a) htarg ho hh hf
    · obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
      simp only [Sum.elim_inr] at hle hcont
      rcases q with ⟨i, x⟩ | q
      · rcases ts with ⟨_, delivery, log, halted, output⟩; dsimp only at htarg ho hh; subst htarg
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := by
          have hb : 1 ≤ bZ := hle
          have h2 : 2 ≤ 2 * bZ * (tA + 1) := by nlinarith
          exact ⟨f - 2, by omega⟩
        rw [runEnvStep, advance_query, ProbOracleComp.sample_pure, map_pure, pure_bind]
        simp only [envAction, TokenState.next_write_of_control_eq_true (ucPushSystem π A C Z)
          ⟨0, delivery, log, halted, output⟩ 2 .input (.partyQuery i x) rfl,
          update_ucState3_0]
        conv_lhs =>
          erw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ (f' + 1)
            (by dsimp; exact ho) (by simp [hh])]
        dsimp only
        simp only [ucPushSystem_node_2, protoNode, StateT.run, ucState3_2, bind_assoc, pure_bind,
          update_ucState3_2, next_write_2_0]
        conv_rhs => rw [execMachine_runFrom_party, map_bind]
        rw [map_bind]
        conv_lhs =>
          erw [show (corruptRouter C (π κ C)).handle (Sum.inl (i, x)) sP =
            ((corruptRouter C (π κ C)).handle (Sum.inl (i, x))).run sP from rfl]
        refine bind_congr fun y => ?_
        conv_lhs =>
          rw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ f'
            (by dsimp; exact ho) (by simp [hh])]
        exact ih y.1 (hcont y.1) rfl ho hh (by
          have : 2 * (bZ - 1) * (tA + 1) + 2 ≤ 2 * bZ * (tA + 1) := by
            obtain ⟨b', rfl⟩ : ∃ b', bZ = b' + 1 := ⟨bZ - 1, by omega⟩
            have hmul : 2 * b' * (tA + 1) + 2 * (tA + 1) = 2 * (b' + 1) * (tA + 1) := by ring
            simp only [Nat.add_sub_cancel] at *
            omega
          omega)
      · rcases ts with ⟨_, delivery, log, halted, output⟩; dsimp only at htarg ho hh; subst htarg
        have hsubB : ProbOracleComp.IsQueryBounded (((A κ C).handle q).run sA) tA :=
          (hA.2 q sA).of_le fun q' => by cases q' <;> simp
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := by
          have hb : 1 ≤ bZ := hle
          have h1 : 1 ≤ 2 * bZ * (tA + 1) := by nlinarith
          exact ⟨f - 1, by omega⟩
        rw [runEnvStep, advance_query, ProbOracleComp.sample_pure, map_pure, pure_bind]
        simp only [envAction, TokenState.next_write_of_control_eq_true (ucPushSystem π A C Z)
          ⟨0, delivery, log, halted, output⟩ 1 .backdoor (.advQuery q) rfl,
          update_ucState3_0]
        conv_lhs =>
          rw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ f'
            (by dsimp; exact ho) (by simp [hh])]
        conv_rhs => rw [execMachine_runFrom_adv_split, map_bind]
        rw [map_bind]
        let e : Envelope 3 (UCMsg n In Out NetQ NetR AdvQ AdvR) := ⟨0, 1, .backdoor, .advQuery q⟩
        trans runAdvStep π A C Z κ f' ⟨1, .deliver e, log ++ [e], halted, output⟩
          (ucState3 π A C Z κ (some ⟨.inr q, cont⟩) (.idle sA) sP) (((A κ C).handle q).run sA)
        · rw [runAdvStep, map_bind]
          rfl
        · rw [← map_bind]
          refine runAdvStep_eq_runFrom π A C Z κ (((A κ C).handle q).run sA) (bZ_rem := bZ - 1)
            hsubB cont
            (fun r f'' ts'' s₀'' sA'' sP'' ht' ho' hh' hf'' =>
              ih r (hcont r) ht' ho' hh' hf'')
            (q := q) (f := f') (s₁ := .idle sA) (sP := sP) ?_ ?_ ?_ ?_
          · rfl
          · exact ho
          · exact hh
          obtain ⟨b', rfl⟩ : ∃ b', bZ = b' + 1 := ⟨bZ - 1, by omega⟩
          have hmul : 2 * b' * (tA + 1) + 2 * (tA + 1) = 2 * (b' + 1) * (tA + 1) := by ring
          simp only [Nat.add_sub_cancel]
          omega

private theorem runFrom_ucPushSystem_eq_runFrom
    (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsBounded tA) (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel)
    (sA : (A κ C).State) (sP : (π κ C).State) :
    (TokenState.output ∘ Prod.fst) <$>
        ((SSP.parFin ((ucPushSystem π A C Z).node κ)).runFrom
          (OracleComp.iterate fuel (step (ucPushSystem π A C Z))
            (TokenState.initialFor (ucPushSystem π A C Z).initial z))
          (ucState3 π A C Z κ none (.idle sA) sP)) =
      (some ∘ Prod.fst) <$> ((execMachine π A κ C).runFrom (Z κ z) (sA, sP)) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [runFrom_iterate_step_succ_of_not_mem_halted (ucPushSystem π A C Z) κ f' rfl
    (by simp [TokenState.initialFor])]
  exact runEnvStep_eq_runFrom π A C Z κ (Z κ z) (bZ := bZ) (tA := tA) hZ hA
    (ucPushSystem_initial π A C Z) rfl rfl (by omega)

end BridgeProof

/-- Pull-to-push bridge for `pushRun`: when `Z κ z` makes at most `bZ` external queries,
each activation of `A κ C` makes at most `tA` calls, and `fuel ≥ 2 * bZ * (tA + 1) + 1`, the
3-node push execution `ucPushSystem` has the exact same output distribution as `UC.exec`
(wrapped in `some`). Call-bounded, fixed 3-node set, non-PPT scheduler step (computational
polynomial time remains open, `#11047`). -/
theorem eval_pushRun_ucPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsBounded tA) (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (pushRun (ucPushSystem π A C Z) κ z fuel).eval =
      (exec π A C Z κ z).eval.map some := by
  rw [eval_pushRun]
  have hinit : ((SSP.parFin ((ucPushSystem π A C Z).node κ)).init).eval =
      ((A κ C).init.eval).bind fun sA =>
        ((π κ C).init.eval).map fun sP => ucState3 π A C Z κ none (.idle sA) sP := by
    change ProbComp.eval
        (OracleComp.pi fun j : Fin 3 => ((ucPushSystem π A C Z).node κ j).init) = _
    simp only [OracleComp.pi_succ, OracleComp.pi_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      ucPushSystem, envNode, advNode, protoNode, pmf_norm]
    refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
    refine congrArg ((π κ C).init.eval.map) (funext fun sP => ?_)
    funext j
    fin_cases j <;> rfl
  rw [hinit, PMF.bind_bind, eval_exec_eq_bind_closeProgram, PMF.map_bind]
  refine congrArg ((A κ C).init.eval.bind) (funext fun sA => ?_)
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg ((π κ C).init.eval.bind) (funext fun sP => ?_)
  have hrun := congrArg (fun p => (Machine.closeProgram p).eval)
    (runFrom_ucPushSystem_eq_runFrom π A C Z κ z hZ hA hfuel sA sP)
  simpa only [Machine.closeProgram_map, ProbComp.eval_map, PMF.map_comp, Function.comp_def] using
    hrun

/-- Pull-to-push bridge for `pushExec`: under the same query bounds and fuel threshold
`2 * bZ * (tA + 1) + 1 ≤ fuel`, `pushExec (ucPushSystem π A C Z)` has the exact same Boolean
output distribution as `UC.exec`. -/
theorem eval_pushExec_ucPushSystem {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsBounded tA) (hfuel : 2 * bZ * (tA + 1) + 1 ≤ fuel) :
    (pushExec (ucPushSystem π A C Z) κ z fuel).eval = (exec π A C Z κ z).eval := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_ucPushSystem π A C Z κ z hZ hA hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Pull-to-push bridge specialized to `Environment.PolyBounded` and `Adversary.PolyBounded`:
for any `fuel ≥ 2 * (pZ.eval κ) * (pA.eval κ + 1) + 1`, `pushExec (ucPushSystem π A C Z)`
matches `UC.exec`. -/
theorem eval_pushExec_ucPushSystem_of_polyBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR)
    {pZ pA : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (hA : A.PolyBounded pA)
    (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hfuel : 2 * pZ.eval κ * (pA.eval κ + 1) + 1 ≤ fuel) :
    (pushExec (ucPushSystem π A C Z) κ z fuel).eval = (exec π A C Z κ z).eval :=
  eval_pushExec_ucPushSystem π A C Z κ z
    ((hZ κ z).of_le fun q => by cases q <;> simp) (hA κ C) hfuel

end PullToPush

end Cslib.Crypto.Protocols.UC.Push

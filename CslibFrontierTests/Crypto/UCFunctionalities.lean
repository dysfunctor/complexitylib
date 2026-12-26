/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
import CslibFrontier.Crypto.Protocols.UC.Functionality.BroadcastConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.SignatureConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatchConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.ObliviousTransferConcrete
import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# UC functionalities and composition tests
-/

set_option linter.privateModule false

/-!
## Tests for Ideal UC Oblivious Transfer and Secure Function Evaluation

Checked witnesses for `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean` and
`CslibFrontier/Crypto/Protocols/UC/SFE.lean`:
1. `fot` positive delivery, pre-delivery polling (`none`), abort, post-abort `deliver` rejection,
   and repeated-write rejection for both sender `0` and receiver `1`.
2. Sender-hiding (`C = {1}`) and receiver-hiding (`C = {0}`) witnesses, paired with boundary checks
   showing distinguishability when `receiverChoice` is unset (`C = {1}`) or when honest receiver
   `1` is polled post-delivery (`C = {0}`).
3. Self-realization (`Realizes`), lazy multi-session budget and session isolation, and a concrete
   one-message plain-model OT scheme (`trivialPlainOT`) failing `Realizes _ (fot Bool)`.
4. Concrete 2-party (`otSFE`) and 3-party (`xor3SFE`) `fsfe` examples checking honest evaluation,
   abort, repeated-write rejection, early delivery rejection, selective abort, and pre- and
   post-output honest-input privacy.
5. Concrete `0`-error agreement and honest-sender validity witnesses for `fbc`
   (`CslibFrontier/Crypto/Protocols/UC/Functionality/BroadcastConcrete.lean`), paired with
   sharpness counterexamples (`< 1` `Game.SuccWithin` failure for faulty broadcast variants that
   equivocate or tamper on `.poll`), and word-port, execution and reply-cap witnesses for the
   strict-PPT certificate of `fbc` at bit-string payloads
   (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast/WordState.lean`).
6. Concrete `0`-error sender privacy, receiver privacy, and adaptive delivery soundness bounds for
   `fot` (`CslibFrontier/Crypto/Protocols/UC/ObliviousTransferConcrete.lean`), including
   `exec_fotSenderChallenge_eq_fot` and `exec_fotReceiverChallenge_eq_fot` delegation witnesses,
   leaky-backdoor breaks, unrestricted-`choose` failure, `0 ∈ C` delivery failure, and
   wrong-branch falsification.
7. `SubmitLatchRel` combinators (`SubmitLatch.lean`), execution call-budget lifting
   (`isQueryBounded_exec` in `ExecutionConcrete.lean`), per-step sticky audit faithfulness
   (`eval_exec_submitLatchAudit_eq`), `0`-error outcome and per-step `Game.SuccWithin` bounds,
   Boolean `fbc` `WordPort` (`broadcastBoolPartyPort`) reply bounds, and `1`- and `2`-query
   `ucWithinCalls` sharpness separations (`not_corruptSubmit_outcome_succWithin_lt`,
   `not_preemptLatch_outcome_succWithin_lt`, `not_overwriteSubmit_step_succWithin_lt`) in
   `CslibFrontier/Crypto/Protocols/UC/Functionality/SubmitLatchConcrete.lean`.
8. Concrete tightness and `FirstWriteRel` checks for
   `CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean`.
9. Capacity monotonicity, non-empty-state monotonicity, reachable-state invariants, pre-opening
   privacy, and separation counterexamples for `fAuthGMW`
   (`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean`).
-/

namespace CslibFrontierTests.Crypto.UCFunctionalities

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

private theorem stateT_map_apply {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

/-! ### `fot` delivery, abort, and repeated-write rejection -/

/-- Positive delivery on `fot (Fin 4)`: polling before delivery returns `none`, and polling after
delivery returns `some (.delivered 3)` when `b = true`. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨1, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let pre ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      let st ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let post ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      return (pre, st, post)).eval =
      PMF.pure (none, OTBackdoorReply.status ⟨true, true, false, false⟩,
        some (OTOutput.delivered (3 : Fin 4))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.status,
    OTState.receiverOutput, OTMessages.select, StateT.run, ProbOracleComp.sample_pure]

/-- Honest execution environment `honestOTEnv` succeeds with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (fot (Fin 4)).toProtocol (dummyAdversary 2 _ _) ∅
      (honestOTEnv ⟨(1 : Fin 4), 3⟩ false) κ z).eval = PMF.pure true :=
  eval_exec_honestOTEnv ⟨(1 : Fin 4), 3⟩ false κ z

/-- Abort on `fot`: once `.abort` occurs before delivery, receiver `1` sees `some .aborted`, a
subsequent `.deliver` is ignored, and sender `0` polling `.query` still sees `none`. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨1, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.abort)
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let r₁ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      let r₀ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.query))
      return (r₁, r₀)).eval =
      PMF.pure (some (OTOutput.aborted : OTOutput (Fin 4)),
        (none : Option (OTOutput (Fin 4)))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.receiverOutput,
    StateT.run, ProbOracleComp.sample_pure]

/-- Abort execution environment `abortOTEnv` succeeds with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (fot (Fin 4)).toProtocol (dummyAdversary 2 _ _) ∅
      (abortOTEnv ⟨(1 : Fin 4), 3⟩ true) κ z).eval = PMF.pure true :=
  eval_exec_abortOTEnv ⟨(1 : Fin 4), 3⟩ true κ z

/-- Repeated-write rejection on `fot`: a second `.send` by sender `0` and a second `.choose` by
receiver `1` are both ignored, so the first inputs prevail. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨2, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose false))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))).eval =
      PMF.pure (some (OTOutput.delivered (0 : Fin 4))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.receiverOutput,
    OTMessages.select, StateT.run, ProbOracleComp.sample_pure]

/-! ### Sender-hiding and receiver-hiding witnesses (plus boundary checks) -/

/-- Sender-hiding witness (`C = {1}`): with `b = false` fixed, changing `m₁` from `1` to `3` leaves
every corrupt-receiver + backdoor program identically distributed. -/
theorem sender_hiding_witness (κ : ℕ) :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (Option (OTOutput (Fin 4)) × OTBackdoorReply) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.choose true)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      let st ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.query))
      let out ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.query)))
      return (match out with | .inl r => r | .inr _ => none,
              match st with | .inr r => r | .inl _ => .ack)
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := some false })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {1})).runFrom prog
          { senderMsgs := some ⟨0, 3⟩, receiverChoice := some false })).eval :=
  eval_runFrom_fot_corruptReceiver_eq_of_select_eq κ rfl _ false false

/-- Boundary check for sender hiding: when `receiverChoice` is NOT yet fixed (`none`), corrupt
receiver `1` can choose `true` and distinguish `m₁ = 1` from `m₁ = 3`. -/
example :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.choose true)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.query)))
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := none })).eval ≠
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
          { senderMsgs := some ⟨0, 3⟩, receiverChoice := none })).eval := by
  intro prog h
  have h1 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := none })).eval =
      PMF.pure (Sum.inl (some (OTOutput.delivered (1 : Fin 4)))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  have h3 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 3⟩, receiverChoice := none })).eval =
      PMF.pure (Sum.inl (some (OTOutput.delivered (3 : Fin 4)))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  rw [h1, h3] at h
  have hEq : (Sum.inl (some (OTOutput.delivered (1 : Fin 4))) :
      RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply) =
      Sum.inl (some (OTOutput.delivered (3 : Fin 4))) := by
    have := congrArg (· (Sum.inl (some (OTOutput.delivered (1 : Fin 4))))) h
    simp [PMF.pure_apply] at this
  cases hEq

/-- Receiver-hiding witness (`C = {0}`): across party-`0` and backdoor queries, receiver `1`'s
choice bit `false` vs. `true` induces identical distributions. -/
theorem receiver_hiding_witness (κ : ℕ) :
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (OTBackdoorReply × OTBackdoorReply) := do
      let st₀ ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let st₁ ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      return (match st₀ with | .inr r => r | .inl _ => .ack,
              match st₁ with | .inr r => r | .inl _ => .ack)
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {0})).runFrom
        (liftNet netProg) { receiverChoice := some false })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {0})).runFrom
          (liftNet netProg) { receiverChoice := some true })).eval :=
  eval_runFrom_fot_corruptSender_flip κ false _
    { senderMsgs := none, delivered := false, aborted := false }

/-- Boundary check for receiver hiding: if honest receiver `1` is queried on the party port after
delivery (`Sum.inl (1, .query)`), then `b = false` and `b = true` produce distinct outputs when
`m₀ ≠ m₁`. -/
example :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (Option (OTOutput (Fin 4))) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some false })).eval ≠
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
          { receiverChoice := some true })).eval := by
  intro prog h
  have h0 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some false })).eval =
      PMF.pure (some (OTOutput.delivered (0 : Fin 4))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  have h1 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some true })).eval =
      PMF.pure (some (OTOutput.delivered (1 : Fin 4))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  rw [h0, h1] at h
  have hEq : (some (OTOutput.delivered (0 : Fin 4)) : Option (OTOutput (Fin 4))) =
      some (OTOutput.delivered (1 : Fin 4)) := by
    have := congrArg (· (some (OTOutput.delivered (0 : Fin 4)))) h
    simp [PMF.pure_apply] at this
  cases hEq

/-! ### Self-realization, multi-session isolation, and plain-model impossibility -/

example : Realizes (fot (Fin 4)).toProtocol (fot (Fin 4)) := Emulates.refl _

/-- Monotonicity check for `fot`: starting with `senderMsgs := some ⟨0, 1⟩`, any reachable
post-execution state locks `senderMsgs` to `some ⟨0, 1⟩`. -/
example (prog : ProbOracleComp
      (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
        (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
        (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply)) Unit)
    {x : Unit × OTState (Fin 4)}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fot (Fin 4)).toProtocol 0 ∅)).runFrom prog
        { senderMsgs := some ⟨0, 1⟩ })).support) :
    x.2.senderMsgs = some ⟨0, 1⟩ :=
  (OTState.monotone_of_mem_support_runFrom 0 ∅ prog { senderMsgs := some ⟨0, 1⟩ }
    hx).senderMsgs_lock ⟨0, 1⟩ rfl

example : ((fot Bool).multiSession (Fin 2)).toProtocol.PolyBounded 0 :=
  fot_multiSession_polyBounded Bool (Fin 2)

/-- Lazy multi-session `fot`: delivering session `0` leaves session `1` independent and idle. -/
example :
    ((((fot Bool).multiSession (Fin 2)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), ⟨0, OTInput.send ⟨false, true⟩⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨0, OTInput.choose true⟩))
      let _ ← ProbOracleComp.query (Sum.inr ⟨0, OTBackdoor.deliver⟩)
      let s₀ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨0, OTInput.query⟩))
      let s₁ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨1, OTInput.query⟩))
      return (s₀, s₁)).eval =
      PMF.pure (some (OTOutput.delivered true), (none : Option (OTOutput Bool))) := by
  simp [Machine.run, Machine.link, IdealFunctionality.multiSession, IdealFunctionality.toProtocol,
    lazySessionStep, fot, OTState.receiverOutput, OTMessages.select, StateT.run,
    ProbOracleComp.sample_pure, Function.update_self, Function.update_of_ne]

/-- Trivial one-message plain-model OT scheme sending `(m₀, m₁)` in the clear. -/
def trivialPlainOT : PlainSenderOT (Bool × Bool) where
  send _ m₀ m₁ := pure (m₀, m₁)
  recv _ c b := pure (if b then c.2 else c.1)

theorem trivialPlainOT_isPolyBounded : trivialPlainOT.IsPolyBounded 0 0 where
  send κ m₀ m₁ := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  recv κ c b := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem trivialPlainOT_acceptProb (κ : ℕ) (b : Bool) :
    trivialPlainOT.acceptProb κ b = 1 := by
  have h : (2 : ℝ≥0∞).toNNReal * (2 : ℝ≥0∞).toNNReal⁻¹ = 1 := by
    rw [mul_inv_cancel₀]
    simp [ENNReal.toNNReal_eq_zero_iff]
  cases b <;>
    simp [PlainSenderOT.acceptProb, PlainSenderOT.acceptGame, trivialPlainOT,
      Game.succProbability, ProbComp.eval_bind, PMF.bind_const, h]

/-- `trivialPlainOT` compiles to a `0`-call-bounded protocol. -/
example : trivialPlainOT.toProtocol.PolyBounded (0 + 0) :=
  trivialPlainOT.toProtocol_polyBounded trivialPlainOT_isPolyBounded

/-- `trivialPlainOT` is perfectly complete, yet cannot UC-realize `fot Bool`. -/
theorem not_realizes_trivialPlainOT : ¬ Realizes trivialPlainOT.toProtocol (fot Bool) := by
  refine not_realizes_fot_of_plainSenderOT (pR := 0) trivialPlainOT_isPolyBounded.recv
    (c := (1 / 2 : ℝ≥0)) (by norm_num) (Filter.Eventually.of_forall fun κ => ?_)
  rw [trivialPlainOT_acceptProb, trivialPlainOT_acceptProb]
  norm_num

/-! ### `fsfe`: 2-party `otSFE` and 3-party `xor3SFE` examples -/

/-- Zero-error UC realization of `fot (Fin 4)` via `otInSFEHybrid` over `otSFE (Fin 4)`. -/
example : Realizes (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (fot (Fin 4)) :=
  realizes_fot_of_otInSFEHybrid (Fin 4)

/-- Composition corollary: any protocol realizing `otSFE (Fin 4)` yields `fot (Fin 4)`. -/
example {NQ NR : Type}
    (π : Protocol 2 (SFEInput (OTMessages (Fin 4) ⊕ Bool)) (SFEOutput (Unit ⊕ Fin 4)) NQ NR)
    (hπ : Realizes π (otSFE (Fin 4))) :
    Realizes (compose (otInSFEHybrid (Fin 4)) π) (fot (Fin 4)) :=
  realizes_fot_of_realizes_otSFE hπ

/-- Boundary check for `otInSFEHybrid` simulation (`C = {0}`): when corrupted sender `0` submits a
malformed `.inr` input, `.deliver 1` runs on `otSFE`, and a subsequent `.abort` arrives, both the
real execution and `(fot, otInSFESim)` agree and evaluate to `true` (honest receiver `1` observes
`none`, not `some .aborted`). -/
example (κ : ℕ) (z : List Bool) :
    let env : Environment 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
        (RoutedNetQ 2 (OTInput (Fin 4))
          (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages (Fin 4) ⊕ Bool)) (SFEBackdoor 2)))
        (RoutedNetR (OTOutput (Fin 4))
          (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ Fin 4)) (SFEBackdoorReply 2))) := fun _ _ => do
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inl ((0 : Fin 2), .input (.inr false))))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inl ((1 : Fin 2), .choose true))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inr (.deliver 1)))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inr .abort))))
      let out ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inl ((1 : Fin 2), .query))
      return decide (out = none)
    exec (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (dummyAdversary 2 _ _)
        {0} env κ z =
      exec (fot (Fin 4)).toProtocol (otInSFESim (Fin 4)) {0} env κ z ∧
    (exec (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (dummyAdversary 2 _ _)
        {0} env κ z).eval = PMF.pure true := by
  refine ⟨exec_compose_otInSFEHybrid_eq (Fin 4) {0} _ κ z, ?_⟩
  rw [exec_compose_dummy, exec_dummyAdversary]
  simp only [absorbHybrid, Machine.run, Machine.link, routeCorrupt, hybridWrap, otInSFEHybrid,
    corruptRouter, routeNet, liftParty, queryParty, queryAdv, StateT.run_map, StateT.run_lift,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_map,
    ProbOracleComp.sample_pure, pure_bind, bind_pure_comp, Functor.map_map,
    Finset.mem_singleton, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
  simp [otSFE, IdealFunctionality.toProtocol, fsfe, SFEState.input, SFEState.backdoor, StateT.run,
    ProbOracleComp.sample_pure, SFEState.allSubmitted, SFEState.partyOutput, SFEState.eval?,
    otEvalFn, Fin.forall_fin_two, Function.update_self, Function.update_of_ne]

/-- Semantic difference witness: selective `.deliver 0` followed by `.abort` in `otSFE`. -/
example :
    (((otSFE (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .input (.inl ⟨1, 3⟩)))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .input (.inr true)))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let r₁Before ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
      let r₀After ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))
      let r₁After ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      return (r₁Before, r₀After, r₁After)).eval =
      PMF.pure (none, some (.output (.inl ())), some .aborted) :=
  otSFE_selective_deliver_zero ⟨(1 : Fin 4), 3⟩ true 0

/-- 3-party Boolean XOR function `x ↦ (x₀ ⊕ x₁ ⊕ x₂)` given to every party. -/
def xor3Fn (x : Fin 3 → Bool) : Fin 3 → Bool := fun _ => x 0 ^^ x 1 ^^ x 2

/-- 3-party SFE for `xor3Fn`: honest evaluation delivers `x 0 ^^ x 1 ^^ x 2` to party `2`. -/
example (x : Fin 3 → Bool) (κ : ℕ) (z : List Bool) :
    (exec (fsfe xor3Fn).toProtocol (dummyAdversary 3 _ _) ∅
      (honestSFEEnv xor3Fn x 2) κ z).eval = PMF.pure true :=
  eval_exec_honestSFEEnv xor3Fn x 2 κ z

/-- 3-party SFE for `xor3Fn`: abort delivers `some .aborted` to party `1`. -/
example (x : Fin 3 → Bool) (κ : ℕ) (z : List Bool) :
    (exec (fsfe xor3Fn).toProtocol (dummyAdversary 3 _ _) ∅
      (abortSFEEnv x 1) κ z).eval = PMF.pure true :=
  eval_exec_abortSFEEnv xor3Fn x 1 κ z

/-- 3-party `fsfe`: early `.deliver 0` before all 3 submit is ignored, and repeated `.input` by
party `1` is rejected (`x = ![true, false, false]`, not `![true, true, false]`). -/
example :
    (((fsfe xor3Fn).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.input true))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 3), SFEInput.input false))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 3), SFEInput.input true))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let early ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      let _ ← ProbOracleComp.query (Sum.inl ((2 : Fin 3), SFEInput.input false))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let final ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return (early, final)).eval =
      PMF.pure (none, some (SFEOutput.output true)) := by
  simp [Machine.run, Machine.link, fsfe, SFEState.input, SFEState.backdoor,
    IdealFunctionality.toProtocol, SFEState.allSubmitted, SFEState.partyOutput, SFEState.eval?,
    xor3Fn, StateT.run, ProbOracleComp.sample_pure, Fin.forall_fin_succ, Function.update_self,
    Function.update_of_ne]

/-- 3-party honest-input privacy witness (`C = {0}`): two input vectors `![false, false, true]` and
`![false, true, false]` agreeing on `C = {0}` and having the same XOR `true` produce identical
corrupt-party and backdoor behavior even after `.deliver 0`. -/
theorem xor3_post_output_privacy_witness (κ : ℕ) :
    let x₁ : Fin 3 → Bool := ![false, false, true]
    let x₂ : Fin 3 → Bool := ![false, true, false]
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3)))
        (Option (SFEOutput Bool)) := do
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let out ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return match out with | .inl r => r | .inr _ => none
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
        (liftNet netProg) { inputs := fun i => some (x₁ i) })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
          (liftNet netProg) { inputs := fun i => some (x₂ i) })).eval := by
  refine eval_runFrom_fsfe_corrupt_inputs_eq ({0} : Finset (Fin 3)) xor3Fn κ
    (fun i hi => by simp only [Finset.mem_singleton] at hi; subst hi; rfl)
    (fun _ => false) false _

/-- 3-party pre-output privacy witness (`C = {0}`): when party `2` has not yet submitted,
honest party `1`'s input (`false` vs. `true`) is completely hidden from `C = {0}` and the
backdoor, even if the adversary attempts `.deliver 0`. -/
theorem xor3_pre_allSubmitted_privacy_witness (κ : ℕ) :
    let s₁ : SFEState 3 Bool := { inputs := ![some false, some false, none] }
    let s₂ : SFEState 3 Bool := { inputs := ![some false, some true, none] }
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3)))
        (Option (SFEOutput Bool)) := do
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let out ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return match out with | .inl r => r | .inr _ => none
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
        (liftNet netProg) s₁)).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
          (liftNet netProg) s₂)).eval := by
  refine eval_runFrom_fsfe_corrupt_preAllSubmitted_eq ({0} : Finset (Fin 3)) xor3Fn κ
    ⟨fun i hi => by simp only [Finset.mem_singleton] at hi; subst hi; rfl,
     fun i => by fin_cases i <;> rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    ⟨2, by decide, rfl⟩ _

/-- Monotonicity check for `fsfe`: once party `0` submits `true`, any reachable post-execution state
preserves `inputs 0 = some true`. -/
example (prog : ProbOracleComp
      (protocolSpec 3 (SFEInput Bool) (SFEOutput Bool)
        (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
        (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3))) Unit)
    {x : Unit × SFEState 3 Bool}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fsfe xor3Fn).toProtocol 0 ∅)).runFrom prog
        { inputs := ![some true, none, none] })).support) :
    x.2.inputs 0 = some true :=
  (SFEState.monotone_of_mem_support_runFrom xor3Fn 0 ∅ prog
    { inputs := ![some true, none, none] } hx).inputs_lock 0 true rfl

end CslibFrontierTests.Crypto.UCFunctionalities

/-!
## Tests for subroutine replacement and call-bounded UC composition

The one-party hybrid protocol `relay` answers every input by asking its subroutine. Composed with
the functionality `bitFunc b`, which answers every input with `b`, the environment `askParty` sees
`b` whatever the adversary (`eval_exec_compose_relay`): the composed protocol really runs the
subroutine. Consequently, `relay` composed with `bitFunc true` does not emulate `relay` composed
with `bitFunc false` (`not_emulatesDummyWithin_compose_relay`), so the conclusion of the
call-bounded composition theorem (`UC.Emulates.compose`, #6043) is not trivially true. That theorem
is instantiated on self-emulation, with the explicit simulator budget and error it produces, and the
budgets of the composed protocol and of the absorbed environment are checked on `relay`.
-/

namespace CslibFrontierTests.Crypto.UCComposition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- The one-party functionality answering every input with the bit `b`. -/
def bitFunc (b : Bool) : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some b)
  onBackdoor _ := pure ()

/-- The one-party hybrid protocol that answers each input by passing it to its subroutine. -/
def relay : HybridProtocol 1 Unit Bool Unit Unit Unit Bool := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl p => StateT.lift (ProbOracleComp.query (spec := partySpec 1 Unit Bool) p)
    | .inr _ => pure () }

theorem relay_polyBounded : relay.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | q
  · change OracleComp.IsQueryBounded
      ((fun a => (a, s)) <$> ProbOracleComp.query (spec := partySpec 1 Unit Bool) p) 1
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Ideal functionalities make no calls. -/
theorem bitFunc_polyBounded (b : Bool) : (bitFunc b).toProtocol.PolyBounded 0 := fun κ C =>
  ⟨OracleComp.IsCostBounded.pure _ _, fun q s => by
    rcases q with p | q <;> exact OracleComp.IsCostBounded.pure _ _⟩

/-- Activate party `0` once and output whether it answered `true`. -/
def askParty {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ => do
  let r ← ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl (0, ()))
  return decide (r = some true)

theorem askParty_polyBounded {AdvQ AdvR : Type} :
    (askParty : Environment 1 Unit Bool AdvQ AdvR).PolyBounded 1 := fun κ z => by
  rw [Polynomial.eval_one]
  simp only [askParty, bind_pure_comp, ProbOracleComp.query]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- With no corruptions, the environment sees the subroutine's bit through `relay`, whatever the
adversary. -/
theorem eval_exec_compose_relay (b : Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (compose relay (bitFunc b).toProtocol) S ∅ askParty κ z).eval = PMF.pure b := by
  simp only [exec, Machine.run, Machine.link, askParty, execMachine, Machine.comp,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  simp only [liftAdversary, Machine.liftRight, StateT.run, compose, Machine.comp, corruptRouter,
    hybridWrap, relay, bitFunc, IdealFunctionality.toProtocol, interp_norm,
    ProbOracleComp.sample_pure, Finset.notMem_empty, ↓reduceIte, bind_pure_comp, map_pure,
    Fin.isValue, StateT.lift, Machine.runFrom_map, Machine.runFrom_query, Prod.map_apply, id_eq,
    Machine.closeProgram_pure, ProbComp.eval_map, liftParty]
  calc _ = PMF.map (Function.const _ b) _ := by congr 1 with a : 1; cases b <;> rfl
    _ = PMF.pure b := PMF.map_const _ _

/-- The environment `askParty` tells `relay` with `bitFunc true` from `relay` with `bitFunc false`
against every simulator. -/
theorem advantage_compose_relay
    (S : Adversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (κ : ℕ) (z : List Bool) :
    advantage (compose relay (bitFunc true).toProtocol) (compose relay (bitFunc false).toProtocol)
      (dummyAdversary 1 _ _) S ∅ askParty κ z = 1 := by
  rw [advantage, eval_exec_compose_relay, eval_exec_compose_relay, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The conclusion of the composition theorem is not vacuous: `relay` composed with `bitFunc true`
does not emulate `relay` composed with `bitFunc false`, for any simulator budget and any error
below `1`. -/
theorem not_emulatesDummyWithin_compose_relay (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ε 1 0 < 1) :
    ¬ EmulatesDummyWithin (compose relay (bitFunc true).toProtocol)
      (compose relay (bitFunc false).toProtocol) pD ε := by
  rintro ⟨S, -, hadv⟩
  have := hadv ∅ askParty 1 askParty_polyBounded 0 []
  rw [advantage_compose_relay] at this
  exact absurd hε (not_lt.mpr this)

/-- The dummy adversary simulates itself with zero error. -/
theorem emulatesDummyWithin_refl (b : Bool) :
    EmulatesDummyWithin (bitFunc b).toProtocol (bitFunc b).toProtocol 1 (fun _ _ => 0) :=
  ⟨dummyAdversary 1 _ _, dummyAdversary_polyBounded 1 _ _, fun _ _ _ _ _ _ => by simp⟩

/-- The composition theorem for dummy-adversary simulators, on `relay`: the composed simulator has
budget `1 + 1`, and the error is evaluated at the absorbed environment budget. -/
example (b : Bool) :
    EmulatesDummyWithin (compose relay (bitFunc b).toProtocol)
      (compose relay (bitFunc b).toProtocol) (1 + 1) (fun _ _ => 0) :=
  (emulatesDummyWithin_refl b).compose relay_polyBounded

/-- The concrete composition theorem on `relay`, with its explicit simulator overhead. -/
example (b : Bool) :
    EmulatesWithin (compose relay (bitFunc b).toProtocol) (compose relay (bitFunc b).toProtocol)
      (compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)) (fun _ _ _ => 0) :=
  ((emulatesDummyWithin_refl b).emulatesWithin).compose relay_polyBounded

/-- Evaluation check for `eval_compSimPoly` on the composed simulator overhead above. -/
example (κ : ℕ) :
    (compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)).eval κ =
      κ * (2 * κ + 5) + (2 * κ + 4) := by
  simp only [eval_compSimPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Signature check for `RealizesWithin.compose_trans` on `relay` and `bitFunc b` with a
hypothetical outer realization `hρG` (not a security claim; non-vacuity of composition is
`not_emulatesDummyWithin_compose_relay`). -/
example {GQ GR : Type} (b : Bool) (G : IdealFunctionality 1 Unit Bool GQ GR)
    (g' : Polynomial ℕ) (ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hρG : RealizesWithin (compose relay (bitFunc b).toProtocol) G g' ε') :
    RealizesWithin (compose relay (bitFunc b).toProtocol) G
      (g'.comp (Polynomial.X + compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => 0 +
        ε' ((compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)).comp
          (Polynomial.X + pA)) pZ κ) :=
  RealizesWithin.compose_trans relay_polyBounded
    (show RealizesWithin (bitFunc b).toProtocol (bitFunc b) (compSimPoly 1) (fun _ _ _ => 0) from
      (emulatesDummyWithin_refl b).emulatesWithin) hρG

/-- The asymptotic composition theorem on `relay`. -/
example (b : Bool) :
    Emulates (compose relay (bitFunc b).toProtocol) (compose relay (bitFunc b).toProtocol) :=
  (Emulates.refl _).compose relay_polyBounded

/-- The composed protocol has a polynomial budget, and absorbing `relay` into `askParty` gives an
environment of the subroutine with budget `absorbPoly 1 1`, that is, `1 + 1 + 1 * (1 + 2) = 5`
calls. -/
example (C : Finset (Fin 1)) (b : Bool) :
    (compose relay (bitFunc b).toProtocol).PolyBounded ((1 + 1) * (0 + 1) + 0) ∧
      (absorbHybrid (NQ := Unit) (NR := Unit) C relay askParty).PolyBounded (absorbPoly 1 1) ∧
      ∀ κ, (absorbPoly 1 1).eval κ = 5 :=
  ⟨compose_polyBounded relay_polyBounded (bitFunc_polyBounded b),
    absorbHybrid_polyBounded C relay_polyBounded askParty_polyBounded, fun κ => by simp⟩

/-!
### Concrete UC composition and sharpness witnesses
-/

section ConcreteComposition

private abbrev NQ₁ := RoutedNetQ 1 Unit Unit
private abbrev NR₁ := RoutedNetR Bool Unit
private abbrev NQ₂ := RoutedNetQ 1 Unit (Unit ⊕ NQ₁)
private abbrev NR₂ := RoutedNetR Bool (Unit ⊕ NR₁)

private theorem dummy₁_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 NQ₁ NR₁ κ C).IsBounded 1 :=
  Machine.isBounded_id _

private theorem dummy₂_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 NQ₂ NR₂ κ C).IsBounded 1 :=
  Machine.isBounded_id _

/-- At `k = 2` and `L = 5`, `compose_indistinguishableWithin` certifies a simulator of call
budget `ucCompSimBound (1 + 1) 1 = 5` and, for one outer call, the error
`ucAbsorbBound (ucAbsorbBound 1 1) 2 / 2 ^ 5 = 23 / 32 < 1`. The exact advantage against that
simulator is `1 - (1 - 1 / 32) ^ 2 = 63 / 1024`, above the single-call subroutine error `1 / 32`
and below the certified bound. -/
example (κ : ℕ) :
    let S := compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂)
    let adv := Game.advantage
      (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto 5)) ⟨∅, askOnceEnv, []⟩ κ)
      (ucGame (compose (orRepeatHybrid 2) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ)
    (S κ ∅).IsBounded 5 ∧ adv ≤ (23 : ℝ≥0) / 32 ∧ (23 : ℝ≥0) / 32 < 1 ∧
      adv = (63 : ℝ≥0) / 1024 ∧ (1 : ℝ≥0) / 32 < adv := by
  intro S adv
  have hSub : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) :=
    bernStepProto_dummy_indistinguishableWithin 5
  have hComp := compose_indistinguishableWithin (orRepeatHybrid_isBounded 2) dummy₁_isBounded
    hSub (dummyAdversary 1 NQ₂ NR₂) dummy₂_isBounded
  have hexact : adv = (63 : ℝ≥0) / 1024 := by
    rw [show adv = _ from advantage_compose_bernStep_eq 2 5 S κ, ← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
    norm_num
  have hbound : adv ≤ (23 : ℝ≥0) / 32 := by
    have h := hComp.2 κ 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls κ)
    rw [← ucDummyGame] at h
    dsimp only [adv, S, NQ₁, NR₁, NQ₂, NR₂] at h ⊢
    exact h.trans_eq (by norm_num [ucAbsorbBound])
  exact ⟨hComp.1 κ ∅, hbound, by norm_num, hexact, by
    rw [hexact]
    norm_num⟩

/-- The transfers for an arbitrary admission predicate, with a resource `Bool × ℕ` that is not a
call count and an admission that requires an empty corruption set in addition to a call budget.
The corruption condition passes through both absorbed tests unchanged, and the call budget
through `ucWithinCalls_ucAbsorbTest` and `ucWithinCalls_ucAbsorbHybridTest`. -/
example :
    Game.IndistinguishableWithin
      (ucGame (compose (orRepeatHybrid 2) (bernStepProto 5)) (dummyAdversary 1 NQ₂ NR₂))
      (ucGame (compose (orRepeatHybrid 2) falseStepProto)
        (compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂)))
      (fun κ (r : Bool × ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test)
      (fun _ r => ((ucAbsorbBound (ucAbsorbBound r.2 1) 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) := by
  have hSub : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁))
      (fun κ (q : ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ q test)
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) :=
    fun κ q test h => bernStepProto_dummy_indistinguishableWithin 5 κ q test h.2
  have htr : ∀ κ (r : Bool × ℕ) (test : UCTest 1 Unit Bool NQ₂ NR₂),
      (test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test) →
      ((ucAbsorbHybridTest (orRepeatHybrid 2)
          (ucAbsorbTest (dummyAdversary 1 NQ₂ NR₂) test)).corrupted = ∅ ∧
        ucWithinCalls κ (ucAbsorbBound (ucAbsorbBound r.2 1) 2)
          (ucAbsorbHybridTest (orRepeatHybrid 2)
            (ucAbsorbTest (dummyAdversary 1 NQ₂ NR₂) test))) := by
    intro κ r test h
    refine ⟨h.1, ?_⟩
    have h1 := ucWithinCalls_ucAbsorbTest (A := dummyAdversary 1 NQ₂ NR₂) (test := test)
        (dummy₂_isBounded κ _) h.2
    exact ucWithinCalls_ucAbsorbHybridTest (ρ := orRepeatHybrid 2)
      (orRepeatHybrid_isBounded 2 κ _) h1
  exact compose_indistinguishableWithin_of_transfer (ρ := orRepeatHybrid 2)
    (WithinOut := fun κ (r : Bool × ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test)
    (WithinSub := fun κ (q : ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ q test)
    (mapRes := fun _ r => ucAbsorbBound (ucAbsorbBound r.2 1) 2)
    (ε := fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5))
    (dummyAdversary 1 NQ₂ NR₂) htr hSub

/-- A two-hop chain through three distinct protocols: `bernStepProto 5` to `bernStepProto 6`
(error `qZ / 32 + qZ / 64`, through `falseStepProto`) and `bernStepProto 6` to `falseStepProto`
(error `qZ / 64`). Chaining `compSim_indistinguishableWithin` with
`Game.IndistinguishableWithin.trans` for the dummy adversary gives a simulator of call budget
`ucCompSimBound 1 (ucCompSimBound 1 1) = 7`. For one call the first error is charged at
`ucAbsorbBound 1 1 = 5` calls and the second at the intermediate simulator's
`ucAbsorbBound 1 3 = 9` calls, for a total of `5 / 32 + 5 / 64 + 9 / 64 = 3 / 8 < 1`. -/
example (κ : ℕ) :
    let S := compSim (dummyAdversary 1 NQ₁ NR₁)
      (compSim (dummyAdversary 1 NQ₁ NR₁) (dummyAdversary 1 NQ₁ NR₁))
    (S κ ∅).IsBounded 7 ∧
      Game.advantage
        (ucGame (bernStepProto 5) (dummyAdversary 1 NQ₁ NR₁) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame falseStepProto S ⟨∅, askOnceEnv, []⟩ κ) ≤ (3 : ℝ≥0) / 8 := by
  intro S
  have h₁₂ : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame (bernStepProto 6) (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5) + (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 6)) :=
    (bernStepProto_dummy_indistinguishableWithin 5).trans
      (bernStepProto_dummy_indistinguishableWithin 6).symm
  have ⟨hB₁, hG₁⟩ := compSim_indistinguishableWithin dummy₁_isBounded h₁₂
    (dummyAdversary 1 NQ₁ NR₁) dummy₁_isBounded
  have ⟨hB₂, hG₂⟩ := compSim_indistinguishableWithin dummy₁_isBounded
    (bernStepProto_dummy_indistinguishableWithin 6) _ hB₁
  refine ⟨hB₂ κ ∅, ?_⟩
  exact ((hG₁.trans hG₂) κ 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls κ)).trans_eq
    (by norm_num [ucAbsorbBound, ucCompSimBound])

/-- At `k = 2` and `L = 1` the exact advantage of one outer call is
`1 - (1 - 1 / 2) ^ 2 = 3 / 4` against every simulator `S`: strictly above the single-call
subroutine error `1 / 2`, so the factor `1` fails, and strictly below the union bound
`2 * (1 / 2) = 1`. By `not_compose_factor_lt`, no composition bound with factor `3 / 2` in place
of `2` holds for all coin parameters `L`, whatever simulators are used. -/
example (S : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂) (κ : ℕ) :
    let adv := Game.advantage
      (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto 1)) ⟨∅, askOnceEnv, []⟩ κ)
      (ucGame (compose (orRepeatHybrid 2) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ)
    adv = (3 : ℝ≥0) / 4 ∧ (1 : ℝ≥0) / 2 ^ 1 < adv ∧ adv < 2 * ((1 : ℝ≥0) / 2 ^ 1) ∧
      ¬ ∀ L : ℕ, ∃ S' : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂,
        Game.IndistinguishableWithin
          (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto L)))
          (ucGame (compose (orRepeatHybrid 2) falseStepProto) S') ucWithinCalls
          (fun _ qZ => (qZ : ℝ≥0) * ((3 / 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L))) := by
  intro adv
  have hexact : adv = (3 : ℝ≥0) / 4 := by
    rw [show adv = _ from advantage_compose_bernStep_eq 2 1 S κ, ← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
    norm_num
  refine ⟨hexact, by
      rw [hexact]
      norm_num,
    by
      rw [hexact]
      norm_num,
    fun hall => ?_⟩
  obtain ⟨L, -, hno⟩ := not_compose_factor_lt 2 (c := 3 / 2) (by norm_num)
  obtain ⟨S', hS'⟩ := hall L
  exact hno S' _ (by simp) hS'

/-- `thresholdProto 2` has error `0` against `falseCountProto` for one call
(`if qZ < 2 then 0 else 1` at `qZ = 1`). Composed with `orRepeatHybrid 2`, that error function
used without absorbing the hybrid fails for every simulator `S`. By contrast, for
`thresholdProto 8` (above the absorbed budget `ucAbsorbBound 1 2 = 7`),
`compose_dummy_indistinguishableWithin` certifies error `0 < 1` at one outer call. -/
example (S : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂) :
    (¬ Game.IndistinguishableWithin
        (ucDummyGame (compose (orRepeatHybrid 2) (thresholdProto 2)))
        (ucGame (compose (orRepeatHybrid 2) falseCountProto) S)
        ucWithinCalls (fun _ qZ => if qZ < 2 then 0 else 1)) ∧
      ((if ucAbsorbBound 1 2 < 8 then (0 : ℝ≥0) else 1) < 1 ∧
        Game.IndistinguishableWithin
          (ucDummyGame (compose (orRepeatHybrid 2) (thresholdProto 8)))
          (ucGame (compose (orRepeatHybrid 2) falseCountProto)
            (hybridSim (dummyAdversary 1 NQ₁ NR₁)))
          ucWithinCalls (fun _ qZ => if ucAbsorbBound qZ 2 < 8 then 0 else 1)) :=
  ⟨not_compose_threshold_of_budget_lt (qSub := fun qZ _ => qZ) (by decide) S,
    ⟨by norm_num [ucAbsorbBound],
      compose_dummy_indistinguishableWithin (orRepeatHybrid_isBounded 2)
        (thresholdProto_dummy_indistinguishableWithin 8)⟩⟩

end ConcreteComposition

end CslibFrontierTests.Crypto.UCComposition

/-! ## Concrete `0`-error UC broadcast checks and sharpness -/

namespace CslibFrontierTests.Crypto.ConcreteUcBroadcast

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private inductive BroadcastFaultMode
  | equivocating
  | tampering

private def recordFaultyPoll {n : ℕ} (v : Bool) (s : BroadcastAuditState n Bool) :
    Option (BroadcastOutput Bool) × BroadcastAuditState n Bool :=
  let o : BroadcastOutput Bool := .delivered (some v)
  let equiv' := s.equivocated ||
    match s.firstDelivered with
    | some o₀ => decide (o₀ ≠ o)
    | none => false
  let badValid' := s.validityBroken ||
    (!s.bc.senderCorrupt && decide (some v ≠ s.bc.submitted))
  (some o,
    { bc := s.bc
      firstDelivered := s.firstDelivered.or (some o)
      equivocated := equiv'
      validityBroken := badValid' })

private def fbcFaulty (mode : BroadcastFaultMode) (n : ℕ) (sender : Fin n) :
    IdealFunctionality n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) where
  State := BroadcastAuditState n Bool
  init _ C := pure { bc := { senderCorrupt := decide (sender ∈ C) } }
  onInput i x s :=
    match x with
    | .broadcast _ => pure (s.onInput sender i x)
    | .poll =>
      pure (recordFaultyPoll (match mode with
        | .equivocating => decide (i.val = 1)
        | .tampering => true) s)
  onBackdoor q s := pure (s.onBackdoor q)

private noncomputable def execFaultyAuditState (mode : BroadcastFaultMode) {n : ℕ}
    {AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
    (test : UCTest n (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR)
    (κ : ℕ) : ProbComp (BroadcastAuditState n Bool) :=
  Machine.closeProgram
    (ProbOracleComp.sample
        (execMachine (fbcFaulty mode n sender).toProtocol A κ test.corrupted).init >>=
      fun st =>
        (fun (_, (_, st')) => st') <$>
          (execMachine (fbcFaulty mode n sender).toProtocol A κ test.corrupted).runFrom
            (test.env κ test.aux) st)

private noncomputable def faultyAgreementGame (mode : BroadcastFaultMode) {n : ℕ}
    {AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
    (test : UCTest n (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR)
    (κ : ℕ) : Game :=
  (execFaultyAuditState mode sender A test κ).eval.map BroadcastAuditState.equivocated

private noncomputable def faultyValidityGame (mode : BroadcastFaultMode) {n : ℕ}
    {AdvQ AdvR : Type} (sender : Fin n)
    (A : ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) AdvQ AdvR)
    (test : UCTest n (BroadcastInput Bool) (BroadcastOutput Bool) AdvQ AdvR)
    (κ : ℕ) : Game :=
  (execFaultyAuditState mode sender A test κ).eval.map BroadcastAuditState.validityBroken

private noncomputable def taggedTagAdv (n : ℕ) :
    ExecAdversary n (BroadcastInput Bool) (BroadcastOutput Bool)
      (BroadcastBackQ n Bool) (BroadcastBackR n Bool) Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun _ => pure false }

private noncomputable def corruptSenderPollEnv :
    Environment 3 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool :=
  fun _ _ => do
    let _ ← queryParty (In := BroadcastInput Bool) (Out := BroadcastOutput Bool)
      (AdvQ := Bool) (AdvR := Bool) 0 .poll
    let _ ← queryParty (In := BroadcastInput Bool) (Out := BroadcastOutput Bool)
      (AdvQ := Bool) (AdvR := Bool) 1 .poll
    pure true

private noncomputable def honestPollEnv :
    Environment 1 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool :=
  fun _ _ => do
    let _ ← queryParty (In := BroadcastInput Bool) (Out := BroadcastOutput Bool)
      (AdvQ := Bool) (AdvR := Bool) 0 .poll
    pure false

private theorem succProbability_equivocating_equivAttack (κ : ℕ) :
    (faultyAgreementGame .equivocating (2 : Fin 3) (taggedTagAdv 3)
      { corrupted := {2}, env := corruptSenderPollEnv, aux := [] } κ).succProbability = 1 := by
  have heval : (execFaultyAuditState .equivocating (2 : Fin 3) (taggedTagAdv 3)
      { corrupted := {2}, env := corruptSenderPollEnv, aux := [] } κ).eval =
      PMF.pure
        { bc := { senderCorrupt := true }
          firstDelivered := some (.delivered (some false))
          equivocated := true
          validityBroken := false } := by
    simp only [execFaultyAuditState, corruptSenderPollEnv, queryParty,
      execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fbcFaulty, taggedTagAdv,
      Machine.closeProgram_bind, Machine.closeProgram_map, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_map, StateT.run_lift, StateT.run_pure,
      interp_norm, ProbOracleComp.sample_pure, bind_pure_comp, map_pure, pure_bind,
      Finset.mem_singleton, decide_true, Fin.isValue]
    rfl
  rw [Game.succProbability_eq_one_iff]
  change ((execFaultyAuditState .equivocating (2 : Fin 3) (taggedTagAdv 3)
      { corrupted := {2}, env := corruptSenderPollEnv, aux := [] } κ).eval.map
      BroadcastAuditState.equivocated) = PMF.pure true
  rw [heval]
  simp [PMF.map]

private theorem succProbability_tampering_tamperAttack (κ : ℕ) :
    (faultyValidityGame .tampering (0 : Fin 1) (taggedTagAdv 1)
      { corrupted := ∅, env := honestPollEnv, aux := [] } κ).succProbability = 1 := by
  have heval : (execFaultyAuditState .tampering (0 : Fin 1) (taggedTagAdv 1)
      { corrupted := ∅, env := honestPollEnv, aux := [] } κ).eval =
      PMF.pure
        { bc := { senderCorrupt := false }
          firstDelivered := some (.delivered (some true))
          equivocated := false
          validityBroken := true } := by
    simp only [execFaultyAuditState, honestPollEnv, queryParty,
      execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fbcFaulty, taggedTagAdv,
      Machine.closeProgram_map, Machine.runFrom_query, Machine.runFrom_map,
      StateT.run_lift, StateT.run_pure, interp_norm, ProbOracleComp.sample_pure,
      bind_pure_comp, map_pure, pure_bind, Finset.notMem_empty, decide_false,
      Fin.isValue]
    rfl
  rw [Game.succProbability_eq_one_iff]
  change ((execFaultyAuditState .tampering (0 : Fin 1) (taggedTagAdv 1)
      { corrupted := ∅, env := honestPollEnv, aux := [] } κ).eval.map
      BroadcastAuditState.validityBroken) = PMF.pure true
  rw [heval]
  simp [PMF.map]

/-- Step-level audit transition check for `BroadcastAuditState`: honest delivery sets
`firstDelivered`, mismatched `.poll` sets `equivocated`, `.onBackdoor` forwards unchanged,
and delivering `none` to an honest sender raises `validityBroken`. -/
example :
    let s0 : BroadcastAuditState 3 Bool := { bc := { senderCorrupt := false } }
    let (_, s1) := s0.onInput 0 0 (.broadcast true)
    let (_, s2) := s1.onBackdoor (.finalize (n := 3) (M := Bool))
    let (_, s2d) := s2.onBackdoor (.deliver 1)
    let (o1, s3) := s2d.onInput 0 1 .poll
    let s3Bad : BroadcastAuditState 3 Bool :=
      { s3 with
        bc := { s3.bc with outcome := some (some false), delivered := insert 2 s3.bc.delivered } }
    let (_, s4) := s3Bad.onInput 0 2 .poll
    let sNone : BroadcastAuditState 1 Bool :=
      { bc := { senderCorrupt := false, outcome := some none, delivered := {0} } }
    let (_, s5) := sNone.onInput 0 0 .poll
    o1 = some (.delivered (some true)) ∧
      s3.firstDelivered = some (.delivered (some true)) ∧
      s3.equivocated = false ∧ s3.validityBroken = false ∧
      s4.equivocated = true ∧ s5.validityBroken = true := by
  decide

/-- Concrete `0`-error agreement, validity, faithfulness (`exec_fbcAudit_eq_fbc`), and
exact `PMF.pure false` audit games under both corrupt-sender and honest-sender tests. -/
example :
    let A3 := taggedTagAdv 3
    let A1 := taggedTagAdv 1
    let test3 : UCTest 3 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool :=
      { corrupted := {2}, env := corruptSenderPollEnv, aux := [] }
    let test1 : UCTest 1 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool :=
      { corrupted := ∅, env := honestPollEnv, aux := [] }
    exec (fbcAudit (M := Bool) 3 2).toProtocol A3 {2} corruptSenderPollEnv 0 [] =
        exec (fbc 3 2 Bool).toProtocol A3 {2} corruptSenderPollEnv 0 [] ∧
      broadcastAgreementGame (M := Bool) 2 A3 test3 0 = PMF.pure false ∧
      broadcastValidityGame (M := Bool) 0 A1 test1 0 = PMF.pure false ∧
      Game.SuccWithin (broadcastAgreementGame (M := Bool) 2 A3)
        (fun _ (b : Bool) t => t.corrupted = {2} ∧ b = true) (fun _ _ => 0) ∧
      Game.SuccWithin (broadcastValidityGame (M := Bool) 0 A1)
        (fun _ (b : Bool) t => t.corrupted = ∅ ∧ b = false) (fun _ _ => 0) ∧
      (∀ s ∈ (execAuditState (M := Bool) 2 A3 test3 0).eval.support,
        s.equivocated = false ∧ s.validityBroken = false) := by
  intro A3 A1 test3 test1
  refine ⟨exec_fbcAudit_eq_fbc 2 A3 corruptSenderPollEnv {2} 0 [],
    broadcastAgreementGame_eq_pure_false 2 A3 test3 0,
    broadcastValidityGame_eq_pure_false 0 A1 test1 0,
    fbc_agreement_succWithin 2 A3 _,
    fbc_validity_succWithin 0 A1 _,
    fun s hs => ?_⟩
  have h1 := broadcastAgreementGame_eq_pure_false (M := Bool) 2 A3 test3 0
  have h2 := broadcastValidityGame_eq_pure_false (M := Bool) 2 A3 test3 0
  dsimp only [broadcastAgreementGame, broadcastValidityGame] at h1 h2
  have he : s.equivocated ∈ (PMF.pure false).support :=
    h1 ▸ (PMF.support_map BroadcastAuditState.equivocated _ ▸ Set.mem_image_of_mem _ hs)
  have hv : s.validityBroken ∈ (PMF.pure false).support :=
    h2 ▸ (PMF.support_map BroadcastAuditState.validityBroken _ ▸ Set.mem_image_of_mem _ hs)
  simp only [PMF.support_pure, Set.mem_singleton_iff] at he hv
  exact ⟨he, hv⟩

/-- Sharpness witnesses for `BroadcastConcrete`: neither equivocating nor tampering faulty
broadcast protocols satisfy `Game.SuccWithin` with error `< 1`. -/
example (κ : ℕ) :
    ¬ Game.SuccWithin
        (faultyAgreementGame .equivocating (2 : Fin 3) (taggedTagAdv 3))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) ∧
      ¬ Game.SuccWithin
        (faultyValidityGame .tampering (0 : Fin 1) (taggedTagAdv 1))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  ⟨Game.SuccWithin.not_of_lt κ ()
      ({ corrupted := {2}, env := corruptSenderPollEnv, aux := [] } :
        UCTest 3 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool) trivial
      (by rw [succProbability_equivocating_equivAttack]; norm_num),
    Game.SuccWithin.not_of_lt κ ()
      ({ corrupted := ∅, env := honestPollEnv, aux := [] } :
        UCTest 1 (BroadcastInput Bool) (BroadcastOutput Bool) Bool Bool) trivial
      (by rw [succProbability_tampering_tamperAttack]; norm_num)⟩

/-! ### Word ports and strict-PPT certificate at bit-string payloads -/

section BroadcastWordState

open Cslib.Probability Turing.MultiTapeTM

/-- Wire words of the bit-string ports at `n = 3`, including the malformed party index `4 ↦ 1`. -/
example :
    let party := broadcastPartyPort 3 Decoder.bits
    let back := broadcastBackPort 3 Decoder.bits
    party.query (1, .broadcast [true, false]) = [true, true, false, true, true, false] ∧
      party.queryDecoder.decode (encProd encUnary encBits (4, [true, true])) =
        (1, .broadcast [true]) ∧
      party.reply (some (.delivered none)) = [true] ∧
      party.reply (some (.delivered (some []))) = [true, true] ∧
      back.query .finalize = [false] ∧ back.query .poll = [true] ∧
      back.query (.corruptBroadcast none) = [false, true] ∧
      back.reply .ack = [] ∧
      (back.reply (.status (some [false]) none {1})).length = 16 := by
  decide

/-- Every query and reply of the bit-string ports round-trips, for every payload length. -/
example (m : List Bool) (o : Option (Option (List Bool))) (C : Finset (Fin 3)) :
    let party := broadcastPartyPort 3 Decoder.bits
    let back := broadcastBackPort 3 Decoder.bits
    party.queryDecoder.decode (party.query (2, .broadcast m)) = (2, .broadcast m) ∧
      back.queryDecoder.decode (back.query (.corruptBroadcast (some m))) =
        .corruptBroadcast (some m) ∧
      back.replyDecoder.decode (back.reply (.status (some m) o C)) = .status (some m) o C :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/-- Honest sender, `n = 3`: `submitted` is write-once, the adversary cannot override it, and only
the served party reads the word. -/
example :
    let s₀ : BroadcastState 3 (List Bool) := { senderCorrupt := false }
    let s₁ := (s₀.onInput 0 0 (.broadcast [true, false])).2
    let s₂ := (s₁.onInput 0 0 (.broadcast [])).2
    let s₃ := ((s₂.onBackdoor (.corruptBroadcast none)).2.onBackdoor .finalize).2
    let s₄ := (s₃.onBackdoor (.deliver 2)).2
    (s₄.onInput 0 2 .poll).1 = some (.delivered (some [true, false])) ∧
      (s₄.onInput 0 1 .poll).1 = none ∧ (s₃.onInput 0 2 .poll).1 = none := by
  decide

/-- Corrupt sender, `n = 2`: the first latched outcome is final, and it may be the fallback. -/
example :
    let s₀ : BroadcastState 2 (List Bool) := { senderCorrupt := true }
    let s₁ := (s₀.onBackdoor (.corruptBroadcast none)).2
    let s₂ := (s₁.onBackdoor (.corruptBroadcast (some [true]))).2
    let s₃ := ((s₂.onBackdoor (.deliver 0)).2.onBackdoor (.deliver 1)).2
    (s₃.onInput 0 0 .poll).1 = some (.delivered none) ∧
      (s₃.onInput 0 1 .poll).1 = some (.delivered none) := by
  decide

private def echoCaller (_ : ℕ) (z : List Bool) :
    ProbOracleComp (protocolSpec 2 (BroadcastInput (List Bool)) (BroadcastOutput (List Bool))
      (BroadcastBackQ 2 (List Bool)) (BroadcastBackR 2 (List Bool))) Bool := do
  let _ ← ProbOracleComp.query (.inl (0, .broadcast z))
  let _ ← ProbOracleComp.query (.inr .poll)
  return true

/-- Strict PPT with bit-string payloads and a reachable reply cap for a caller that broadcasts its
whole auxiliary input, although `Machine.IsReplyBounded` fails for the same functionality. -/
example (C : Finset (Fin 2)) :
    (fbc 2 0 (List Bool)).IsPPT (broadcastPartyPort 2 .bits) (broadcastBackPort 2 .bits) ∧
      Computational.ReplyCapOn (fbc 2 0 (List Bool)).toProtocol WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 2 .bits) (broadcastBackPort 2 .bits)) C
          echoCaller ∧
      ¬ Machine.IsReplyBounded (fbc 2 0 (List Bool)).toProtocol WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort 2 .bits) (broadcastBackPort 2 .bits)) := by
  refine ⟨fbc_isPPT 0 .bits, fbc_replyCapOn 0 .bits C (B := fun e => e.aux.length + 2)
    (by realize_ppt) fun e => ?_, not_isReplyBounded_fbc 0⟩
  refine OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ =>
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨?_, fun _ => OracleComp.QueriesSatisfy.pure _⟩⟩
  · exact Nat.le_of_eq (show e.aux.length + 2 = _ from rfl)
  · exact Nat.le_add_left 1 (e.aux.length + 1)

end BroadcastWordState

end CslibFrontierTests.Crypto.ConcreteUcBroadcast

/-!
## Concrete monitors, reply bounds, and separations for `SubmitLatchRel`
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSubmitLatch

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Value-level checks for the `SubmitLatchRel` combinators (`honest_outcome_eq_of_submitted`,
`outcome_eq_of_branch`, `comap`, `update`, and `foldl`) on `BroadcastState`. -/
example :
    let s₀ : BroadcastState 2 Bool := { senderCorrupt := false }
    let s₁ := (s₀.onInput 0 0 (.broadcast true)).2
    let s₂ := (s₁.onBackdoor .finalize).2
    let s₃ := (s₂.onInput 0 1 .poll).2
    let s₄ := (s₂.onBackdoor (.deliver 1)).2
    let arr : Fin 2 → BroadcastState 2 Bool := fun _ => s₀
    let step : BroadcastInput Bool → BroadcastState 2 Bool → BroadcastState 2 Bool :=
      fun x s => (s.onInput 0 0 x).2
    (∀ v, s₂.outcome = some v → s₂.submitted = some true ∧ v = some true) ∧
      s₃.outcome = s₄.outcome ∧
      (∀ j, BroadcastStepRel (arr j) (Function.update arr 0 s₁ j)) ∧
      ([.broadcast false, .poll].foldl (fun acc x => step x acc) s₁).submitted = some true ∧
      SubmitLatchRel (fun p : BroadcastState 2 Bool × Unit => p.1.senderCorrupt = false)
        (fun p => p.1.submitted) (fun p => p.1.outcome) (s₁, ()) (s₃, ()) := by
  intro s₀ s₁ s₂ s₃ s₄ arr step
  have rel₀₁ : BroadcastStepRel s₀ s₁ := broadcastStepRel_onInput 0 0 (.broadcast true) s₀
  have rel₁₂ : BroadcastStepRel s₁ s₂ := broadcastStepRel_onBackdoor .finalize s₁
  have rel₂₃ : BroadcastStepRel s₂ s₃ := broadcastStepRel_onInput 0 1 .poll s₂
  have rel₂₄ : BroadcastStepRel s₂ s₄ := broadcastStepRel_onBackdoor (.deliver 1) s₂
  refine ⟨fun v hv => rel₁₂.honest_outcome_eq_of_submitted rfl rfl rfl hv,
    SubmitLatchRel.outcome_eq_of_branch (v := some true) rfl rel₂₃ rel₂₄,
    SubmitLatchRel.update arr 0 rel₀₁,
    (SubmitLatchRel.foldl step (fun x s => broadcastStepRel_onInput 0 0 x s)
      [.broadcast false, .poll] s₁).submitted_mono true rfl,
    SubmitLatchRel.comap Prod.fst (t₁ := (s₁, ())) (t₂ := (s₃, ())) (rel₁₂.trans rel₂₃)⟩

/-- `fbc` call-budget bounds (`isBounded_execMachine`, `isQueryBounded_exec`), `submitLatchAudit`
execution faithfulness, and `0`-error outcome/per-step `Game.SuccWithin` witnesses. -/
example (κ : ℕ) :
    let A := dummyAdversary 2 (RoutedNetQ 2 (BroadcastInput Bool) (BroadcastBackQ 2 Bool))
      (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 2 Bool))
    let test : UCTest 2 (BroadcastInput Bool) (BroadcastOutput Bool)
        (RoutedNetQ 2 (BroadcastInput Bool) (BroadcastBackQ 2 Bool))
        (RoutedNetR (BroadcastOutput Bool) (BroadcastBackR 2 Bool)) :=
      { corrupted := {1}
        env := fun _ _ => queryParty 0 (.broadcast true) *> pure false
        aux := [] }
    (execMachine (fbc 2 0 Bool).toProtocol A κ {1}).IsBounded 1 ∧
      (exec (fbc 2 0 Bool).toProtocol A {1} test.env κ test.aux).IsQueryBounded 3 ∧
      (exec (submitLatchAudit (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome).toProtocol A {1}
          test.env κ test.aux).eval =
        (exec (fbc 2 0 Bool).toProtocol A {1} test.env κ test.aux).eval ∧
      submitLatchOutcomeGame (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false ∧
      submitLatchStepGame (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
        BroadcastState.submitted BroadcastState.outcome A test κ = PMF.pure false ∧
      Game.SuccWithin
        (submitLatchOutcomeGame (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome A)
        ucWithinCalls (fun _ _ => 0) ∧
      Game.SuccWithin
        (submitLatchStepGame (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
          BroadcastState.submitted BroadcastState.outcome A)
        ucWithinCalls (fun _ _ => 0) := by
  intro A test
  have hA : (A κ {1}).IsBounded 1 := Machine.isBounded_id _
  have hfbc : ((fbc 2 0 Bool).toProtocol κ {1}).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using fbc_polyBounded 2 0 Bool κ {1}
  have hZ : ucWithinCalls κ 1 test :=
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨by simpa using isBounded_execMachine hfbc hA,
    (isQueryBounded_exec hfbc hA hZ).mono (by simp),
    eval_exec_submitLatchAudit_eq (fbc 2 0 Bool) (fun st => !st.senderCorrupt)
      BroadcastState.submitted BroadcastState.outcome A {1} test.env κ test.aux,
    fbc_submitLatchOutcomeGame_eq_pure_false 0 A test κ,
    fbc_submitLatchStepGame_eq_pure_false 0 A test κ,
    fbc_submitLatchOutcome_succWithin 0 A ucWithinCalls,
    fbc_submitLatchStep_succWithin 0 A ucWithinCalls⟩

/-- `broadcastBoolPartyPort` reply encoding fits in at most `3` bits and yields
`ExecReplyBoundedOn` for `fbc` with `Bool` control port. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    let control : WordPort Unit Bool :=
      WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.bool
    let adv : ExecAdversary 2 (BroadcastInput Bool) (BroadcastOutput Bool)
        (BroadcastBackQ 2 Bool) (BroadcastBackR 2 Bool) Unit Bool :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ s => pure (false, s) }
    ((broadcastBoolPartyPort 2).reply (some (.delivered (some true)))).length ≤ 3 ∧
      Computational.ExecReplyBoundedOn (broadcastBoolPartyPort 2) control
        (fbc 2 0 Bool).toProtocol adv κ C 3 := by
  intro control adv
  have hCtl : ∀ r : Bool, (control.reply r).length ≤ 1 := fun b => by cases b <;> decide
  have hbd : Computational.ExecReplyBoundedOn (broadcastBoolPartyPort 2) control
      (fbc 2 0 Bool).toProtocol adv κ C 3 := by
    simpa using Computational.execReplyBoundedOn_fbc_bool (n := 2) hCtl 0 adv κ C
  exact ⟨broadcastBoolPartyPort_reply_length_le 2 _, hbd⟩

/-- Sharpness and separation witnesses for `SubmitLatchRel`: dropping `honest`, dropping the
prior-submission guard before honest finalization (`preemptLatchF`), or dropping only the write-once
`submitted.isNone` guard (`overwriteSubmitF`, `2` queries) each break `SubmitLatchRel` and refute
`Game.SuccWithin` below `1` under `ucWithinCalls`. -/
example (κ : ℕ) :
    (let s₁ : BroadcastState 1 Bool := { senderCorrupt := true, submitted := some true }
      let s₂ := (s₁.onBackdoor (.corruptBroadcast (some false))).2
      BroadcastStepRel s₁ s₂ ∧
        ¬ SubmitLatchRel (fun _ => true) BroadcastState.submitted BroadcastState.outcome s₁ s₂) ∧
      ¬ Game.SuccWithin
          (submitLatchOutcomeGame (fbc 1 0 Bool) (fun _ => true)
            BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
          ucWithinCalls (fun _ _ => 9 / 10) ∧
      ¬ Game.SuccWithin
          (submitLatchOutcomeGame (preemptLatchF 1 0 Bool) (fun st => !st.senderCorrupt)
            BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
          ucWithinCalls (fun _ _ => 9 / 10) ∧
      ¬ Game.SuccWithin
          (submitLatchStepGame (overwriteSubmitF 1 0 Bool) (fun st => !st.senderCorrupt)
            BroadcastState.submitted BroadcastState.outcome (dummyAdversary 1 _ _))
          ucWithinCalls (fun _ _ => 9 / 10) :=
  ⟨⟨fbc_corruptLatch_step_not_honestSubmitLatchRel.1,
      fbc_corruptLatch_step_not_honestSubmitLatchRel.2.1⟩,
    not_corruptSubmit_outcome_succWithin_lt κ (by norm_num),
    not_preemptLatch_outcome_succWithin_lt κ (by norm_num),
    not_overwriteSubmit_step_succWithin_lt κ (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteUcSubmitLatch

/-!
## Concrete zero-error bounds and sharpness witnesses for `fsig`

Checks on `CslibFrontier/Crypto/Protocols/UC/Functionality/SignatureConcrete.lean`:
* `exec_fsigMonitor_eq` identifies `fsigMonitor` with `fsig` on a seven-query honest signing and
  verification trace where completeness overrides `deliverVerify false` to `some (.verified true)`;
* a broken variant `fsigMonitorAcceptAll` (omitting Rule 2 unforgeability) allows the five-query
  environment `sigForgeAttack` to forge at `C = ∅` with probability `1` (refuting `< 1 / 2` under
  `Game.WithinQueries` via `Game.SuccWithin.not_of_lt`), while `sigForgeAttack` scores `0` against
  honest `fsigMonitor` under `fsig_unforgeable_succWithin`;
* a five-query corrupted-signer environment achieves forgery probability `1` against honest
  `fsigMonitor` once `0 ∈ C` (via `sigEventGame_dummyAdversary`), refuting `< 3 / 4` under
  `Game.WithinQueries` and showing `0 ∉ C` in `fsig_unforgeable_succWithin` cannot be dropped;
* `fsig_consistent_succWithin` and `fsig_complete_succWithin` hold with error `0` even when `0 ∈ C`
  on an active eleven-query Rule 2 -> Rule 3 consistency and corrupted-signer completeness trace.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcSignature

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

private def sigAcceptAllBackdoor (q : SigBackQ) (s : SigMonitorState) :
    SigBackR × SigMonitorState :=
  match q with
  | .deliverVerify ok =>
    match s.sig.pendingVerify with
    | some (pk, msg, sig) =>
      let sig' := { s.sig with
        pendingVerify := none
        verifyOut := some ok
        verifyTable := (ok, pk, msg, sig) :: s.sig.verifyTable }
      (.ack, { s with sig := sig', lastVerify := some (pk, msg, sig) })
    | none => (.ack, s)
  | q => SigMonitorState.backdoor q s

private def fsigMonitorAcceptAll :
    IdealFunctionality 2 SigInput SigOutput SigBackQ SigBackR where
  State := SigMonitorState
  init _ C := pure { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x s := pure (SigMonitorState.input i x s)
  onBackdoor q s := pure (sigAcceptAllBackdoor q s)

private noncomputable def sigAcceptAllDummyGame (ev : SigSecurityEvent)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR)) (κ : ℕ) : Game :=
  (Machine.closeEval ((corruptRouter C (fsigMonitorAcceptAll.toProtocol κ C)).runFrom
    (Z κ z) { sig := { signerCorrupt := decide ((0 : Fin 2) ∈ C) } })).map
    fun res => res.2.event ev

private def sigForgeAttack :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.verify [false] [true] [])
    let _ ← queryAdv (.inr (.deliverVerify true))
    let _ ← queryParty 1 .pollVerify
    pure true

private theorem sigForgeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (sigForgeAttack κ z).IsQueryBounded 5 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- On a seven-query honest signing and verification trace where the simulator proposes `false`,
`fsigMonitor` and `fsig` both evaluate to `PMF.pure true` (completeness overrides the verdict to
`.verified true`), matching `exec_fsigMonitor_eq`. -/
example (κ : ℕ) (z : List Bool) :
    let honestEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryParty 0 .keyGen
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 0 (.sign [true])
      let _ ← queryAdv (.inr (.deliverSign [true, false]))
      let _ ← queryParty 1 (.verify [false] [true] [true, false])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r ← queryParty 1 .pollVerify
      pure (r == some (.verified true))
    (exec fsigMonitor.toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval =
        PMF.pure true ∧
      (exec fsig.toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval = PMF.pure true := by
  intro honestEnv
  have hM : (exec fsigMonitor.toProtocol (dummyAdversary 2 _ _) ∅ honestEnv κ z).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [honestEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, fsigOnBackdoor,
      SigState.acceptsKey, SigState.acceptsSig, SigState.verdict, hasSignedPair, hasSignedMsg,
      hasAcceptedPk, lookupVerify, Finset.notMem_empty, ↓reduceIte, StateT.run]
  exact ⟨hM, by rw [← exec_fsigMonitor_eq (dummyAdversary 2 _ _) ∅ honestEnv κ z, hM]⟩

/-- Against the unsound variant `fsigMonitorAcceptAll` (omitting Rule 2 unforgeability at `C = ∅`),
`sigForgeAttack` makes `5` queries, achieves forgery probability `1`, and refutes any `< 1 / 2`
unforgeability bound under `Game.WithinQueries`. -/
example (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (sigForgeAttack κ z) 5 ∧
      Game.succProbability (sigAcceptAllDummyGame .forgery ∅ z sigForgeAttack κ) = 1 ∧
      ¬ Game.SuccWithin (sigAcceptAllDummyGame .forgery ∅ [])
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob : ∀ κ' z',
      Game.succProbability (sigAcceptAllDummyGame .forgery ∅ z' sigForgeAttack κ') = 1 := by
    intro κ' z'
    rw [Game.succProbability_eq_one_iff]
    uc_norm [sigAcceptAllDummyGame, sigForgeAttack, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitorAcceptAll, SigMonitorState.input,
      sigAcceptAllBackdoor, SigMonitorState.backdoor, SigMonitorState.event, fsigOnInput,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, fsigOnBackdoor,
      SigState.acceptsKey, hasAcceptedPk, hasSignedMsg, Finset.notMem_empty, ↓reduceIte,
      StateT.run]
  exact ⟨sigForgeAttack_isQueryBounded κ z, hprob κ z,
    Game.SuccWithin.not_of_lt 0 5 sigForgeAttack (sigForgeAttack_isQueryBounded 0 [])
      (lt_of_lt_of_eq (by norm_num) (hprob 0 []).symm)⟩

/-- Against honest `fsigMonitor` (`0 ∉ C`), `sigForgeAttack` has forgery probability `0`, while the
`5`-query budget `WithinExact5` still yields `Game.SuccWithin` error `0` via
`fsig_unforgeable_succWithin`. -/
example (κ : ℕ) :
    let WithinExact5 : ℕ → ℕ →
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) → Prop :=
      fun κ q Z => (Z κ []).IsQueryBounded q
    sigEventGame .forgery (dummyAdversary 2 _ _) ∅ [] sigForgeAttack κ = PMF.pure false ∧
      Game.succProbability
          (sigEventGame .forgery (dummyAdversary 2 _ _) ∅ [] sigForgeAttack κ) = 0 ∧
      WithinExact5 0 5 sigForgeAttack ∧
      Game.SuccWithin (sigEventGame .forgery (dummyAdversary 2 _ _) ∅ [])
        WithinExact5 (fun _ _ => 0) :=
  ⟨sigEventGame_eq_pure_false .forgery (dummyAdversary 2 _ _) (by simp) [] sigForgeAttack κ,
    by simp [sigEventGame_eq_pure_false, Game.succProbability],
    sigForgeAttack_isQueryBounded 0 [],
    fsig_unforgeable_succWithin (dummyAdversary 2 _ _) (by simp) [] _⟩

/-- When signer `0` is corrupted (`0 ∈ C`), routing `0`'s key generation through the adversary
triggers `.forgery` against honest `fsigMonitor` in `5` queries with probability `1`, refuting any
`< 3 / 4` bound under `Game.WithinQueries` and showing `0 ∉ C` in `fsig_unforgeable_succWithin`
cannot be dropped. -/
example (κ : ℕ) :
    let forgedEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryAdv (.inl (0, .keyGen))
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 1 (.verify [false] [true] [])
      let _ ← queryAdv (.inr (.deliverVerify true))
      let _ ← queryParty 1 .pollVerify
      pure true
    Game.succProbability
        (sigEventGame .forgery (dummyAdversary 2 _ _) {0} [] forgedEnv κ) = 1 ∧
      ¬ Game.SuccWithin (sigEventGame .forgery (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => (3 / 4 : ℝ≥0)) := by
  intro forgedEnv
  have hprob : Game.succProbability
      (sigEventGame .forgery (dummyAdversary 2 _ _) {0} [] forgedEnv κ) = 1 := by
    rw [Game.succProbability_eq_one_iff, sigEventGame_dummyAdversary]
    uc_norm [forgedEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      SigMonitorState.event, fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier,
      fsigOnBackdoor, SigState.acceptsKey, hasAcceptedPk, SigState.verdict, hasSignedPair,
      hasSignedMsg, lookupVerify, Finset.mem_singleton, Finset.notMem_empty, ↓reduceIte,
      StateT.run_map, StateT.run_pure, StateT.run_bind, Prod.map, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero]
    uc_norm [StateT.run]
  have hqb : (forgedEnv κ []).IsQueryBounded 5 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  exact ⟨hprob,
    Game.SuccWithin.not_of_lt κ 5 forgedEnv hqb (lt_of_lt_of_eq (by norm_num) hprob.symm)⟩

/-- Consistency and completeness hold with error `0` even when `0 ∈ C`: rejecting a triple before
signing locks later re-verification to `false` despite `deliverVerify true`, and a signed pair
under `0 ∈ C` verifies `true` despite `deliverVerify false`, with `.inconsistency` and
`.incompleteness` remaining false under `fsig_consistent_succWithin` and
`fsig_complete_succWithin`. -/
example (κ : ℕ) :
    let traceEnv :
        Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
          (RoutedNetR SigOutput SigBackR) := fun _ _ => do
      let _ ← queryAdv (.inl (0, .keyGen))
      let _ ← queryAdv (.inr (.deliverKeyGen [false]))
      let _ ← queryParty 1 (.verify [false] [true] [false])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r₁ ← queryParty 1 .pollVerify
      let _ ← queryAdv (.inl (0, .sign [true]))
      let _ ← queryAdv (.inr (.deliverSign [true]))
      let _ ← queryParty 1 (.verify [false] [true] [false])
      let _ ← queryAdv (.inr (.deliverVerify true))
      let r₂ ← queryParty 1 .pollVerify
      let _ ← queryParty 1 (.verify [false] [true] [true])
      let _ ← queryAdv (.inr (.deliverVerify false))
      let r₃ ← queryParty 1 .pollVerify
      pure (r₁ == some (.verified false) && r₂ == some (.verified false) &&
        r₃ == some (.verified true))
    (exec fsigMonitor.toProtocol (dummyAdversary 2 _ _) {0} traceEnv κ []).eval =
        PMF.pure true ∧
      Game.SuccWithin (sigEventGame .inconsistency (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) ∧
      Game.SuccWithin (sigEventGame .incompleteness (dummyAdversary 2 _ _) {0} [])
        Game.WithinQueries (fun _ _ => 0) := by
  intro traceEnv
  have htrace :
      (exec fsigMonitor.toProtocol (dummyAdversary 2 _ _) {0} traceEnv κ []).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [traceEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fsigMonitor, SigMonitorState.input, SigMonitorState.backdoor,
      fsigOnInput, SigSlots.onInput, SigSlots.onSigner, SigSlots.onVerifier, fsigOnBackdoor,
      SigState.acceptsKey, hasAcceptedPk, SigState.acceptsSig, SigState.verdict, hasSignedPair,
      hasSignedMsg, lookupVerify, Finset.mem_singleton, ↓reduceIte, StateT.run_map,
      StateT.run_pure, StateT.run_bind, Prod.map, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Nat.zero_ne_one, Nat.one_ne_zero]
    uc_norm [StateT.run]
  exact ⟨htrace,
    fsig_consistent_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries,
    fsig_complete_succWithin (dummyAdversary 2 _ _) {0} [] Game.WithinQueries⟩

end CslibFrontierTests.Crypto.ConcreteUcSignature

/-!
## Concrete Security Bounds and Boundaries for `fot`

Private non-vacuity and boundary tests for
`CslibFrontier/Crypto/Protocols/UC/ObliviousTransferConcrete.lean`. All helpers are `private` so no
new declarations are exported.
-/

section ConcreteUcObliviousTransfer

namespace CslibFrontierTests.Crypto.ConcreteUcObliviousTransfer

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def fotLeakyBackdoorPure {M L R : Type} (mk : OTStatus → Option L → R)
    (leak : OTState M → Option L) (q : OTBackdoor) (s : OTState M) : R × OTState M :=
  match q with
  | .query => (mk s.status (leak s), s)
  | .deliver =>
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      (mk s.status none, { s with delivered := true })
    else (mk s.status none, s)
  | .abort =>
    if !s.delivered then (mk s.status none, { s with aborted := true })
    else (mk s.status none, s)

/-! ### Sender privacy (`C = {1}`), leaky backdoor, and unrestricted-`choose` boundary -/

private structure OTSenderLeakReply (M : Type) : Type where
  status : OTStatus
  senderMsgs : Option (OTMessages M)

private def fotSenderLeakyChallenge (M : Type) [DecidableEq M] (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput M) (OTOutput M) OTBackdoor
      (OTSenderLeakReply M) where
  State := OTState M
  init := (fot M).init
  onInput := (fotSenderChallenge M c₀ b).onInput
  onBackdoor q s := pure (fotLeakyBackdoorPure OTSenderLeakReply.mk (·.senderMsgs) q s)

private def otSenderLeakAttack (c₀ : Bool) :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) (OTSenderLeakReply Bool)) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨c₀, !c₀⟩)
  let r ← queryAdv (.inr .query)
  return match r with
    | .inr rep => decide (rep.senderMsgs = some ⟨false, false⟩)
    | _ => false

private theorem otSenderLeakAttack_isQueryBounded (c₀ : Bool) (κ : ℕ) (z : List Bool) :
    (otSenderLeakAttack c₀ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem advantage_otSenderLeakAttack_fotSenderLeaky (c₀ : Bool) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (fotSenderLeakyChallenge Bool c₀ false).toProtocol
      (fotSenderLeakyChallenge Bool c₀ true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C (otSenderLeakAttack c₀) κ z = 1 := by
  have heval b :
      (exec (fotSenderLeakyChallenge Bool c₀ b).toProtocol (dummyAdversary 2 _ _) C
        (otSenderLeakAttack c₀) κ z).eval = PMF.pure (!b) := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    cases b <;> cases c₀ <;> (
      uc_norm [otSenderLeakAttack, queryParty, queryAdv, corruptRouter, routeNet,
        IdealFunctionality.toProtocol, fotSenderLeakyChallenge, fotSenderChallenge,
        OTSenderChallengeInput.toOTInput?, fot, fotLeakyBackdoorPure, OTMessages.select,
        OTState.status, h0, ↓reduceIte, Option.isNone_none, Bool.false_eq_true, Bool.not_true,
        Bool.not_false]
      uc_norm [StateT.run, ↓reduceIte, Option.isNone_none, Option.isSome_some, Bool.true_and,
        Bool.and_true, Bool.not_false, Bool.false_eq_true])
    all_goals simp
  rw [advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

private def senderPrivacyEnv :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨false, true⟩)
  let _ ← queryAdv (.inl (1, .choose false))
  let _ ← queryAdv (.inr .deliver)
  let r ← queryAdv (.inl (1, .query))
  return decide (r = .inl (some (.delivered false)))

private theorem senderPrivacyEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (senderPrivacyEnv κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_senderPrivacyEnv (b : Bool) :
    (exec (fotSenderChallenge Bool false b).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
      senderPrivacyEnv 1 []).eval = PMF.pure true := by
  have heval0 :
      (exec (fotSenderChallenge Bool false false).toProtocol (dummyAdversary 2 _ _)
        {(1 : Fin 2)} senderPrivacyEnv 1 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [senderPrivacyEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fotSenderChallenge, OTSenderChallengeInput.toOTInput?,
      fot, OTState.receiverOutput, OTMessages.select, Finset.mem_singleton, ↓reduceIte,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero,
      Option.isNone_none, Option.isSome_some, Bool.true_and, Bool.not_false, Bool.false_eq_true,
      beq_self_eq_true]
    uc_norm [StateT.run, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      Option.isNone_none, Option.isSome_some, Bool.true_and, Bool.and_true, Bool.not_false,
      Bool.false_eq_true, beq_self_eq_true]
  cases b
  · exact heval0
  · rw [← exec_fotSenderChallenge_eq false (dummyAdversary 2 _ _) {(1 : Fin 2)}
      senderPrivacyEnv 1 [], heval0]

private def fotSenderUnrestrictedChoose (c₀ b : Bool) :
    IdealFunctionality 2 (OTSenderChallengeInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
    where
  State := OTState Bool
  init := (fot Bool).init
  onInput i x s :=
    if i = 1 then
      match x with
      | .choose c =>
        pure (none, if s.receiverChoice.isNone then { s with receiverChoice := some c } else s)
      | _ => (fotSenderChallenge Bool c₀ b).onInput i x s
    else (fotSenderChallenge Bool c₀ b).onInput i x s
  onBackdoor := (fot Bool).onBackdoor

private def unrestrictedChooseAttack :
    Environment 2 (OTSenderChallengeInput Bool) (OTOutput Bool)
      (RoutedNetQ 2 (OTSenderChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) := fun _ _ => do
  let _ ← queryParty 0 (.sendPair ⟨false, false⟩ ⟨false, true⟩)
  let _ ← queryAdv (.inl (1, .choose true))
  let _ ← queryAdv (.inr .deliver)
  let r ← queryAdv (.inl (1, .query))
  return decide (r = .inl (some (.delivered false)))

private theorem eval_unrestrictedChooseAttack (b : Bool) :
    (exec (fotSenderUnrestrictedChoose false b).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
      unrestrictedChooseAttack 1 []).eval = PMF.pure (!b) := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
  cases b <;> (
    uc_norm [unrestrictedChooseAttack, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fotSenderUnrestrictedChoose, fotSenderChallenge,
      OTSenderChallengeInput.toOTInput?, fot, OTState.receiverOutput, OTMessages.select,
      Finset.mem_singleton, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Nat.zero_ne_one, Nat.one_ne_zero, Option.isNone_none, Option.isSome_some, Bool.true_and,
      Bool.not_false, Bool.false_eq_true, beq_self_eq_true]
    uc_norm [StateT.run, ↓reduceIte, Option.isNone_none, Option.isSome_some, Bool.true_and,
      Bool.and_true, Bool.not_false, Bool.false_eq_true])
  · simp

/-- Sender privacy witness (`C = {1}`): `fotSenderChallenge` matches translated `fot`
(`exec_fotSenderChallenge_eq_fot`), `senderPrivacyEnv` achieves `advantage = 0`
(`Game.IndistinguishableWithin`), whereas `fotSenderLeakyChallenge` fails
`Game.IndistinguishableWithin` below `1`. -/
example :
    (exec (fotSenderChallenge Bool false false).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
        senderPrivacyEnv 1 [] =
      exec (fot Bool).toProtocol
        (translateOTAdv (OTSenderChallengeInput.toOTInput? false false) _root_.id
          (dummyAdversary 2 _ _)) {(1 : Fin 2)}
        (translateOTEnv (OTSenderChallengeInput.toOTInput? false false) _root_.id
          senderPrivacyEnv) 1 []) ∧
      (exec (fotSenderChallenge Bool false false).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
        senderPrivacyEnv 1 []).eval = PMF.pure true ∧
      (exec (fotSenderChallenge Bool false true).toProtocol (dummyAdversary 2 _ _) {(1 : Fin 2)}
        senderPrivacyEnv 1 []).eval = PMF.pure true ∧
      advantage (fotSenderChallenge Bool false false).toProtocol
        (fotSenderChallenge Bool false true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(1 : Fin 2)} senderPrivacyEnv 1 [] = 0 ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fotSenderLeakyChallenge Bool true false).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fotSenderLeakyChallenge Bool true true).toProtocol
          (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨exec_fotSenderChallenge_eq_fot false false (dummyAdversary 2 _ _) {(1 : Fin 2)}
      senderPrivacyEnv 1 [],
    eval_senderPrivacyEnv false, eval_senderPrivacyEnv true,
    le_antisymm
      (fotSenderChallenge_indistinguishableWithin false (dummyAdversary 2 _ _) {(1 : Fin 2)}
        Game.WithinQueries [] 1 4 senderPrivacyEnv (senderPrivacyEnv_isQueryBounded 1 []))
      zero_le,
    Game.IndistinguishableWithin.not_of_lt 1 2 (otSenderLeakAttack true)
      (otSenderLeakAttack_isQueryBounded true 1 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_otSenderLeakAttack_fotSenderLeaky true (by decide) 1 []).symm)⟩

/-- Unrestricted `.choose` breaks sender privacy (`C = {1}`) when `c₀ = false` on
`.sendPair ⟨false, false⟩ ⟨false, true⟩` (which agrees on `false` and differs on `true`). -/
example :
    ¬ Game.IndistinguishableWithin
      (fun Z κ => (exec (fotSenderUnrestrictedChoose false false).toProtocol
        (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
      (fun Z κ => (exec (fotSenderUnrestrictedChoose false true).toProtocol
        (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ []).eval)
      Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadvUnr :
      advantage (fotSenderUnrestrictedChoose false false).toProtocol
        (fotSenderUnrestrictedChoose false true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(1 : Fin 2)} unrestrictedChooseAttack 1 [] =
        1 := by
    rw [advantage, eval_unrestrictedChooseAttack false, eval_unrestrictedChooseAttack true]
    simp [Game.advantage, Game.succProbability]
  have hqbUnr : (unrestrictedChooseAttack 1 []).IsQueryBounded 4 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  exact Game.IndistinguishableWithin.not_of_lt 1 4 unrestrictedChooseAttack hqbUnr (by
    change (1 / 2 : ℝ≥0) < advantage (fotSenderUnrestrictedChoose false false).toProtocol
      (fotSenderUnrestrictedChoose false true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(1 : Fin 2)} unrestrictedChooseAttack 1 []
    rw [hadvUnr]
    norm_num)

/-! ### Receiver privacy (`C = {0}`) and leaky choice-bit break -/

private structure OTChoiceLeakReply : Type where
  status : OTStatus
  receiverChoice : Option Bool

private def fotReceiverLeakyChallenge (M : Type) (b : Bool) :
    IdealFunctionality 2 (OTReceiverChallengeInput M) (OTOutput PUnit) OTBackdoor
      OTChoiceLeakReply where
  State := OTState M
  init := (fot M).init
  onInput := (fotReceiverChallenge M b).onInput
  onBackdoor q s := pure (fotLeakyBackdoorPure OTChoiceLeakReply.mk (·.receiverChoice) q s)

private def otChoiceLeakAttack (M : Type) :
    Environment 2 (OTReceiverChallengeInput M) (OTOutput PUnit)
      (RoutedNetQ 2 (OTReceiverChallengeInput M) OTBackdoor)
      (RoutedNetR (OTOutput PUnit) OTChoiceLeakReply) := fun _ _ => do
  let _ ← queryParty 1 (.choosePair false true)
  let r ← queryAdv (.inr .query)
  return match r with
    | .inr rep => decide (rep.receiverChoice = some false)
    | _ => false

private theorem otChoiceLeakAttack_isQueryBounded (M : Type) (κ : ℕ) (z : List Bool) :
    (otChoiceLeakAttack M κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem advantage_otChoiceLeakAttack_fotReceiverLeaky (M : Type) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    advantage (fotReceiverLeakyChallenge M false).toProtocol
      (fotReceiverLeakyChallenge M true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C (otChoiceLeakAttack M) κ z = 1 := by
  have heval b :
      (exec (fotReceiverLeakyChallenge M b).toProtocol (dummyAdversary 2 _ _) C
        (otChoiceLeakAttack M) κ z).eval = PMF.pure (!b) := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    cases b <;> (
      uc_norm [otChoiceLeakAttack, queryParty, queryAdv, corruptRouter, routeNet,
        IdealFunctionality.toProtocol, fotReceiverLeakyChallenge, fotReceiverChallenge,
        OTReceiverChallengeInput.toOTInput, maskOTOutput, fot, fotLeakyBackdoorPure,
        OTState.status, h1, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one,
        Nat.zero_ne_one, Nat.one_ne_zero, Option.isNone_none, Bool.false_eq_true,
        Bool.not_true, Bool.not_false]
      uc_norm [StateT.run, ↓reduceIte, Option.isNone_none, Option.isSome_some, Bool.true_and,
        Bool.and_true, Bool.not_false, Bool.false_eq_true])
  rw [advantage, heval false, heval true]
  simp [Game.advantage, Game.succProbability]

private def receiverPrivacyEnv :
    Environment 2 (OTReceiverChallengeInput Bool) (OTOutput PUnit)
      (RoutedNetQ 2 (OTReceiverChallengeInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput PUnit) OTBackdoorReply) := fun _ _ => do
  let _ ← queryAdv (.inl (0, .send ⟨false, true⟩))
  let _ ← queryParty 1 (.choosePair false true)
  let _ ← queryAdv (.inr .deliver)
  let r ← queryParty 1 .query
  return decide (r = some (.delivered PUnit.unit))

private theorem receiverPrivacyEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    (receiverPrivacyEnv κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_receiverPrivacyEnv (b : Bool) :
    (exec (fotReceiverChallenge Bool b).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)}
      receiverPrivacyEnv 1 []).eval = PMF.pure true := by
  have heval0 :
      (exec (fotReceiverChallenge Bool false).toProtocol (dummyAdversary 2 _ _)
        {(0 : Fin 2)} receiverPrivacyEnv 1 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [receiverPrivacyEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fotReceiverChallenge, OTReceiverChallengeInput.toOTInput,
      maskOTOutput, fot, OTState.receiverOutput, OTMessages.select, Finset.mem_singleton,
      ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero,
      Option.isNone_none, Option.isSome_some, Bool.true_and, Bool.not_false, Bool.false_eq_true]
    uc_norm [StateT.run, ↓reduceIte, Option.isNone_none, Option.isSome_some, Bool.true_and,
      Bool.and_true, Bool.not_false, Bool.false_eq_true]
  cases b
  · exact heval0
  · rw [← exec_fotReceiverChallenge_eq (dummyAdversary 2 _ _) {(0 : Fin 2)}
      receiverPrivacyEnv 1 [], heval0]

/-- Receiver privacy witness (`C = {0}`): `fotReceiverChallenge` matches translated `fot`
(`exec_fotReceiverChallenge_eq_fot`), `receiverPrivacyEnv` observes masked `.delivered ()`
identically across both worlds (`advantage = 0`), whereas `fotReceiverLeakyChallenge` fails
`Game.IndistinguishableWithin` below `1`. -/
example :
    (exec (fotReceiverChallenge Bool false).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)}
        receiverPrivacyEnv 1 [] =
      exec (fot Bool).toProtocol
        (translateOTAdv (some ∘ OTReceiverChallengeInput.toOTInput false) maskOTOutput
          (dummyAdversary 2 _ _)) {(0 : Fin 2)}
        (translateOTEnv (some ∘ OTReceiverChallengeInput.toOTInput false) maskOTOutput
          receiverPrivacyEnv) 1 []) ∧
      (exec (fotReceiverChallenge Bool false).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)}
        receiverPrivacyEnv 1 []).eval = PMF.pure true ∧
      (exec (fotReceiverChallenge Bool true).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)}
        receiverPrivacyEnv 1 []).eval = PMF.pure true ∧
      advantage (fotReceiverChallenge Bool false).toProtocol
        (fotReceiverChallenge Bool true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(0 : Fin 2)} receiverPrivacyEnv 1 [] = 0 ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fotReceiverLeakyChallenge Bool false).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fotReceiverLeakyChallenge Bool true).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨exec_fotReceiverChallenge_eq_fot false (dummyAdversary 2 _ _) {(0 : Fin 2)}
      receiverPrivacyEnv 1 [],
    eval_receiverPrivacyEnv false, eval_receiverPrivacyEnv true,
    le_antisymm
      (fotReceiverChallenge_indistinguishableWithin (dummyAdversary 2 _ _) {(0 : Fin 2)}
        Game.WithinQueries [] 1 4 receiverPrivacyEnv (receiverPrivacyEnv_isQueryBounded 1 []))
      zero_le,
    Game.IndistinguishableWithin.not_of_lt 1 2 (otChoiceLeakAttack Bool)
      (otChoiceLeakAttack_isQueryBounded Bool 1 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_otChoiceLeakAttack_fotReceiverLeaky Bool (by decide) 1 []).symm)⟩

/-! ### State invariants (`execMachine`), `fot_deliverySound_succWithin`, and boundaries -/

private def corruptSenderDeliveryAdv :
    OTDeliveryAdv Bool (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) where
  chooseMsgs _ _ := pure ⟨false, true⟩
  chooseBit _ _ := pure false
  deliverPhase _ _ := do
    let _ ← queryNet (.inl (0, .send ⟨true, false⟩))
    let _ ← queryNet (.inr .deliver)
    pure ()

private def honestDeliverAdv :
    OTDeliveryAdv Bool (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply) where
  chooseMsgs _ _ := pure ⟨false, true⟩
  chooseBit _ _ := pure false
  deliverPhase _ _ := do
    let _ ← queryNet (.inr .deliver)
    pure ()

private def fotWrongBranch :
    IdealFunctionality 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply where
  State := OTState Bool
  init := (fot Bool).init
  onInput i x s :=
    if i = 1 then
      match x with
      | .query =>
        pure (if s.delivered then
            match s.senderMsgs, s.receiverChoice with
            | some msgs, some b => some (.delivered (msgs.select (!b)))
            | _, _ => none
          else none, s)
      | _ => (fot Bool).onInput i x s
    else (fot Bool).onInput i x s
  onBackdoor := (fot Bool).onBackdoor

private theorem eval_corruptSenderDeliveryAdv :
    otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} []
      corruptSenderDeliveryAdv 1 = PMF.pure true := by
  rw [otDeliveryGame, execMachine, dummyAdversary, Machine.run_comp, liftAdversary,
    Machine.liftRight_id, Machine.link_id, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [otDeliveryProgram, corruptSenderDeliveryAdv, queryParty, queryNet, liftNet,
    corruptRouter, routeNet, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
    OTMessages.select, Finset.mem_singleton, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one,
    Nat.zero_ne_one, Nat.one_ne_zero, Option.isNone_none, Option.isSome_some, Bool.true_and,
    Bool.not_false, Bool.false_eq_true]
  uc_norm [StateT.run, corruptRouter, routeNet, IdealFunctionality.toProtocol, fot,
    OTState.receiverOutput, OTMessages.select, Finset.mem_singleton, ↓reduceIte, Fin.ext_iff,
    Fin.val_zero, Fin.val_one, Nat.zero_ne_one, Nat.one_ne_zero, Option.isNone_none,
    Option.isSome_some, Bool.true_and, Bool.and_true, Bool.not_false, Bool.false_eq_true]

private theorem eval_honestDeliverAdv_wrongBranch :
    otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ [] honestDeliverAdv 1 =
      PMF.pure true := by
  rw [otDeliveryGame, execMachine, dummyAdversary, Machine.run_comp, liftAdversary,
    Machine.liftRight_id, Machine.link_id, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [otDeliveryProgram, honestDeliverAdv, queryParty, queryNet, liftNet, corruptRouter,
    routeNet, IdealFunctionality.toProtocol, fotWrongBranch, fot, OTMessages.select,
    Finset.notMem_empty, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
    Nat.one_ne_zero, Option.isNone_none, Option.isSome_some, Bool.true_and, Bool.not_false,
    Bool.false_eq_true]
  uc_norm [StateT.run, ↓reduceIte, Option.isNone_none, Option.isSome_some, Bool.true_and,
    Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true]

/-- State invariants (`execMachine_fot_validState`, `execMachine_fot_monotone`) and delivery
soundness (`fot_deliverySound_succWithin`) witness for `C = ∅` (`honestDeliverAdv`). -/
example :
    (∀ a st₁, (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fot Bool).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
          (RoutedNetR (OTOutput Bool) OTBackdoorReply)) 1 {(1 : Fin 2)}).runFrom
        (queryParty 0 (.send ⟨false, true⟩)) (PUnit.unit, ({} : OTState Bool)))).support →
      OTValidState st₁.2 ∧ OTState.Monotone ({} : OTState Bool) st₁.2) ∧
      (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) ∅ []
        honestDeliverAdv 1).succProbability = 0 := by
  refine ⟨?_, ?_⟩
  · intro a st₁ hrun
    let A := dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
      (RoutedNetR (OTOutput Bool) OTBackdoorReply)
    let st₀ : (execMachine (fot Bool).toProtocol A 1 {(1 : Fin 2)}).State :=
      (PUnit.unit, ({} : OTState Bool))
    have hinit : st₀ ∈ (execMachine (fot Bool).toProtocol A 1 {(1 : Fin 2)}).init.eval.support := by
      uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fot, A, dummyAdversary, Machine.id]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact ⟨execMachine_fot_validState A 1 {(1 : Fin 2)} _ hinit hrun,
      execMachine_fot_monotone A 1 {(1 : Fin 2)} _ st₀ hrun⟩
  · exact le_antisymm
      (fot_deliverySound_succWithin (dummyAdversary 2 _ _) (Finset.notMem_empty 0) []
        (fun _ (_ : Unit) _ => True) 1 () honestDeliverAdv trivial)
      zero_le

/-- Corrupt sender (`C = {0}`) can replace `send` inputs (`corruptSenderDeliveryAdv`), so delivery
soundness fails below `1` without `0 ∉ C`. -/
example :
    ¬ Game.SuccWithin (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob :
      (otDeliveryGame (fot Bool).toProtocol (dummyAdversary 2 _ _) {(0 : Fin 2)} []
        corruptSenderDeliveryAdv 1).succProbability = 1 := by
    rw [eval_corruptSenderDeliveryAdv]
    simp [Game.succProbability]
  exact Game.SuccWithin.not_of_lt 1 () corruptSenderDeliveryAdv trivial (by
    rw [hprob]
    norm_num)

/-- Mutating `fotWrongBranch` to return `.select (!b)` fails `otDeliveryGame` soundness under
honest execution (`C = ∅`). -/
example :
    ¬ Game.SuccWithin (otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ [])
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob :
      (otDeliveryGame fotWrongBranch.toProtocol (dummyAdversary 2 _ _) ∅ []
        honestDeliverAdv 1).succProbability = 1 := by
    rw [eval_honestDeliverAdv_wrongBranch]
    simp [Game.succProbability]
  exact Game.SuccWithin.not_of_lt 1 () honestDeliverAdv trivial (by
    rw [hprob]
    norm_num)

end CslibFrontierTests.Crypto.ConcreteUcObliviousTransfer

end ConcreteUcObliviousTransfer

/-!
## Shared First-Write Table Encoding and `FirstWriteRel` Checks

Compact concrete checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean` (anonymous
`example`s only; `0` new exported declarations).
-/

section ConcreteUcFirstWriteTable

open Cslib.Crypto.Protocols.UC

-- Fresh insertion attains the exact `4 * c.length + 2 * m.length + 3` bit-length bound in
-- `length_encFirstWriteTable_insertTableIfAbsent_le`; a colliding insertion leaves the table
-- unchanged.
example :
    let c : List Bool := [true]
    let m : List Bool := [false, true]
    let t₁ := insertTableIfAbsent [] c m
    let t₂ := insertTableIfAbsent t₁ c [true, true, true]
    (encFirstWriteTable t₁).length =
      (encFirstWriteTable []).length + (4 * c.length + 2 * m.length + 3) ∧
      t₂ = t₁ := by
  decide

-- `FirstWriteRel` holds for `insertTableIfAbsent` and rejects overwriting a recorded key.
example :
    FirstWriteRel [([true], [false])] (insertTableIfAbsent [([true], [false])] [true] [true]) ∧
    ¬ FirstWriteRel [([true], [false])] [([true], [true])] := by
  refine ⟨FirstWriteRel.insertTableIfAbsent _ _ _, fun h => ?_⟩
  have hbad := h [true] [false] (by decide)
  cases hbad

end ConcreteUcFirstWriteTable

section ConcreteUcAuthGMW

namespace CslibFrontierTests.Crypto.ConcreteUcAuthGMW

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- Capacity monotonicity (`fAuthGMW_cap_indistinguishableWithin`) on a query-bounded test and
negative separation (`authGMWCapProbe_separates`) failing `< 1` indistinguishability. -/
example :
    (Game.advantage
      (ucDummyGame (fAuthGMW 1 (fun _ => 1)).toProtocol
        { corrupted := ∅
          aux := []
          env := fun _ _ => do
            let _ ← queryParty (0 : Fin 1) (AuthGMWInput.queryOpen 0)
            return true } 0)
      (ucDummyGame (fAuthGMW 1 (fun _ => 2)).toProtocol
        { corrupted := ∅
          aux := []
          env := fun _ _ => do
            let _ ← queryParty (0 : Fin 1) (AuthGMWInput.queryOpen 0)
            return true } 0) = 0) ∧
      ¬ Game.IndistinguishableWithin
        (fun (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput
          (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
          (RoutedNetR AuthGMWOutput (AuthGMWBackR 1))) κ =>
          (exec (fAuthGMW 1 (fun _ => 0)).toProtocol (dummyAdversary 1 _ _) ∅ Z κ []).eval)
        (fun Z κ =>
          (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅ Z κ []).eval)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, fun h => ?_⟩
  · have hq : ProbOracleComp.QueriesSatisfy
        (Sum.elim (fun p => AuthGMWInput.wiresLt 1 p.2) (AuthGMWNetWireBound 1))
        (do
          let _ ← queryParty (n := 1) (In := AuthGMWInput 1) (Out := AuthGMWOutput)
            (AdvQ := RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
            (AdvR := RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) 0 (AuthGMWInput.queryOpen 0)
          return true) :=
      OracleComp.QueriesSatisfy.bind
        (ProbOracleComp.QueriesSatisfy.query (by simp [AuthGMWInput.wiresLt]))
        fun _ => OracleComp.QueriesSatisfy.pure _
    exact le_antisymm
      (fAuthGMW_cap_indistinguishableWithin (Resource := Unit) (fun _ => 1) (fun _ => 2)
        (fun _ => by omega) (fun _ _ _ => True) 0 () _ ⟨trivial, hq⟩)
      zero_le
  · have hadv := h 0 () authGMWCapProbe trivial
    rw [authGMWCapProbe_separates] at hadv
    exact absurd hadv (by norm_num)

/-- Reachable-state invariant (`execMachine_fAuthGMW_inv`), non-vacuous monotonicity
(`execMachine_fAuthGMW_monotone`) from a populated starting state resisting an overwrite attempt
on wire `0`, and `< 1` failure on `fAuthGMWUncheckedMonitor`
(`authGMWConsensusAttack_wins_unchecked`). -/
example :
    let sPop : AuthGMWState 1 :=
      { cap := 2
        wires := fun w => if w = 0 then some true else none
        inputVal := fun w _ => if w = 0 then some true else none
        wireCmd := fun w _ => if w = 0 then some (.input 0) else none
        openVote := fun w _ _ => decide (w = 0)
        opened := fun w _ => decide (w = 0)
        aborted := true }
    (∀ a st₁, (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) 0 ∅).runFrom
        (queryParty (0 : Fin 1) (.commitInput 0 0 true))
        (PUnit.unit, ({ cap := 1 } : AuthGMWState 1)))).support →
      AuthGMWExecInv 1 1 st₁.2) ∧
      (∀ a st₁, (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fAuthGMW 1 (fun _ => 2)).toProtocol (dummyAdversary 1 _ _) 0 ∅).runFrom
          (do
            let _ ← queryParty (0 : Fin 1) (.commitInput 0 0 false)
            queryParty (0 : Fin 1) (.commitInput 1 0 false))
          (PUnit.unit, sPop))).support →
        st₁.2.wires 0 = some true ∧ st₁.2.inputVal 0 0 = some true ∧
          st₁.2.wireCmd 0 0 = some (.input 0) ∧ st₁.2.openVote 0 0 0 = true ∧
          st₁.2.opened 0 0 = true ∧ st₁.2.aborted = true) ∧
      ¬ Game.SuccWithin
        (authGMWConsensusGame (fAuthGMWUncheckedMonitor 1 (fun _ => 1))
          AuthGMWMonitorState.consensusBroken (dummyAdversary 1 _ _) ∅ [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro sPop
  refine ⟨fun a st₁ hrun => ?_, fun a st₁ hrun => ?_, fun h => ?_⟩
  · have hinit : (PUnit.unit, ({ cap := 1 } : AuthGMWState 1)) ∈
        (execMachine (fAuthGMW 1 (fun _ => 1)).toProtocol
          (dummyAdversary 1 _ _) 0 ∅).init.eval.support := by
      uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fAuthGMW, dummyAdversary, Machine.id]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    exact execMachine_fAuthGMW_inv (fun _ => 1) (dummyAdversary 1 _ _) 0 ∅ _ hinit hrun
  · have hclean : ∀ w j, sPop.wireCmd w j = none → sPop.inputVal w j = none := by
      intro w j hw
      dsimp only [sPop] at hw ⊢
      split_ifs at hw ⊢
      rfl
    have hle := execMachine_fAuthGMW_monotone (fun _ => 2) (dummyAdversary 1 _ _) 0 ∅ _ hclean hrun
    exact ⟨hle.wires_mono 0 true rfl, hle.inputVal_mono 0 0 true rfl,
      hle.wireCmd_mono 0 0 (.input 0) rfl, hle.openVote_mono 0 0 0 rfl,
      hle.opened_mono 0 0 rfl, hle.aborted_mono rfl⟩
  · have hsuc := h 0 () authGMWConsensusAttack trivial
    rw [authGMWConsensusAttack_wins_unchecked] at hsuc
    exact absurd hsuc (by norm_num)

/-- Pre-opening `0`-error privacy (`fAuthGMW_preOpen_indistinguishableWithin`) on a single
`.commitInput` query, paired with `< 1` failure once `.openTo` is permitted
(`authGMWOpenProbe_separates`). -/
example :
    (Game.advantage
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅
        (mapAuthGMWInputEnv (fun _ _ b => !b) fun _ _ => do
          let _ ← queryParty (0 : Fin 1) (AuthGMWInput.commitInput 0 0 true)
          return true) 0 []).eval
      (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅
        (fun _ _ => do
          let _ ← queryParty (0 : Fin 1) (AuthGMWInput.commitInput 0 0 true)
          return true) 0 []).eval = 0) ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅
          (mapAuthGMWInputEnv (fun _ _ b => !b) Z) κ []).eval)
        (fun Z κ =>
          (exec (fAuthGMW 1 (fun _ => 1)).toProtocol (dummyAdversary 1 _ _) ∅ Z κ []).eval)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, fun h => ?_⟩
  · have hno : ∀ κ (_ : Unit) (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput
        (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR 1))),
        Z = (fun _ _ => do
          let _ ← queryParty (0 : Fin 1) (AuthGMWInput.commitInput 0 0 true)
          return true) →
          AuthGMWNoOpenVote 0 (Z κ []) := by
      rintro κ _ Z rfl
      exact OracleComp.QueriesSatisfy.bind
        (ProbOracleComp.QueriesSatisfy.query trivial)
        fun _ => OracleComp.QueriesSatisfy.pure _
    exact le_antisymm
      (fAuthGMW_preOpen_indistinguishableWithin 0 (fun _ => 1) (fun _ _ b => !b)
        (dummyAdversary 1 _ _) ∅ (Finset.notMem_empty 0) [] _ hno 0 () _ rfl)
      zero_le
  · have hadv := h 0 () authGMWCapProbe trivial
    rw [authGMWOpenProbe_separates] at hadv
    exact absurd hadv (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcAuthGMW

end ConcreteUcAuthGMW

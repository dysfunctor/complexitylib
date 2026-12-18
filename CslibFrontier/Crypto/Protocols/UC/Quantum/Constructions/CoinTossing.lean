/-
Copyright (c) 2026 Karn Seth and Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClassicalReplacement

/-!
# Coin tossing against quantum participants

This is an original result for the local quantum UC model of #17208. Two parties run one
pull-based session with static corruptions and classical protocol ports. The real protocol
uses ideal commitment `fcom`. The ideal coin toss `fcoin` allows selective delivery and explicit
abort. The proof requires no computational hardness assumption.

## Main definitions

* `qCoinTossProtocol` and `qCoinTossIdeal` lift the real and ideal classical protocols.
* `qCoinTossSim` lifts the classical straight-line simulator.

## Main results

* `qExec_coinToss_compSim_eq` proves exact output-law equality for arbitrary adversaries and
  environments. It places no efficiency or zero-initialization requirement on either participant.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-- The classical commitment-hybrid coin-tossing protocol on classical ports. -/
abbrev qCoinTossProtocol := coinTossProtocol.toQ (LP := fun _ _ => Empty)
  (LN := fun _ _ => Empty)

/-- The classical ideal coin-tossing protocol on classical ports. -/
abbrev qCoinTossIdeal := fcoin.toProtocol.toQ (LP := fun _ _ => Empty)
  (LN := fun _ _ => Empty)

/-- The straight-line core coin-tossing simulator lifted to classical quantum-UC ports. -/
abbrev qCoinTossSim := coinTossSim.toQ
  (LAdv := fun _ => Sum.elim (fun _ => Empty) (fun _ => Empty))

/-- Exact simulation for a quantum caller with direct access to the routed real-world ports.
The equality includes quantum callers with an entangled reference. -/
private theorem qCoinToss_runEq (C : Finset (Fin 2)) (k : ℕ) :
    QMachine.RunEq ((qCoinTossProtocol k C).routeCorrupt C)
      (qExecMachine qCoinTossIdeal qCoinTossSim k C) := by
  change QMachine.RunEq ((QMachine.ofMachine _ _ (coinTossProtocol k C)).routeCorrupt C)
    (qExecMachine qCoinTossIdeal qCoinTossSim k C)
  rw [QMachine.routeCorrupt_ofMachine]
  let real := corruptRouter C (coinTossProtocol k C)
  let ideal := execMachine fcoin.toProtocol coinTossSim k C
  have eqClassical (Z : ProbOracleComp _ Bool) : (real.run Z).eval = (ideal.run Z).eval := by
    have h := eval_exec_coinToss_eq C (fun _ _ => Z) k []
    rw [exec_dummyAdversary] at h
    exact h
  intro W Ref α _ _ _ Z ρ
  have first := QMachine.runEq_ofMachine_of_eval_run_eq real ideal eqClassical Z ρ
  have second : QMachine.RunEq (qExecMachine qCoinTossIdeal qCoinTossSim k C)
      (QMachine.ofMachine (fun _ => Empty) _ ideal) := by
    unfold qExecMachine
    change QMachine.RunEq (((QMachine.ofMachine _ _ (coinTossSim k C)).liftRight
      (fun _ => Empty) (partySpec 2 CoinTossInput CoinTossOutput)).comp
        ((QMachine.ofMachine _ _ (fcoin.toProtocol k C)).routeCorrupt C)) _
    rw [QMachine.liftRight_ofMachine, QMachine.routeCorrupt_ofMachine]
    exact QMachine.runEq_comp_ofMachine _ _
  exact first.trans (second Z ρ).symm

/-- Exact quantum output-law equality against arbitrary adversaries and environments. Attaching
the same core simulator to the adversary works for every environment and corruption set. -/
theorem qExec_coinToss_compSim_eq {Q R : Type} {L : ℕ → Q → Type}
    (A : QExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R
      (fun _ _ => Empty) (fun _ _ => Empty) L)
    (C : Finset (Fin 2)) (Z : QEnvironment 2 CoinTossInput CoinTossOutput Q R (fun _ _ => Empty) L)
    (k : ℕ) (z : List Bool) :
    qExec qCoinTossProtocol A C Z k z =
      qExec qCoinTossIdeal (qCompSim qCoinTossSim A) C Z k z := by
  rw [qExec_eq_run_qAbsorbAdversary, qExec_compSim]
  exact qCoinToss_runEq C k (qAbsorbAdversary C A Z k z) ((qAbsorbAdversary C A Z).init k z)

end Cslib.Crypto.Protocols.UC.Quantum

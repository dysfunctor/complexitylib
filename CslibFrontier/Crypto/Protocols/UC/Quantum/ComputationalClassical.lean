/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Classical
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# Classical participants in computational quantum UC

Strict-PPT adversaries and environments are admitted after lifting to ports with empty
lending. For two executions in which all participants are lifted, the sampled comparison
is exactly the classical comparison. This result does not extend a classical witness
to arbitrary quantum environments.

## Main results

* `Machine.IsReplyBounded.toQ` preserves supported reply bounds for a lifted machine.
* `Profile.eligible_all_toQ` and `Profile.tests_all_toQ` certify the lifted participants.
* `run_toQ` identifies the execution laws, and `close_toQ_iff` compares the two
  indistinguishability predicates after sampling the auxiliary input.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open _root_.Cslib.Crypto.Protocols.UC.Quantum in
/-- A classical reply bound still holds after lifting to imports with no lent wires. -/
theorem Machine.IsReplyBounded.toQ {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}
    (h : Machine.IsReplyBounded M iI iE)
    {LI : ℕ → ιI → Type} [∀ k j, IsEmpty (LI k j)]
    {LE : ℕ → ιE → Type} {card : ℕ → ιI → ℕ} (lend : ∀ k j, LI k j ≃ Fin (card k j)) :
    QMachine.IsReplyBounded (fun k C => QMachine.ofMachine (LI k) (LE k) (M k C))
      iI iE lend := by
  obtain ⟨bound, hpoly, fits⟩ := h
  refine ⟨bound, hpoly, fun p q pos s x hx => ?_⟩
  apply fits p q s x
  change x ∈ OracleComp.support (qLowerWith iI (lend p.secParam) pos p.replyBound
    (ProbOracleComp.simulate liftC (((M p.secParam p.corrupted).handle q).run s))) at hx
  rw [qLowerWith_simulate_liftC] at hx
  exact ProbOracleComp.support_simulate_subset _ _ hx

end Cslib.Crypto.Protocols.UC

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open DepWordInterface

variable {n : ℕ} {In Out Q R NQ NR NQ' NR' : Type}
  (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
  (net : WordPort NQ NR)

/-- A lifted classical strict-PPT adversary is eligible under the unrestricted profile. -/
theorem Profile.eligible_all_toQ {A : ExecAdversary n In Out NQ NR Q R}
    (hA : A.IsPPT (WordPort.sum party net) control) :
    (Profile.all (RoutedPort.const party control noLend noLend net noLend)).Eligible
      (fun _ => A.toQ (LAdv := fun _ _ => Empty)) := by
  apply (Profile.eligible_all_const_iff party control noLend noLend net noLend _).mpr
  exact hA.toQ (lendSum noLend noLend) noLend (by unfold HasLendCard; fun_prop)

/-- The quantum tester condition admits every lifted classical strict-PPT environment. -/
theorem Profile.tests_all_toQ
    (A : Adversary (Boundary.const party control noLend noLend)
      (Network.const (fun _ (_ : NQ) => Empty) NR))
    (C : Corruptions n) {Z : Environment n In Out Q R} (hZ : Z.IsPPT party control) :
    (Profile.all (RoutedPort.const party control noLend noLend net noLend)).Tests A C
      (fun _ => Z.toQ) := by
  apply (Profile.tests_all_const_iff party control noLend noLend net noLend A C Z.toQ).mpr
  exact hZ.toQ (lendSum noLend noLend)

/-- Present a classical protocol on the common boundary, lending no wires. -/
abbrev Family.ofProtocol (π : Protocol n In Out NQ NR) :=
  Family.const (π.toQ (LP := fun _ _ => Empty) (LN := fun _ _ => Empty))
    party control noLend noLend

/-- With all participants lifted, each quantum output law is the classical law. -/
theorem run_toQ (π : Protocol n In Out NQ NR) (A : ExecAdversary n In Out NQ NR Q R)
    (C : Corruptions n) (Z : Environment n In Out Q R) :
    run (Family.ofProtocol party control π) (fun _ => A.toQ (LAdv := fun _ _ => Empty))
      C (fun _ => Z.toQ) = (fun k z => (exec π A C Z k z).eval) :=
  funext fun k => funext fun z => qExec_ofMachine π A C Z k z

/-- The auxiliary-input policy and distinguishing advantage agree on lifted executions. -/
theorem close_toQ_iff (X : Protocol n In Out NQ NR) (F : Protocol n In Out NQ' NR')
    (A : ExecAdversary n In Out NQ NR Q R) (S : ExecAdversary n In Out NQ' NR' Q R)
    (C : Corruptions n) (Z : Environment n In Out Q R) :
    Close (run (Family.ofProtocol party control X)
      (fun _ => A.toQ (LAdv := fun _ _ => Empty)) C (fun _ => Z.toQ))
      (run (Family.ofProtocol party control F)
        (fun _ => S.toQ (LAdv := fun _ _ => Empty)) C (fun _ => Z.toQ)) ↔
    UC.Computational.Close (exec X A C Z) (exec F S C Z) := by
  rw [run_toQ, run_toQ]
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.Computational

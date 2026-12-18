/-
Copyright (c) 2026 Karn Seth and Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalFixed
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Constructions.CoinTossing
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Classical
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalClassical
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-!
# Computational quantum UC coin tossing

This is an original result in the local quantum UC model of #17208. Two parties run a single
pull-based session with static corruptions and classical protocol ports. The real protocol
uses ideal commitment `fcom`. The ideal coin toss `fcoin` permits selective delivery and explicit
abort. The theorem assumes no computational hardness and makes no equivalence claim with ITM UC
or other quantum UC models.

Both profiles admit uniform strict-QPT adversaries and testers. The tester starts its wires at
zero and receives no quantum advice. `Close` compares the output laws on auxiliary inputs drawn
by uniform strict-PPT samplers. The choice of control port may depend on the security parameter.

The proof attaches the classical simulator to the quantum adversary. Its encoded simulator
state fits in 25 bits. Exported replies on `coinTossRealNetPort` fit in six bits, while imported
ideal-port replies can reach ten bits. The certificate covers the attached simulator.
Certificates for the honest protocol and functionality and reachable reply caps for the
closed execution (#10521) are outside the conclusion of `EmulatesOn`.

## Main definitions

* `qCoinTossRealNet` and `qCoinTossIdealNet` describe the two raw networks.
* `qCoinTossBoundary` combines the fixed party interface with the chosen control port.
* `qCoinTossSource` and `qCoinTossTarget` give the corresponding strict-QPT profiles.

## Main results

* `qCoinTossReal_lendCard` supplies the wire-count certificate for the source network,
  as needed by `Profile.eligible_all_dummy`.
* `qCoinToss_emulatesOn` gives computational emulation of the ideal coin toss.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open _root_.Cslib.Crypto.Protocols.UC.Quantum.Computational
open DepWordInterface Cslib.Probability Turing.MultiTapeTM

/-- The raw network of the lifted commitment-hybrid protocol. -/
abbrev qCoinTossRealNet :=
  Network.const (fun (_ : ℕ) (_ : CoinTossFullNetQ) => Empty) CoinTossFullNetR

/-- The raw network behind the lifted ideal functionality. -/
abbrev qCoinTossIdealNet :=
  Network.const (fun (_ : ℕ) (_ : CoinTossBackdoor) => Empty) (Option CoinTossStatus)

variable {Q R : ℕ → Type} {L : (k : ℕ) → ℕ → Q k → Type}
  (ctl : Presentation (fun k => L k k) (fun k => netSpec (Q k) (R k)))

/-- The party messages are classical. The quantum control interface may grow with security. -/
abbrev qCoinTossBoundary : Boundary 2 :=
  Boundary.withControl (L := L) coinTossPartyPort noLend ctl

/-- The computational source admits every uniform strict-QPT adversary and tester. -/
abbrev qCoinTossSource : Profile (qCoinTossBoundary (L := L) ctl) qCoinTossRealNet :=
  Profile.all ⟨DepWordInterface.const (WordInterface.net coinTossRealNetPort),
    fun _ => Sum.elim (fun _ => 0) (fun _ => 0),
    lendSum (noLend (α := Fin 2 × CoinTossInput)) noLend⟩

/-- The computational target admits every uniform strict-QPT simulator and tester. -/
abbrev qCoinTossTarget : Profile (qCoinTossBoundary (L := L) ctl) qCoinTossIdealNet :=
  Profile.all ⟨DepWordInterface.const (WordInterface.net coinTossIdealNetPort),
    fun _ => Sum.elim (fun _ => 0) (fun _ => 0),
    lendSum (noLend (α := Fin 2 × CoinTossInput)) noLend⟩

/-- From the parameter and request word, the unary lending count of the decoded request
is uniformly computable in polynomial time. Both branches have count zero. -/
theorem qCoinTossReal_lendCard :
    HasLendCard 2 (.const (.net coinTossRealNetPort)) (fun _ => Sum.elim (fun _ => 0)
      (fun _ => 0)) := by
  unfold HasLendCard
  convert ComputableInPolyTime.const 0 using 1
  funext x
  cases (const (WordInterface.net coinTossRealNetPort)).decodeQuery x.1.secParam x.2.1 x.2.2 <;> rfl

private noncomputable def simCertificate :
    QPTCertificate qCoinTossSim.machine (WordInterface.net coinTossIdealNetPort)
      (WordInterface.net coinTossRealNetPort) (lendSum noLend noLend)
      (lendSum noLend noLend) :=
  coinTossSimCertificate.toQ (lendSum noLend noLend) (lendSum noLend noLend)
    qCoinTossReal_lendCard

private theorem simStateBound (p : PPTParam 2) (s : (qCoinTossSim p.secParam p.corrupted).State) :
    ((simCertificate.codec p.secParam p.corrupted).enc s).length ≤ 25 := by
  unfold simCertificate
  rw [PPTCertificate.toQ_codec]
  exact coinTossSim_boundedState _ _ s

/-- In the two-party, single-session model above, the `fcom`-hybrid protocol emulates `fcoin`
with selective delivery and abort. Each uniform strict-QPT adversary has a uniform strict-QPT
simulator for all static corruption sets and all uniform strict-QPT testers with zero-initialized
wires. The conclusion gives negligible advantage under uniform strict-PPT auxiliary-input sampling.
The proof attaches `qCoinTossSim` and derives `Close` from `qExec_coinToss_compSim_eq`. -/
theorem qCoinToss_emulatesOn :
    EmulatesOn (qCoinTossSource (L := L) ctl) (qCoinTossTarget (L := L) ctl)
      (Family.withControl (L := L) qCoinTossProtocol coinTossPartyPort noLend ctl)
      (Family.withControl (L := L) qCoinTossIdeal coinTossPartyPort noLend ctl) := by
  intro A hA
  let S : Computational.Adversary (qCoinTossBoundary (L := L) ctl) qCoinTossIdealNet :=
    fun k => qCompSim qCoinTossSim (A k)
  refine ⟨S, ⟨?_, fun C Z hZ => ⟨hZ.1, trivial⟩, ?_⟩⟩
  · obtain ⟨a⟩ := hA.1
    exact ⟨⟨a.compOfBoundedState simCertificate
      (coinTossSim_isReplyBounded.toQ (lendSum noLend noLend))
      (fun _ => 25) (PolyBounded.const 25)
      (fun p _ _ _ y _ => (simStateBound p y.2).trans (le_max_left _ _))⟩, trivial⟩
  · intro C Z _
    exact Close.of_eval_eq (fun k z => qExec_coinToss_compSim_eq (A k) C (Z k) k z)

end Cslib.Crypto.Protocols.UC.Quantum

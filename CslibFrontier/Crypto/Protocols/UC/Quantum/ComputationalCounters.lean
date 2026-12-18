/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummy
public import CslibFrontier.Crypto.Protocols.UC.PPT.CounterCodec
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalTester
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.CounterComp
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalDummyCertificate

/-!
# Dummy lifting with a counter-based simulator

These are conditional lifting rules for computational quantum UC. Start with a witness
for the dummy adversary, valid for all uniform strict QPT testers in `Profile.all`.
Assume its simulator has a counter representation and polynomially bounded supported
replies. The party port must admit uniform reply normalization and efficient lending
counts. The rules attach the given strict QPT adversary to this simulator and preserve
the original relation on runs. No separate bound on the adversary's imported calls is
required. Each rule states which replies the absorption argument must cover.

## Main definitions

* `Adversary.CounterState` requires a strict QPT certificate with bounded growth per call
  and a `CounterCodec.Fits` encoding at each static corruption set.

## Main results

* `Adversary.CounterState.forward` preserves a counter representation under forwarding.
* `WitnessWith.of_dummy_counters` uses a reply bound along the interaction with the tester.
* `WitnessWith.of_dummy_counters_all` uses one adversary reply bound for all strict QPT testers.
-/

public section
namespace Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Quantum

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- A uniform certificate with a common growth bound over requests and a counter
representation for each corruption set. -/
@[expose] def Adversary.CounterState (w : RoutedPort B N) (A : Adversary B N) : Prop :=
  ∃ a : DepQPTCertificate (fun k C => A k k C) w.words B.control.words w.lend B.control.lend,
    a.BoundedGrowth ∧ ∀ C, CounterCodec.Fits (fun k => a.codec k C)

variable {w : RoutedPort B N} {w' : RoutedPort B N'}
  {X : Family B N} {F : Family B N'} {A : Adversary B N}
  {D : Adversary (dummyBoundary w) N'} {rel : Run → Run → Prop}

variable (child : WitnessWith rel (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) w') (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (state : Adversary.CounterState (B := dummyBoundary w) w' D)
    (ha : (Profile.all w).Eligible A)
    (reply : Presentation.ReplyBounded (B := dummyBoundary w) w' D)
    (norm : B.party.words.UniformNormalization)
    (card : HasLendCard n B.party.words B.party.card)

/-- The stateless forwarder adds only an empty component to a controller's state. -/
theorem Adversary.CounterState.forward
    (hs : Adversary.CounterState (B := dummyBoundary w) w' D)
    (reply : Presentation.ReplyBounded (B := dummyBoundary w) w' D)
    (norm : w.words.UniformNormalization)
    (card : HasLendCard n w.words w.card) :
    Adversary.CounterState (B := dummyBoundary w) w'
      (compSim (B := dummyBoundary w) (w := w) D (dummyAdversary w)) := by
  obtain ⟨b, hg, hb⟩ := hs
  obtain ⟨a, haG, ha0⟩ := exists_forwardCertificate (lend := w.lend) norm card
  obtain ⟨p, hp⟩ := (Profile.Eligible.importBounded
    (Profile.eligible_bounded_dummy w norm card)).2.2
  refine ⟨a.compOfImportedBound b reply hg p hp, ?_, ?_⟩
  · exact haG.compOfImportedBound reply hg p hp
  intro C
  rw [a.compOfImportedBound_codec b reply hg p hp]
  have ha : CounterCodec.Fits (fun k => a.codec k C) :=
    CounterCodec.Fits.bounded 0 (by intro k s; rw [Polynomial.eval_zero, ha0])
  exact ha.prod (hb C)

include child state ha reply norm card in
/-- Under the dummy witness and simulator bounds above, attach the source adversary.
The source profile bounds the adversary's replies along its interaction with the tester. -/
theorem WitnessWith.of_dummy_counters :
    WitnessWith rel (Profile.all w).withAdversaryCap (Profile.all w') X F A (compSim D A) := by
  refine child.of_dummy ?_ ?_ (fun _ _ hz _ => ⟨hz.1, trivial⟩)
  · obtain ⟨a⟩ := ha.1
    obtain ⟨b, hg, hb⟩ := state
    exact ⟨a.compOfCounters b reply hg hb, trivial⟩
  intro C Z hz
  exact ⟨DepQEnvironmentOn.IsQPT.absorbAdversary_of_reachable
    (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
    (iL := B.party.words) (lendL := B.party.lend)
    (iE := B.control.words) (lendE := B.control.lend)
    (iR := w.words) (lendR := w.lend) hz.1 norm card ha.1 C hz.2.2, trivial⟩

include child state ha reply norm card in
/-- Under the same dummy witness and simulator bounds, a uniform bound on the
adversary's supported replies gives the witness for every tester in `Profile.all`. -/
theorem WitnessWith.of_dummy_counters_all (hr : Presentation.ReplyBounded w A) :
    WitnessWith rel (Profile.all w) (Profile.all w') X F A (compSim D A) := by
  have h := child.of_dummy_counters state ha reply norm card
  refine ⟨h.eligible, fun _ _ hz => hz, fun C Z hz => h.close C Z ?_⟩
  exact (Profile.tests_withAdversaryCap_iff ..).mpr
    ⟨hz, DepReplyCap.of_global _ C (QMachine.IsDepReplyBounded.liftRight hr norm)⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational

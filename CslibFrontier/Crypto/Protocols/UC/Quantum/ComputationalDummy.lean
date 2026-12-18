/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
public import CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentAbsorb
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalComposition

/-!
# Dummy-adversary lifting for computational quantum UC

The same absorbed tester runs on both sides of the dummy witness. The native execution
laws preserve its output under the forwarder and the attached simulator.
`WitnessWith.of_dummy` transports a witness under the corresponding profile conditions.
`EmulatesOn.of_dummy` discharges these obligations for the imported-call profile when the
core simulator has polynomial bounds on imported calls, supported reply lengths and growth
per request, and the party port admits uniform normalization and wire counts.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.Computational

open Cslib.Quantum DepWordInterface

variable {n : ℕ} {B : Boundary n} {N N' : Network}

/-- Keep the party interface and use the source's corruption-routed network as the control port. -/
@[expose]
def dummyBoundary (w : RoutedPort B N) : Boundary n where
  input := B.input
  output := B.output
  query k := RoutedNetQ n (B.input k) (N.query k)
  reply k := RoutedNetR (B.output k) (N.reply k)
  partyLend := B.partyLend
  controlLend k j := Sum.elim (B.partyLend k j) (N.lend k j)
  party := B.party
  control := w

/-- The same protocol under the dummy adversary's control interface. -/
@[expose]
def Family.onDummy (X : Family B N') (w : RoutedPort B N) : Family (dummyBoundary w) N' where
  reg := X.reg
  wires := X.wires
  protocol := X.protocol

/-- The forwarding adversary on the source's routed network. -/
@[expose]
def dummyAdversary (w : RoutedPort B N) : Adversary (dummyBoundary w) N :=
  fun _ => qDummyAdversary n _ _ _

/-- Move the adversary and its register into the tester at the dummy interface. -/
@[expose]
def absorbAdversary (w : RoutedPort B N) (C : Corruptions n) (A : Adversary B N)
    (Z : Tester B) : Tester (dummyBoundary w) :=
  fun k => qAbsorbAdversary C (A k) (Z k)

/-- The simulator obtained by placing the original adversary in front of the core simulator. -/
@[expose]
def compSim {w : RoutedPort B N} (D : Adversary (dummyBoundary w) N') (A : Adversary B N) :
    Adversary B N' :=
  Adversary.attach (B := B) (N := N) (N' := N') (O := fun k => (D k).Reg) A
    (fun k j C => D k j C)

/-- At the source, absorption followed by the actual forwarding adversary preserves the run. -/
theorem run_eq_run_dummy {w : RoutedPort B N} (X : Family B N) (A : Adversary B N)
    (C : Corruptions n) (Z : Tester B) :
    run X A C Z = run (X.onDummy w) (dummyAdversary w) C (absorbAdversary w C A Z) := by
  funext k z
  exact qExec_eq_exec_dummy (X.protocol k) (A k) C (Z k) k z

/-- At the target, the attached simulator has the run of the core simulator against the same
absorbed tester. -/
theorem run_compSim {w : RoutedPort B N} (F : Family B N') (D : Adversary (dummyBoundary w) N')
    (A : Adversary B N) (C : Corruptions n) (Z : Tester B) :
    run F (compSim D A) C Z = run (F.onDummy w) D C (absorbAdversary w C A Z) := by
  funext k z
  exact qExec_compSim (F.protocol k) (D k) (A k) C (Z k) k z

variable {w : RoutedPort B N} {p : Profile B N} {t : Profile B N'}
  {pDum : Profile (dummyBoundary w) N} {tDum : Profile (dummyBoundary w) N'}
  {X : Family B N} {F : Family B N'} {A : Adversary B N}
  {D : Adversary (dummyBoundary w) N'}

/-- Conditional transport of a dummy witness through absorption and simulator attachment.
The profiles must admit the attached simulator and the absorbed tester, and carry the original
tester to the target. `EmulatesOn.of_dummy` proves these conditions for imported-call bounds. -/
theorem WitnessWith.of_dummy {rel : Run → Run → Prop}
    (child : WitnessWith rel pDum tDum (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hsim : t.Eligible (compSim D A))
    (habsorb : ∀ C Z, p.Tests A C Z →
      pDum.Tests (dummyAdversary w) C (absorbAdversary w C A Z))
    (hcarry : ∀ C Z, p.Tests A C Z →
      tDum.Tests D C (absorbAdversary w C A Z) → t.Tests (compSim D A) C Z) :
    WitnessWith rel p t X F A (compSim D A) := by
  apply child.transport hsim (fun C Z hz => hcarry C Z hz (child.carry C _ (habsorb C Z hz)))
  exact fun C Z hz =>
    ⟨C, absorbAdversary w C A Z, habsorb C Z hz, run_eq_run_dummy X A C Z, run_compSim F D A C Z⟩

/-- An eligible adversary with a reply bound can run inside a strict QPT tester.
The corruption set of the embedded adversary can be chosen independently of the original test. -/
theorem Profile.Tests.absorb {C : Corruptions n} {Z : Tester B}
    (hz : p.Tests A C Z) (ha : p.Eligible A) (hr : Presentation.ReplyBounded p.network A)
    (hn : B.party.words.UniformNormalization) (hc : HasLendCard n B.party.words B.party.card)
    (D : Corruptions n) :
    (DepQEnvironmentOn.diagonal (absorbAdversary p.network D A Z)).IsQPT
      (B.party.words.sum p.network.words) (lendSum B.party.lend p.network.lend) :=
  DepQEnvironmentOn.IsQPT.absorbAdversary
    (M := fun k C => A k k C) (Z := DepQEnvironmentOn.diagonal Z)
    (iL := B.party.words) (lendL := B.party.lend)
    (iE := B.control.words) (lendE := B.control.lend)
    (iR := p.network.words) (lendR := p.network.lend) hz.1 hn hc ha.1 hr D

/-- A single dummy witness suffices for every adversary in the imported-call profile.
The core simulator's imported-call bound multiplies the outer adversary's budget.
The original tester retains its own call budget. The absorbed tester only needs strict QPT. -/
theorem EmulatesOn.of_dummy {w' : RoutedPort B N'}
    (child : Witness (Profile.all (B := dummyBoundary w) w)
      (Profile.all (B := dummyBoundary w) w') (X.onDummy w) (F.onDummy w) (dummyAdversary w) D)
    (hr : Presentation.ReplyBounded (B := dummyBoundary w) w' D)
    (hm : ∃ m : DepQPTCertificate (fun k C => D k k C) w'.words w.words w'.lend w.lend,
      m.BoundedGrowth)
    (partyNorm : B.party.words.UniformNormalization)
    (partyCard : HasLendCard n B.party.words B.party.card)
    (budget : Polynomial ℕ)
    (hBudget : Adversary.ImportedCalls (B := dummyBoundary w) (N := N') D budget) :
    EmulatesOn (Profile.importBounded w) (Profile.importBounded w') X F := by
  intro A ha
  refine ⟨compSim D A, child.of_dummy ?_ ?_ (fun _ _ hz _ => hz)⟩
  · exact Profile.Eligible.attach (O := fun k => (D k).Reg) ha
      (fun k j C => D k j C) hr hm budget hBudget
  · intro C Z hz
    exact ⟨hz.absorb ha ha.2.1 partyNorm partyCard C, trivial⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational

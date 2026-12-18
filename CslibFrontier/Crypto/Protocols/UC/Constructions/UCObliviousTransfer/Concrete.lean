/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer

/-!
# Concrete Corrupt-Sender Security for CRS-Hybrid 1-out-of-2 Oblivious Transfer

Original library infrastructure (no cited theorem) packaging the unconditional concrete UC
real-vs-ideal bound for the fair-coin (`sampleExp`) protocol `pvwOTProtocol F d` realizing
`(fot Bool).toProtocol` (`CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer`)
in the single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid pull-based word-port UC model
(`#11047`, `#5293`, `#8377`):

* `pvwOT_corruptSender_indistinguishableWithin`: unconditional `Game.IndistinguishableWithin` bound
  over an arbitrary tester admissibility predicate `Within` whenever sender `0 ∈ C` (`0` for
  `C = {0, 1}` and statistical `(6 : ℝ≥0) / 2 ^ κ` for `C = {0}`).

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOT_corruptSender_indistinguishableWithin`: unconditional
  `Game.IndistinguishableWithin` security for corrupt-sender sets `0 ∈ C`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Unconditional corrupt-sender UC bound -/

/-- Original library theorem in `cslib-frontier`'s pull-based UC model (`#11047`, `#5293`, `#8377`):
unconditional concrete `Game.IndistinguishableWithin` bound for the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol F d` against `(fot Bool).toProtocol` with simulator
`compSim (pvwOTSim F d) A` whenever sender `0 ∈ C` (`C = {0}` or `{0, 1}`), holding for arbitrary
`(Resource, Within)` with no DDH assumption: exact `0` when `C = {0, 1}` and statistical
`(6 : ℝ≥0) / 2 ^ κ` when `C = {0}`. -/
theorem pvwOT_corruptSender_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    {Resource : Type*}
    (Within : ℕ → Resource →
      Environment 2 (OTInput Bool) (OTOutput Bool) Q R × Computational.Sampler → Prop) :
    Game.IndistinguishableWithin
      (fun tester κ => Computational.sampled (exec (pvwOTProtocol F d) A C tester.1) tester.2 κ)
      (fun tester κ =>
        Computational.sampled
          (exec (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C tester.1) tester.2 κ)
      Within (fun κ _ => if (1 : Fin 2) ∈ C then 0 else (6 : ℝ≥0) / 2 ^ κ) := by
  intro κ _ tester _
  dsimp only
  have hreal : Computational.sampled (exec (pvwOTProtocol F d) A C tester.1) tester.2 κ =
      (tester.2 κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C
          (absorbAdversary C A tester.1) κ z).eval :=
    congrArg ((tester.2 κ).eval.bind ·)
      (funext fun z => congrArg ProbComp.eval (exec_eq_exec_dummy _ A C tester.1 κ z))
  have hideal : Computational.sampled
      (exec (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C tester.1) tester.2 κ =
      (tester.2 κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C
          (absorbAdversary C A tester.1) κ z).eval :=
    congrArg ((tester.2 κ).eval.bind ·)
      (funext fun z => congrArg ProbComp.eval (exec_compSim _ (pvwOTSim F d) A C tester.1 κ z))
  rw [hreal, hideal]
  simpa only [h0, ↓reduceIte] using
    advantage_pvwOT_dummy_sampled_le F d C (absorbAdversary C A tester.1) tester.2 κ

end Cslib.Crypto.Protocols.UC

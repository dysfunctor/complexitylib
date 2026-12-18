/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Converse
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize

/-!
# Plain-model multi-session signatures via computational UC composition

Public barrel re-exporting the end-to-end computational UC composition chaining
`UCSignature.Realize` (`sig_dummy_witness`) with `JointStateSignature.Realize` (`jucSigProtocol`)
via `Computational.oneChildWitness` and `Computational.EmulatesOn.trans`. The composed protocol
`jucSigPlainProtocol m S := compose (jucSigHybrid m) (sigProtocol S)` realizes
`(fsig.multiSession (Fin m)).toProtocol` in the plain model (zero ideal subroutines in the real
endpoint) for every fixed `m ≥ 1`, every `WordSignatureScheme S` satisfying `S.EUFCMA` (with no
assumptions on `S` beyond the fields of `WordSignatureScheme` and `S.EUFCMA`), and all four static
corruption sets `C : Finset (Fin 2)`.

## Submodule layout

* `Composed.HybridCert`: public ports (`JucPlainRoutedQ`, `JucPlainRoutedR`,
  `jucSigPlainProtocol`, `jucSigPlainNetPort`), `jucSigHybrid_isPPT`, and unconditional
  `jucSigHybrid_parentCap` (using `RepliesFitOn.of_inv`).
* `Composed.Simulator`: state record `JucPlainSimState`, explicit plain-model simulator
  `jucSigPlainDummySim`, and internal execution-law equivalence and lifted child simulator PPT
  under `JucPlainInternal`.
* `Composed.SimulatorCert`: private unary amortized potential and codec over `JucPlainSimState`,
  certifying `jucSigPlainDummySim` and compositions under `SteadyAdversaryAdmissible` via
  `PPTCertificate.isPPT_comp_of_steady_budget`.
* `Composed.Realize`: `jucSigPlainSource`, `jucSigPlain_emulatesOn_admissible_of_eufcma`, and
  `jucSigPlain_dummy_witness` (with intermediate middle-profile plumbing kept `private`).
* `Composed.Converse`: `tagForger`, `jucPlainForgerEnv` (`4 * q + 9` UC query bound),
  `eval_exec_jucSigPlain_jucPlainForgerEnv`, `eval_exec_multiSig_jucPlainForgerEnv`,
  `advantage_jucSigPlain_jucPlainForgerEnv`, `isPPT_jucPlainForgerEnv`,
  `jucPlainForgerEnv_protocolCap`, and `eufCmaOnTagged_of_jucSigPlain_emulatesOn` (per-session
  tagged EUF-CMA necessity).
* `Composed.Concrete`: `zeroPairForger`, corrupt-signer zero-error concrete bounds (`0 ∈ C`:
  `jucSigPlain_corrupt_concreteEmulates_ppt`, `jucSigPlain_corrupt_concreteEmulates_runtime`),
  honest-signer and unrestricted-`C` concrete reductions (`jucSigHybrid_isBounded`,
  `isQueryBounded_ucForger_innerTester`, `advantage_jucSigPlain_le_eufCma`,
  `advantage_jucSigPlain_withinCalls_le`, `isOraclePPT_jucPlainCutForger`,
  `advantage_jucSigPlain_le_sigCutForger_of_repliesFitOn`), non-necessity of untagged `S.EUFCMA` for
  honest-verifier (`1 ∉ C`, not covering `C = {1}`) UC security (`not_eufCma_untaggedBypassSig`,
  `jucSigPlain_honestVerifier_emulatesOn_untaggedBypassSig`), and parameterizable `< 1` and `= 1`
  UC separations for `dyadicBrokenSig S b num` across arbitrary `Within`, `PPTEnvBudget`,
  `RuntimeBudget`, and `Computational.EmulatesOn` (`succProbability_eufCmaGame_dyadicBrokenSig_le`,
  `not_jucSigPlain_indistinguishableWithin_dyadic`,
  `not_jucSigPlain_concreteWitness_ppt_dyadic`,
  `not_jucSigPlain_concreteEmulates_ppt_dyadic`, `not_jucSigPlain_concreteEmulates_runtime_dyadic`,
  `not_jucSigPlain_emulatesOn_dyadic`).

## Scope, quantifier order, and PPT boundaries

* **Quantifier order**: `∀ A, Eligible A → ∃ T, Witness ... A T` — one simulator `T` per eligible
  adversary `A`, uniformly over all `C : Finset (Fin 2)`, admitted testers `Z`, and strict-PPT
  auxiliary-input samplers `draw`.
* **Local vs global bounds**: simulator certificates bound lowered steps with reply prefix and
  encoded starting state (paying inner calls from the outer adversary's request budget). They do
  not establish an unconditional raw ideal-side `ReplyCap`, a whole-closed-execution `IsPPT`
  theorem, or `jucSigPlainProtocol.IsPPT`.
* **Sealed-key boundary (`0 ∈ C`)**: inherited from `sigProtocol S` (`sigResource S`); a corrupted
  signer acts only through its party inputs and neither learns `sk` nor chooses `pk`.
* **Model boundary**: fixed `m ≥ 1` sessions, two parties, static corruption, pulled messages, and
  strict polynomial time on binary word ports (#8377, #5293, #6043), not the ITM model of
  [Canetti2020] or [CanettiRabin2003].

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.CorruptSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.HonestSender
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.GameHop

/-!
# CRS-Hybrid 1-out-of-2 Oblivious Transfer: Fair-Coin (`sampleExp`) Protocol and Concrete DDH Bounds

This module assembles the honest-run completeness and abort correctness for both the ideal-sampling
protocol `pvwOTProtocolIdeal` and the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
protocol `pvwOTProtocol`, the statistical switching bridge (`advantage_pvwOTProtocol_ideal_le`),
and the unified concrete four-corruption advantage bound (`advantage_pvwOT_dummy_sampled_le`) for
shifted-key variant of the dual-mode DDH cryptosystem of [PeikertVaikuntanathanWaters2008]
(Sections 3–5; locator not verified) against `fot Bool` with simulators `pvwOTSimIdeal` and
`pvwOTSim` and the dummy adversary across all four static corruption sets in the
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model
(`CslibFrontier.Crypto.Protocols.UC.Execution`, #8377 / #5293). Strict-PPT (`IsPPT`)
certificates and asymptotic `Computational.EmulatesOn` composition are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Certificates.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Realize.lean`.

## Model and scope

* **Not Canetti (2020) ITM UC:** All bounds hold in Frontier's static-corruption, pull-based,
  single-session local `fcrs`-hybrid port model for every environment (no call bound is assumed).
* **Concrete advantage reduction (no `IsPPT` hypothesis; `IsPPT` certificates are in downstream
  modules):**
  Because `PrimeOrderGroupFamily.DDH` requires a uniform strict-PPT witness
  `DDHDistinguisher.IsPPT`, whereas `UC.EmulatesWithin` / `UC.RealizesWithin` / `UC.Realizes`
  quantify over computationally unbounded environments, `advantage_pvwOT_dummy_sampled_le`
  states concrete advantage inequalities directly against `pvwDDHDistinguisherSampled` (in the
  same concrete reduction style as `CRSCommitment.Security`'s `advantage_crsCommit_dummy_le`). No
  `DDHDistinguisher.IsPPT` hypothesis is assumed; strict-PPT certificates for `pvwOTSim` and
  `pvwDDHDistinguisherSampled` and asymptotic `Computational.EmulatesOn` composition are proved in
  `Certificates.lean` and `Realize.lean` (#8377 / #5293).
  Alongside `pvwOTProtocolIdeal`, the fair-coin (`PrimeOrderGroupFamily.sampleExp`) sanitized
  protocol `pvwOTProtocol` satisfies exact probability-1 completeness and abort correctness, and
  `advantage_pvwOTProtocol_ideal_le` bounds its distinguishing distance from `pvwOTProtocolIdeal`
  by `(2 + (if 1 ∈ C then 0 else 1) + (if 0 ∈ C then 0 else 4)) / 2 ^ κ` (`7 / 2 ^ κ`, `3 / 2 ^ κ`,
  `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`).
* **Authenticated channels and validation:** Honest-party messages on `1 → 0` (`deliverPK`) and
  `0 → 1` (`deliverCT`) are delivered authentically. Corrupted-receiver keys are validated with
  `DecodablePrimeOrderGroupFamily.isElem` on both coordinates; honest receiver `1` applies total
  word decryption without validating sender ciphertexts and never aborts on malformed words.
* **Explicit abort:** `PVWNetQ.abort` mirrors `fot`'s explicit `OTBackdoor.abort` / `.aborted`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestPVWOTEnv`: canonical 7-step honest-execution environment.
* `Cslib.Crypto.Protocols.UC.abortPVWOTEnv`: canonical abort-execution environment.
* `Cslib.Crypto.Protocols.UC.pvwBothHonestMachineSampled`,
  `Cslib.Crypto.Protocols.UC.pvwDDHDistinguisherSampled`: fair-coin (`sampleExp`) both-honest
  machine and DDH distinguisher (re-exported from `HonestSender.lean`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_honest_complete`: honest-run completeness with
  probability `1` for both `pvwOTProtocolIdeal` and the fair-coin (`sampleExp`) sanitized protocol
  `pvwOTProtocol` for every `msgs : OTMessages Bool`, `b : Bool`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete_ideal`,
  `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_abort_complete`: on the canonical abort schedule
  `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`, honest receiver), `PVWNetQ.abort`
  delivers `some .aborted` with probability `1` for both `pvwOTProtocolIdeal` and `pvwOTProtocol`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: statistical switching bound
  (re-exported from `Sampling.lean`) between `pvwOTProtocol` and `pvwOTProtocolIdeal`, equal to
  `7 / 2 ^ κ` (`∅`), `3 / 2 ^ κ` (`{0}`), `6 / 2 ^ κ` (`{1}`), or `2 / 2 ^ κ` (`{0, 1}`).
* `Cslib.Crypto.Protocols.UC.advantage_pvwOT_dummy_sampled_le`: unified 4-corruption concrete
  advantage bound for the fair-coin (`sampleExp`) protocol `pvwOTProtocol` and simulator `pvwOTSim`
  against `dummyAdversary` under `pvwDDHDistinguisherSampled`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Honest completeness and abort correctness -/

/-- Canonical 7-step honest-execution environment (`C = ∅`) for `pvwOTProtocolIdeal` and
`pvwOTProtocol`: sender `0` submits `msgs`, receiver `1` submits `b`, the dummy adversary relays
`pk` and `ct`, and receiver `1` checks that its output is `some (.delivered (msgs.select b))`. -/
@[expose] def honestPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let rpk ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readPK)))
  match rpk with
  | .inr (.inl (.pk (some pk))) =>
    let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverPK pk))))
    let rct ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .readCT)))
    match rct with
    | .inr (.inl (.ct (some ct))) =>
      let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl (.deliverCT ct))))
      let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
      return decide (out = some (.delivered (msgs.select b)))
    | _ => return false
  | _ => return false

/-- Canonical abort environment (`C = ∅`) for `pvwOTProtocolIdeal` and `pvwOTProtocol`: sender `0`
submits `msgs`, receiver `1` submits `b`, the adversary aborts, and receiver `1` checks for
`some .aborted`. -/
@[expose] def abortPVWOTEnv (msgs : OTMessages Bool) (b : Bool) : PVWEnvironment := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (0, .send msgs))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .choose b))
  let _ ← ProbOracleComp.query (spec := PVWExecSpec) (.inr (.inr (.inl .abort)))
  let out ← ProbOracleComp.query (spec := PVWExecSpec) (.inl (1, .query))
  return decide (out = some .aborted)

private theorem runFrom_fixedCRS_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (msgs : OTMessages Bool) (b : Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachine F desc crs ∅).run (honestPVWOTEnv msgs b 0 [])).eval = PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
  let M := pvwFixedCRSMachine F desc crs ∅
  change Machine.closeEval (M.link (honestPVWOTEnv msgs b 0 [])) = _
  simp only [Machine.link, honestPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, M, pvwFixedCRSMachine, pvwSampleEncPair, Finset.notMem_empty, h10,
    ↓reduceIte, StateT.run, pure_bind, bind_assoc, Machine.closeEval_bind, Machine.closeEval_sample,
    Machine.closeEval_pure, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Option.map_some, beq_self_eq_true, Bool.or_true, PMF.map_bind,
    PMF.pure_map]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      PMF.pure (decide (some (OTOutput.delivered (pvwDecrypt F.toPrimeOrderGroupFamily desc b r
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b r) s₀ t₀ s₁ t₁ msgs))) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    rw [pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b r s₀ t₀ s₁ t₁ msgs,
      decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

private theorem runFrom_fixedCRSSampled_honest (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y : ZMod (F.order desc)) (κ : ℕ) (msgs : OTMessages Bool) (b : Bool) :
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    ((pvwFixedCRSMachineSampled F desc crs κ ∅).run (honestPVWOTEnv msgs b 0 [])).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  change Machine.closeEval ((pvwFixedCRSMachineSampled F desc
    (crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)) κ ∅).link
    (honestPVWOTEnv msgs b 0 [])) = _
  uc_norm [Machine.link, honestPVWOTEnv, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty,
    h10, ↓reduceIte, StateT.run, sanitizePVWState, clampCRS_crsOfExponents, Option.map_none,
    Option.map_some, pvwClampRecvMsg_idem, pvwClampSendMsg_idem, beq_self_eq_true, Bool.or_true,
    Nat.mod_mod]
  have hconst : ∀ r s₀ t₀ s₁ t₁ : ℕ,
      let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
      let pk := pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
      let ct := pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs pk s₀ t₀ s₁ t₁ msgs)
      PMF.pure (decide (some (OTOutput.delivered
        (pvwDecrypt F.toPrimeOrderGroupFamily desc b (r % F.order desc) ct)) =
        some (.delivered (msgs.select b)))) = PMF.pure true := fun r s₀ t₀ s₁ t₁ => by
    let crs := crsOfExponents F.toPrimeOrderGroupFamily desc α y (α * y)
    have hpk := pvwClampRecvMsg_choosePK_ofExponents F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc)
    have hct : pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc)
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs) =
        pvwEncryptPair F.toPrimeOrderGroupFamily desc crs
          (pvwChoosePK F.toPrimeOrderGroupFamily desc crs b (r % F.order desc))
          s₀ t₀ s₁ t₁ msgs := by
      rw [pvwChoosePK_crsOfExponents]
      cases b <;>
        exact pvwClampSendMsg_encryptPair_encode F.toPrimeOrderGroupFamily desc α y (α * y) _ _
          s₀ t₀ s₁ t₁ msgs
    dsimp only
    rw [hpk, hct, pvw_decrypt_correct F.toPrimeOrderGroupFamily desc α y (α * y) b
      (r % F.order desc) s₀ t₀ s₁ t₁ msgs, decide_eq_true rfl]
  simp only [hconst, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): honest-run
completeness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). With `C = ∅` and the dummy adversary relaying
`pk` and `ct`, honest receiver `1` recovers `some (.delivered (msgs.select b))` with probability
`1` for every `msgs`, `b`, `κ`, and `z`. -/
theorem eval_exec_pvwOT_honest_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS, pvwRealCRS_eval]
  simp only [PMF.bind_bind, PMF.pure_bind]
  have h : ∀ α y : ZMod (F.order (d κ)),
      ((pvwFixedCRSMachine F (d κ)
        (crsOfExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) ∅).run
          (honestPVWOTEnv msgs b κ z)).eval = PMF.pure true :=
    fun α y => runFrom_fixedCRS_honest F (d κ) α y msgs b
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): honest-run completeness of the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid port model
(#8377 / #5293). With `C = ∅` and the dummy adversary relaying `pk` and `ct`, honest receiver `1`
recovers `some (.delivered (msgs.select b))` with exact probability `1` for every `msgs`, `b`, `κ`,
and `z`. -/
theorem eval_exec_pvwOT_honest_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (honestPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs ∈ (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.support,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (honestPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := fun crs hcrs => by
    obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS F.toPrimeOrderGroupFamily d κ hcrs
    exact runFrom_fixedCRSSampled_honest F (d κ) α y κ msgs b
  rw [Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) h, PMF.bind_const]

/-- Library construction (no cited result; ideal-sampling concrete step towards
[PeikertVaikuntanathanWaters2008] in this library's static-corruption port model): explicit abort
correctness of `pvwOTProtocolIdeal` in the static-corruption, pull-based `fcrs`-hybrid port model
with exact uniform exponent sampling (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`,
`abort`, `query`, `C = ∅`, honest receiver) yields `some .aborted` with probability `1`. -/
theorem eval_exec_pvwOT_abort_complete_ideal (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocolIdeal_eq_fixedCRS]
  have h : ∀ crs : CRSTriple,
      ((pvwFixedCRSMachine F (d κ) crs ∅).run (abortPVWOTEnv msgs b κ z)).eval = PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachine F (d κ) crs ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    simp only [Machine.link, abortPVWOTEnv, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_pure, pvwFixedCRSMachine, Finset.notMem_empty, h10, ↓reduceIte, StateT.run,
      pure_bind, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
      Machine.closeEval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, eq_self, decide_true, PMF.bind_const]
  simp only [h, PMF.bind_const]

/-- Library construction (no cited result): explicit abort correctness of the fair-coin
(`sampleExp`) sanitized protocol `pvwOTProtocol` in the static-corruption, pull-based `fcrs`-hybrid
port model (#8377 / #5293). Running `abortPVWOTEnv` (`send`, `choose`, `abort`, `query`, `C = ∅`,
honest receiver) yields `some .aborted` with exact probability `1`. -/
theorem eval_exec_pvwOT_abort_complete (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (msgs : OTMessages Bool) (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) ∅ (abortPVWOTEnv msgs b) κ z).eval =
      PMF.pure true := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS]
  have h : ∀ crs : CRSTriple,
      ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).run (abortPVWOTEnv msgs b κ z)).eval =
        PMF.pure true := by
    intro crs
    change Machine.closeEval ((pvwFixedCRSMachineSampled F (d κ) crs κ ∅).link
      (abortPVWOTEnv msgs b κ z)) = _
    uc_norm [Machine.link, abortPVWOTEnv, pvwFixedCRSMachineSampled, pvwStep, Finset.notMem_empty,
      h10, ↓reduceIte, StateT.run, sanitizePVWState, Option.map_none, eq_self, decide_true,
      PMF.bind_const]
  simp only [h, PMF.bind_const]

/-! ### Unified four-corruption concrete advantage bound -/

private theorem advantage_pvwOT_corruptSender_only_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : PVWEnvironment) (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (6 : ℝ≥0) / 2 ^ κ := by
  have hp : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) ≤
      (3 : ℝ≥0) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (advantage_pvwOTProtocol_ideal_le F d C Z κ z).trans_eq (by simp [h0, h1]; norm_num)
  have hid : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) ≤ 0 := by
    have heq : ((draw κ).eval.bind fun z =>
          (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
        ((draw κ).eval.bind fun z =>
          (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval) :=
      congrArg _ (funext fun z => eval_exec_pvwOT_corruptSender_ideal F d h0 Z κ z)
    rw [heq, Game.advantage_self]
  have hs : Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      (3 : ℝ≥0) / 2 ^ κ :=
    Game.advantage_bind_le_nnreal (draw κ).eval _ _ fun z =>
      (Game.closeTo_iff_advantage_le.mp
        (closeTo_eval_exec_pvwOTSim_ideal F d C Z κ z).symm).trans_eq (by simp [h0, h1]; norm_num)
  game_trans using [hp, hid, hs]

/-- Unified four-corruption concrete distinguishing advantage bound for the fair-coin (`sampleExp`)
sanitized protocol `pvwOTProtocol` against `fot Bool` with simulator `pvwOTSim` for the dummy
adversary under any auxiliary-input sampler `draw` (#8377 / #5293). The bound is `0` on
`C = {0, 1}`, `6 / 2 ^ κ` on `C = {0}`, and `ddhAdv(pvwDDHDistinguisherSampled) + q⁻¹ + 25 / 2 ^ κ`
whenever `0 ∉ C` (`21 / 2 ^ κ ≤ 25 / 2 ^ κ` on `C = {1}`, `25 / 2 ^ κ` on `C = ∅`). -/
theorem advantage_pvwOT_dummy_sampled_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C : Finset (Fin 2)) (Z : PVWEnvironment)
    (draw : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    Game.advantage
      ((draw κ).eval.bind fun z =>
        (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval)
      ((draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (6 : ℝ≥0) / 2 ^ κ
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisherSampled F C Z draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ +
        (25 : ℝ≥0) / 2 ^ κ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte]
      have heq : ((draw κ).eval.bind fun z =>
            (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval) =
          ((draw κ).eval.bind fun z =>
            (exec (fot Bool).toProtocol (pvwOTSim F d) C Z κ z).eval) :=
        congrArg _ (funext fun z => eval_exec_pvwOT_corruptBoth F d h0 h1 Z κ z)
      rw [heq, Game.advantage_self]
    · simp only [h0, h1, ↓reduceIte]
      exact advantage_pvwOT_corruptSender_only_sampled_le F d h0 h1 Z draw κ
  · simp only [h0, ↓reduceIte]
    exact advantage_pvwOT_honestSender_sampled_le F d h0 Z draw κ

end Cslib.Crypto.Protocols.UC

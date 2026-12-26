/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCompose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
import CslibFrontier.Crypto.Protocols.UC.EmulationConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds

/-!
# Malicious `n`-Party Word-State GMW Protocol over `(fMultiHComWord, fHComMulWord)`

Composes the authenticated-wire-share hybrid protocol `maliciousGMWAuthHybrid`
(`MaliciousGMW.Hybrid`) with the compiled word-state `fAuthGMW` realization
`authGMWWordProtocol` (`AuthGMWMultiParty.AuthGMWWordState`) at capacity
`gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C` (`#1212`).

## Model boundary

* This module constructs an **intermediate fixed-circuit** (`C`), **fixed-rank** (`n`, with
  `n ≥ 1` via `[NeZero n]` for strict-PPT word certification), **static-corruption**,
  pull-based word-port UC composition in this library's execution model (`#1212`, `#5285`).
* It inherits `authGMWHybridWord`'s synchronous-barrier, circuit-`C`-dependent branching,
  implicit-relay, and shared-transcript stand-ins (`AuthGMWWordState.lean`), as well as the
  fixed-instance, non-circuit-uniform `IsOraclePPTOn.finite_cases` PPT witness from
  `maliciousGMWAuthHybrid_handle_isOraclePPT_of_fixedFinite` (`MaliciousGMW.SimStep`, with
  computable `n`-bit binary state codec `Decoder.bitString n`).
* `maliciousGMWWordProtocol_isPPT_of_fixedFinite` establishes intermediate fixed-instance strict PPT
  (`Protocol.IsPPT`) in the library's
  word-port model only. `realizes_maliciousGMWWord_of_syncBarrier` transfers the call-bounded
  statistical `Realizes` (`Emulates`) theorem of `maliciousGMWProtocolOfHComMul`
  (`AuthGMWCompose.lean`), **not** computational strict-PPT `EmulatesOn`. No distributed,
  party-local, circuit-uniform, or ITM UC ([Canetti2020]) claim is made.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordNetPort`: binary word port for the exposed network
  interface of `maliciousGMWWordProtocol` (`Unit` outer channel alongside `authGMWRealNetPort n`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol`: composition of
  `maliciousGMWAuthHybrid n wIn wOut C` with `authGMWWordProtocol n (gmwCap n wIn wOut C)`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_isPPT_of_fixedFinite`: intermediate
  fixed-instance / synchronous-barrier strict-PPT (`Protocol.IsPPT`) certificate over
  `(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` for every fixed `n ≥ 1` (`[NeZero n]`) and
  fixed Boolean circuit `C` (`#1212` / `#5285`).
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWWordProtocol_eq`: exact UC execution
  distribution equality between `maliciousGMWWordProtocol` and `maliciousGMWProtocolOfHComMul`
  for all adversaries, corruption sets, environments, security parameters, and auxiliary inputs.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordProtocol_polyBounded`: unconditional polynomial
  call-bounded budget for `maliciousGMWWordProtocol n wIn wOut C`, matching
  `maliciousGMWProtocolOfHComMul_polyBounded`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMWWord_of_syncBarrier`: statistical call-bounded
  realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` within the synchronous-barrier
  stand-in model.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3:
  static-corruption UC execution and composition context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  ideal SFE (`fsfe`).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM Polynomial
open scoped NNReal

/-! ### Definitions -/

section Definitions

/-- Binary network word port for `maliciousGMWWordProtocol n wIn wOut C` (`[NeZero n]`), pairing
`maliciousGMWAuthHybrid`'s trivial `Unit` network port with `authGMWRealNetPort n`. -/
noncomputable abbrev maliciousGMWWordNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)

/-- Intermediate fixed-circuit (`C`), static-corruption word-state `MaliciousGMW` protocol over
`(fMultiHComWord, fHComMulWord)`, composing `maliciousGMWAuthHybrid` with `authGMWWordProtocol` at
fixed circuit capacity `gmwCap n wIn wOut C = fun _ => gmwCapVal n wIn wOut C`. Inherits
`authGMWHybridWord`'s synchronous-barrier, circuit-branching, implicit-relay, and shared-transcript
stand-ins (`#1212`, `#5285`). -/
@[expose] def maliciousGMWWordProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) :=
  UC.compose (maliciousGMWAuthHybrid n wIn wOut C)
    (authGMWWordProtocol n (gmwCap n wIn wOut C))

end Definitions

/-! ### Strict-PPT word certification (`maliciousGMWWordProtocol_isPPT_of_fixedFinite`) -/

section StrictPPT

private theorem exists_maliciousGMWAuthHybrid_queryLen_le (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ∃ Q_hyb : ℕ, ∀ (q : (Fin n × SFEInput (BitString wIn)) ⊕ Unit) (st : Fin n → Bool),
      ProbOracleComp.QueriesSatisfy (fun jq => ((authGMWPartyPort n).query jq).length ≤ Q_hyb)
        ((maliciousGMWAuthHybridHandle n wIn wOut C q).run st) := by
  let cert := maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C
  obtain ⟨cA, dA, _, _, _, _, _, _, hact⟩ := cert.exists_handle_activation_bounds
  let iE := WordInterface.protocol (sfePartyPort n wIn wOut)
    (WordPort.ofDecoder Decoder.unit Decoder.unit)
  have : Finite (SFEInput (BitString wIn)) := finite_sfeInput wIn
  let _ : Fintype ((Fin n × SFEInput (BitString wIn)) ⊕ Unit) := Fintype.ofFinite _
  let R_max : ℕ := Finset.univ.sup fun q => (iE.request q).length
  let p_a : PPTParam n := ⟨0, 4, ∅⟩
  let Q_hyb : ℕ := gluePoly cA dA (4 * 0 + 4 * 4 + 2 * Nat.card (Finset (Fin n)) +
    4 * Nat.card iE.Channel + 2 * R_max + n + 8)
  refine ⟨Q_hyb, fun q st => ?_⟩
  let st' : (maliciousGMWAuthHybrid n wIn wOut C p_a.secParam p_a.corrupted).State := st
  have hqs := (hact p_a (iE.channel q) (iE.request q)
    ((cert.codec p_a.secParam p_a.corrupted).enc st')).2.1
  dsimp only [iE] at hqs
  rw [wordHandle_canonical] at hqs
  dsimp only [ProbOracleComp.QueriesSatisfy] at hqs
  rw [OracleComp.queriesSatisfy_map_iff] at hqs
  refine ProbOracleComp.queriesSatisfy_of_lowerWith (WordInterface.net (authGMWPartyPort n))
    (fun _ => length_authGMWPartyPort_reply_le n) _ (hqs.mono fun cw hcw => ?_)
  rcases cw with k | ⟨ch, w⟩
  · exact hcw
  · have hr : (iE.request q).length ≤ R_max :=
      Finset.le_sup (f := fun x => (iE.request x).length) (Finset.mem_univ q)
    have hs := length_maliciousGMWAuthHybridFixedFiniteCert_enc_le n wIn wOut C 0 ∅ st
    exact hcw.trans (gluePoly_mono_right cA dA (by
      dsimp only [p_a, iE, cert, Q_hyb, R_max, st'] at hr hs hcw ⊢
      omega))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, the
outer hybrid uses `maliciousGMWAuthHybrid_isPPT_of_fixedFinite` via `IsOraclePPTOn.finite_cases`
with computable `n`-bit binary state codec `Decoder.bitString n`, and the subprotocol retains
`authGMWHybridWord`'s synchronous-barrier, circuit-`C`-dependent branching, implicit-relay, and
shared-transcript stand-ins; not ITM UC [Canetti2020]): `maliciousGMWWordProtocol n wIn wOut C`
satisfies `Protocol.IsPPT` over `(sfePartyPort n wIn wOut, maliciousGMWWordNetPort n)` at every
fixed `n ≥ 1` (`[NeZero n]`) and fixed Boolean circuit `C`. -/
theorem maliciousGMWWordProtocol_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n) :=
  let ⟨_, hQ_hyb⟩ := exists_maliciousGMWAuthHybrid_queryLen_le n wIn wOut C
  (maliciousGMWAuthHybrid_isPPT_of_fixedFinite n wIn wOut C).compose_of_queryBounded
    (authGMWWordProtocol_isPPT n (ComputableInPolyTime.const (gmwCapVal n wIn wOut C)))
    4 (length_authGMWPartyPort_reply_le n) (gmwHybridBudget n wIn wOut C) _
    (fun _ _ q s => (isQueryBounded_maliciousGMWAuthHybridHandle n wIn wOut C q s).of_le
      (fun | .inl _ => Nat.zero_le _ | .inr _ => le_rfl))
    (fun _ _ q s => hQ_hyb q s)

end StrictPPT

/-! ### Execution equivalence, polynomial call bounds, and realization transfer -/

section ExecutionAndRealization

/-- Exact UC execution equivalence between `maliciousGMWWordProtocol n wIn wOut C` and
`maliciousGMWProtocolOfHComMul n wIn wOut C` for all adversaries, corruption sets, environments,
security parameters, and auxiliary inputs (`#1212`).

In this fixed-circuit, static-corruption, pull-based UC model, `maliciousGMWWordProtocol` and
`maliciousGMWProtocolOfHComMul` induce identical execution distributions by lifting
`eval_exec_authGMWWordProtocol_eq` through `exec_compose_dummy`. -/
theorem eval_exec_maliciousGMWWordProtocol_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval =
      (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
  calc (exec (maliciousGMWWordProtocol n wIn wOut C) A Cset Z κ z).eval
      = (exec (maliciousGMWWordProtocol n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by rw [exec_eq_exec_dummy]
    _ = (exec (authGMWWordProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval := by
          rw [maliciousGMWWordProtocol, exec_compose_dummy]
    _ = (exec (authGMWProtocol n (gmwCap n wIn wOut C)) (dummyAdversary n _ _) Cset
          (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C)
            (absorbAdversary Cset A Z)) κ z).eval :=
          eval_exec_authGMWWordProtocol_eq n (gmwCap n wIn wOut C) _ Cset _ κ z
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) (dummyAdversary n _ _) Cset
          (absorbAdversary Cset A Z) κ z).eval := by
          rw [maliciousGMWProtocolOfHComMul, exec_compose_dummy]
    _ = (exec (maliciousGMWProtocolOfHComMul n wIn wOut C) A Cset Z κ z).eval := by
          rw [← exec_eq_exec_dummy]

/-- Unconditional polynomial call budget for `maliciousGMWWordProtocol n wIn wOut C`, matching
`maliciousGMWProtocolOfHComMul_polyBounded`. -/
theorem maliciousGMWWordProtocol_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordProtocol n wIn wOut C).PolyBounded
      ((Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) *
          (Polynomial.C (authGMWProtocolBudget n) + 1) +
        Polynomial.C (authGMWProtocolBudget n)) :=
  compose_polyBounded
    (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (authGMWWordProtocol_polyBounded n (gmwCap n wIn wOut C))

/-- In the synchronous-barrier `authGMWHybrid` model, `maliciousGMWWordProtocol n wIn wOut C`
statistically UC-realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)` (`Realizes`, i.e.,
call-bounded `Emulates` rather than computational strict-PPT `EmulatesOn` or [Canetti2020]; inherits
the synchronous-barrier, circuit-`C`-branching, implicit-relay, and shared-transcript stand-ins
from `authGMWHybrid` / `authGMWHybridWord`, `#1212`, `#5285`). -/
theorem realizes_maliciousGMWWord_of_syncBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) :=
  (Emulates.of_eval_exec_eq (eval_exec_maliciousGMWWordProtocol_eq n wIn wOut C)).trans
    (realizes_maliciousGMW_of_hComMul_syncBarrier n wIn wOut C)

end ExecutionAndRealization

/-! ### Checked boundary and instantiation witnesses -/

section Witnesses

/-- Non-vacuity `n = 1` boundary witness for `maliciousGMWWordProtocol_isPPT_of_fixedFinite`
(`pairCount 1 = 0`, only `fMultiHComWord 1` in the subroutine family). -/
private example (C : Circuit Boolean.signature (1 * 1) (1 * 1)) :
    (maliciousGMWWordProtocol 1 1 1 C).IsPPT (sfePartyPort 1 1 1) (maliciousGMWWordNetPort 1) :=
  maliciousGMWWordProtocol_isPPT_of_fixedFinite 1 1 1 C

/-- Non-vacuity `n = 2` joint witness bundling strict PPT (`IsPPT`), unconditional call budget
`maliciousGMWWordProtocol_polyBounded`, component call budgets for `authGMWHybridWord` and
`fMultiHComWord`, and synchronous-barrier `Realizes`. -/
private example (C : Circuit Boolean.signature (2 * 1) (2 * 1)) :
    (maliciousGMWWordProtocol 2 1 1 C).IsPPT (sfePartyPort 2 1 1) (maliciousGMWWordNetPort 2) ∧
    (maliciousGMWWordProtocol 2 1 1 C).PolyBounded
      ((Polynomial.C (gmwHybridBudget 2 1 1 C) + 1) *
          (Polynomial.C (authGMWProtocolBudget 2) + 1) +
        Polynomial.C (authGMWProtocolBudget 2)) ∧
    (authGMWHybridWord 2 (gmwCap 2 1 1 C)).PolyBounded (Polynomial.C (authGMWHybridBudget 2)) ∧
    (fMultiHComWord 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C))).toProtocol.PolyBounded 0 ∧
    Realizes (maliciousGMWWordProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)) :=
  ⟨maliciousGMWWordProtocol_isPPT_of_fixedFinite 2 1 1 C,
    maliciousGMWWordProtocol_polyBounded 2 1 1 C,
    authGMWHybridWord_polyBounded 2 (gmwCap 2 1 1 C),
    fMultiHComWord_polyBounded 2 (authGMWMultiCap 2 (gmwCap 2 1 1 C)),
    realizes_maliciousGMWWord_of_syncBarrier 2 1 1 C⟩

/-- Non-vacuity `n = 3` execution-equivalence and simulator-extraction witness against
`dummyAdversary` on a `3`-party Boolean circuit. -/
private example (C : Circuit Boolean.signature (3 * 1) (3 * 1)) :
    (∀ (Cset : Finset (Fin 3))
        (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _)
        (κ : ℕ) (z : List Bool),
      (exec (maliciousGMWWordProtocol 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval =
        (exec (maliciousGMWProtocolOfHComMul 3 1 1 C) (dummyAdversary 3 _ _) Cset Z κ z).eval) ∧
    (∃ S pS, Adversary.PolyBounded S pS ∧
      ∀ pZ : Polynomial ℕ, ∃ ν, Negligible ν ∧
        ∀ (Cset : Finset (Fin 3))
          (Z : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _),
          Z.PolyBounded pZ → ∀ κ z,
            advantage (maliciousGMWWordProtocol 3 1 1 C)
              (fsfe (MPC.circuitFunctionality 3 1 1 C)).toProtocol
              (dummyAdversary 3 _ _) S Cset Z κ z ≤ ν κ) :=
  ⟨fun Cset Z κ z => eval_exec_maliciousGMWWordProtocol_eq 3 1 1 C _ Cset Z κ z,
    realizes_maliciousGMWWord_of_syncBarrier 3 1 1 C _ _ (dummyAdversary 3 _ _) 1
      (dummyAdversary_polyBounded 3 _ _)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC

end

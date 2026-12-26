/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Bounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.PurePolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator for `n`-Party authGMW

Assembles the word-state straight-line simulator `authGMWSimWord n cap` for `authGMWProtocol n cap`
against `fAuthGMW n cap` (#1212) into a uniform strict-PPT certificate. The certificate combines
the total state codec `authGMWSimWordStateDecoder n`, the polynomial-time initial state, the
oracle-PPT handler, and the additive reply-length and encoded-state growth bounds of the
`AuthGMWSimWordState` submodules. Composition with any `SteadyAdversaryAdmissible` real-world
adversary is then uniform strict PPT as well.

Importing this module also provides the exact execution equivalences
`eval_exec_authGMWSimWord_eq` and `eval_exec_fAuthGMWWord_authGMWSimWord_eq` with the abstract
simulator `authGMWSim n cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWSimWordCertificate`: strict-PPT certificate for
  `authGMWSimWord n cap` over `authGMWIdealNetPort n` and `authGMWRealNetPort n`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWSimWordCertificate_step_le`: linear-in-request reply and
  encoded-state growth bounds for `authGMWSimWordCertificate`.
* `Cslib.Crypto.Protocols.UC.authGMWSimWord_isPPT`: `authGMWSimWord n cap` is uniform strict PPT
  over `authGMWIdealNetPort n` and `authGMWRealNetPort n` whenever `cap` is polynomial-time
  computable from unary `κ` to binary `encNat`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMWSimWord`: composing it with any
  `SteadyAdversaryAdmissible` real-world adversary over `authGMWRealNetPort n` is uniform strict
  PPT.

## Scope and guarantees

All certificates hold for every fixed constant party count `n ≥ 1` (`[NeZero n]`, not a function of
`κ`), including `n = 1` where `pairCount 1 = 0`; the execution equivalences also cover `n = 0`. The
capacity `cap κ` is only required to be polynomial-time computable in binary, so it may exceed
every polynomial in `κ`. Replies of `authGMWSimWord` can echo identifier lists supplied by the
environment, so they are bounded relative to the encoded state and the request rather than by a
polynomial in the security parameter alone. All statements live in this library's
static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability AuthGMWSimWordState

/-- Uniform strict-PPT certificate for `authGMWSimWord n cap` over `authGMWIdealNetPort n` and
`authGMWRealNetPort n`, whose state codec is the total word codec of `AuthGMWSimWordState n`. -/
noncomputable def authGMWSimWordCertificate (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMWSimWord n cap)
      (WordInterface.net (authGMWIdealNetPort n)) (WordInterface.net (authGMWRealNetPort n)) :=
  have hinit : ComputableInPolyTime
      (fun p : PPTParam n => init n p.secParam (cap p.secParam) p.corrupted)
      (encPPTParam n) (encAuthGMWSimWordState n) :=
    computable_init (by realize_ppt) (by realize_ppt) (by realize_ppt)
  { codec _ _ := WordCodec.ofDecoder (authGMWSimWordStateDecoder n)
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [authGMWSimWord]
      simp only [map_pure]
      rfl
    handle := isOraclePPTOn_authGMWSimWord_wordHandle n hcap
    normalize := WordCodec.computable_normalize_ofDecoder (authGMWSimWordStateDecoder n)
    growth p w := simStepFactor n p.secParam (cap p.secParam) *
      (((authGMWRealNetPort n).query ((authGMWRealNetPort n).queryDecoder.decode w)).length + 1)
    growth_poly := polyBounded_simGrowth n hcap
    preserve p req s _ hr := by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (authGMWSimWord_stepBounds cap p _ s y hy).2 }

/-- Linear-step bound for `authGMWSimWordCertificate`: on every supported activation, over any
reply bound `b`, the reply and the new encoded state exceed the old encoded state by at most
`simStepFactor n κ (cap κ)` bits per unit of request cost. -/
theorem authGMWSimWordCertificate_step_le (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (κ : ℕ) (C : Finset (Fin n)) (b : ℕ)
    (q : AuthGMWRealQ n) (s : (authGMWSimWord n cap κ C).State)
    (y : AuthGMWRealR n × (authGMWSimWord n cap κ C).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) b
      (((authGMWSimWord n cap κ C).handle q).run s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (((authGMWSimWordCertificate n hcap).codec κ C).enc s).length +
          simStepFactor n κ (cap κ) * (((authGMWRealNetPort n).query q).length + 1) ∧
      (((authGMWSimWordCertificate n hcap).codec κ C).enc y.2).length ≤
        (((authGMWSimWordCertificate n hcap).codec κ C).enc s).length +
          simStepFactor n κ (cap κ) * (((authGMWRealNetPort n).query q).length + 1) :=
  authGMWSimWord_stepBounds cap ⟨κ, b, C⟩ q s y hy

/-- `authGMWSimWord n cap` is uniform strict PPT over `authGMWIdealNetPort n` and
`authGMWRealNetPort n`, for every fixed `n ≥ 1` and any capacity function `cap` computable in
polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWSimWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWSimWord n cap).IsPPT (authGMWIdealNetPort n) (authGMWRealNetPort n) :=
  ⟨authGMWSimWordCertificate n hcap⟩

/-- Composing `authGMWSimWord n cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
over `authGMWRealNetPort n` yields a uniform strict-PPT ideal-world adversary
`compSim (authGMWSimWord n cap) A` over `authGMWIdealNetPort n` and `control`. -/
theorem isPPT_compSim_authGMWSimWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWRealNetPort n) control A) :
    (compSim (authGMWSimWord n cap) A).IsPPT (authGMWIdealNetPort n) control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  exact a.isPPT_comp_of_steady (authGMWSimWordCertificate n hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (fun p => simStepFactor n p.secParam (cap p.secParam))
    (computable_simStepFactor n hcap) fun p q s y hy =>
      authGMWSimWordCertificate_step_le n hcap p.secParam p.corrupted p.replyBound q s y hy

-- Non-vacuity: the identity capacity meets the hypothesis of `authGMWSimWord_isPPT` and
-- `isPPT_compSim_authGMWSimWord` (instantiated at the dummy adversary), including the boundary
-- `n = 1` without pairwise sessions.
private example :
    (authGMWSimWord 1 fun κ => κ).IsPPT (authGMWIdealNetPort 1) (authGMWRealNetPort 1) ∧
      (compSim (authGMWSimWord 3 fun κ => κ)
        (dummyAdversary 3 (AuthGMWRealQ 3) (AuthGMWRealR 3))).IsPPT
        (authGMWIdealNetPort 3) (authGMWRealNetPort 3) :=
  ⟨authGMWSimWord_isPPT 1 ComputableInPolyTime.unary_to_binary,
    isPPT_compSim_authGMWSimWord 3 ComputableInPolyTime.unary_to_binary
      (steadyAdversaryAdmissible_dummy 3 (authGMWRealNetPort 3))⟩

end Cslib.Crypto.Protocols.UC

end

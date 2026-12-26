/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.NetBounds
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Encoded-State Growth, Reply-Length, and Request-Cost Bounds for `authGMWSimWord`

Proves the quantitative bounds consumed by `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState` to
assemble the uniform strict-PPT certificate for `authGMWSimWord n cap` and its composition via
`PPTCertificate.isPPT_comp_of_steady` (#1212):

1. **State-independent additive growth (`authGMWSimWord_stepBounds`):** every supported activation
   of `authGMWSimWord` (lowered over any reply bound) increases the encoded state length by at most
   `simStepFactor n κ (cap κ) * (|q| + 1)`, independently of `s` and `PPTParam.replyBound`.
2. **Reply length (`authGMWSimWord_stepBounds`):** every reply encodes within the current encoded
   state length plus the same increment, as required by `PPTCertificate.isPPT_comp_of_steady`.
3. **Outgoing request cost (`isCostBounded_authGMWSimWord`):** every activation issues ideal-network
   queries of total `(WordInterface.net (authGMWIdealNetPort n)).requestCost` at most
   `simCostBound n q`, depending only on `n` and `|(authGMWRealNetPort n).query q|`.
4. **Polytime growth witnesses (`computable_simStepFactor`, `polyBounded_simGrowth`):** ready-to-use
   `ComputableInPolyTime` and `PolyBounded` witnesses for the strict-PPT certificate.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.simStepFactor`, `simCostBound`: fixed-`n`
  step-factor and outgoing request-cost bounds.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.authGMWSimWord_stepBounds`: combined reply-length
  and additive state-growth bounds for `authGMWSimWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.isCostBounded_authGMWSimWord`: outgoing
  ideal-network `requestCost` bound.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_simStepFactor`,
  `polyBounded_simGrowth`: polynomial-time and polynomial-bound witnesses for downstream strict-PPT
  certification.

## Scope and guarantees

All declarations live in this library's fixed-`n` (`[NeZero n]`), static-corruption, pull-based
word-port UC model (`Execution.lean`, `HetMultiSession.lean`, `PPT.lean`, #1212). No uniform
strict-PPT certificate for `authGMWSimWord` and no equivalence with interactive Turing machine UC
[Canetti2020] is claimed here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

open Turing.MultiTapeTM Cslib.Probability
open AuthGMWSim (IdealNetSpec pivot? qIdealParty qIdealBack forCorrupt)
open AuthGMWWordState (wireOpAsAnd slotLenBound)

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encAuthGMWNetQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    authGMWNetQEquiv, Equiv.coe_fn_mk])

/-! ### Step-factor and request-cost definitions -/

/-- Combined per-unit step factor `simGrowthSlope n + simGrowthConst n κ c` matching
`PPTCertificate.isPPT_comp_of_steady`. -/
@[expose] def simStepFactor (n κ c : ℕ) : ℕ :=
  simGrowthSlope n + simGrowthConst n κ c

/-- State-independent upper bound on the outgoing
`(WordInterface.net (authGMWIdealNetPort n)).requestCost` of one `handleWord` activation. -/
@[expose] noncomputable def simCostBound (n : ℕ) [NeZero n] (q : AuthGMWRealQ n) : ℕ :=
  (n + 2) * (2 * ((authGMWRealNetPort n).query q).length + 3 * n + 32)

/-! ### Subroutine handler, combined `handleWord` bounds, and polytime growth witnesses -/

private theorem hcomMulWordState_entry_le {n : ℕ} (s : AuthGMWSimWordState n)
    (e : Fin (pairCount n)) :
    (encHComMulWordState (s.hm e)).length ≤ (encAuthGMWSimWordState n s).length := by
  rw [length_encSimState s, length_encFinFn]
  have hs := Finset.single_le_sum (f := fun k => 2 * (encHComMulWordState (s.hm k)).length + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  omega

/-- Reply-length and state-growth budget of one session-`j` subroutine activation. -/
private abbrev SubStepLe {n : ℕ} [NeZero n] (j : Fin (pairCount n + 1))
    (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)) (s s' : AuthGMWSimWordState n)
    (r : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)) : Prop :=
  ((authGMWSubNetPort n j).reply r).length ≤
      (encAuthGMWSimWordState n s).length + 64 * ((authGMWSubNetPort n j).query subQ).length + 256 ∧
    (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length +
        (128 * ((authGMWSubNetPort n j).query subQ).length + 1024)

/-- Lifts bounds on an inner reply and query through their shared one-bit routing tag. -/
private theorem subStep_of {n : ℕ} [NeZero n] {j : Fin (pairCount n + 1)}
    {subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)} {s s' : AuthGMWSimWordState n}
    {r : RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)} (ql rl : ℕ)
    (hq : ((authGMWSubNetPort n j).query subQ).length = ql + 1)
    (hr : ((authGMWSubNetPort n j).reply r).length = rl + 1)
    (h1 : rl ≤ (encAuthGMWSimWordState n s).length + 64 * ql + 256)
    (h2 : (encAuthGMWSimWordState n s').length ≤
      (encAuthGMWSimWordState n s).length + (128 * ql + 1024)) : SubStepLe j subQ s s' r := by
  rw [SubStepLe, hq, hr]
  exact ⟨by omega, h2.trans (Nat.add_le_add_left (by omega) _)⟩

private theorem simSub_zero_le {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)) (s : AuthGMWSimWordState n) :
    let res := routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ s.mh
    SubStepLe 0 subQ s { s with mh := res.2 } res.1 := by
  have hmk {mh' : MultiHComWordState} {q : ℕ} (h : (encMultiHComWordState mh').length ≤
      (encMultiHComWordState s.mh).length + 8 * q + 32) :=
    slen_mk3_le s s.st mh' s.hm (Nat.le_add_right _ 0) (h.trans_eq (Nat.add_assoc _ _ _))
      (Nat.le_add_right _ 0)
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only
    rw [routedPure_inl]
    split_ifs
    · have hr := length_reply_multiHComPartyPort_le i x (s.mh.toMultiHComState n)
      rw [← MultiHComWordState.stepInput_toMultiHComState] at hr
      exact subStep_of ((multiHComPartyPort n).query (i, x)).length _ rfl rfl (hr.trans (by omega))
        ((hmk (length_encMultiHComWordState_stepInput_le (i, x) s.mh)).trans (by omega))
    · exact subStep_of ((multiHComPartyPort n).query (i, x)).length 0 rfl rfl (Nat.zero_le _)
        (Nat.le_add_right _ _)
  · have hr := length_reply_multiHComBackPort_le bq (s.mh.toMultiHComState n)
    rw [← MultiHComWordState.stepBackdoor_toMultiHComState] at hr
    exact subStep_of ((multiHComBackPort n).query bq).length _ rfl rfl (hr.trans (by omega))
      ((hmk (length_encMultiHComWordState_stepBackdoor_le bq s.mh)).trans (by omega))

private theorem simSub_pairBackdoor_le {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (bq : HComMulBackdoor) (h : HComMulWordState)
    (res : HComMulBackR × HComMulWordState)
    (hres : res ∈ OracleComp.support (simPairBackdoorWord κ C e bq h)) :
    (hcomMulBackPort.reply res.1).length ≤
        (encHComMulWordState h).length + 64 * (hcomMulBackPort.query bq).length + 256 ∧
      (encHComMulWordState res.2).length ≤
        (encHComMulWordState h).length + 64 * (hcomMulBackPort.query bq).length + 192 := by
  cases bq with
  | computeMul mId cs =>
    have hAck : (hcomMulBackPort.reply .ack).length ≤ 256 := by decide
    have hmul (v : Bool) : (encHComMulWordState (simPairComputeMulWith κ C e v mId cs h)).length ≤
        (encHComMulWordState h).length +
          64 * (hcomMulBackPort.query (.computeMul mId cs)).length + 192 := by
      dsimp only [simPairComputeMulWith]
      repeat' split
      all_goals first
        | omega
        | exact HComMulWordState.length_addShares_le h mId cs _
    dsimp only [simPairBackdoorWord] at hres
    split_ifs at hres
    · obtain ⟨v, _, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
      rw [OracleComp.eq_of_mem_supportWith_pure hret]
      exact ⟨hAck.trans (Nat.le_add_left _ _), hmul v⟩
    · rw [OracleComp.eq_of_mem_supportWith_pure hres]
      exact ⟨hAck.trans (Nat.le_add_left _ _), hmul false⟩
  | _ =>
    rw [OracleComp.eq_of_mem_supportWith_pure hres]
    exact ⟨HComMulWordState.length_reply_stepBackdoorWith_le false _ h,
      HComMulWordState.length_stepBackdoorWith_le false _ h⟩

private theorem simSub_pair_le {n : ℕ} [NeZero n] (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (s : AuthGMWSimWordState n) (res : RoutedNetR HComMulOutput HComMulBackR × HComMulWordState)
    (hres : res ∈ OracleComp.support
      (ProbOracleComp.sample (spec := IdealNetSpec n) (simPairRoutedWord κ C e subQ (s.hm e)))) :
    SubStepLe e.succ subQ s { s with hm := Function.update s.hm e res.2 } res.1 := by
  rw [ProbOracleComp.support_sample, ProbComp.support_eval] at hres
  have hhm := hcomMulWordState_entry_le s e
  have hupd {h' : HComMulWordState} {q : ℕ} (hd : (encHComMulWordState h').length ≤
      (encHComMulWordState (s.hm e)).length + 64 * q + 192) :=
    slen_mk3_le s s.st s.mh _ (Nat.le_add_right _ 0) (Nat.le_add_right _ 0)
      (length_encFinFn_update_le _ s.hm e h' (hd.trans_eq (Nat.add_assoc _ _ _)))
  rcases subQ with ⟨i, x⟩ | bq
  · have hstep {s' r} := subStep_of (j := e.succ) (subQ := .inl (i, x)) (s := s) (s' := s') (r := r)
      (encProd (encFinEnum (Fin n)) encHComMulInput (i, x)).length
    dsimp only [simPairRoutedWord] at hres
    split at hres
    · split at hres
      · rename_i role _
        have hrole := ((length_encFinEnum_lt role).trans_eq (Nat.card_fin 2)).le
        have hq : (hcomMulPartyPort.query (role, x)).length ≤
            (encProd (encFinEnum (Fin n)) encHComMulInput (i, x)).length + 4 := by
          change (encProd (encFinEnum (Fin 2)) encHComMulInput (role, x)).length ≤ _
          enc_len
        rw [OracleComp.eq_of_mem_supportWith_pure hres]
        exact hstep _ rfl rfl
          ((HComMulWordState.length_reply_stepInput_le role x (s.hm e)).trans (by omega))
          ((hupd (HComMulWordState.length_stepInput_le (role, x) (s.hm e))).trans (by omega))
      · rw [OracleComp.eq_of_mem_supportWith_pure hres, Function.update_eq_self]
        exact hstep 0 rfl rfl (Nat.zero_le _) (Nat.le_add_right _ _)
    · rw [OracleComp.eq_of_mem_supportWith_pure hres, Function.update_eq_self]
      exact hstep 0 rfl rfl (Nat.zero_le _) (Nat.le_add_right _ _)
  · obtain ⟨r, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hres
    obtain ⟨h1, h2⟩ := simSub_pairBackdoor_le κ C e bq (s.hm e) r hr
    rw [OracleComp.eq_of_mem_supportWith_pure hret]
    exact subStep_of (hcomMulBackPort.query bq).length _ rfl rfl (h1.trans (by omega))
      ((hupd h2).trans (by omega))

private theorem bounds_simSubWord {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (simSubWord κ C j subQ s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length +
            simGrowthConst n κ c) := by
  obtain ⟨r, s', rfl, hr, hs⟩ : ∃ r s', y = (.inr (.inr ⟨j, r⟩), s') ∧ SubStepLe j subQ s s' r := by
    replace hy := ProbOracleComp.support_lowerWith_subset _ _ _ hy
    refine Fin.cases (fun subQ hy => ?_) (fun e subQ hy => ?_) j subQ hy
    · exact ⟨_, _, OracleComp.eq_of_mem_supportWith_pure hy, simSub_zero_le C subQ s⟩
    · obtain ⟨res, hres, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      exact ⟨_, _, OracleComp.eq_of_mem_supportWith_pure hret, simSub_pair_le κ C e subQ s res hres⟩
  have hj := ((length_encFinite_lt j).trans_eq (Nat.card_fin (pairCount n + 1))).le
  have hlen (l : List Bool) : (true :: true :: encProd (encFinite (Fin (pairCount n + 1))) encBits
      (j, l)).length = 2 * (encFinite (Fin (pairCount n + 1)) j).length + l.length + 3 := by
    enc_len
  have hq : ((authGMWRealNetPort n).query (.inr (.sub j subQ))).length = _ := hlen _
  have hre : ((authGMWRealNetPort n).reply (.inr (.inr ⟨j, r⟩))).length = _ := hlen _
  unfold simGrowthSlope simGrowthConst
  constructor <;> nlinarith only [hr, hs, hq, hre, hj]

/-- Combined single-activation reply-length and state-independent additive encoded-state growth
bounds for `handleWord κ c C q s`, independent of `s` and `lim`. -/
private theorem bounds_handleWord {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (handleWord κ c C q s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query q).length + simGrowthConst n κ c) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          (simGrowthSlope n * ((authGMWRealNetPort n).query q).length + simGrowthConst n κ c) := by
  have hc : 16 ≤ simGrowthConst n κ c := by unfold simGrowthConst; nlinarith only []
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    have h0 : ((authGMWRealNetPort n).reply (.inl none)).length = 1 := rfl
    exact ⟨by dsimp only; omega, Nat.le_add_right _ _⟩
  · rw [handleWord, map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at hy
    obtain ⟨⟨r, s'⟩, hrs, hret⟩ := hy
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    have hr := length_authGMWNetPort_reply_le n r
    have hre : ((authGMWRealNetPort n).reply (.inr (.inl r))).length =
        ((authGMWNetPort n).reply r).length + 2 := rfl
    have hq : ((authGMWRealNetPort n).query (.inr (.outer nq))).length =
        ((authGMWNetPort n).query nq).length + 2 := rfl
    exact ⟨by dsimp only; omega, (length_simNetWord_le κ c lim C nq s (r, s') hrs).trans
      (by rw [hq]; nlinarith only [])⟩
  · exact bounds_simSubWord κ c lim C j subQ s y hy

/-- `PPTCertificate.isPPT_comp_of_steady`-ready step bound for `authGMWSimWord n cap`. -/
theorem authGMWSimWord_stepBounds {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (p : PPTParam n)
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) (y : AuthGMWRealR n × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) p.replyBound
      (((authGMWSimWord n cap p.secParam p.corrupted).handle q).run s))) :
    ((authGMWRealNetPort n).reply y.1).length ≤
        (encAuthGMWSimWordState n s).length +
          simStepFactor n p.secParam (cap p.secParam) *
            (((authGMWRealNetPort n).query q).length + 1) ∧
      (encAuthGMWSimWordState n y.2).length ≤
        (encAuthGMWSimWordState n s).length +
          simStepFactor n p.secParam (cap p.secParam) *
            (((authGMWRealNetPort n).query q).length + 1) := by
  have hle {a : ℕ} (h : a ≤ (encAuthGMWSimWordState n s).length + _) :=
    h.trans (Nat.add_le_add_left (by unfold simStepFactor; nlinarith only [] :
      simGrowthSlope n * ((authGMWRealNetPort n).query q).length +
          simGrowthConst n p.secParam (cap p.secParam) ≤
        simStepFactor n p.secParam (cap p.secParam) *
          (((authGMWRealNetPort n).query q).length + 1)) _)
  exact (bounds_handleWord p.secParam _ p.replyBound p.corrupted q s y hy).imp hle hle

/-- `simStepFactor n p.secParam (cap p.secParam)` is computable in polynomial time from
`encPPTParam n` to `encUnary` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem computable_simStepFactor (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun p : PPTParam n => simStepFactor n p.secParam (cap p.secParam))
      (encPPTParam n) encUnary := by
  have hκ : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen
  realize_ppt [simStepFactor, simGrowthSlope, simGrowthConst, slotLenBound]

/-- Polynomial bound for `simStepFactor n p.secParam (cap p.secParam) * (|q| + 1)` over
`encProd (encPPTParam n) encBits`. -/
theorem polyBounded_simGrowth (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolyBounded (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => simStepFactor n x.1.secParam (cap x.1.secParam) *
        (((authGMWRealNetPort n).query
          ((authGMWRealNetPort n).queryDecoder.decode x.2)).length + 1)) := by
  have hκ : ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary := by realize_ppt
  have hmLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWMultiCap n hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    ((AuthGMWWordState.computable_authGMWPairCap hcap).encoding_comp.comp hκ)
  have hqLen := ComputableInPolyTime.length_bits.comp
    ((authGMWRealNetPort n).queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam n) encBits))
  dsimp only [Function.comp_def, authGMWMultiCap, authGMWPairCap] at hmLen hpLen hqLen
  exact (by realize_ppt [simStepFactor, simGrowthSlope, simGrowthConst, slotLenBound] :
    ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      simStepFactor n x.1.secParam (cap x.1.secParam) *
        (((authGMWRealNetPort n).query
          ((authGMWRealNetPort n).queryDecoder.decode x.2)).length + 1))
      (encProd (encPPTParam n) encBits) encUnary).polyBounded

/-! ### Outgoing `WordInterface.requestCost` bounds -/

private abbrev idealCost (n : ℕ) [NeZero n] :=
  (WordInterface.net (authGMWIdealNetPort n)).requestCost

private theorem cost_ite {n : ℕ} [NeZero n] {α : Type} {P : Prop} [Decidable P]
    {a b : ProbOracleComp (IdealNetSpec n) α} {B : ℕ}
    (ha : P → a.IsCostBounded (idealCost n) B) (hb : b.IsCostBounded (idealCost n) B) :
    (if P then a else b).IsCostBounded (idealCost n) B :=
  iteInduction (motive := (OracleComp.IsCostBounded (idealCost n) · B)) ha fun _ => hb

private theorem cost_qIdealParty {n : ℕ} [NeZero n] (i : Fin n) (x : AuthGMWInput n) :
    (qIdealParty i x).IsCostBounded (idealCost n)
      (((authGMWPartyPort n).query (i, x)).length + 2) := by
  refine ((ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) _
    (.inl (i, x))).bind_zero_right fun r => by cases r <;> exact .pure _ 0).mono ?_
  change (false :: (authGMWPartyPort n).query (i, x)).length + 1 ≤ _
  simp only [List.length_cons]; omega

private theorem cost_qIdealBack {n : ℕ} [NeZero n] (bq : AuthGMWBackQ n) :
    (qIdealBack bq).IsCostBounded (idealCost n) (((authGMWBackPort n).query bq).length + 2) := by
  refine ((ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) _
    (.inr bq)).bind_zero_right fun r => by cases r <;> exact .pure _ 0).mono ?_
  change (true :: (authGMWBackPort n).query bq).length + 1 ≤ _
  simp only [List.length_cons]; omega

private theorem cost_forCorrupt {n : ℕ} [NeZero n] (C : Finset (Fin n))
    (f : Fin n → AuthGMWInput n) {B : ℕ}
    (hf : ∀ j ∈ C, ((authGMWPartyPort n).query (j, f j)).length + 2 ≤ B) :
    (forCorrupt C f).IsCostBounded (idealCost n) (n * B) := by
  have hfold : ∀ l : List (Fin n),
      (∀ j ∈ l, j ∈ C → ((authGMWPartyPort n).query (j, f j)).length + 2 ≤ B) →
      (l.foldlM (fun _ j => if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ())
        ()).IsCostBounded (idealCost n) (l.length * B) := by
    intro l hl
    induction l with
    | nil => exact (OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le _)
    | cons j rest ih =>
      simp only [List.foldlM_cons, List.length_cons]
      have hstep :
          (if j ∈ C then do let _ ← qIdealParty j (f j); pure () else pure ()).IsCostBounded
          (idealCost n) B := by
        split_ifs with hj
        · exact ((cost_qIdealParty j (f j)).bind_pure).mono (hl j (List.mem_cons_self ..) hj)
        · exact .pure _ _
      exact (hstep.bind fun _ => ih fun k hk => hl k (List.mem_cons_of_mem _ hk)).mono
        (by nlinarith)
  simpa only [forCorrupt, List.length_finRange] using hfold (List.finRange n) fun j _ => hf j

private theorem cost_openTo_le {n : ℕ} [NeZero n] (j r : Fin n) (w : ℕ) :
    ((authGMWPartyPort n).query (j, .openTo w r)).length + 2 ≤
      2 * (encNat w).length + 3 * n + 10 := by
  have hj := ((length_encFinEnum_lt j).trans_eq (Nat.card_fin n)).le
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query (j, .openTo w r)).length + 2 ≤ _
  rw [length_encProd, authGMWInputPort_query_apply]; simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

private theorem cost_deliverOpen_le {n : ℕ} [NeZero n] (w : ℕ) (r : Fin n) :
    ((authGMWBackPort n).query (.deliverOpen w r)).length + 2 ≤
      2 * (encNat w).length + 2 * n + 10 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

private theorem cost_queryOpen_le {n : ℕ} [NeZero n] (r : Fin n) (w : ℕ) :
    ((authGMWPartyPort n).query (r, .queryOpen w)).length + 2 ≤
      2 * (encNat w).length + 3 * n + 10 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query (r, .queryOpen w)).length + 2 ≤ _
  rw [length_encProd, authGMWInputPort_query_apply]; simp only [authGMWInputEquiv, Equiv.coe_fn_mk]
  enc_len

private theorem cost_corruptVote_le {n : ℕ} [NeZero n] (κ : ℕ) (h₀ j : Fin n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWPartyPort n).query (j, corruptWireVoteWord κ h₀ j mh hm w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 3 * n + 16 := by
  have hj := ((length_encFinEnum_lt j).trans_eq (Nat.card_fin n)).le
  cases op with
  | input owner =>
    have ho := ((length_encFinEnum_lt owner).trans_eq (Nat.card_fin n)).le
    have hop :
        (encAuthGMWWireOp n (.input owner)).length = (encFinEnum (Fin n) owner).length + 1 := rfl
    change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length + 2 ≤ _
    rw [length_encProd, authGMWInputPort_query_apply]
    simp only [corruptWireVoteWord, authGMWInputEquiv, Equiv.coe_fn_mk]; enc_len
  | gate g =>
    have hop : (encAuthGMWWireOp n (.gate g)).length = (encAuthGMWGateOp g).length + 1 := rfl
    change (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query _).length + 2 ≤ _
    rw [length_encProd, authGMWInputPort_query_apply]
    simp only [corruptWireVoteWord, authGMWInputEquiv, Equiv.coe_fn_mk]; enc_len

private theorem cost_deliverWire_le {n : ℕ} [NeZero n] (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWBackPort n).query (.deliverWire w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 2 * n + 16 := by
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  dsimp only [encAuthGMWWireOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  enc_len [encSilentOption_some]

private theorem cost_queryWire_le {n : ℕ} [NeZero n] (w : ℕ) (op : AuthGMWWireOp n) :
    ((authGMWBackPort n).query (.queryWire w op)).length + 2 ≤
      2 * (encNat w).length + 2 * (encAuthGMWWireOp n op).length + 2 * n + 16 := by
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  dsimp only [encAuthGMWWireOp, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  enc_len [encSilentOption_some]

private theorem cost_pure {n : ℕ} [NeZero n] {α : Type} (x : α) (B : ℕ) :
    (pure x : ProbOracleComp (IdealNetSpec n) α).IsCostBounded (idealCost n) B :=
  .pure x B

private theorem cost_simSendOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.sendOpen sender w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.sendOpen sender w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.sendOpen sender w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simSendOpenWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  refine cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _) (cost_ite ?_ (cost_pure _ _)))
    (cost_pure _ _)
  intro _
  cases authGMWExtractMulShare (pairReplyWord s.hm sender r _) with
  | none => exact cost_pure _ _
  | some _ =>
    refine cost_ite (fun _ => cost_ite (fun _ => ?_)
      (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _)
    refine ((cost_forCorrupt C (fun _ => .openTo w r) fun j _ => cost_openTo_le j r w).bind
      fun _ => (cost_qIdealBack (.deliverOpen w r)).bind fun _ =>
      (cost_qIdealParty r (.queryOpen w)).bind_pure).mono ?_
    have hd := cost_deliverOpen_le (n := n) w r
    have hqu := cost_queryOpen_le r w
    nlinarith only [hq, hd, hqu]

private theorem cost_simFinalizeWire {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.finalizeWire w op) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.finalizeWire w op)).length + 3 * n + 32)) := by
  have hq : (encNat w).length + (encAuthGMWWireOp n op).length ≤
      ((authGMWNetPort n).query (.finalizeWire w op)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simFinalizeWireWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  cases pivot? C with
  | none => exact cost_pure _ _
  | some h₀ =>
    refine (cost_ite (fun _ =>
      (cost_forCorrupt C (fun j => corruptWireVoteWord κ h₀ j s.mh s.hm w op) fun j _ =>
        cost_corruptVote_le κ h₀ j s.mh s.hm w op).bind fun _ =>
      (cost_qIdealBack (.deliverWire w op)).bind_pure) (cost_pure _ _)).mono ?_
    have hd := cost_deliverWire_le (n := n) w op; nlinarith only [hq, hd]

private theorem cost_simStartWire {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.startWire i w op) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.startWire i w op)).length + 3 * n + 32)) := by
  have hq : (encNat w).length + (encAuthGMWWireOp n op).length ≤
      ((authGMWNetPort n).query (.startWire i w op)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simStartWireWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  refine (cost_ite (fun _ => cost_pure _ _)
    (cost_ite (fun _ => (cost_qIdealBack (.queryWire w op)).bind_pure) (cost_pure _ _))).mono ?_
  have hdw := cost_queryWire_le (n := n) w op; nlinarith only [hq, hdw]

private theorem cost_queryOpenBack_le {n : ℕ} [NeZero n] (w : ℕ) (r : Fin n) :
    ((authGMWBackPort n).query (.queryOpen w r)).length + 2 ≤ 2 * (encNat w).length + n + 8 := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
  enc_len [encSilentOption_some]

private theorem cost_simStartOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.startOpen i w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.startOpen i w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.startOpen i w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simStartOpenWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  refine (cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _) (cost_pure _ _))
    (cost_ite (fun _ => (cost_qIdealBack (.queryOpen w r)).bind_zero_right fun _ =>
      cost_ite (fun _ => cost_pure _ _) (cost_pure _ _)) (cost_pure _ _))).mono ?_
  have hd := cost_queryOpenBack_le w r; nlinarith only [hq, hd]

private theorem cost_simFinalizeOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C (.finalizeOpen w r) s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query (.finalizeOpen w r)).length + 3 * n + 32)) := by
  have hq : (encNat w).length ≤ ((authGMWNetPort n).query (.finalizeOpen w r)).length := by
    change _ ≤ (encAuthGMWNetQ n _).length; enc_netq
  dsimp only [simNetWord, simFinalizeOpenWord]
  refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
  refine cost_ite (fun _ => cost_pure _ _) (cost_ite ?_ (cost_pure _ _))
  intro _
  cases collectPeerOpenWord κ w s.hm r with
  | none => exact cost_pure _ _
  | some _ =>
    refine ((cost_forCorrupt C (fun _ => .openTo w r) fun j _ => cost_openTo_le j r w).bind
      fun _ => (cost_qIdealBack (.deliverOpen w r)).bind_pure).mono ?_
    have hd := cost_deliverOpen_le (n := n) w r
    nlinarith only [hq, hd]

private theorem cost_simSacZero {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n)
    (hnq : (∃ i w t, nq = .sacStart i w t) ∨ (∃ i w t, nq = .sacCommitCoin i w t) ∨
      (∃ i w t, nq = .sacOpenCoin i w t) ∨ (∃ i w t, nq = .sacOpenD i w t)) :
    (simNetWord κ c C nq s).IsCostBounded (idealCost n)
      ((n + 2) * (2 * ((authGMWNetPort n).query nq).length + 3 * n + 32)) := by
  rcases hnq with ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩ | ⟨i, w, t, rfl⟩
  · dsimp only [simNetWord, simSacStartWord]
    refine cost_ite (fun _ => cost_pure _ _)
      ((OracleComp.isCostBounded_map_iff ..).mpr (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_pure _ _)
        (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)
  · dsimp only [simNetWord, simSacCommitCoinWord]
    refine cost_ite (fun _ => cost_pure _ _)
      ((OracleComp.isCostBounded_map_iff ..).mpr (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
        (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _)
  · dsimp only [simNetWord, simSacOpenCoinWord]
    exact cost_ite (fun _ => cost_pure _ _) ((OracleComp.isCostBounded_map_iff ..).mpr
      (cost_ite (fun _ => cost_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ =>
        cost_pure _ _) (cost_pure _ _))
      (cost_pure _ _)))
  · dsimp only [simNetWord, simSacOpenDWord]
    refine cost_ite (fun _ => cost_pure _ _)
      ((OracleComp.isCostBounded_map_iff ..).mpr (cost_ite ?_ (cost_pure _ _)))
    intro _; cases wireOpAsAnd _ with
    | none => exact cost_pure _ _
    | some _ => cases collectPeerMHOpenWord s.mh i _ with
      | none => exact cost_pure _ _
      | some _ =>
        exact cost_ite (fun _ =>
          ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _) (cost_pure _ _)

private theorem isCostBounded_simNetWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) :
    (simNetWord κ c C nq s).IsCostBounded (WordInterface.net (authGMWIdealNetPort n)).requestCost
      ((n + 2) * (2 * ((authGMWNetPort n).query nq).length + 3 * n + 32)) := by
  cases nq with
  | initZero _ | finishInputShare _ _ | finishAndShare _ _ | sacFinishProd _ _ _
  | sacOpenV _ _ _ | sacVerify _ _ _ | syncVerify _ => exact .pure _ _
  | startWire i w op => exact cost_simStartWire κ c C i w op s
  | sacStart i w t => exact cost_simSacZero κ c C _ s (.inl ⟨i, w, t, rfl⟩)
  | sacCommitCoin i w t => exact cost_simSacZero κ c C _ s (.inr (.inl ⟨i, w, t, rfl⟩))
  | sacOpenCoin i w t => exact cost_simSacZero κ c C _ s (.inr (.inr (.inl ⟨i, w, t, rfl⟩)))
  | sacOpenD i w t => exact cost_simSacZero κ c C _ s (.inr (.inr (.inr ⟨i, w, t, rfl⟩)))
  | syncCommitMask sk =>
    dsimp only [simNetWord, simSyncCommitMaskWord]
    exact cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      (ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)) (cost_pure _ _))
      (cost_pure _ _)
  | syncChallenge sk b =>
    dsimp only [simNetWord, simSyncChallengeWord]
    exact cost_ite (fun _ => cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      (cost_ite (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _)
        (cost_pure _ _))) (cost_pure _ _)) (cost_pure _ _)
  | syncRespond sk b =>
    dsimp only [simNetWord, simSyncRespondWord]
    refine cost_ite (fun _ => cost_ite ?_ (cost_pure _ _)) (cost_pure _ _)
    intro _; cases s.st.pub.syncChallenge.lookup sk with
    | none => exact cost_pure _ _
    | some _ =>
      exact cost_ite (fun _ => cost_pure _ _) (cost_ite (fun _ => cost_ite (fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ => cost_pure _ _) (cost_pure _ _))
        (cost_pure _ _))
  | finalizeWire w op => exact cost_simFinalizeWire κ c C w op s
  | startOpen i w r => exact cost_simStartOpen κ c C i w r s
  | sendOpen sender w r => exact cost_simSendOpen κ c C sender w r s
  | finalizeOpen w r => exact cost_simFinalizeOpen κ c C w r s
  | abort =>
    dsimp only [simNetWord, simAbortWord]
    refine (OracleComp.isCostBounded_map_iff ..).mpr ?_
    refine (cost_ite (fun _ => cost_ite (fun _ => cost_pure _ _)
      ((cost_qIdealBack .abort).bind_pure)) (cost_pure _ _)).mono ?_
    have ha : ((authGMWBackPort n).query .abort).length + 2 ≤ 4 := by
      rw [authGMWBackPort_query_apply]; simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]; enc_len
    nlinarith only [ha]

/-- State-independent outgoing `(WordInterface.net (authGMWIdealNetPort n)).requestCost` bound for
one activation of `authGMWSimWord n cap`. -/
theorem isCostBounded_authGMWSimWord {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    (((authGMWSimWord n cap κ C).handle q).run s).IsCostBounded
      (WordInterface.net (authGMWIdealNetPort n)).requestCost (simCostBound n q) := by
  change (handleWord κ (cap κ) C q s).IsCostBounded (idealCost n) _
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact .pure _ _
  · have hq : ((authGMWRealNetPort n).query (.inr (.outer nq))).length =
        ((authGMWNetPort n).query nq).length + 2 := rfl
    dsimp only [handleWord]
    exact ((OracleComp.isCostBounded_map_iff ..).mpr
      (isCostBounded_simNetWord κ (cap κ) C nq s)).mono (by
        rw [simCostBound, hq]; nlinarith only [])
  · refine Fin.cases (fun _ => ?_) (fun e subQ => ?_) j subQ
    · simp only [handleWord, simSubWord, Fin.cases_zero]; exact .pure _ _
    · simp only [handleWord, simSubWord, Fin.cases_succ]
      exact ((ProbOracleComp.isCostBounded_sample _
        (simPairRoutedWord κ C e subQ (s.hm e))).bind_pure).mono (Nat.zero_le _)

/-! ### Checked instantiation and usability witnesses -/

/- Boundary `n = 1` (`pairCount 1 = 0`) and `n = 3` (`pairCount 3 = 3`) with `cap := id`: step
bounds, `requestCost` bound, and polytime step-factor / growth witnesses all instantiate cleanly. -/
private example (C : Finset (Fin 1)) (q : AuthGMWRealQ 1) :
    (((authGMWSimWord 1 id 2 C).handle q).run (init 1 2 2 C)).IsCostBounded
        (WordInterface.net (authGMWIdealNetPort 1)).requestCost (simCostBound 1 q) ∧
      ComputableInPolyTime (fun p : PPTParam 1 => simStepFactor 1 p.secParam (id p.secParam))
        (encPPTParam 1) encUnary :=
  ⟨isCostBounded_authGMWSimWord id 2 C q _,
    computable_simStepFactor 1 ComputableInPolyTime.unary_to_binary⟩

private example (p : PPTParam 3) (q : AuthGMWRealQ 3) (s : AuthGMWSimWordState 3)
    (y : AuthGMWRealR 3 × AuthGMWSimWordState 3)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort 3)) p.replyBound
      (((authGMWSimWord 3 id p.secParam p.corrupted).handle q).run s))) :
    ((authGMWRealNetPort 3).reply y.1).length ≤
        (encAuthGMWSimWordState 3 s).length +
          simStepFactor 3 p.secParam (id p.secParam) *
            (((authGMWRealNetPort 3).query q).length + 1) ∧
      (encAuthGMWSimWordState 3 y.2).length ≤
        (encAuthGMWSimWordState 3 s).length +
          simStepFactor 3 p.secParam (id p.secParam) *
            (((authGMWRealNetPort 3).query q).length + 1) ∧
      PolyBounded (fun x : PPTParam 3 × List Bool => (encProd (encPPTParam 3) encBits x).length)
        (fun x => simStepFactor 3 x.1.secParam (id x.1.secParam) *
          (((authGMWRealNetPort 3).query
            ((authGMWRealNetPort 3).queryDecoder.decode x.2)).length + 1)) :=
  let h := authGMWSimWord_stepBounds (n := 3) id p q s y hy
  ⟨h.1, h.2, polyBounded_simGrowth 3 ComputableInPolyTime.unary_to_binary⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end

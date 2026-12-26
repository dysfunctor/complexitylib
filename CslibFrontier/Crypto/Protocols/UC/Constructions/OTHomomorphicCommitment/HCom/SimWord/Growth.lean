/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# State-Growth and Reply-Length Bounds for `hComSim0Word`

Proves the single-activation reply-length and encoded-state growth bounds for the computable
word-state straight-line simulator `hComSim0Word cap` (`HCom.SimWord.Core`, #1212) over
`hComIdealNetPort` and `hComRealNetPort`, independently of the lowered prefix bound `lim` and of
the starting state `s`.

The strict-PPT certificate `hComSim0Word_isPPT` and steady-adversary composition
`isPPT_compSim_hComSim0Word` live in the sibling module `HCom.SimWord.PPT`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_hComSim0Word_handle_le`: single-activation reply-length and
  prefix-bound-independent additive encoded-state growth bounds for `hComSim0Word cap`.

## Scope and guarantees

All bounds operate inside this library's two-party, static-corruption, pull-based word-port UC
model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with [Canetti2020] interactive Turing
machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString HCom

private abbrev slen (s : HComSimWordState) : ℕ := (encHComSimWordState s).length

private abbrev tlen (t : SimOTTables) : ℕ := (encSimOTTables t).length

/-! ### Encoding-length expansions and state-update helpers -/

private theorem length_encSimOTTables (t : SimOTTables) :
    tlen t =
      2 * (encList (encProd encNat (encProd encBits encBits)) t.msgs).length +
      2 * (encList (encProd encNat encBool) t.choice).length +
      2 * (encList encNat t.deliv).length +
      (encList encNat t.abort).length + 3 := by
  enc_len [tlen, encSimOTTables_apply, encSimOTTablesFields]

private theorem length_encHComSimWordState (s : HComSimWordState) :
    slen s =
      2 * tlen s.sub +
      2 * (encOption (encProd (encList encBits) (encProd encBits (encList encBits)))
        s.setupResp).length +
      2 * (encList (encProd encNat encBool) s.sentD).length +
      2 * (encList (encProd (encList encNat) (encProd encBool encBits)) s.sentOpen).length +
      2 * (encList (encProd encNat encOpenEqWord) s.openEqs).length +
      2 * (encList (encProd encNat encDelQWord) s.delQ).length +
      2 * (encOption (encList encBits) s.chalEs).length +
      2 * (encList (encProd encNat encBool) s.recvD).length +
      2 * (encList (encProd (encList encNat) encBool) s.recvOpen).length +
      2 * s.deltaKnown.length +
      2 * s.deltaVals.length +
      (encOption encBits s.extractedU).length + 23 := by
  enc_len [slen, tlen, encHComSimWordState_apply, encHComSimWordStateFields, encBool_apply]

private theorem slen_setSub_le (s : HComSimWordState) (cs vs : Bool) {t' : SimOTTables} {D : ℕ}
    (ht : tlen t' ≤ tlen s.sub + D) :
    slen { s with committerSetup := cs, verifierSetup := vs, sub := t' } ≤ slen s + 2 * D := by
  rw [length_encHComSimWordState, length_encHComSimWordState]
  dsimp only
  omega

private theorem slen_setAborted (s : HComSimWordState) :
    slen { s with aborted := true } = slen s := by
  rw [length_encHComSimWordState, length_encHComSimWordState]

private theorem slen_with_recvOpen (s : HComSimWordState) (ids : List ℕ) (y0 : Bool)
    (q : HComNetQ) (hq : (encList encNat ids).length ≤ (hComNetPort.query q).length) :
    slen { s with recvOpen := (ids, y0) :: s.recvOpen } ≤
      slen s + 8 * (hComNetPort.query q).length + 10 := by
  rw [length_encHComSimWordState, length_encHComSimWordState]
  dsimp only
  enc_len [encList_cons, encBool_apply, hq]

private theorem length_real_reply_outer (nr : HComNetR) :
    (hComRealNetPort.reply (.inr (.inl nr))).length = (hComNetPort.reply nr).length + 2 := by
  change (encSum hcomPartyPort.reply (encSum hComNetPort.reply fotFixedLenIdealNetPort.reply)
    (.inr (.inl nr))).length = _
  enc_len

private theorem length_real_reply_sub (rr : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) :
    (hComRealNetPort.reply (.inr (.inr rr))).length =
      (fotFixedLenIdealNetPort.reply rr).length + 2 := by
  change (encSum hcomPartyPort.reply (encSum hComNetPort.reply fotFixedLenIdealNetPort.reply)
    (.inr (.inr rr))).length = _
  enc_len

private theorem length_netQuery_le_real (nq : HComNetQ) :
    (hComNetPort.query nq).length ≤ (hComRealNetPort.query (.inr (.outer nq))).length := by
  change _ ≤ (encSum hcomPartyPort.query
    (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
    (.inr (.inl nq))).length
  enc_len

private theorem length_subQuery_le_real (sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) :
    (encNat sid).length ≤ (hComRealNetPort.query (.inr (.sub sid rq))).length ∧
      (fotFixedLenIdealNetPort.query rq).length ≤
        (hComRealNetPort.query (.inr (.sub sid rq))).length := by
  change (encNat sid).length ≤ (encSum hcomPartyPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
      (.inr (.inr (sid, rq)))).length ∧
    (fotFixedLenIdealNetPort.query rq).length ≤ (encSum hcomPartyPort.query
      (encSum hComNetPort.query (encProd encNat fotFixedLenIdealNetPort.query))
      (.inr (.inr (sid, rq)))).length
  refine ⟨?_, ?_⟩ <;> enc_len

private theorem length_hComNetPort_ack : (hComNetPort.reply .ack).length ≤ 6 := by
  change (encHComNetR .ack).length ≤ 6
  rw [encHComNetR_apply]
  decide

private theorem length_hComNetPort_challenge_none :
    (hComNetPort.reply (.challenge none)).length ≤ 6 := by
  change (encHComNetR (.challenge none)).length ≤ 6
  rw [encHComNetR_apply]
  decide

private theorem length_hComNetPort_challenge_some (es : List (List Bool)) :
    (hComNetPort.reply (.challenge (some es))).length ≤ (encList encBits es).length + 6 := by
  change (encHComNetR (.challenge (some es))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some]

private theorem length_hComNetPort_setupResp_none :
    (hComNetPort.reply (.setupResp none)).length ≤ 6 := by
  change (encHComNetR (.setupResp none)).length ≤ 6
  rw [encHComNetR_apply]
  decide

private theorem length_hComNetPort_setupResp_some (resp : SetupResp) :
    (hComNetPort.reply (.setupResp (some resp))).length ≤ (encSetupResp resp).length + 6 := by
  change (encHComNetR (.setupResp (some resp))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some]

private theorem length_hComNetPort_commitBit (b : Option Bool) :
    (hComNetPort.reply (.commitBit b)).length ≤ 6 := by
  change (encHComNetR (.commitBit b)).length ≤ 6
  rw [encHComNetR_apply]
  rcases b with _ | (_ | _) <;> decide

private theorem length_hComNetPort_openMsg_none :
    (hComNetPort.reply (.openMsg none)).length ≤ 6 := by
  change (encHComNetR (.openMsg none)).length ≤ 6
  rw [encHComNetR_apply]
  decide

private theorem length_hComNetPort_openMsg_some (v : Bool) (tag : List Bool) :
    (hComNetPort.reply (.openMsg (some (v, tag)))).length ≤ tag.length + 8 := by
  change (encHComNetR (.openMsg (some (v, tag)))).length ≤ _
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, encSilentOption_some, encBool_apply]

/-! ### `SimOTTables` state-growth and reply-length bounds -/

private theorem length_fotIdealReply_inl (o : Option (OTOutput (List Bool))) :
    (fotFixedLenIdealNetPort.reply (.inl o)).length =
      (fotFixedLenPartyPort.reply o).length + 1 := by
  change (encSum fotFixedLenPartyPort.reply fotBoolBackPort.reply (.inl o)).length = _
  enc_len

private theorem length_fotIdealReply_inr (br : OTBackdoorReply) :
    (fotFixedLenIdealNetPort.reply (.inr br)).length ≤ 12 := by
  have h := length_fotBoolBackPort_reply_le br
  change (encSum fotFixedLenPartyPort.reply fotBoolBackPort.reply (.inr br)).length ≤ _
  enc_len

private theorem length_real_reply_backdoor_le (br : OTBackdoorReply) :
    (hComRealNetPort.reply (.inr (.inr (.inr br)))).length ≤ 15 := by
  have h1 := length_real_reply_sub (.inr br)
  have h2 := length_fotIdealReply_inr br
  omega

private theorem growth_stepInput (L sid : ℕ) (i : Fin 2) (x : OTInput (List Bool))
    (t : SimOTTables) :
    (fotFixedLenPartyPort.reply (t.stepInput L sid i x).1).length ≤ tlen t + 4 ∧
      tlen (t.stepInput L sid i x).2 ≤ tlen t + (8 * (encNat sid).length + 16 * L + 20) := by
  have h0 : (fotFixedLenPartyPort.reply none).length ≤ tlen t + 4 := by
    simp [length_fotFixedLenPartyPort_reply]
  have hstay : (fotFixedLenPartyPort.reply none).length ≤ tlen t + 4 ∧
      tlen t ≤ tlen t + (8 * (encNat sid).length + 16 * L + 20) := ⟨h0, by omega⟩
  have hrep : (fotFixedLenPartyPort.reply (t.toSub L sid).ot.receiverOutput).length ≤
      tlen t + 4 := by
    rw [length_fotFixedLenPartyPort_reply]
    dsimp only [SimOTTables.toSub, OTState.receiverOutput, OTMessages.select]
    split_ifs <;> try exact Nat.le_add_left _ _
    cases hm : t.msgs.lookup sid with
    | none => exact Nat.le_add_left _ _
    | some p =>
      cases t.choice.lookup sid with
      | none => exact Nat.le_add_left _ _
      | some δ =>
        have hlu := length_enc_of_lookup_eq_some encNat (encProd encBits encBits) hm
        have htl := length_encSimOTTables t
        have hp : (if δ then p.2 else p.1).length ≤ (encProd encBits encBits p).length := by
          rcases p with ⟨m₀, m₁⟩
          cases δ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> enc_len
        simp only [Option.map_some]
        omega
  by_cases hi : i = 0 <;> simp only [SimOTTables.stepInput, hi, ↓reduceIte] <;> cases x <;>
    dsimp only
  · split_ifs
    · have hm0 := length_listRow L 0 ‹OTMessages (List Bool)›.m₀
      have hm1 := length_listRow L 0 ‹OTMessages (List Bool)›.m₁
      refine ⟨h0, ?_⟩
      dsimp only
      enc_len [length_encSimOTTables, encList_cons, hm0, hm1]
    · exact hstay
  · exact hstay
  · exact hstay
  · exact hstay
  · split_ifs
    · refine ⟨h0, ?_⟩
      dsimp only
      enc_len [length_encSimOTTables, encList_cons, encBool_apply]
    · exact hstay
  · exact ⟨hrep, Nat.le_add_right _ _⟩

private theorem growth_stepBackdoor (L sid : ℕ) (bq : OTBackdoor) (t : SimOTTables) :
    (fotBoolBackPort.reply (t.stepBackdoor L sid bq).1).length ≤ 11 ∧
      tlen (t.stepBackdoor L sid bq).2 ≤ tlen t + (4 * (encNat sid).length + 4) := by
  refine ⟨length_fotBoolBackPort_reply_le _, ?_⟩
  cases bq <;> dsimp only [SimOTTables.stepBackdoor] <;> repeat' split_ifs
  all_goals first | omega | enc_len [length_encSimOTTables, encList_cons]

private theorem growth_stepRouted (C : Finset (Fin 2)) (L sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (t : SimOTTables) :
    (fotFixedLenIdealNetPort.reply (t.stepRouted C L sid rq).1).length ≤ tlen t + 12 ∧
      tlen (t.stepRouted C L sid rq).2 ≤ tlen t + (8 * (encNat sid).length + 16 * L + 20) := by
  cases rq with
  | inl ix =>
    by_cases hi : ix.1 ∈ C <;> simp only [SimOTTables.stepRouted, hi, ↓reduceIte]
    · have hi' := growth_stepInput L sid ix.1 ix.2 t
      have hrep := length_fotIdealReply_inl (t.stepInput L sid ix.1 ix.2).1
      omega
    · have hrep := length_fotIdealReply_inl none
      simp only [length_fotFixedLenPartyPort_reply] at hrep
      omega
  | inr bq =>
    have hb := growth_stepBackdoor L sid bq t
    have hrep := length_fotIdealReply_inr (t.stepBackdoor L sid bq).1
    dsimp only [SimOTTables.stepRouted]
    omega

private theorem growth_fillMsgs (m : ℕ) (d : List Bool) (t : SimOTTables) :
    tlen (t.fillMsgs m d) ≤ tlen t + 4 * m * (2 * m + 3 * d.length + 3) := by
  let added := ((List.range m).filter fun sid => (t.msgs.lookup sid).isNone).map (·, (d, d))
  have hlen : added.length ≤ m := by
    simpa [added] using List.length_filter_le (fun sid => (t.msgs.lookup sid).isNone) (List.range m)
  have hadd : (encList (encProd encNat (encProd encBits encBits)) added).length ≤
      m * (2 * (2 * m + 3 * d.length + 2) + 1) := by
    refine length_encList_le_mul _ hlen fun p hp => ?_
    simp only [added, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨sid, ⟨hsid, -⟩, rfl⟩
    have hnat := length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
    enc_len [hnat]
  have hmul : 2 * (m * (2 * (2 * m + 3 * d.length + 2) + 1)) ≤
      4 * m * (2 * m + 3 * d.length + 3) := by nlinarith
  dsimp only [added] at hadd
  dsimp only [SimOTTables.fillMsgs]
  enc_len [length_encSimOTTables, encList_append]

private theorem growth_fillChoice (m : ℕ) (t : SimOTTables) :
    tlen (t.fillChoice m) ≤ tlen t + 10 * m * (m + 1) := by
  let added := ((List.range m).filter fun sid => (t.choice.lookup sid).isNone).map (·, false)
  have hlen : added.length ≤ m := by
    simpa [added] using
      List.length_filter_le (fun sid => (t.choice.lookup sid).isNone) (List.range m)
  have hadd : (encList (encProd encNat encBool) added).length ≤ m * (2 * (2 * m + 2) + 1) := by
    refine length_encList_le_mul _ hlen fun p hp => ?_
    simp only [added, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨sid, ⟨hsid, -⟩, rfl⟩
    have hnat := length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
    enc_len [hnat, encBool_apply]
  have hmul : 2 * (m * (2 * (2 * m + 2) + 1)) ≤ 10 * m * (m + 1) := by nlinarith
  dsimp only [added] at hadd
  dsimp only [SimOTTables.fillChoice]
  enc_len [length_encSimOTTables, encList_append]

/-! ### `deliver`, `subCorruptVerifier`, and `openTagLoopWord` bounds -/

private theorem length_recordDelivery (c κ sid : ℕ) (s : HComSimWordState) (δ : Bool)
    (main mask : List Bool) :
    slen (s.recordDelivery c κ sid δ main mask) ≤
      slen s + 32 * (encNat sid).length + 24 * c + 24 * κ + 8 * main.length + 4 * mask.length +
        64 := by
  have hq : (listRow c 0 main ++ listRow κ 0 mask).length = c + κ := by simp
  have ht : tlen {
      msgs := (sid, (listRow c 0 main ++ listRow κ 0 mask,
        listRow c 0 main ++ listRow κ 0 mask)) :: s.sub.msgs
      choice := s.sub.choice
      deliv := sid :: s.sub.deliv
      abort := s.sub.abort } ≤
      tlen s.sub + 12 * (encNat sid).length + 12 * c + 12 * κ + 16 := by
    enc_len [length_encSimOTTables, encList_cons, hq]
  rw [length_encHComSimWordState, length_encHComSimWordState]
  dsimp only [HComSimWordState.recordDelivery]
  enc_len [encList_cons, ht, encDelQWord_apply, encDelQWordFields, encBool_apply]

private theorem growth_deliver {c κ sid : ℕ} (hsid : sid < 4 * κ) (s : HComSimWordState)
    (δ : Bool) {s' : HComSimWordState}
    (hs' : s' ∈ (ProbComp.eval (s.deliver c κ sid δ)).support) :
    slen s' ≤ slen s + 168 * κ + 32 * c + 64 := by
  dsimp only [HComSimWordState.deliver] at hs'
  supp_cases hs' with ⟨main, hmain, mask, hmask, rfl⟩
  have hml := length_mem_sampleGF2Affine hmain
  have hkl : mask.length = κ := by
    dsimp only [HComSimWordState.deliverMask] at hmask
    cases hs : s.setupResp <;> rw [hs] at hmask
    · exact length_of_mem_support_uniformList (eval_uniformBits κ ▸ hmask)
    · supp_cases hmask
      simp [maskColumn]
  have hnat : (encNat sid).length ≤ 4 * κ :=
    length_encNat_le_of_lt_two_pow (hsid.trans Nat.lt_two_pow_self)
  exact (length_recordDelivery c κ sid s δ (main.getD []) mask).trans (by omega)

private theorem growth_subCorruptVerifier (c κ sid : ℕ)
    (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor) (s : HComSimWordState)
    {y : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComSimWordState}
    (hy : y ∈ (ProbComp.eval (s.subCorruptVerifier c κ sid rq)).support) :
    (hComRealNetPort.reply (.inr (.inr y.1))).length ≤ slen s + 24 ∧
      slen y.2 ≤ slen s + 16 * (hComRealNetPort.query (.inr (.sub sid rq))).length +
        168 * κ + 32 * c + 64 := by
  have hsub := length_subQuery_le_real sid rq
  have hs_sub : 2 * tlen s.sub ≤ slen s := by
    rw [length_encHComSimWordState]
    omega
  cases rq with
  | inl ix =>
    rcases ix with ⟨i, x⟩
    dsimp only [HComSimWordState.subCorruptVerifier] at hy
    split_ifs at hy with hi <;> supp_cases hy <;> dsimp only
    · have hi' := growth_stepInput (c + κ) sid 1 x s.sub
      have hrep := length_real_reply_sub (.inl (s.sub.stepInput (c + κ) sid 1 x).1)
      have hpi := length_fotIdealReply_inl (s.sub.stepInput (c + κ) sid 1 x).1
      have hst := slen_setSub_le s s.committerSetup s.verifierSetup hi'.2
      exact ⟨by omega, by omega⟩
    · have hrep := length_real_reply_sub (.inl none)
      have hpi1 := length_fotIdealReply_inl none
      have hpi2 : (fotFixedLenPartyPort.reply none).length ≤ 4 := by
        simp [length_fotFixedLenPartyPort_reply]
      exact ⟨by omega, by omega⟩
  | inr bq =>
    have hbr := length_real_reply_backdoor_le
    cases bq with
    | query =>
      supp_cases hy [HComSimWordState.subCorruptVerifier]
      have hrep := hbr (.status (s.sub.toSub (c + κ) sid).ot.status)
      dsimp only
      exact ⟨by omega, by omega⟩
    | abort =>
      supp_cases hy [HComSimWordState.subCorruptVerifier]
      have hb := growth_stepBackdoor (c + κ) sid .abort s.sub
      have hrep := hbr (s.sub.stepBackdoor (c + κ) sid .abort).1
      have hst := slen_setSub_le s s.committerSetup s.verifierSetup hb.2
      dsimp only
      exact ⟨by omega, by omega⟩
    | deliver =>
      have hrep := hbr .ack
      dsimp only [HComSimWordState.subCorruptVerifier] at hy
      split_ifs at hy with hcond
      · have hsid : sid < 4 * κ := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          exact hcond.1.1.1
        cases hl : s.sub.choice.lookup sid <;> rw [hl] at hy
        · supp_cases hy
          dsimp only
          exact ⟨by omega, by omega⟩
        · supp_cases hy with ⟨s', hs', rfl⟩
          have hd := growth_deliver hsid s _ hs'
          dsimp only
          exact ⟨by omega, by omega⟩
      · supp_cases hy
        dsimp only
        exact ⟨by omega, by omega⟩

private theorem growth_openTagStep {m k B : ℕ} {a : List Bool} {v bit : Bool}
    {eqs : List (ℕ × OpenEqWord)} (hk : (encNat k).length ≤ m)
    (hih : (encList (encProd encNat encOpenEqWord) eqs).length ≤
      B + k * (4 * m + 4 * a.length + 17)) :
    (encList (encProd encNat encOpenEqWord)
      ((k, { vec := a, idealVal := v, tagBit := bit }) :: eqs)).length ≤
      B + (k + 1) * (4 * m + 4 * a.length + 17) := by
  rw [Nat.succ_mul]
  enc_len [encList_cons, encOpenEqWord_apply, encOpenEqWordFields, hk, encBool_apply, hih]

private theorem growth_openTagLoopWord (c m : ℕ) (ids : List ℕ) (a : List Bool) (v : Bool)
    (sentD : List (ℕ × Bool)) (delQ : List (ℕ × DelQWord)) (openEqs : List (ℕ × OpenEqWord)) :
    ∀ k ≤ m, ∀ {res},
      res ∈ (ProbComp.eval (openTagLoopWord c ids a v sentD delQ openEqs k)).support →
        (encList (encProd encNat encOpenEqWord) res.2).length ≤
          (encList (encProd encNat encOpenEqWord) openEqs).length +
            k * (4 * m + 4 * a.length + 17) := by
  intro k hk res hres
  induction k generalizing res with
  | zero =>
    simp only [openTagLoopWord, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    simp [hres]
  | succ k ih =>
    supp_cases hres [openTagLoopWord] with ⟨⟨bits, eqs⟩, hprev, hstep⟩
    have hih := ih (Nat.le_of_succ_le hk) hprev
    have hk_nat := length_encNat_le_of_lt_two_pow ((Nat.lt_of_succ_le hk).trans Nat.lt_two_pow_self)
    cases hl : delQ.lookup k <;> rw [hl] at hstep <;> dsimp only at hstep
    · split_ifs at hstep <;> supp_cases hstep <;> exact growth_openTagStep hk_nat hih
    · supp_cases hstep
      simp only [Nat.succ_mul] at hih ⊢
      omega

/-! ### Per-handler state-growth and reply-length bounds for `netHandle` -/

/-- Support-invariant reply and state-growth predicate for outer-network handlers. -/
private def NetBound (R G : ℕ)
    (prog : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)) : Prop :=
  ∀ ⦃y : HComNetR × HComSimWordState⦄, y ∈ OracleComp.support prog →
    (hComNetPort.reply y.1).length ≤ R ∧ slen y.2 ≤ G

private theorem netBound_pure {R G : ℕ} {r : HComNetR} {s : HComSimWordState}
    (hr : (hComNetPort.reply r).length ≤ R) (hs : slen s ≤ G) :
    NetBound R G (pure (r, s)) := by
  intro y hy
  supp_cases hy
  exact ⟨hr, hs⟩

private theorem netBound_ite {R G : ℕ} {c : Prop} [Decidable c]
    {a b : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)}
    (ha : NetBound R G a) (hb : NetBound R G b) :
    NetBound R G (if c then a else b) := by
  intro y hy
  rw [OracleComp.mem_supportWith_ite_iff] at hy
  rcases hy with ⟨-, hy⟩ | ⟨-, hy⟩
  · exact ha hy
  · exact hb hy

private theorem netBound_bind_qIdeal {R G : ℕ}
    {q : RoutedNetQ 2 HComInput HComBackdoor}
    {f : RoutedNetR HComOutput (Option HComOutput) →
      ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)}
    (hf : ∀ r, NetBound R G (f r)) :
    NetBound R G (qIdeal q >>= f) := by
  intro y hy
  supp_cases hy with ⟨r, -, hr⟩
  exact hf r hr

private theorem netBound_bind_sample {α : Type} {R G : ℕ} {p : ProbComp α}
    {f : α → ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)}
    (hf : ∀ a ∈ (ProbComp.eval p).support, NetBound R G (f a)) :
    NetBound R G (ProbOracleComp.sample p >>= f) := by
  intro y hy
  supp_cases hy with ⟨a, ha, hf'⟩
  exact hf a (ProbOracleComp.support_sample p ▸ ha) hf'

private theorem growth_startCommitter (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    NetBound 6 (slen s + 32 * κ * (11 * κ + 3 * c + 3))
      (pure (s.netStartCommitterSetup c κ C)) := by
  dsimp only [HComSimWordState.netStartCommitterSetup]
  split_ifs
  · exact netBound_pure length_hComNetPort_ack (Nat.le_add_right _ _)
  · have hm := growth_fillMsgs (4 * κ) (List.replicate (c + κ) false) s.sub
    rw [List.length_replicate] at hm
    have hmul : 2 * (4 * (4 * κ) * (2 * (4 * κ) + 3 * (c + κ) + 3)) =
        32 * κ * (11 * κ + 3 * c + 3) := by ring
    exact netBound_pure length_hComNetPort_ack
      ((slen_setSub_le s true s.verifierSetup hm).trans (by omega))

private theorem growth_startVerifier (κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    NetBound 6 (slen s + 80 * κ * (4 * κ + 1)) (pure (s.netStartVerifierSetup κ C)) := by
  dsimp only [HComSimWordState.netStartVerifierSetup]
  split_ifs
  · exact netBound_pure length_hComNetPort_ack (Nat.le_add_right _ _)
  · have hc := growth_fillChoice (4 * κ) s.sub
    have hmul : 2 * (10 * (4 * κ) * (4 * κ + 1)) = 80 * κ * (4 * κ + 1) := by ring
    exact netBound_pure length_hComNetPort_ack
      ((slen_setSub_le s s.committerSetup true hc).trans (by omega))

private theorem length_extractedU_le (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    (encOption encBits (if (0 : Fin 2) ∈ C then
      strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ)))
    else none)).length ≤ c + 1 := by
  split_ifs
  · cases hm : strictMajorityWord ((List.range (4 * κ)).map (s.sub.mainDiff c (c + κ))) with
    | none => simp [encOption]
    | some u =>
      have hum := List.mem_of_find?_eq_some hm
      rw [List.mem_map] at hum
      rcases hum with ⟨j, -, rfl⟩
      have hul : (s.sub.mainDiff c (c + κ) j).length = c := by simp [SimOTTables.mainDiff]
      enc_len [encOption_some, hul]
  · simp [encOption]

private theorem growth_sendChallenge (c κ : ℕ) (C : Finset (Fin 2)) (s : HComSimWordState) :
    NetBound (slen s + (2 * κ * (2 * c + 1) + 6)) (slen s + (4 * κ * (2 * c + 1) + 2 * c + 6))
      (s.netSendSetupChallenge c κ C) := by
  have hnone := length_hComNetPort_challenge_none
  dsimp only [HComSimWordState.netSendSetupChallenge]
  refine netBound_ite (netBound_pure (by omega) (by omega)) ?_
  cases hc : s.chalEs with
  | some es =>
    have hch := length_hComNetPort_challenge_some es
    have hse : (encList encBits es).length ≤ slen s := by
      rw [length_encHComSimWordState, hc]
      enc_len [encOption_some]
    exact netBound_pure (by omega) (by omega)
  | none =>
    refine netBound_ite (netBound_pure (by omega) (by omega)) ?_
    cases pollFixedLenSubState (s.sub.toSub (c + κ)) (4 * κ) with
    | aborted =>
      refine netBound_bind_qIdeal fun _ => netBound_pure (by omega) ?_
      simp only [length_encHComSimWordState, hc]
      omega
    | pending => exact netBound_pure (by omega) (by omega)
    | ready _ =>
      refine netBound_bind_sample fun es hes => ?_
      have hes_b := length_encList_of_mem_replicate_uniformBits hes
      have hch := length_hComNetPort_challenge_some es
      have hext := length_extractedU_le c κ C s
      have hκc : 2 * (κ * (2 * c + 1)) ≤ 4 * κ * (2 * c + 1) := by nlinarith
      refine netBound_pure (by nlinarith) ?_
      simp only [length_encHComSimWordState, hc]
      enc_len [encOption_none, encOption_some, hext, hes_b, hκc]

private theorem growth_sendSetupResp (c κ : ℕ) (C : Finset (Fin 2)) (es : List (List Bool))
    (s : HComSimWordState) :
    NetBound (slen s + (8 * κ * (κ + 1) + 8))
      (slen s + 4 * (hComNetPort.query (.sendSetupResponse es)).length + (16 * κ * (κ + 1) + 8))
      (s.netSendSetupResponse c κ C es) := by
  have hnone := length_hComNetPort_setupResp_none
  dsimp only [HComSimWordState.netSendSetupResponse]
  refine netBound_ite (netBound_pure (by omega) (by omega)) ?_
  cases hs : s.setupResp with
  | some p =>
    rcases p with ⟨es', ys, tags⟩
    have hr := length_hComNetPort_setupResp_some ⟨ys, tags⟩
    have hsp : (encSetupResp ⟨ys, tags⟩).length ≤ slen s := by
      rw [length_encHComSimWordState, hs]
      enc_len [encOption_some, encSetupResp_apply]
    exact netBound_pure (by omega) (by omega)
  | none =>
    refine netBound_ite ?_ (netBound_pure (by omega) (by omega))
    refine netBound_bind_sample fun ys hys => netBound_bind_sample fun cols _ => ?_
    have hyl := length_of_mem_support_uniformList (eval_uniformBits κ ▸ hys)
    set tags := (List.range κ).map fun t =>
      (List.range (4 * κ)).map fun j => ((cols.lookup j).getD []).getD t false
    have htl : (encList encBits tags).length ≤ 8 * κ * κ + κ := by
      refine (length_encList_le_mul encBits (n := κ) (b := 4 * κ)
        (by simp [tags]) fun _ hr => ?_).trans (by nlinarith)
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
      simp
    have hr := length_hComNetPort_setupResp_some ⟨ys, tags⟩
    rw [encSetupResp_apply, Cslib.Encoding.length_encProd, encBits_apply] at hr
    dsimp only at hr
    have hq := length_sendSetupResp_le_hComNetPort es
    have hmul : 4 * κ + 2 * (8 * κ * κ + κ) + 6 ≤ 16 * κ * (κ + 1) + 8 := by nlinarith
    refine netBound_pure (by nlinarith) ?_
    simp only [length_encHComSimWordState, hs]
    enc_len [encOption_none, encOption_some, hyl, htl, hq, hmul]

private theorem growth_verifySetup (c κ : ℕ) (C : Finset (Fin 2)) (resp : SetupResp)
    (s : HComSimWordState) :
    NetBound 6 (slen s + (16 * κ + 4)) (s.netVerifySetup c κ C resp) := by
  intro y hy
  have hAck := length_hComNetPort_ack
  dsimp only [HComSimWordState.netVerifySetup] at hy
  cases hc : s.chalEs <;> rw [hc] at hy <;> dsimp only at hy <;> supp_cases hy <;> dsimp only
  all_goals refine ⟨hAck, ?_⟩
  all_goals
    simp only [length_encHComSimWordState, hc, HComSimWordState.setupSampleMask,
      List.length_map, List.length_range]
    omega

private theorem growth_sendCommit (C : Finset (Fin 2)) (id : ℕ) (s : HComSimWordState) :
    NetBound 6 (slen s + 8 * (hComNetPort.query (.sendCommit id)).length + 10)
      (s.netSendCommit C id) := by
  have hcb := length_hComNetPort_commitBit
  dsimp only [HComSimWordState.netSendCommit]
  refine netBound_ite (netBound_pure (hcb none) (by omega)) ?_
  cases s.sentD.lookup id with
  | some d => exact netBound_pure (hcb (some d)) (by omega)
  | none =>
    refine netBound_ite (netBound_pure (hcb none) (by omega)) (netBound_bind_qIdeal fun r => ?_)
    rcases r with _ | (_ | (_ | _ | _)) <;> simp only
    all_goals try exact netBound_pure (hcb none) (by omega)
    refine netBound_bind_sample fun d _ => netBound_pure (hcb (some d)) ?_
    have hq := length_sendCommit_le_hComNetPort id
    simp only [length_encHComSimWordState]
    enc_len [encList_cons, encBool_apply, hq]

private theorem growth_recvCommit (c : ℕ) (C : Finset (Fin 2)) (id : ℕ) (d : Bool)
    (s : HComSimWordState) :
    NetBound 6 (slen s + 8 * (hComNetPort.query (.recvCommit id d)).length + 10)
      (s.netRecvCommit c C id d) := by
  have hAck := length_hComNetPort_ack
  have hq := length_recvCommit_le_hComNetPort id d
  have hpush : slen { s with recvD := (id, d) :: s.recvD } ≤
      slen s + 8 * (hComNetPort.query (.recvCommit id d)).length + 10 := by
    rw [length_encHComSimWordState, length_encHComSimWordState]
    dsimp only
    enc_len [encList_cons, encBool_apply, hq]
  intro y hy
  dsimp only [HComSimWordState.netRecvCommit] at hy
  supp_cases hy <;> dsimp only
  · exact ⟨hAck, by omega⟩
  · exact ⟨hAck, hpush⟩
  · exact ⟨hAck, hpush⟩
  · exact ⟨hAck, by omega⟩

private theorem growth_sendOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ)
    (s : HComSimWordState) :
    NetBound (slen s + (4 * κ + 8))
      (slen s + 8 * (hComNetPort.query (.sendOpen ids)).length +
        (8 * κ * (16 * κ + 4 * c + 19) + 18))
      (s.netSendOpen c κ C ids) := by
  have hnone := length_hComNetPort_openMsg_none
  dsimp only [HComSimWordState.netSendOpen]
  refine netBound_ite (netBound_pure (by omega) (by omega)) ?_
  cases hs : s.sentOpen.lookup ids with
  | some msg =>
    rcases msg with ⟨v, tag⟩
    have hr := length_hComNetPort_openMsg_some v tag
    have hlu := length_enc_of_lookup_eq_some (encList encNat) (encProd encBool encBits) hs
    have hsl := length_encHComSimWordState s
    have hp : tag.length ≤ (encProd encBool encBits (v, tag)).length := by enc_len
    exact netBound_pure (by omega) (by omega)
  | none =>
    refine netBound_ite (netBound_pure (by omega) (by omega)) (netBound_bind_qIdeal fun r => ?_)
    rcases r with _ | (_ | (_ | ⟨_, v⟩ | _)) <;> simp only
    all_goals try exact netBound_pure (by omega) (by omega)
    refine netBound_bind_sample fun res hres => ?_
    have hl := growth_openTagLoopWord c (4 * κ) ids (linVecWord c ids) v s.sentD s.delQ s.openEqs
      (4 * κ) le_rfl hres
    have hr := length_hComNetPort_openMsg_some v
      ((List.range (4 * κ)).map fun j => (res.1.lookup j).getD false)
    simp only [linVecWord, List.length_map, List.length_range] at hl hr
    have hq := length_sendOpen_le_hComNetPort ids
    have hmul : 4 * (4 * κ) + 2 * (4 * κ * (4 * (4 * κ) + 4 * c + 17)) + 18 ≤
        8 * κ * (16 * κ + 4 * c + 19) + 18 := by nlinarith
    refine netBound_pure (by omega) ?_
    simp only [length_encHComSimWordState]
    enc_len [encList_cons, encBool_apply, List.length_map, List.length_range, hq, hl, hmul]

private theorem growth_settleOpen (κ : ℕ) (ids : List ℕ) (y0 : Bool) (tag delta : List Bool)
    (s' : HComSimWordState) :
    NetBound 6 (slen s' + 8 * (hComNetPort.query (.recvOpen ids y0 tag)).length + 10)
      (s'.settleOpen κ ids y0 tag delta) := by
  have hAck := length_hComNetPort_ack
  have hq := length_recvOpen_le_hComNetPort ids y0 tag
  dsimp only [HComSimWordState.settleOpen]
  refine netBound_ite
    (netBound_bind_qIdeal fun _ => netBound_bind_qIdeal fun _ =>
      netBound_pure hAck (slen_with_recvOpen s' ids y0 (.recvOpen ids y0 tag) hq))
    (netBound_bind_qIdeal fun _ => netBound_pure hAck ?_)
  rw [slen_setAborted]
  omega

private theorem growth_recvOpen (c κ : ℕ) (C : Finset (Fin 2)) (ids : List ℕ) (y0 : Bool)
    (tag : List Bool) (s : HComSimWordState) :
    NetBound 6 (slen s + 8 * (hComNetPort.query (.recvOpen ids y0 tag)).length + (16 * κ + 10))
      (s.netRecvOpen c κ C ids y0 tag) := by
  dsimp only [HComSimWordState.netRecvOpen]
  refine netBound_ite (netBound_pure length_hComNetPort_ack (by omega))
    (netBound_ite (netBound_ite ?_ ?_)
      (netBound_ite ?_ (netBound_pure length_hComNetPort_ack (by omega))))
  · exact fun _ hy => ⟨(growth_settleOpen κ ids y0 tag _ s hy).1,
      (growth_settleOpen κ ids y0 tag _ s hy).2.trans (by omega)⟩
  · refine netBound_bind_sample fun w _ y hy => ?_
    have hst := growth_settleOpen κ ids y0 tag _ _ hy
    refine ⟨hst.1, hst.2.trans ?_⟩
    simp [length_encHComSimWordState]
    omega
  · refine netBound_bind_qIdeal fun _ => netBound_pure length_hComNetPort_ack ?_
    exact (slen_with_recvOpen s ids y0 _
      (length_recvOpen_le_hComNetPort ids y0 tag)).trans (by omega)

/-! ### Uniform activation bound -/

private theorem toNet {c κ R B₂ G : ℕ} {nq : HComNetQ}
    {prog : ProbOracleComp HComIdealNetSpec (HComNetR × HComSimWordState)} {s : HComSimWordState}
    (h : NetBound R (B₂ + G) prog)
    (hR : R ≤ slen s + 8 * κ * (κ + c + 2) + 8)
    (hB : B₂ ≤ slen s + 8 * (hComNetPort.query nq).length)
    (hG : G ≤ 360 * (κ + 1) * (c + κ + 1) + 16) :
    NetBound (slen s + 8 * κ * (κ + c + 2) + 8)
      (slen s + 8 * (hComNetPort.query nq).length + 360 * (κ + 1) * (c + κ + 1) + 16) prog := by
  intro _ hy
  have hb := Nat.add_le_add hB hG
  exact ⟨(h hy).1.trans hR, (h hy).2.trans (by omega)⟩

private theorem netHandle_bounds (c κ S ql : ℕ) :
    (6 ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (2 * κ * (2 * c + 1) + 6) ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (8 * κ * (κ + 1) + 8) ≤ S + 8 * κ * (κ + c + 2) + 8 ∧
      S + (4 * κ + 8) ≤ S + 8 * κ * (κ + c + 2) + 8) ∧
    (S ≤ S + 8 * ql ∧ S + 4 * ql ≤ S + 8 * ql ∧ S + 8 * ql ≤ S + 8 * ql) ∧
    (32 * κ * (11 * κ + 3 * c + 3) ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      80 * κ * (4 * κ + 1) ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      4 * κ * (2 * c + 1) + 2 * c + 6 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ * (κ + 1) + 8 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ + 4 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      10 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      8 * κ * (16 * κ + 4 * c + 19) + 18 ≤ 360 * (κ + 1) * (c + κ + 1) + 16 ∧
      16 * κ + 10 ≤ 360 * (κ + 1) * (c + κ + 1) + 16) :=
  ⟨⟨by omega, by nlinarith, by nlinarith, by nlinarith⟩, ⟨by omega, by omega, le_rfl⟩,
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by omega,
      by nlinarith, by nlinarith⟩⟩

private theorem growth_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (nq : HComNetQ)
    (s : HComSimWordState) :
    NetBound (slen s + 8 * κ * (κ + c + 2) + 8)
      (slen s + 8 * (hComNetPort.query nq).length + 360 * (κ + 1) * (c + κ + 1) + 16)
      (s.netHandle c κ C nq) := by
  obtain ⟨⟨hr0, hr1, hr2, hr3⟩, ⟨hb0, hb4, hb8⟩,
      ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩⟩ :=
    netHandle_bounds c κ (slen s) (hComNetPort.query nq).length
  cases nq with
  | startCommitterSetup => exact toNet (growth_startCommitter c κ C s) hr0 hb0 hg1
  | startVerifierSetup => exact toNet (growth_startVerifier κ C s) hr0 hb0 hg2
  | sendSetupChallenge => exact toNet (growth_sendChallenge c κ C s) hr1 hb0 hg3
  | sendSetupResponse es => exact toNet (growth_sendSetupResp c κ C es s) hr2 hb4 hg4
  | verifySetup resp => exact toNet (growth_verifySetup c κ C resp s) hr0 hb0 hg5
  | sendCommit id => exact toNet (growth_sendCommit C id s) hr0 hb8 hg6
  | recvCommit id d => exact toNet (growth_recvCommit c C id d s) hr0 hb8 hg6
  | sendOpen ids => exact toNet (growth_sendOpen c κ C ids s) hr3 hb8 hg7
  | recvOpen ids y0 tag => exact toNet (growth_recvOpen c κ C ids y0 tag s) hr0 hb8 hg8

/-- **Single-activation reply and state-growth bounds:** from every word state `s`, reachable
or not, each outcome of one activation of `hComSim0Word cap` on query `q` has reply length at
most `|s| + (368 * (κ + 1) * (cap κ + κ + 1) + 128) * (|q| + 1)` and lengthens the encoded state
by at most `16 * |q| + 368 * (κ + 1) * (cap κ + κ + 1) + 128` bits, independently of `lim`. -/
theorem length_hComSim0Word_handle_le (cap : ℕ → ℕ) (κ lim : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComInput HComCompNetQ) (s : HComSimWordState)
    {y : RoutedNetR HComOutput HComCompNetR × HComSimWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hComIdealNetPort)
      lim ((hComSim0Word cap κ C).handle q s))) :
    (hComRealNetPort.reply y.1).length ≤ (encHComSimWordState s).length +
        (368 * (κ + 1) * (cap κ + κ + 1) + 128) * ((hComRealNetPort.query q).length + 1) ∧
      (encHComSimWordState y.2).length ≤ (encHComSimWordState s).length +
        16 * (hComRealNetPort.query q).length + 368 * (κ + 1) * (cap κ + κ + 1) + 128 := by
  have hB : 8 * κ * (κ + cap κ + 2) + 10 ≤
      (368 * (κ + 1) * (cap κ + κ + 1) + 128) * ((hComRealNetPort.query q).length + 1) ∧
      24 ≤ (368 * (κ + 1) * (cap κ + κ + 1) + 128) * ((hComRealNetPort.query q).length + 1) ∧
      168 * κ + 32 * cap κ + 64 ≤ 368 * (κ + 1) * (cap κ + κ + 1) + 128 ∧
      64 * (cap κ + κ) + 40 ≤ 368 * (κ + 1) * (cap κ + κ + 1) + 128 ∧
      360 * (κ + 1) * (cap κ + κ + 1) + 16 ≤ 368 * (κ + 1) * (cap κ + κ + 1) + 128 := by
    have hqpos : 1 ≤ (hComRealNetPort.query q).length + 1 := Nat.succ_pos _
    have h1 : 8 * κ * (κ + cap κ + 2) + 10 ≤ 368 * (κ + 1) * (cap κ + κ + 1) + 128 := by nlinarith
    have h2 : 24 ≤ 368 * (κ + 1) * (cap κ + κ + 1) + 128 := by nlinarith
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hqpos),
      h2.trans (Nat.le_mul_of_pos_right _ hqpos), by nlinarith, by nlinarith, by nlinarith⟩
  replace hy := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases q with _ | nq | ⟨sid, rq⟩
  · have hinl : (hComRealNetPort.reply (.inl none)).length ≤ 16 := by decide
    dsimp only [hComSim0Word] at hy
    supp_cases hy
    dsimp only
    exact ⟨by omega, by omega⟩
  · dsimp only [hComSim0Word] at hy
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hnet := growth_netHandle (cap κ) κ C nq s hu
    have hrep := length_real_reply_outer u.1
    have hq := length_netQuery_le_real nq
    dsimp only [slen] at hnet ⊢
    omega
  · dsimp only [hComSim0Word] at hy
    rw [OracleComp.mem_supportWith_ite_iff] at hy
    rcases hy with ⟨-, hy⟩ | ⟨-, hy⟩
    · supp_cases hy with ⟨u, hu, rfl⟩
      have hu' : u ∈ OracleComp.support
          (ProbOracleComp.sample (s.subCorruptVerifier (cap κ) κ sid rq)) := hu
      have hsv := growth_subCorruptVerifier (cap κ) κ sid rq s
        (ProbOracleComp.support_sample _ ▸ hu')
      dsimp only [slen] at hsv ⊢
      omega
    · supp_cases hy
      have hgr := growth_stepRouted C (cap κ + κ) sid rq s.sub
      have hrep := length_real_reply_sub (s.sub.stepRouted C (cap κ + κ) sid rq).1
      have hsub := length_subQuery_le_real sid rq
      have hs_sub : 2 * tlen s.sub ≤ slen s := by
        rw [length_encHComSimWordState]
        omega
      have hsl := slen_setSub_le s s.committerSetup s.verifierSetup hgr.2
      dsimp only [slen] at hs_sub hsl ⊢
      omega

end Cslib.Crypto.Protocols.UC

end

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.PolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Certificates for `comAndHybridWord` and `comAndWordProtocol`

Certifies uniform strict polynomial time for the association-list word-state committed-AND hybrid
protocol `comAndHybridWord cap` (`comAndHybridWord_isPPT`), its global hybrid reply-length bound
(`comAndHybridWord_isReplyBounded`), and the composed `fHCom2Word`-hybrid protocol
`comAndWordProtocol cap` (`comAndWordProtocol_isPPT`), for every capacity schedule `cap : ℕ → ℕ`
computable in polynomial time from unary `κ` to binary `encNat`.

The word-state definitions and exact UC execution equivalence `eval_exec_comAndWordProtocol_eq` are
publicly imported from `ComAnd.ProtocolWord.Hybrid`; the state codecs and lowered handler
certificates `ComAndProtocolWord.oppt_partyHandleWord` and `ComAndProtocolWord.oppt_netHandleWord`
are imported privately from `ComAnd.ProtocolWord.PolyTime`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndHybridWord_isPPT`: uniform strict-PPT certificate
  (`HybridProtocol.IsPPT`) for `comAndHybridWord cap` over
  `(hcomAndPartyPort, comAndNetPort, hcomPartyPort)`.
* `Cslib.Crypto.Protocols.UC.comAndHybridWord_isReplyBounded`: global `Machine.IsReplyBounded`
  certificate for `comAndHybridWord cap` over `(WordInterface.net hcomPartyPort)` and
  `WordInterface.protocol hcomAndPartyPort comAndNetPort`.
* `Cslib.Crypto.Protocols.UC.comAndWordProtocol_isPPT`: uniform strict-PPT certificate
  (`Protocol.IsPPT`) for `comAndWordProtocol cap` over `(hcomAndPartyPort, comAndFullNetPort)`.

## Scope and guarantees

1. **Steady composition:** because `ComAndHybridWordState.bitAt`, `proverAt`, and `verifierAt`
   filter out slot indices `≥ cap κ` (and challenges of length `≠ κ`), `comAndHybridWord`'s additive
   encoded-state growth is bounded solely by `κ` and `(encNat (cap κ)).length` (independent of
   `PPTParam.replyBound`, the request word, and the current state), and its per-activation
   `WordInterface.requestCost` is bounded by a polynomial-time unary function of `κ`,
   `(encNat (extCap cap κ)).length`, and the decoded request length. Thus
   `comAndWordProtocol_isPPT` composes `PPTCertificate.hybridWrap` with a `StepPolyBounded`
   certificate for `corruptRouter` over `fHCom2Word (extCap cap)` obtained from `fHCom2Word_isPPT`
   via `StepPolyBounded.exists_ideal`, `StepPolyBounded.routeCorrupt`, and
   `StepPolyBounded.isPPT_comp`.
2. **Reply-length boundary:** `comAndHybridWord cap` satisfies `Machine.IsReplyBounded` because its
   imported `fHCom2` replies are truncated at `PPTParam.replyBound` and its locally produced replies
   contain only slot indices `< cap κ` or challenge vectors of length `κ`. By contrast, the composed
   protocol `comAndWordProtocol cap` is not globally `Machine.IsReplyBounded`, because
   `fHCom2Word`'s `openedLin ids v` replies echo arbitrarily long queried index lists `ids`.
3. **Model boundary:** all certificates hold in this library's two-party, static-corruption,
   pull-based word-port UC model (`WordInterface.lean`, `PPT.lean`, `PPT.Wrappers`,
   `PPT.StepBounds`). No `PolynomiallyBounded cap` hypothesis is required, and no equivalence with
   interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability ComAndProtocolWord ComAndWordInternal

private abbrev subIf := WordInterface.net hcomPartyPort
private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HCom2PartySpec α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith subIf b p
private abbrev slen (s : ComAndHybridWordState) : ℕ := (encComAndHybridWordState s).length

/-! ### Encoded-state growth and hybrid reply-length bounds -/

private theorem length_encState (s : ComAndHybridWordState) :
    slen s =
      2 * (encList (encProd encNat encBool) s.bits0).length +
      2 * (encList (encProd encNat encBool) s.bits1).length +
      2 * (encList (encProd encNat encProverProofState) s.prover0).length +
      2 * (encList (encProd encNat encProverProofState) s.prover1).length +
      2 * (encList (encProd encNat encVerifierProofState) s.verifier0).length +
      (encList (encProd encNat encVerifierProofState) s.verifier1).length + 5 := by
  enc_len [slen, encComAndHybridWordState_apply, encComAndHybridWordStateFields]

private theorem len_encProverProofState (st : ProverProofState) :
    (encProverProofState st).length ≤ match st with
      | .idle => 2
      | .committed idA idB rBits =>
        2 * (encNat idA).length + 2 * (encNat idB).length + rBits.length + 6
      | .responded idA idB => 2 * (encNat idA).length + (encNat idB).length + 6 := by
  cases st with
  | idle =>
    have hu : (encUnit ()).length = 0 := rfl
    enc_len [encProverProofState_apply, encProverProofState_toSum, hu]
  | committed _ _ _ | responded _ _ =>
    enc_len [encProverProofState_apply, encProverProofState_toSum]

private abbrev hybGrowth (c κ : ℕ) : ℕ := 32 * (encNat c).length + 4 * κ + 32

private theorem slen_setBit_le {c κ id : ℕ} (s : ComAndHybridWordState) (i : Fin 2) (b : Bool)
    (hid : id < c) : slen (s.setBit i id b) ≤ slen s + hybGrowth c κ := by
  have h1 := length_encNat_mono hid.le
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  by_cases hi : i = 0 <;> simp only [ComAndHybridWordState.setBit, hi, ↓reduceIte] <;>
    rw [length_encState, length_encState] <;> enc_len [encList_cons, h1, hb, hybGrowth]

private theorem slen_setProver_le {c κ idD : ℕ} (s : ComAndHybridWordState) (i : Fin 2)
    (st : ProverProofState) (hD : idD < c)
    (hst : (encProverProofState st).length ≤ 6 * (encNat c).length + κ + 6) :
    slen (s.setProver i idD st) ≤ slen s + hybGrowth c κ := by
  have h1 := length_encNat_mono hD.le
  by_cases hi : i = 0 <;> simp only [ComAndHybridWordState.setProver, hi, ↓reduceIte] <;>
    rw [length_encState, length_encState] <;> enc_len [encList_cons, h1, hst, hybGrowth]

private theorem slen_setVerifier_le {c κ idD : ℕ} (s : ComAndHybridWordState) (sender : Fin 2)
    (st : VerifierProofState) (hD : idD < c)
    (hst : (encVerifierProofState st).length ≤ 6 * (encNat c).length + κ + 6) :
    slen (s.setVerifier sender idD st) ≤ slen s + hybGrowth c κ := by
  have h1 := length_encNat_mono hD.le
  by_cases hs : sender = 0 <;> simp only [ComAndHybridWordState.setVerifier, hs, ↓reduceIte] <;>
    rw [length_encState, length_encState] <;> enc_len [encList_cons, h1, hst, hybGrowth]

private theorem slen_setProver_bounds {c κ idD : ℕ} (s : ComAndHybridWordState) (p : Fin 2)
    (st : ProverProofState) (hD : idD < c)
    (hst : match st with
      | .idle => True
      | .committed idA idB rBits => idA < c ∧ idB < c ∧ rBits.length = κ
      | .responded idA idB => idA < c ∧ idB < c) :
    slen (s.setProver p idD st) ≤ slen s + hybGrowth c κ := by
  refine slen_setProver_le s p _ hD ((len_encProverProofState st).trans ?_)
  cases st with
  | idle =>
    dsimp only
    omega
  | committed idA idB rBits =>
    have hA := length_encNat_mono hst.1.le
    have hB := length_encNat_mono hst.2.1.le
    dsimp only
    rw [hst.2.2]
    omega
  | responded idA idB =>
    have hA := length_encNat_mono hst.1.le
    have hB := length_encNat_mono hst.2.le
    dsimp only
    omega

private theorem slen_setVerifier_bounds {c κ idD : ℕ} (s : ComAndHybridWordState) (p : Fin 2)
    (st : VerifierProofState) (hD : idD < c)
    (hst : match st with
      | .idle | .aborted => True
      | .verified idA idB => idA < c ∧ idB < c
      | .challenged idA idB es => idA < c ∧ idB < c ∧ es.length = κ) :
    slen (s.setVerifier p idD st) ≤ slen s + hybGrowth c κ := by
  refine slen_setVerifier_le s p _ hD ((len_encVerifierProofState st).le.trans ?_)
  cases st with
  | idle | aborted =>
    dsimp only
    omega
  | verified idA idB =>
    have hA := length_encNat_mono hst.1.le
    have hB := length_encNat_mono hst.2.le
    dsimp only
    omega
  | challenged idA idB es =>
    have hA := length_encNat_mono hst.1.le
    have hB := length_encNat_mono hst.2.1.le
    dsimp only
    rw [hst.2.2]
    omega

private theorem len_of_mem_low_sampleBits {lim k : ℕ} {bs : List Bool}
    (h : bs ∈ OracleComp.support (low lim (ProbOracleComp.sample (sampleBits k)))) :
    bs.length = k := by
  dsimp only [low] at h
  rw [ProbOracleComp.lowerWith_sample] at h
  have hs := (congrArg (bs ∈ ·) (ProbOracleComp.support_sample
    (spec := fun _ : subIf.Channel × List Bool => List Bool) (sampleBits k))).mp h
  rw [eval_sampleBits, PMF.mem_support_map_iff] at hs
  obtain ⟨f, -, rfl⟩ := hs
  exact List.length_ofFn

private theorem len_toAnd_opt_le (o : Option HComOutput) :
    (hcomAndPartyPort.reply (o.map HComOutput.toAnd)).length ≤
      (hcomPartyPort.reply o).length + 2 := by
  have hu : (encUnit ()).length = 0 := rfl
  rcases o with _ | (_ | ⟨_, _⟩ | _)
  · decide
  · change (encSilentOption encHComAndOutput (some _)).length ≤
      (encSilentOption encHComOutput (some _)).length + 2
    enc_len [HComOutput.toAnd, encSilentOption_some, encHComAndOutput_apply,
      encHComAndOutput_toSum, encHComOutput_apply, encHComOutput_toSum]
  · change (encSilentOption encHComAndOutput (some _)).length ≤
      (encSilentOption encHComOutput (some _)).length + 2
    enc_len [HComOutput.toAnd, encSilentOption_some, encHComAndOutput_apply,
      encHComAndOutput_toSum, encHComOutput_apply, encHComOutput_toSum]
  · change (encSilentOption encHComAndOutput (some _)).length ≤
      (encSilentOption encHComOutput (some _)).length + 2
    enc_len [HComOutput.toAnd, encSilentOption_some, encHComAndOutput_apply,
      encHComAndOutput_toSum, encHComOutput_apply, encHComOutput_toSum, hu]

private abbrev hybReplyBound (c κ R : ℕ) : ℕ := 8 * (encNat c).length + κ + R + 16

private theorem bounds_pollHComWord {c κ lim R : ℕ} (i : Fin 2) (q : HComInput)
    (s : ComAndHybridWordState)
    (hR : ∀ u : List Bool, u.length ≤ lim →
      (hcomPartyPort.reply (hcomPartyPort.replyDecoder.decode u)).length ≤ R)
    {y : Option HComAndOutput × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support (low lim (pollHComWord i q s))) :
    (hcomAndPartyPort.reply y.1).length ≤ hybReplyBound c κ R ∧
      slen y.2 ≤ slen s + hybGrowth c κ := by
  obtain ⟨out, hout, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
  obtain ⟨u, hu, hdec⟩ := subIf.exists_word_of_mem_support_lowerWith_query lim (i, q) hout
  dsimp only [subIf, WordInterface.net] at hdec
  have hr := (len_toAnd_opt_le out).trans (Nat.add_le_add_right (hdec ▸ hR u hu) 2)
  exact ⟨hr.trans (by dsimp only [hybReplyBound]; omega), Nat.le_add_right _ _⟩

private theorem party_pure {lim c κ R : ℕ} {s0 s : ComAndHybridWordState}
    {r : Option HComAndOutput} {y : Option HComAndOutput × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support (low lim (pure (r, s))))
    (hr : (hcomAndPartyPort.reply r).length ≤ hybReplyBound c κ R)
    (hs : slen s ≤ slen s0 + hybGrowth c κ) :
    (hcomAndPartyPort.reply y.1).length ≤ hybReplyBound c κ R ∧
      slen y.2 ≤ slen s0 + hybGrowth c κ := by
  obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
  exact ⟨hr, hs⟩

private theorem net_pure {lim c κ R : ℕ} {s0 s : ComAndHybridWordState} {r : ComAndNetR}
    {y : ComAndNetR × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support (low lim (pure (r, s))))
    (hr : (comAndNetPort.reply r).length ≤ hybReplyBound c κ R)
    (hs : slen s ≤ slen s0 + hybGrowth c κ) :
    (comAndNetPort.reply y.1).length ≤ hybReplyBound c κ R ∧
      slen y.2 ≤ slen s0 + hybGrowth c κ := by
  obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
  exact ⟨hr, hs⟩

private theorem bounds_partyHandleWord (cap : ℕ → ℕ) (p : PPTParam 2) (i : Fin 2)
    (x : HComAndInput) (s : ComAndHybridWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (hcomPartyPort.reply (hcomPartyPort.replyDecoder.decode u)).length ≤ R)
    {y : Option HComAndOutput × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support
      (low p.replyBound (partyHandleWord cap p.secParam p.corrupted i x s))) :
    (hcomAndPartyPort.reply y.1).length ≤ hybReplyBound (cap p.secParam) p.secParam R ∧
      slen y.2 ≤ slen s + hybGrowth (cap p.secParam) p.secParam := by
  have hnone_le : (hcomAndPartyPort.reply none).length ≤
      hybReplyBound (cap p.secParam) p.secParam R :=
    Nat.le_trans (by decide) (Nat.zero_le _)
  dsimp only [partyHandleWord] at hy
  by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte] at hy
  · exact party_pure hy hnone_le (Nat.le_add_right _ _)
  cases x with
  | commit id b =>
    dsimp only at hy
    split_ifs at hy with h
    · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      have hid : id < cap p.secParam := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
      exact party_pure hret hnone_le (slen_setBit_le s i b hid)
    · exact party_pure hy hnone_le (Nat.le_add_right _ _)
  | openLin _ =>
    dsimp only at hy
    split_ifs at hy
    · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      exact party_pure hret hnone_le (Nat.le_add_right _ _)
    · exact party_pure hy hnone_le (Nat.le_add_right _ _)
  | queryCommit _ | queryOpen _ => exact bounds_pollHComWord i _ s hR hy
  | proveAnd idA idB idD =>
    dsimp only at hy
    split_ifs at hy with h
    · obtain ⟨_, hand⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨_, _, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hand
      obtain ⟨rBits, hrb, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
      exact party_pure hret hnone_le (slen_setProver_bounds s i (.committed idA idB rBits)
        (bitAt_lt hd) ⟨bitAt_lt ha, bitAt_lt hb, len_of_mem_low_sampleBits hrb⟩)
    · exact party_pure hy hnone_le (Nat.le_add_right _ _)
  | queryAnd idA idB idD =>
    cases hvf : s.verifierAt (cap p.secParam) p.secParam (1 - i) idD <;> simp only [hvf] at hy
    · exact bounds_pollHComWord i _ s hR hy
    · exact bounds_pollHComWord i _ s hR hy
    · split_ifs at hy with heq
      · obtain ⟨hD, hAB⟩ := verifierAt_inBounds (by rw [hvf]; simp)
        rw [hvf] at hAB
        simp only [verifierInBounds, Bool.and_eq_true, decide_eq_true_eq] at hAB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
        have hA := length_encNat_mono (heq.1 ▸ hAB.1).le
        have hB := length_encNat_mono (heq.2 ▸ hAB.2).le
        have hDl := length_encNat_mono hD.le
        have hsd : (1 - i).val ≤ 1 := by omega
        have hr : (hcomAndPartyPort.reply (some (.andVerified (1 - i) idA idB idD))).length ≤
            hybReplyBound (cap p.secParam) p.secParam R := by
          change (encSilentOption encHComAndOutput (some _)).length ≤ _
          enc_len [encSilentOption_some, encHComAndOutput_apply, encHComAndOutput_toSum,
            encFinEnum_fin_apply, hybReplyBound]
        exact party_pure hy hr (Nat.le_add_right _ _)
      · exact bounds_pollHComWord i _ s hR hy
    · exact party_pure hy ((by decide : (hcomAndPartyPort.reply (some .aborted)).length ≤ 16).trans
        (by dsimp only [hybReplyBound]; omega)) (Nat.le_add_right _ _)

private theorem len_netReply_challenge (es : List Bool) :
    (comAndNetPort.reply (.challenge (some es))).length ≤ es.length + 16 := by
  change (encComAndNetR (.challenge (some es))).length ≤ _
  enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some]

private theorem proverAt_ann_ids_lt {c idD idA idB : ℕ} {s : ComAndHybridWordState} {i : Fin 2}
    (h : (s.proverAt c i idD).ann? = some (idA, idB)) :
    idD < c ∧ idA < c ∧ idB < c := by
  cases hpr : s.proverAt c i idD with
  | idle => simp [hpr, ProverProofState.ann?] at h
  | committed _ _ _ | responded _ _ =>
    have hne : s.proverAt c i idD ≠ .idle := by simp [hpr]
    obtain ⟨hD, hAB⟩ := proverAt_inBounds hne
    simp only [hpr, ProverProofState.ann?, Option.some.injEq, Prod.mk.injEq, proverInBounds,
      Bool.and_eq_true, decide_eq_true_eq] at h hAB
    rcases h with ⟨rfl, rfl⟩
    tauto

private theorem verifierAt_challenged_bounds {c κ idD idA idB : ℕ} {s : ComAndHybridWordState}
    {i : Fin 2} {es : List Bool} (h : s.verifierAt c κ i idD = .challenged idA idB es) :
    idD < c ∧ idA < c ∧ idB < c ∧ es.length = κ := by
  have hne : s.verifierAt c κ i idD ≠ .idle := by simp [h]
  obtain ⟨hD, hAB⟩ := verifierAt_inBounds hne
  rw [h] at hAB
  refine ⟨hD, ?_⟩
  simpa [verifierInBounds, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hAB

private theorem bounds_net_sendChallenge (cap : ℕ → ℕ) (p : PPTParam 2) (sender : Fin 2)
    (idA idB idD : ℕ) (s : ComAndHybridWordState) (R : ℕ)
    {y : ComAndNetR × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support (low p.replyBound (netHandleWord cap p.secParam p.corrupted
      (.sendChallenge sender idA idB idD) s))) :
    (comAndNetPort.reply y.1).length ≤ hybReplyBound (cap p.secParam) p.secParam R ∧
      slen y.2 ≤ slen s + hybGrowth (cap p.secParam) p.secParam := by
  have hnone_le : (comAndNetPort.reply (.challenge none)).length ≤
      hybReplyBound (cap p.secParam) p.secParam R :=
    (by decide : (comAndNetPort.reply (.challenge none)).length ≤ 16).trans
      (by dsimp only [hybReplyBound]; omega)
  dsimp only [netHandleWord] at hy
  by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
  · exact net_pure hy hnone_le (Nat.le_add_right _ _)
  cases hvf : s.verifierAt (cap p.secParam) p.secParam sender idD with
  | verified _ _ | aborted =>
    simp only [hvf] at hy
    exact net_pure hy hnone_le (Nat.le_add_right _ _)
  | challenged _ _ es =>
    simp only [hvf] at hy
    split_ifs at hy
    · obtain ⟨_, _, _, hes⟩ := verifierAt_challenged_bounds hvf
      exact net_pure hy ((len_netReply_challenge es).trans
        (by rw [hes]; dsimp only [hybReplyBound]; omega)) (Nat.le_add_right _ _)
    · exact net_pure hy hnone_le (Nat.le_add_right _ _)
  | idle =>
    simp only [hvf] at hy
    by_cases hpre : (idA < cap p.secParam && idB < cap p.secParam && idD < cap p.secParam &&
        (if sender ∈ p.corrupted then true
          else (s.proverAt (cap p.secParam) sender idD).ann? == some (idA, idB))) = true <;>
      simp only [hpre, Bool.false_eq_true, ↓reduceIte] at hy
    · obtain ⟨⟨⟨hA, hB⟩, hD⟩, _⟩ := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpre
      obtain ⟨_, _, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      split_ifs at h1
      · exact net_pure h1 hnone_le (Nat.le_add_right _ _)
      · obtain ⟨_, _, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
        obtain ⟨_, _, h3⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
        obtain ⟨_, _, h4⟩ := WordInterface.mem_lowerWith_bind_iff.mp h3
        obtain ⟨_, _, h5⟩ := WordInterface.mem_lowerWith_bind_iff.mp h4
        split_ifs at h5
        · obtain ⟨es, hes, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h5
          have hlen := len_of_mem_low_sampleBits hes
          exact net_pure hret ((len_netReply_challenge es).trans
              (by rw [hlen]; dsimp only [hybReplyBound]; omega))
            (slen_setVerifier_bounds s sender (.challenged idA idB es) hD ⟨hA, hB, hlen⟩)
        · exact net_pure h5 hnone_le (Nat.le_add_right _ _)
    · exact net_pure hy hnone_le (Nat.le_add_right _ _)

private theorem bounds_netHandleWord (cap : ℕ → ℕ) (p : PPTParam 2) (nq : ComAndNetQ)
    (s : ComAndHybridWordState) (R : ℕ) {y : ComAndNetR × ComAndHybridWordState}
    (hy : y ∈ OracleComp.support
      (low p.replyBound (netHandleWord cap p.secParam p.corrupted nq s))) :
    (comAndNetPort.reply y.1).length ≤ hybReplyBound (cap p.secParam) p.secParam R ∧
      slen y.2 ≤ slen s + hybGrowth (cap p.secParam) p.secParam := by
  have hack : (comAndNetPort.reply .ack).length ≤ hybReplyBound (cap p.secParam) p.secParam R :=
    (by decide : (comAndNetPort.reply .ack).length ≤ 16).trans
      (by dsimp only [hybReplyBound]; omega)
  cases nq with
  | sendChallenge sender idA idB idD =>
    exact bounds_net_sendChallenge cap p sender idA idB idD s R hy
  | readProof sender idD =>
    dsimp only [netHandleWord] at hy
    split_ifs at hy
    · exact net_pure hy ((by decide : (comAndNetPort.reply (.proofAnn none)).length ≤ 16).trans
        (by dsimp only [hybReplyBound]; omega)) (Nat.le_add_right _ _)
    · refine net_pure hy ?_ (Nat.le_add_right _ _)
      cases hpr : s.proverAt (cap p.secParam) sender idD with
      | idle =>
        dsimp only [ProverProofState.ann?]
        exact (by decide : (comAndNetPort.reply (.proofAnn none)).length ≤ 16).trans
          (by dsimp only [hybReplyBound]; omega)
      | committed idA idB _ | responded idA idB =>
        obtain ⟨_, h1, h2⟩ := proverAt_ann_ids_lt (by rw [hpr]; rfl)
        have hA := length_encNat_mono h1.le
        have hB := length_encNat_mono h2.le
        change (encComAndNetR (.proofAnn (some (idA, idB)))).length ≤ _
        enc_len [encComAndNetR_apply, encComAndNetR_toSum, encSilentOption_some, hybReplyBound]
  | deliverChallenge sender idD es =>
    dsimp only [netHandleWord] at hy
    by_cases hm : sender ∈ p.corrupted <;> simp only [hm, ↓reduceIte] at hy
    · exact net_pure hy hack (Nat.le_add_right _ _)
    cases hpr : s.proverAt (cap p.secParam) sender idD with
    | idle | responded _ _ =>
      simp only [hpr] at hy
      exact net_pure hy hack (Nat.le_add_right _ _)
    | committed idA idB _ =>
      simp only [hpr] at hy
      split_ifs at hy
      · obtain ⟨_, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        obtain ⟨hD, h1, h2⟩ := proverAt_ann_ids_lt (by rw [hpr]; rfl)
        exact net_pure hret hack (slen_setProver_bounds s sender (.responded idA idB) hD ⟨h1, h2⟩)
      · exact net_pure hy hack (Nat.le_add_right _ _)
  | finishVerify sender idD =>
    dsimp only [netHandleWord] at hy
    by_cases hv : (1 - sender) ∈ p.corrupted <;> simp only [hv, ↓reduceIte] at hy
    · exact net_pure hy hack (Nat.le_add_right _ _)
    cases hvf : s.verifierAt (cap p.secParam) p.secParam sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvf] at hy
      exact net_pure hy hack (Nat.le_add_right _ _)
    | challenged idA idB _ =>
      simp only [hvf] at hy
      obtain ⟨_, _, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      split_ifs at h1
      · exact net_pure h1 hack (Nat.le_add_right _ _)
      · obtain ⟨st, _, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
        obtain ⟨hD, h1', h2', _⟩ := verifierAt_challenged_bounds hvf
        refine net_pure hret hack ?_
        cases st with
        | waiting => exact Nat.le_add_right _ _
        | accepted => exact slen_setVerifier_bounds s sender (.verified idA idB) hD ⟨h1', h2'⟩
        | rejected => exact slen_setVerifier_bounds s sender .aborted hD trivial

/-! ### Strict-PPT and reply-bounded certificates for `comAndHybridWord` -/

private theorem channel_branch {Q R ch : Type} [Finite ch] (port : WordPort Q R)
    {f : Finset (Fin 2) → (PPTParam 2 × ComAndHybridWordState) × Q →
      ProbOracleComp (partySpec 2 HComInput HComOutput) (R × ComAndHybridWordState)}
    (hf : ∀ C, IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) port.query)
      (encProd port.reply encComAndHybridWordState) fun z =>
        ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) z.1.1.replyBound (f C z)) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite ch) encBits) (encProd encBits encBits)
      fun x => (fun r => (port.reply r.1, encComAndHybridWordState r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) x.1.replyBound
          (f x.1.corrupted ((x.1, comAndHybridWordStateDecoder.decode x.2.2),
            port.queryDecoder.decode x.2.1.2)) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite ch) encBits
  have hC : ComputableInPolyTime (fun x : PPTParam 2 × (ch × List Bool) × List Bool =>
      x.1.corrupted) eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall; realize_ppt
  have hsd := comAndHybridWordStateDecoder.computableInPolyTime
  have hqd := port.queryDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime (fun x : PPTParam 2 × (ch × List Bool) × List Bool =>
      ((x.1, comAndHybridWordStateDecoder.decode x.2.2), port.queryDecoder.decode x.2.1.2))
      eX (encProd (encProd (encPPTParam 2) encComAndHybridWordState) port.query) := by
    unfold eX encHandlerCall; realize_ppt
  exact (IsOraclePPTOn.finite_cases hC fun C => (hf C).preprocess hprep).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)

private noncomputable def comAndHybridWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (comAndHybridWord cap) (WordInterface.net hcomPartyPort)
      (WordInterface.protocol hcomAndPartyPort comAndNetPort) where
  codec _ _ := WordCodec.ofDecoder comAndHybridWordStateDecoder
  init := (isPPTOn_iff_encoded.mp (ComputableInPolyTime.const (encIn := encPPTParam 2)
    (encOut := encComAndHybridWordState) {}).isPPTOn).congr fun _ => rfl
  handle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (comAndHybridWord cap) (WordInterface.net hcomPartyPort)
      (WordInterface.protocol hcomAndPartyPort comAndNetPort)
      (fun _ _ => WordCodec.ofDecoder comAndHybridWordStateDecoder) x.1 (c, x.2.1.2) x.2.2)
    (by unfold encHandlerCall; realize_ppt) fun
    | .inl () => (channel_branch hcomAndPartyPort (oppt_partyHandleWord hcap)).congr
        fun _ _ _ _ => rfl
    | .inr () => (channel_branch comAndNetPort (oppt_netHandleWord hcap)).congr
        fun _ _ _ _ => rfl
  normalize := WordCodec.computable_normalize_ofDecoder comAndHybridWordStateDecoder
  growth p _ := hybGrowth (cap p.secParam) p.secParam
  growth_poly := by
    have hc := (hcap.comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary)).polyBounded_length
    dsimp only [hybGrowth]
    growth_poly [hc]
  preserve p req s res hres := by
    obtain ⟨cR, dR, hR⟩ := hcomPartyPort.exists_decodeReply_length_bound
    dsimp only [wordHandle] at hres
    rw [OracleComp.mem_supportWith_map_iff] at hres
    obtain ⟨y, hy, rfl⟩ := hres
    change ComAndHybridWordState at s
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · change y ∈ OracleComp.support (low p.replyBound (partyHandleWord cap p.secParam p.corrupted
        (hcomAndPartyPort.queryDecoder.decode w).1 (hcomAndPartyPort.queryDecoder.decode w).2
        (comAndHybridWordStateDecoder.decode (encComAndHybridWordState s)))) at hy
      rw [comAndHybridWordStateDecoder.decode_enc] at hy
      exact (bounds_partyHandleWord cap p _ _ s (hR p.replyBound) hy).2
    · change y ∈ OracleComp.support (low p.replyBound (netHandleWord cap p.secParam p.corrupted
        (comAndNetPort.queryDecoder.decode w)
        (comAndHybridWordStateDecoder.decode (encComAndHybridWordState s)))) at hy
      rw [comAndHybridWordStateDecoder.decode_enc] at hy
      exact (bounds_netHandleWord cap p _ s (cR * (p.replyBound + 1) ^ dR) hy).2

/-- In the two-party word-port UC model over `(hcomAndPartyPort, comAndNetPort, hcomPartyPort)`,
`comAndHybridWord cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem comAndHybridWord_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (comAndHybridWord cap).IsPPT hcomAndPartyPort comAndNetPort hcomPartyPort :=
  ⟨comAndHybridWordCert hcap⟩

/-- Every reply exported by `comAndHybridWord cap` from any state and any query, when imported
`hcomPartyPort` replies are truncated at `p.replyBound`, has encoded length bounded by a polynomial
in `(encPPTParam 2 p).length` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem comAndHybridWord_isReplyBounded {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Machine.IsReplyBounded (comAndHybridWord cap) (WordInterface.net hcomPartyPort)
      (WordInterface.protocol hcomAndPartyPort comAndNetPort) := by
  obtain ⟨cR, dR, hR⟩ := hcomPartyPort.exists_decodeReply_length_bound
  refine ⟨fun p => hybReplyBound (cap p.secParam) p.secParam (cR * (p.replyBound + 1) ^ dR),
    ?_, fun p q s x hx => ?_⟩
  · have hc := (hcap.comp (by realize_ppt : ComputableInPolyTime
      (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary)).polyBounded_length
    dsimp only [hybReplyBound]
    growth_poly [hc]
  · rcases q with ⟨i, inp⟩ | nq
    · exact (bounds_partyHandleWord cap p i inp s (hR p.replyBound) hx).1
    · exact (bounds_netHandleWord cap p nq s (cR * (p.replyBound + 1) ^ dR) hx).1

/-! ### Per-activation request-cost bounds and `comAndWordProtocol_isPPT` -/

private abbrev subCost : ℕ ⊕ (Fin 2 × HComInput) → ℕ :=
  Sum.elim (fun _ => 0) fun q => (hcomPartyPort.query q).length + 1

private abbrev slotQueryCost (L : ℕ) : ℕ := 6 * L + 24

private theorem cost_query_le (i : Fin 2) (x : HComInput) :
    (ProbOracleComp.query (spec := HCom2PartySpec) (i, x)).IsCostBounded subCost
      ((encHComInput x).length + 6) := by
  have hi : i.val ≤ 1 := by omega
  have hlen : (hcomPartyPort.query (i, x)).length + 1 ≤ (encHComInput x).length + 6 := by
    change (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length + 1 ≤ _
    enc_len [encFinEnum_fin_apply]
  exact (OracleComp.IsCostBounded.query (spec := probOracleSpec HCom2PartySpec)
    (cost := subCost) (Sum.inr (i, x))).mono hlen

private theorem cost_indexedLoop {α : Type} (body : ℕ → α → ProbOracleComp HCom2PartySpec α)
    (init : α) {B κ : ℕ} (hbody : ∀ k a, k < κ → (body k a).IsCostBounded subCost B) :
    (indexedLoop body init κ).IsCostBounded subCost (κ * B) := by
  have hgen : ∀ m k a, k + m ≤ κ →
      (OracleComp.iterate m (indexedStep body) (k, a)).IsCostBounded subCost (m * B) := by
    intro m
    induction m with
    | zero => intro _ _ _; exact .pure _ _
    | succ m ih =>
      intro k a hkm
      rw [OracleComp.iterate_succ_bind, indexedStep, bind_map_left]
      dsimp only
      exact ((hbody k a (by omega)).bind fun a' => ih (k + 1) a' (by omega)).mono
        (by rw [Nat.succ_mul, Nat.add_comm])
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hgen κ 0 init (Nat.zero_add κ).le)

private theorem cost_commit_le {m id : ℕ} (i : Fin 2) (b : Bool) (hid : id ≤ m) :
    (ProbOracleComp.query (spec := HCom2PartySpec) (i, .commit id b)).IsCostBounded subCost
      (slotQueryCost (encNat m).length) := by
  have h := length_encNat_mono hid
  have hb : (encBool b).length = 1 := by cases b <;> rfl
  exact (cost_query_le i (.commit id b)).mono
    (by enc_len [encHComInput_apply, encHComInput_toSum, slotQueryCost])

private theorem cost_queryCommit_le {m id : ℕ} (i : Fin 2) (hid : id ≤ m) :
    (ProbOracleComp.query (spec := HCom2PartySpec) (i, .queryCommit id)).IsCostBounded subCost
      (slotQueryCost (encNat m).length) := by
  have h := length_encNat_mono hid
  exact (cost_query_le i (.queryCommit id)).mono
    (by enc_len [encHComInput_apply, encHComInput_toSum, slotQueryCost])

private theorem len_andLin_le {c κ idD idA idB k : ℕ} (e t : Bool)
    (hD : idD < c) (hA : idA < c) (hB : idB < c) (hk : k < κ) :
    let L := (encNat (c + 2 * κ * c)).length
    (encList encNat (andLin1 c κ idD idA k e)).length ≤ 6 * L + 6 ∧
      (encList encNat (andLin2 c κ idD idB k e t)).length ≤ 6 * L + 6 := by
  have hR := length_encNat_mono (andRSlot_lt hD hk).le
  have hU := length_encNat_mono (andUSlot_lt hD hk).le
  have hAl := length_encNat_mono (hA.le.trans (Nat.le_add_right c (2 * κ * c)))
  have hBl := length_encNat_mono (hB.le.trans (Nat.le_add_right c (2 * κ * c)))
  have hDl := length_encNat_mono (hD.le.trans (Nat.le_add_right c (2 * κ * c)))
  refine ⟨?_, ?_⟩
  · cases e <;> simp only [andLin1, Bool.false_eq_true, ↓reduceIte] <;> enc_len [encList_cons]
  · cases e <;> cases t <;>
      simp only [andLin2, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append] <;>
      enc_len [encList_cons]

private theorem cost_lin_le {L : ℕ} (i : Fin 2) (ids : List ℕ)
    (hids : (encList encNat ids).length ≤ 6 * L + 6) :
    (ProbOracleComp.query (spec := HCom2PartySpec) (i, .openLin ids)).IsCostBounded subCost
        (slotQueryCost L) ∧
      (ProbOracleComp.query (spec := HCom2PartySpec) (i, .queryOpen ids)).IsCostBounded subCost
        (slotQueryCost L) :=
  ⟨(cost_query_le i _).mono (by enc_len [encHComInput_apply, encHComInput_toSum, slotQueryCost]),
   (cost_query_le i _).mono (by enc_len [encHComInput_apply, encHComInput_toSum, slotQueryCost])⟩

private theorem cost_ite {α : Type} {P : Prop} [Decidable P] {B : ℕ}
    {a b : ProbOracleComp HCom2PartySpec α}
    (ha : P → a.IsCostBounded subCost B) (hb : ¬ P → b.IsCostBounded subCost B) :
    (if P then a else b).IsCostBounded subCost B := by
  split_ifs with h <;> [exact ha h; exact hb h]

private theorem cost_query_listOp_le {β : Type} (cap : ℕ → ℕ) (κ : ℕ) {i : Fin 2}
    {x : HComAndInput} {q : HComInput} {P : Prop} [Decidable P] (ids : List ℕ)
    (f : Option HComOutput → β) (s : ComAndHybridWordState)
    {alt : ProbOracleComp HCom2PartySpec (β × ComAndHybridWordState)}
    (hx : (x = .openLin ids ∧ q = .openLin ids) ∨
      (x = .queryOpen ids ∧ q = .queryOpen ids))
    (halt : alt.IsCostBounded subCost
      ((2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length +
        (hcomAndPartyPort.query (i, x)).length)) :
    (if P then ProbOracleComp.query (spec := HCom2PartySpec) (i, q) >>= fun out =>
        pure (f out, s) else alt).IsCostBounded subCost
      ((2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length +
        (hcomAndPartyPort.query (i, x)).length) := by
  refine cost_ite (fun _ => ?_) (fun _ => halt)
  have h14 : 14 ≤ (2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length :=
    (Nat.le_trans (by decide : 14 ≤ 24) (Nat.le_add_left 24 _)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  refine ((cost_query_le i q).mono ?_).bind_pure
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · change _ ≤ _ + (encProd (encFinEnum (Fin 2)) encHComAndInput _).length
      enc_len [encHComInput_apply, encHComInput_toSum, encHComAndInput_apply,
        encHComAndInput_toSum]

private theorem cost_queryCommit_lt {cap : ℕ → ℕ} {κ id : ℕ} (i : Fin 2) (h : id < cap κ) :
    (ProbOracleComp.query (spec := HCom2PartySpec) (i, .queryCommit id)).IsCostBounded subCost
      (slotQueryCost (encNat (extCap cap κ)).length) :=
  cost_queryCommit_le i (h.le.trans (le_extCap cap κ))

private theorem cost_senderPairLoop {L κ : ℕ} (p : Fin 2) {q₁ q₂ : ℕ → HComInput}
    (h₁ : ∀ k < κ,
      (ProbOracleComp.query (spec := HCom2PartySpec) (p, q₁ k)).IsCostBounded subCost
        (slotQueryCost L))
    (h₂ : ∀ k < κ,
      (ProbOracleComp.query (spec := HCom2PartySpec) (p, q₂ k)).IsCostBounded subCost
        (slotQueryCost L)) :
    (senderPairLoopWord p q₁ q₂ κ).IsCostBounded subCost
      (κ * (slotQueryCost L + slotQueryCost L)) :=
  cost_indexedLoop _ () fun k _ hk => (h₁ k hk).bind fun _ => (h₂ k hk).bind_pure

private theorem cost_checkAuxComLoop {v : Fin 2} {c κ idD : ℕ} (hD : idD < c) :
    (checkAuxComLoopWord v c κ idD κ).IsCostBounded subCost
      (κ * (slotQueryCost (encNat (c + 2 * κ * c)).length +
        slotQueryCost (encNat (c + 2 * κ * c)).length)) :=
  cost_indexedLoop _ true fun _ _ hk => cost_ite (fun _ => .pure _ _) fun _ =>
    (cost_queryCommit_le _ (andRSlot_lt hD hk).le).bind fun _ =>
      (cost_queryCommit_le _ (andUSlot_lt hD hk).le).bind_pure

private theorem cost_verifyAuxLoop {v : Fin 2} {c κ idD idA idB : ℕ} {es : List Bool}
    (hD : idD < c) (hA : idA < c) (hB : idB < c) :
    (verifyAuxLoopWord v c κ idD idA idB es κ).IsCostBounded subCost
      (κ * (slotQueryCost (encNat (c + 2 * κ * c)).length +
        slotQueryCost (encNat (c + 2 * κ * c)).length)) :=
  cost_indexedLoop _ VerifyStatus.accepted fun _ _ hk => cost_ite (fun _ => .pure _ _) fun _ =>
    (cost_lin_le _ _ (len_andLin_le _ false hD hA hB hk).1).2.bind fun o1 =>
      match openedBit? o1 with
      | none => .pure _ _
      | some _ => (cost_lin_le _ _ (len_andLin_le _ _ hD hA hB hk).2).2.bind_pure

private theorem cost_mono_extCap {α : Type} {p : ProbOracleComp HCom2PartySpec α}
    (cap : ℕ → ℕ) (κ : ℕ) {B B' : ℕ} (hp : p.IsCostBounded subCost B)
    (hB : B ≤ 4 * slotQueryCost (encNat (extCap cap κ)).length +
      κ * (slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length +
        slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length))
    (hB' : (2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length ≤ B') :
    p.IsCostBounded subCost B' :=
  hp.mono ((by dsimp only [extCap] at *; nlinarith : B ≤ (2 * κ + 4) * _).trans hB')

private theorem cost_abortGuard {α : Type} {fail : α} {v : Fin 2} (cap : ℕ → ℕ) (κ : ℕ) {B : ℕ}
    {k : ProbOracleComp HCom2PartySpec α} (hk : k.IsCostBounded subCost B)
    (hB : slotQueryCost (encNat (extCap cap κ)).length + B ≤
      4 * slotQueryCost (encNat (extCap cap κ)).length +
        κ * (slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length +
          slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length)) :
    (do
      let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit (extCap cap κ))
      if ab == some HComOutput.aborted then pure fail else k).IsCostBounded subCost
      ((2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length) :=
  cost_mono_extCap cap κ ((cost_queryCommit_le v (m := extCap cap κ) le_rfl).bind fun _ =>
    cost_ite (fun _ => .pure _ _) fun _ => hk) hB le_rfl

private theorem cost_senderPairLoop_extCap {β : Type} (cap : ℕ → ℕ) (κ : ℕ) (p : Fin 2)
    {q₁ q₂ : ℕ → HComInput} {ret : β} {B' : ℕ}
    (h₁ : ∀ k < κ,
      (ProbOracleComp.query (spec := HCom2PartySpec) (p, q₁ k)).IsCostBounded subCost
        (slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length))
    (h₂ : ∀ k < κ,
      (ProbOracleComp.query (spec := HCom2PartySpec) (p, q₂ k)).IsCostBounded subCost
        (slotQueryCost (encNat (cap κ + 2 * κ * cap κ)).length))
    (hB' : (2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length ≤ B') :
    (senderPairLoopWord p q₁ q₂ κ >>= fun _ => pure ret).IsCostBounded subCost B' :=
  cost_mono_extCap cap κ (cost_senderPairLoop p h₁ h₂).bind_pure (by omega) hB'

private theorem cost_partyHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (s : ComAndHybridWordState) :
    (partyHandleWord cap κ C i x s).IsCostBounded subCost
      ((2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length +
        (hcomAndPartyPort.query (i, x)).length) := by
  let Q := slotQueryCost (encNat (extCap cap κ)).length
  have hQ : Q ≤ (2 * κ + 4) * Q + (hcomAndPartyPort.query (i, x)).length := by nlinarith
  have hsent : (pollHComWord i (.queryCommit (extCap cap κ)) s).IsCostBounded subCost
      ((2 * κ + 4) * Q + (hcomAndPartyPort.query (i, x)).length) :=
    ((cost_queryCommit_le i (m := extCap cap κ) le_rfl).bind_pure).mono hQ
  dsimp only [partyHandleWord]
  refine cost_ite (fun _ => .pure _ _) fun _ => ?_
  cases x with
  | commit id b =>
    exact cost_ite (fun h => (cost_commit_le i b ((of_decide_eq_true
      (Bool.and_eq_true _ _ |>.mp h).1).le.trans (le_extCap cap κ))).bind_pure.mono hQ)
      fun _ => .pure _ _
  | openLin ids =>
    exact cost_query_listOp_le cap κ ids (fun _ => none) s (.inl ⟨rfl, rfl⟩) (.pure _ _)
  | queryCommit id =>
    dsimp only
    rw [apply_ite HComInput.queryCommit, apply_ite (pollHComWord i · s)]
    exact cost_ite (fun h => (cost_queryCommit_lt i h).bind_pure.mono hQ) fun _ => hsent
  | queryOpen ids =>
    dsimp only
    rw [apply_ite (pollHComWord i · s)]
    exact cost_query_listOp_le cap κ ids (Option.map HComOutput.toAnd) s (.inr ⟨rfl, rfl⟩) hsent
  | proveAnd _ _ _ =>
    refine cost_ite (fun h => ?_) (fun _ => .pure _ _)
    obtain ⟨_, _, _, _, hd⟩ := exists_bits_of_bitsAndHolds (Bool.and_eq_true _ _ |>.mp h).2
    exact ProbOracleComp.isCostBounded_sample_bind fun _ => cost_senderPairLoop_extCap cap κ i
      (fun _ hk => cost_commit_le i _ (andRSlot_lt (bitAt_lt hd) hk).le) (fun _ hk =>
        cost_commit_le i _ (andUSlot_lt (bitAt_lt hd) hk).le) (Nat.le_add_right _ _)
  | queryAnd _ _ idD =>
    dsimp only
    cases s.verifierAt (cap κ) κ (1 - i) idD with
    | aborted => exact .pure _ _
    | idle | challenged _ _ _ => exact hsent
    | verified _ _ => exact cost_ite (fun _ => .pure _ _) (fun _ => hsent)

private theorem cost_netHandleWord (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : ComAndNetQ) (s : ComAndHybridWordState) :
    (netHandleWord cap κ C nq s).IsCostBounded subCost
      ((2 * κ + 4) * slotQueryCost (encNat (extCap cap κ)).length) := by
  dsimp only [netHandleWord]
  cases nq with
  | readProof _ _ => exact cost_ite (fun _ => .pure _ _) (fun _ => .pure _ _)
  | sendChallenge sender idA idB idD =>
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases s.verifierAt (cap κ) κ sender idD with
    | verified _ _ | aborted => exact .pure _ _
    | challenged _ _ _ => exact cost_ite (fun _ => .pure _ _) (fun _ => .pure _ _)
    | idle =>
      refine cost_ite (fun hpre => ?_) (fun _ => .pure _ _)
      obtain ⟨⟨⟨hA, hB⟩, hD⟩, _⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpre
      exact cost_abortGuard cap κ ((cost_queryCommit_lt _ hA).bind fun _ =>
        (cost_queryCommit_lt _ hB).bind fun _ => (cost_queryCommit_lt _ hD).bind fun _ =>
          (cost_checkAuxComLoop hD).bind fun _ => cost_ite
            (fun _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0)
            (fun _ => .pure _ 0)) (by omega)
  | deliverChallenge sender idD es =>
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases hpr : s.proverAt (cap κ) sender idD with
    | idle | responded _ _ => exact .pure _ _
    | committed idA idB rBits =>
      refine cost_ite (fun _ => ?_) (fun _ => .pure _ _)
      obtain ⟨hD, hA, hB⟩ := proverAt_ann_ids_lt (by rw [hpr]; rfl)
      exact cost_senderPairLoop_extCap cap κ sender (fun _ hk => (cost_lin_le sender _
        (len_andLin_le _ false hD hA hB hk).1).1) (fun _ hk => (cost_lin_le sender _
          (len_andLin_le _ _ hD hA hB hk).2).1) le_rfl
  | finishVerify sender idD =>
    refine cost_ite (fun _ => .pure _ _) fun _ => ?_
    cases hvf : s.verifierAt (cap κ) κ sender idD with
    | idle | verified _ _ | aborted => exact .pure _ _
    | challenged idA idB es =>
      obtain ⟨hD, hA, hB, _⟩ := verifierAt_challenged_bounds hvf
      exact cost_abortGuard cap κ (cost_verifyAuxLoop hD hA hB).bind_pure (by omega)

private theorem cost_liftParty {α : Type} {prog : ProbOracleComp HCom2PartySpec α} {B : ℕ}
    (hp : prog.IsCostBounded subCost B) :
    (liftParty (NetQ := RoutedNetQ 2 HComInput HCom2Backdoor)
      (NetR := RoutedNetR HComOutput (Option HComOutput)) prog).IsCostBounded
      (WordInterface.protocol hcomPartyPort
        (WordPort.sum hcomPartyPort hcom2BackPort)).requestCost B := by
  induction hp with
  | pure a n => exact .pure a n
  | liftBind q _ n _ ih =>
    cases q with
    | inl k => exact .liftBind (Sum.inl k) _ n ih
    | inr p => exact .liftBind (Sum.inr (Sum.inl p)) _ n ih

private def comAndCompBudget (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  (2 * p.secParam + 4) * slotQueryCost (encNat (extCap cap p.secParam)).length +
    (hcomAndPartyPort.query (hcomAndPartyPort.queryDecoder.decode w)).length +
    (comAndFullNetPort.query (comAndFullNetPort.queryDecoder.decode w)).length + 1

private theorem computable_comAndCompBudget {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool => comAndCompBudget cap x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
  have hκ : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
  have heLen := ComputableInPolyTime.length_bits.comp
    ((computable_extCap hcap).encoding_comp.comp hκ)
  have hpLen := ComputableInPolyTime.length_bits.comp
    (hcomAndPartyPort.queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam 2) encBits))
  have hnLen := ComputableInPolyTime.length_bits.comp
    (comAndFullNetPort.queryDecoder.computableInPolyTime.encoding_comp.comp
      (.snd (encPPTParam 2) encBits))
  dsimp only [Function.comp_def] at heLen hpLen hnLen
  realize_ppt [comAndCompBudget, slotQueryCost]

/-- In the composed two-party word-port UC model over `(hcomAndPartyPort, comAndFullNetPort)`,
`comAndWordProtocol cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem comAndWordProtocol_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (comAndWordProtocol cap).IsPPT hcomAndPartyPort comAndFullNetPort := by
  obtain ⟨_, _, _, hsub⟩ := StepPolyBounded.exists_ideal (cR := 8)
    (fHCom2Word_isPPT (computable_extCap hcap))
    (fun i x s _ hy => (OracleComp.eq_of_mem_supportWith_pure hy ▸
      length_encHCom2WordState_reply_stepInput_le i x s).trans (by
      rw [show (hcomPartyPort.query (i, x)).length = 2 * (encFinEnum (Fin 2) i).length +
        1 + (encHComInput x).length from length_encProd _ _ (i, x)]
      omega))
    (fun bq s _ hy => (OracleComp.eq_of_mem_supportWith_pure hy ▸
      length_encHCom2WordState_reply_stepBackdoor_le bq s).trans (by
      change _ ≤ 8 * ((encHCom2Backdoor bq).length + 1)
      omega))
  refine hsub.routeCorrupt.isPPT_comp ((comAndHybridWordCert hcap).hybridWrap
      (nq := WordPort.sum hcomPartyPort hcom2BackPort)) (fun _ _ _ => le_rfl)
    (comAndCompBudget cap) (computable_comAndCompBudget hcap) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact (cost_liftParty (cost_partyHandleWord _ _ _ _ _ s)).mono
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1))
  · change OracleComp.IsCostBounded _ (((hybridWrap (comAndHybridWord cap p.secParam
      p.corrupted)).handle (.inr (comAndFullNetPort.queryDecoder.decode w))).run s)
      (comAndCompBudget cap p w)
    cases hq : comAndFullNetPort.queryDecoder.decode w with
    | inl nq =>
      rw [hybridWrap_handle_inr_inl (comAndHybridWord cap p.secParam p.corrupted) nq s]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((cost_liftParty (cost_netHandleWord _ _ _ nq s)).mono
          ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1))))
    | inr sq =>
      rw [hybridWrap_handle_inr_inr (comAndHybridWord cap p.secParam p.corrupted) sq s]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono ?_)
      rw [Nat.zero_add, comAndCompBudget, hq]
      exact Nat.add_le_add_right ((Nat.le_succ _).trans (Nat.le_add_left _ _)) 1

end Cslib.Crypto.Protocols.UC

end

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Tactic.EncLen

/-!
# State-Growth and Reply-Length Bounds for `hComHybrid0Word`

A strict-PPT certificate for a word-state protocol needs a bound on how much one activation can
lengthen the encoded state, holding from every decoded state and not only from reachable ones. This
module proves that bound for `hComHybrid0Word cap` (#1212): one activation adds at most
`16 * |q| + 64 * (κ + 1) * (cap κ + κ + R + 1)` bits, where `|q|` is the length of the encoded query
and `R` bounds the strings delivered by `fotFixedLen` sessions through truncated replies. Every
encoded reply has at most `2 * |q| + 4` bits more than the updated state.

## Main results

* `Cslib.Crypto.Protocols.UC.length_hComHybrid0Word_handle_le`: single-activation state growth of
  `hComHybrid0Word cap` over any word interface for its `fotFixedLen` calls.
* `Cslib.Crypto.Protocols.UC.length_hComHybrid0Word_reply_le`: encoded reply length of one
  activation, relative to the updated state and the query.

## Scope and guarantees

Both results are length bounds in this library's two-party, static-corruption, pull-based word-port
UC model. The strict-PPT certificate `hComHybrid0Word_isPPT` (#1212) is in the sibling module
`HCom.ProtocolWord.PPT`. The reply bound depends on the state because handlers return stored lists;
combined with the growth bound it limits replies after a bounded number of activations from a state
of known length.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.BitString Cslib.Probability
open HCom

/-! ### Sampled and polled payload lengths -/

section Support

variable {ι : Type} {E : ι → Type} (I : WordInterface E) {lim : ℕ}

private theorem length_of_mem_lowerWith_uniformBits {w : ℕ} {r : List Bool}
    (h : r ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (ProbOracleComp.sample (uniformBits w)))) :
    r.length = w := by
  rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample, eval_uniformBits] at h
  exact length_of_mem_support_uniformList h

end Support

section Poll

variable (I : WordInterface StringOTDynSpec) {lim R : ℕ}

private theorem poll_ready_bound
    (hR : ∀ q u, u.length ≤ lim → ∀ m, I.decodeReply q u = some (.delivered m) → m.length ≤ R) :
    ∀ {k : ℕ} {qs : List (List Bool)},
      .ready qs ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (pollStringOTLoop k)) →
        qs.length ≤ k ∧ ∀ m ∈ qs, m.length ≤ R
  | 0, qs, h => by
    cases WordInterface.eq_of_mem_lowerWith_pure h
    simp
  | k + 1, qs, h => by
    obtain ⟨acc, hacc, h⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    obtain ⟨o, ho, h⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
    obtain ⟨u, hu, hdec⟩ := I.exists_word_of_mem_support_lowerWith_query lim _ ho
    have heq := WordInterface.eq_of_mem_lowerWith_pure h
    rcases acc with acc | _ | _ <;> rcases o with _ | m | _ <;>
      simp only [reduceCtorEq, StringOTPollResult.ready.injEq] at heq
    obtain ⟨hlen, hmem⟩ := poll_ready_bound hR hacc
    subst heq
    refine ⟨by simpa using hlen, fun m' hm' => ?_⟩
    rcases List.mem_append.mp hm' with h' | h'
    · exact hmem m' h'
    · cases List.mem_singleton.mp h'
      exact hR _ u hu _ hdec

end Poll

/-! ### Encoded state length -/

private theorem length_encBool (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

private theorem length_encHComHybridWordState (s : HComHybridWordState) :
    (encHComHybridWordState s).length =
      4 * (encList (encProd encNat encBool) s.sender.bits).length +
      4 * (encList (encProd (encList encNat) encBool) s.sender.opened).length +
      4 * (encSilentOption (encProd encBits (encList encBits)) s.sender.setup).length +
      4 * (encSilentOption encSetupResp s.sender.setupResp).length +
      4 * (encList (encProd encNat encBool) s.sender.sentD).length +
      2 * (encList (encProd (encList encNat) (encProd encBool encBits)) s.sender.sentOpen).length +
      2 * (encSilentOption encBits s.receiver.delta).length +
      2 * (encSilentOption (encProd (encList encBits) (encList encBits)) s.receiver.chal).length +
      2 * (encList (encProd encNat encBool) s.receiver.recvD).length +
      2 * (encList (encProd (encList encNat) encBool) s.receiver.recvOpen).length + 19 := by
  enc_len [encHComHybridWordState_apply, encHComHybridWordStateFields, encHComSenderWordState_apply,
    encHComSenderWordStateFields, encHComReceiverWordState_apply, encHComReceiverWordStateFields,
    length_encBool]

private theorem length_encList_cons_prod {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (a : α) (b : β) (l : List (α × β)) :
    (encList (encProd eA eB) ((a, b) :: l)).length =
      (encList (encProd eA eB) l).length + 4 * (eA a).length + 2 * (eB b).length + 3 := by
  enc_len [encList_cons]

/-! ### Growth of the deterministic transitions -/

section Steps

variable (c κ : ℕ) (C : Finset (Fin 2)) (s : HComHybridWordState)

private theorem growth_stepParty (i : Fin 2) (x : HComInput) :
    (encHComHybridWordState (s.stepParty c C i x).2).length ≤
      (encHComHybridWordState s).length + 16 * (hcomPartyPort.query (i, x)).length + 20 := by
  have h0 : (encHComHybridWordState s).length ≤ _ + 16 * (hcomPartyPort.query (i, x)).length + 20 :=
    Nat.le_add_right_of_le (Nat.le_add_right _ _)
  dsimp only [HComHybridWordState.stepParty, HComSenderWordState.stepInput]
  repeat' split_ifs
  all_goals first | with_reducible exact h0 | rcases x with ⟨id, b⟩ | ⟨ids⟩ | _ | _
  all_goals dsimp only
  all_goals first | with_reducible exact h0 | split_ifs
  all_goals try with_reducible exact h0
  · have hq := length_encNat_commit_le_hcomPartyPort i id b
    simp only [length_encHComHybridWordState, length_encList_cons_prod, length_encBool]
    omega
  · have hq := length_encList_openLin_le_hcomPartyPort i ids
    simp only [length_encHComHybridWordState, length_encList_cons_prod, length_encBool]
    omega

private theorem growth_netSendSetupResponse (es : List (List Bool)) :
    (encHComHybridWordState (s.netSendSetupResponse c κ C es).2).length ≤
      (encHComHybridWordState s).length + 4 * (κ * (8 * κ + 3) + 2) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length (4 * (κ * (8 * κ + 3) + 2))
  dsimp only [HComHybridWordState.netSendSetupResponse]
  rcases hs : s.sender.setup with _ | ⟨r, m0s⟩ <;> dsimp only <;> repeat' split
  all_goals dsimp only
  all_goals first
    | with_reducible exact h0
    | have h := length_encSetupResp_mkSetupResp_le c κ r m0s es
      rw [length_encHComHybridWordState, length_encHComHybridWordState]
      dsimp only
      enc_len [hs]

private theorem growth_netVerifySetup (resp : SetupResp) :
    (encHComHybridWordState (s.netVerifySetup c κ C resp).2).length ≤
      (encHComHybridWordState s).length := by
  dsimp only [HComHybridWordState.netVerifySetup]
  repeat' split
  all_goals simp only [length_encHComHybridWordState, le_refl]

private theorem growth_netSendCommit (id : ℕ) :
    (encHComHybridWordState (s.netSendCommit C id).2).length ≤
      (encHComHybridWordState s).length + (16 * (encNat id).length + 20) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length (16 * (encNat id).length + 20)
  dsimp only [HComHybridWordState.netSendCommit]
  repeat' split
  all_goals first
    | with_reducible exact h0
    | simp only [length_encHComHybridWordState, length_encList_cons_prod, length_encBool]
      omega

private theorem growth_netRecvCommit (id : ℕ) (d : Bool) :
    (encHComHybridWordState (s.netRecvCommit c C id d).2).length ≤
      (encHComHybridWordState s).length + (8 * (encNat id).length + 10) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length (8 * (encNat id).length + 10)
  dsimp only [HComHybridWordState.netRecvCommit]
  repeat' split
  all_goals first
    | with_reducible exact h0
    | simp only [length_encHComHybridWordState, length_encList_cons_prod, length_encBool]
      omega

private theorem growth_netSendOpen (ids : List ℕ) :
    (encHComHybridWordState (s.netSendOpen κ C ids).2).length ≤
      (encHComHybridWordState s).length +
        (8 * (encList encNat ids).length + 16 * κ + 18) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length
    (8 * (encList encNat ids).length + 16 * κ + 18)
  have ht (m0s : List (List Bool)) : (mkOpenTag κ m0s ids).length = 4 * κ := by simp [mkOpenTag]
  dsimp only [HComHybridWordState.netSendOpen]
  repeat' split
  all_goals first
    | with_reducible exact h0
    | enc_len [length_encHComHybridWordState, length_encList_cons_prod, length_encBool, ht]

private theorem growth_netRecvOpen (ids : List ℕ) (y : Bool) (tag : List Bool) :
    (encHComHybridWordState (s.netRecvOpen κ C ids y tag).2).length ≤
      (encHComHybridWordState s).length + (8 * (encList encNat ids).length + 10) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length
    (8 * (encList encNat ids).length + 10)
  dsimp only [HComHybridWordState.netRecvOpen]
  repeat' split
  all_goals first
    | with_reducible exact h0
    | simp only [length_encHComHybridWordState, length_encList_cons_prod, length_encBool]
      omega

end Steps

/-! ### Growth of the sampling and polling handlers -/

section Lowered

variable (I : WordInterface StringOTDynSpec) {lim R : ℕ} (c κ : ℕ) (C : Finset (Fin 2))
  (s : HComHybridWordState) {y : HComNetR × HComHybridWordState}

private theorem growth_netStartCommitterSetup
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netStartCommitterSetup c κ C))) :
    (encHComHybridWordState y.2).length ≤
      (encHComHybridWordState s).length + (4 * ((4 * κ + 1) * (2 * (c + κ) + 1)) + 4) := by
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · cases WordInterface.eq_of_mem_lowerWith_pure hy
    exact Nat.le_add_right _ _
  · obtain ⟨r, hr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨m0s, hm, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    cases WordInterface.eq_of_mem_lowerWith_pure hy
    have hr' := length_of_mem_lowerWith_uniformBits I hr
    rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at hm
    have hm' : _ ≤ 4 * κ * _ := length_encList_of_mem_replicate_uniformBits hm
    rw [length_encHComHybridWordState, length_encHComHybridWordState, Nat.succ_mul (4 * κ)]
    dsimp only
    enc_len [hr', hm']

private theorem growth_netStartVerifierSetup
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netStartVerifierSetup κ C))) :
    (encHComHybridWordState y.2).length ≤ (encHComHybridWordState s).length + (8 * κ + 2) := by
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · cases WordInterface.eq_of_mem_lowerWith_pure hy
    exact Nat.le_add_right _ _
  · obtain ⟨delta, hd, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    cases WordInterface.eq_of_mem_lowerWith_pure hy
    have hd' : delta.length = 4 * κ := length_of_mem_lowerWith_uniformBits I hd
    rw [length_encHComHybridWordState, length_encHComHybridWordState]
    dsimp only
    enc_len [hd']

private theorem growth_netSendSetupChallenge
    (hR : ∀ q u, u.length ≤ lim → ∀ m, I.decodeReply q u = some (.delivered m) → m.length ≤ R)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netSendSetupChallenge c κ C))) :
    (encHComHybridWordState y.2).length ≤ (encHComHybridWordState s).length +
      (4 * (4 * κ * (2 * R + 1)) + 2 * (κ * (2 * c + 1)) + 4) := by
  have h0 := Nat.le_add_right (encHComHybridWordState s).length
    (4 * (4 * κ * (2 * R + 1)) + 2 * (κ * (2 * c + 1)) + 4)
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ h0
  · cases hc : s.receiver.chal <;> simp only [hc] at hy
    case some => exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ h0
    rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
    · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ h0
    · obtain ⟨res, hres, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      cases res with
      | ready qs =>
        obtain ⟨es, he, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        cases WordInterface.eq_of_mem_lowerWith_pure hy
        obtain ⟨hlen, hmem⟩ := poll_ready_bound I hR hres
        have hq' : _ ≤ 4 * κ * _ := length_encList_le_mul encBits hlen hmem
        rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample] at he
        have he' := length_encList_of_mem_replicate_uniformBits he
        enc_len [length_encHComHybridWordState, hc, hq', he']
      | aborted =>
        cases WordInterface.eq_of_mem_lowerWith_pure hy
        simp only [length_encHComHybridWordState, hc, le_add_iff_nonneg_right, zero_le]
      | pending => exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ h0

end Lowered

/-! ### Single-activation state growth -/

private theorem mul_le_budget {κ N a b i j : ℕ} (ha : a ≤ i * (κ + 1)) (hb : b ≤ j * N) :
    a * b ≤ i * j * ((κ + 1) * N) :=
  (Nat.mul_le_mul ha hb).trans (by rw [Nat.mul_mul_mul_comm])

private theorem growth_netHandle (I : WordInterface StringOTDynSpec) {lim R : ℕ} (c κ : ℕ)
    (C : Finset (Fin 2))
    (hR : ∀ q u, u.length ≤ lim → ∀ m, I.decodeReply q u = some (.delivered m) → m.length ≤ R)
    (nq : HComNetQ) (s : HComHybridWordState) {y : HComNetR × HComHybridWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (s.netHandle c κ C nq))) :
    (encHComHybridWordState y.2).length ≤
      (encHComHybridWordState s).length + 16 * (hComNetPort.query nq).length +
        64 * ((κ + 1) * (c + κ + R + 1)) := by
  have hB : κ + 1 ≤ (κ + 1) * (c + κ + R + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases nq with _ | _ | _ | es | r | id | ⟨id, m⟩ | ids | ⟨ids, b, ok⟩
  · have hm : (4 * κ + 1) * (2 * (c + κ) + 1) ≤ 4 * 2 * ((κ + 1) * (c + κ + R + 1)) :=
      mul_le_budget (by omega) (by omega)
    exact (growth_netStartCommitterSetup I c κ C s hy).trans (by omega)
  · exact (growth_netStartVerifierSetup I κ C s hy).trans (by omega)
  · have hq : 4 * κ * (2 * R + 1) ≤ 4 * 2 * ((κ + 1) * (c + κ + R + 1)) :=
      mul_le_budget (by omega) (by omega)
    have he : κ * (2 * c + 1) ≤ 1 * 2 * ((κ + 1) * (c + κ + R + 1)) :=
      mul_le_budget (by omega) (by omega)
    exact (growth_netSendSetupChallenge I c κ C s hR hy).trans (by omega)
  all_goals cases WordInterface.eq_of_mem_lowerWith_pure hy
  · have hm : κ * (8 * κ + 3) ≤ 1 * 8 * ((κ + 1) * (c + κ + R + 1)) :=
      mul_le_budget (by omega) (by omega)
    exact (growth_netSendSetupResponse c κ C s es).trans (by omega)
  · exact (growth_netVerifySetup c κ C s r).trans (by omega)
  · have hq := length_sendCommit_le_hComNetPort id
    exact (growth_netSendCommit C s id).trans (by omega)
  · have hq := length_recvCommit_le_hComNetPort id m
    exact (growth_netRecvCommit c C s id m).trans (by omega)
  · have hq := length_sendOpen_le_hComNetPort ids
    exact (growth_netSendOpen κ C s ids).trans (by omega)
  · have hq := length_recvOpen_le_hComNetPort ids b ok
    exact (growth_netRecvOpen κ C s ids b ok).trans (by omega)

/-! ### Encoded reply length -/

private theorem reply_ack_le (s : HComHybridWordState) :
    (encHComNetR .ack).length ≤ (encHComHybridWordState s).length := by
  rw [length_encHComHybridWordState, show (encHComNetR .ack).length = 4 from rfl]
  omega

private theorem reply_noChallenge_le (s : HComHybridWordState) :
    (encHComNetR (.challenge none)).length ≤ (encHComHybridWordState s).length := by
  rw [length_encHComHybridWordState, show (encHComNetR (.challenge none)).length = 1 from rfl]
  omega

private theorem reply_challenge_le (s : HComHybridWordState) {qs es : List (List Bool)}
    (h : s.receiver.chal = some (qs, es)) :
    (encHComNetR (.challenge (some es))).length ≤ (encHComHybridWordState s).length := by
  rw [encHComNetR_apply]
  enc_len [encHComNetR_toSum, length_encHComHybridWordState, h]

section Replies

variable (I : WordInterface StringOTDynSpec) {lim : ℕ} (c κ : ℕ) (C : Finset (Fin 2))
  (s : HComHybridWordState) {y : HComNetR × HComHybridWordState}

private theorem reply_netStartCommitterSetup
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netStartCommitterSetup c κ C))) :
    (encHComNetR y.1).length ≤ (encHComHybridWordState y.2).length := by
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_ack_le _
  · obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_ack_le _

private theorem reply_netStartVerifierSetup
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netStartVerifierSetup κ C))) :
    (encHComNetR y.1).length ≤ (encHComHybridWordState y.2).length := by
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_ack_le _
  · obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    obtain ⟨_, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
    exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_ack_le _

private theorem reply_netSendSetupChallenge
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (s.netSendSetupChallenge c κ C))) :
    (encHComNetR y.1).length ≤ (encHComHybridWordState y.2).length := by
  rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_noChallenge_le _
  · cases hc : s.receiver.chal <;> simp only [hc] at hy
    case some => exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_challenge_le _ hc
    rcases WordInterface.mem_lowerWith_ite hy with ⟨_, hy⟩ | ⟨_, hy⟩
    · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_noChallenge_le _
    · obtain ⟨res, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      cases res with
      | ready qs =>
        obtain ⟨es, -, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
        exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_challenge_le _ rfl
      | aborted | pending =>
        exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ reply_noChallenge_le _

private theorem reply_netHandle (nq : HComNetQ)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (s.netHandle c κ C nq))) :
    (encHComNetR y.1).length ≤ (encHComHybridWordState y.2).length := by
  rcases nq with _ | _ | _ | es | r | id | ⟨id, m⟩ | ids | ⟨ids, b, ok⟩
  · exact reply_netStartCommitterSetup I c κ C s hy
  · exact reply_netStartVerifierSetup I κ C s hy
  · exact reply_netSendSetupChallenge I c κ C s hy
  all_goals cases WordInterface.eq_of_mem_lowerWith_pure hy
  all_goals dsimp only [HComHybridWordState.netSendSetupResponse,
    HComHybridWordState.netVerifySetup, HComHybridWordState.netSendCommit,
    HComHybridWordState.netRecvCommit, HComHybridWordState.netSendOpen,
    HComHybridWordState.netRecvOpen]
  all_goals repeat' split
  all_goals first
    | exact reply_ack_le _
    | rw [encHComNetR_apply]
      try
        have hm := length_enc_of_lookup_eq_some (encList encNat) (encProd encBool encBits) ‹_›
        rw [Cslib.Encoding.length_encProd, length_encBool, encBits_apply] at hm
      enc_len [encHComNetR_toSum, length_encHComHybridWordState, length_encBool, *]

private theorem reply_stepParty (i : Fin 2) (x : HComInput) :
    (hcomPartyPort.reply (s.stepParty c C i x).1).length ≤
      2 * (hcomPartyPort.query (i, x)).length + 4 := by
  have h0 : (hcomPartyPort.reply none).length ≤ 2 * (hcomPartyPort.query (i, x)).length + 4 :=
    Nat.zero_le _
  change (encSilentOption encHComOutput _).length ≤
    2 * (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length + 4
  dsimp only [HComHybridWordState.stepParty, HComReceiverWordState.poll]
  repeat' split
  all_goals enc_len [encHComInput_apply, encHComInput_toSum, encHComOutput_apply,
    encHComOutput_toSum, length_encBool, show (encUnit ()).length = 0 from rfl]

end Replies

/-- **Single-activation state growth:** from every word state `s`, reachable or not, each possible
outcome of one activation of `hComHybrid0Word cap` on query `q` lengthens the encoded state by at
most `16 * |q| + 64 * (κ + 1) * (cap κ + κ + R + 1)` bits. The `fotFixedLen` calls are lowered over
an arbitrary word interface `I` with replies read up to `lim` bits, and `R` bounds every string
delivered by such a reply. -/
theorem length_hComHybrid0Word_handle_le (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (I : WordInterface StringOTDynSpec) {lim R : ℕ}
    (hR : ∀ q u, u.length ≤ lim → ∀ m, I.decodeReply q u = some (.delivered m) → m.length ≤ R)
    (q : (Fin 2 × HComInput) ⊕ HComNetQ) (s : HComHybridWordState)
    {y : protocolSpec 2 HComInput HComOutput HComNetQ HComNetR q × HComHybridWordState}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (((hComHybrid0Word cap κ C).handle q).run s))) :
    (encHComHybridWordState y.2).length ≤ (encHComHybridWordState s).length +
      16 * ((WordInterface.protocol hcomPartyPort hComNetPort).request q).length +
        64 * ((κ + 1) * (cap κ + κ + R + 1)) := by
  rcases q with ⟨i, x⟩ | nq
  · cases WordInterface.eq_of_mem_lowerWith_pure hy
    refine (growth_stepParty (cap κ) C s i x).trans (Nat.add_le_add_left ?_ _)
    exact (show 20 ≤ 64 * 1 by omega).trans
      (Nat.mul_le_mul_left 64 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  · exact growth_netHandle I (cap κ) κ C hR nq s hy

/-- **Encoded reply length:** every reply of one activation of `hComHybrid0Word cap` on query `q`
encodes in at most `2 * |q| + 4` bits more than the updated state. The state length enters because
handlers return stored lists. -/
theorem length_hComHybrid0Word_reply_le (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (I : WordInterface StringOTDynSpec) {lim : ℕ}
    (q : (Fin 2 × HComInput) ⊕ HComNetQ) (s : HComHybridWordState)
    {y : protocolSpec 2 HComInput HComOutput HComNetQ HComNetR q × HComHybridWordState}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith I lim (((hComHybrid0Word cap κ C).handle q).run s))) :
    ((WordInterface.protocol hcomPartyPort hComNetPort).reply q y.1).length ≤
      (encHComHybridWordState y.2).length +
        2 * ((WordInterface.protocol hcomPartyPort hComNetPort).request q).length + 4 := by
  rcases q with ⟨i, x⟩ | nq
  · cases WordInterface.eq_of_mem_lowerWith_pure hy
    exact (reply_stepParty (cap κ) C s i x).trans (Nat.add_le_add_right (Nat.le_add_left _ _) 4)
  · exact (reply_netHandle I (cap κ) κ C s nq hy).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Cslib.Crypto.Protocols.UC

end

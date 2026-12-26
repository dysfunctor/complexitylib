/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Exact UC Execution Equivalence for `authGMWSimWord`

Proves that `authGMWSimWord n cap` (`AuthGMWSimWordState.Core`) induces the exact same UC execution
distribution as `authGMWSim n cap` (`AuthGMWMultiParty.AuthGMWSim`, #1212) against both
`fAuthGMW n cap` and `fAuthGMWWord n cap`, for every party count `n : ℕ` (including `n = 0` and
`n = 1`), capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter
`κ`, and auxiliary input `z`.

## Proof strategy

The combined ideal execution state `(sW, sF) : AuthGMWSimWordState n × AuthGMWState n` maintains
the invariant `PairWF sW.hm ∧ sF.cap = cap κ`: `PairWF sW.hm` preserves prepaid framing credits so
`simPairBackdoorWord` simulates `AuthGMWSim.simPairBackdoor` in law, and `sF.cap = cap κ` ensures
`wireVote i br = true` on `.startWire i w op` forces `op.inBounds (cap κ) = true`. Every activation
commutes with `(sW, sF) ↦ (sW.toSimState (cap κ), sF)` on invariant states, so
`ProbOracleComp.runWith_map_fst_of_invariant` yields `eval_exec_authGMWSimWord_eq`, and composing
with `eval_exec_fAuthGMWWord_eq` yields `eval_exec_fAuthGMWWord_authGMWSimWord_eq`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMWSimWord_eq`: exact UC execution equivalence between
  `(fAuthGMW n cap, authGMWSimWord n cap)` and `(fAuthGMW n cap, authGMWSim n cap)` for every `n`.
* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMWWord_authGMWSimWord_eq`: exact UC execution
  equivalence between `(fAuthGMWWord n cap, authGMWSimWord n cap)` and
  `(fAuthGMW n cap, authGMWSim n cap)` for every `n`.

## Scope and guarantees

All results hold in this library's fixed-`n`, static-corruption, pull-based UC execution model
(`Execution.lean`, `HetMultiSession.lean`). No uniform strict-PPT certificate and no equivalence
with interactive Turing machine UC [Canetti2020] is claimed here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open AuthGMWSim (IdealNetSpec edgeParty edgeCorrupt roleShare pivot? isPivot isPad1MulId
  wireVote openVote qIdealParty qIdealBack forCorrupt)
open AuthGMWWordState (HybridState PartyState wireOpAsInput wireOpAsAnd localShareWord
  syncSlotReady syncLocalBit allSyncVerified allSacVerified allOpenStarted
  toPartyState_cons_wireCmd toPartyState_cons_started toPartyState_cons_share
  toPartyState_cons_locAnd toPartyState_finishAnd toPartyState_cons_sacMask
  toPartyState_cons_sacProd toPartyState_cons_sacCoin toPartyState_cons_sacCoinOpened
  toPartyState_cons_sacDOpen toPartyState_cons_sacVOpen toPartyState_cons_sacVerified
  toPartyState_cons_syncMask toPartyState_cons_syncVerified toPartyState_cons_openStarted
  toPartyState_cons_openSent toPartyState_cons_opened toHybridState_updParty_eq
  toHybridState_updShare toHybridState_updSyncCh toHybridState_updSyncResp
  toHybridState_updOpenReady toHybridState_setReadyAll toHybridState_setAbortAll
  syncSlotReady_eq syncLocalBit_eq match_wireOpAsAnd_eq match_wireOpAsAnd_any_eq)

namespace AuthGMWSimWordState

/-! ### Initial state and control-flow combinators -/

/-- `AuthGMWSimWordState.init` projects to `AuthGMWSim.initState`. -/
theorem toSimState_init (n κ c : ℕ) (C : Finset (Fin n)) :
    (init n κ c C).toSimState c = AuthGMWSim.initState n κ c C :=
  AuthGMWSimState.ext rfl rfl
    (funext fun e => HComMulWordState.toHComMulState_init _ (edgeCorrupt C e)) rfl rfl rfl

/-- `AuthGMWSimWordState.init` satisfies `PairWF`. -/
theorem pairWF_init (n κ c : ℕ) (C : Finset (Fin n)) : PairWF (init n κ c C).hm :=
  fun e => HComMulWordState.wf_init _ (edgeCorrupt C e)

private abbrev pureSim {n : ℕ} (c : ℕ) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n) :=
  pure (s.toSimState c)

private abbrev pureAck {n : ℕ} (c : ℕ) (s : AuthGMWSimWordState n) :
    ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimState n) :=
  pure (.ack, s.toSimState c)

private theorem sim_map_pure {n c : ℕ} (s : AuthGMWSimWordState n) :
    toSimState c <$> (pure s : ProbOracleComp (IdealNetSpec n) _) = pure (s.toSimState c) :=
  map_pure _ _

private theorem net_map_pure {n c : ℕ} (r : AuthGMWNetR) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> (pure (r, s) : ProbOracleComp (IdealNetSpec n) _) =
      pure (r, s.toSimState c) :=
  map_pure _ _

private theorem map_ack_lift {n c : ℕ}
    {pW : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)} (h : toSimState c <$> pW = pA) :
    Prod.map id (toSimState c) <$> ((fun s' => (AuthGMWNetR.ack, s')) <$> pW) =
      (fun s' => (AuthGMWNetR.ack, s')) <$> pA := by
  rw [← h, Functor.map_map, Functor.map_map]
  rfl

private theorem map_ack_ite {n c : ℕ} {P : Prop} [Decidable P] (s : AuthGMWSimWordState n)
    {pW : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)} (h : toSimState c <$> pW = pA) :
    Prod.map id (toSimState c) <$>
        (if P then pure (AuthGMWNetR.ack, s) else (fun s' => (AuthGMWNetR.ack, s')) <$> pW) =
      if P then pure (AuthGMWNetR.ack, s.toSimState c)
      else (fun s' => (AuthGMWNetR.ack, s')) <$> pA :=
  (apply_ite _ _ _ _).trans (if_congr Iff.rfl (net_map_pure .ack s) (map_ack_lift h))

private theorem map_pure_ite {n c : ℕ} {P : Prop} [Decidable P] (s : AuthGMWSimWordState n)
    {sW : AuthGMWSimWordState n} {pA : ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n)}
    (h : pure (sW.toSimState c) = pA) :
    Prod.map id (toSimState c) <$>
        (pure (AuthGMWNetR.ack, if P then s else sW) : ProbOracleComp (IdealNetSpec n) _) =
      if P then pure (AuthGMWNetR.ack, s.toSimState c)
      else (fun s' => (AuthGMWNetR.ack, s')) <$> pA :=
  (net_map_pure .ack _).trans
    ((apply_ite (pureAck c) _ _ _).trans (if_congr Iff.rfl rfl (by rw [← h, map_pure])))

/-! ### Shadow `MultiHComWordState` and `HComMulWordState` commutation -/

private theorem mhReplyWord_eq {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (x : MultiHComInput n) :
    mhReplyWord mh i x = AuthGMWSim.mhReply (mh.toMultiHComState n) i x :=
  congrArg Prod.fst (mh.stepInput_toMultiHComState i x)

private theorem toMultiHComState_mhCommitWord {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (id : ℕ) (b : Bool) :
    (mhCommitWord mh i id b).toMultiHComState n =
      AuthGMWSim.mhCommit (mh.toMultiHComState n) i id b :=
  congrArg Prod.snd (mh.stepInput_toMultiHComState i (.commit id b))

private theorem toMultiHComState_mhCommitCrossAllWord {n : ℕ} (κ w : ℕ) (i : Fin n)
    (cross : Fin n → Bool) (mh : MultiHComWordState) :
    (mhCommitCrossAllWord κ w i cross mh).toMultiHComState n =
      AuthGMWSim.mhCommitCrossAll κ w i cross (mh.toMultiHComState n) := by
  refine (List.foldl_hom (MultiHComWordState.toMultiHComState n) fun acc j => ?_).symm
  split_ifs
  · rw [toMultiHComState_mhCommitWord]
  · rfl

private theorem toHComMulState_hmStepWord (role : Fin 2) (x : HComMulInput)
    (s : HComMulWordState) :
    (hmStepWord role x s).toHComMulState = AuthGMWSim.hmStep role x s.toHComMulState :=
  congrArg Prod.snd (HComMulWordState.stepInput_toHComMulState role x s)

private theorem pairReplyWord_eq {n : ℕ} (hm : PairMapWord n) {i j : Fin n} (hne : i ≠ j)
    (x : HComMulInput) :
    pairReplyWord hm i j x = AuthGMWSim.pairReply (toPairMap hm) i j hne x := by
  dsimp only [pairReplyWord, findPair?, AuthGMWSim.pairReply, toPairMap]
  rw [dite_eq_left hne]
  exact congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState (pairRoleOf i j) x _)

private theorem pairMulShareWord_eq {n : ℕ} (hm : PairMapWord n) {i j : Fin n} (hne : i ≠ j)
    (mId : ℕ) :
    pairMulShareWord hm i j mId = AuthGMWSim.pairMulShare (toPairMap hm) i j hne mId := by
  dsimp only [pairMulShareWord, findPair?, AuthGMWSim.pairMulShare, toPairMap]
  rw [dite_eq_left hne]
  rfl

private theorem toPairMap_update {n : ℕ} (hm : PairMapWord n) (e : Fin (pairCount n))
    (st : HComMulWordState) :
    toPairMap (Function.update hm e st) = Function.update (toPairMap hm) e st.toHComMulState :=
  Function.comp_update HComMulWordState.toHComMulState hm e st

private theorem toPairMap_updPairWord {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    {gW : Fin 2 → HComMulWordState → HComMulWordState} {gA : Fin 2 → HComMulState → HComMulState}
    (hg : ∀ role s, (gW role s).toHComMulState = gA role s.toHComMulState) (hm : PairMapWord n) :
    toPairMap (updPairWord i j gW hm) = AuthGMWSim.updPair i j hne gA (toPairMap hm) := by
  dsimp only [updPairWord, findPair?, AuthGMWSim.updPair]
  rw [dite_eq_left hne, toPairMap_update, hg]
  rfl

private theorem toPairMap_applyPairPeersWord {n : ℕ} (i : Fin n)
    {gW : Fin 2 → Fin n → HComMulWordState → HComMulWordState}
    {gA : Fin 2 → Fin n → HComMulState → HComMulState}
    (hg : ∀ role peer s, (gW role peer s).toHComMulState = gA role peer s.toHComMulState)
    (hm : PairMapWord n) :
    toPairMap (applyPairPeersWord i gW hm) = AuthGMWSim.applyPairPeers i gA (toPairMap hm) := by
  funext e
  dsimp only [toPairMap, applyPairPeersWord, AuthGMWSim.applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => rfl
  | some role => exact hg role _ (hm e)

/-! ### Pure collectors, readiness predicates, and corrupt-error commutation -/

private theorem foldl_peers_eq {n : ℕ} {α : Type} (i : Fin n) (fW : α → Fin n → α)
    (fA : α → (j : Fin n) → i ≠ j → α) (hf : ∀ a j (h : i ≠ j), fW a j = fA a j h) (init : α) :
    (List.finRange n).foldl (fun a j => if i ≠ j then fW a j else a) init =
      (List.finRange n).foldl (fun a j => if h : i ≠ j then fA a j h else a) init := by
  refine congrArg (fun f => (List.finRange n).foldl f init) (funext fun a => funext fun j => ?_)
  by_cases h : i ≠ j
  · rw [ite_eq_left h, dite_eq_left h, hf a j h]
  · rw [ite_eq_right h, dite_eq_right h]

private theorem foldOptXorPeersWord_eq {n : ℕ} (i : Fin n) (fW : Fin n → Option Bool)
    (fA : (j : Fin n) → i ≠ j → Option Bool) (hf : ∀ j (h : i ≠ j), fW j = fA j h) :
    foldOptXorPeersWord i fW = AuthGMWSim.foldOptXorPeers i fA :=
  foldl_peers_eq i _ _ (fun acc j h => by
    rw [hf j h]
    cases acc <;> cases fA j h <;> rfl) _

private theorem allPeersWord_eq {n : ℕ} (i : Fin n) (pW : Fin n → Bool)
    (pA : (j : Fin n) → i ≠ j → Bool) (hp : ∀ j (h : i ≠ j), pW j = pA j h) :
    allPeersWord i pW = AuthGMWSim.allPeers i pA :=
  foldl_peers_eq i _ _ (fun _ j h => by rw [hp j h]) true

private theorem collectPeerMHOpenWord_eq {n : ℕ} (mh : MultiHComWordState) (i : Fin n)
    (ids : List ℕ) :
    collectPeerMHOpenWord mh i ids = AuthGMWSim.collectPeerMHOpen (mh.toMultiHComState n) i ids :=
  foldOptXorPeersWord_eq i _ _ fun j _ => by rw [mhReplyWord_eq]

private theorem collectPeerMulWord_eq {n : ℕ} (hm : PairMapWord n) (i : Fin n) (mId : ℕ) :
    collectPeerMulWord hm i mId = AuthGMWSim.collectPeerMul (toPairMap hm) i mId :=
  foldOptXorPeersWord_eq i _ _ fun j h => by rw [pairReplyWord_eq hm h]

private theorem collectPeerMulPairXorWord_eq {n : ℕ} (hm : PairMapWord n) (i : Fin n)
    (m1 m2 : ℕ) :
    collectPeerMulPairXorWord hm i m1 m2 =
      AuthGMWSim.collectPeerMulPairXor (toPairMap hm) i m1 m2 :=
  foldOptXorPeersWord_eq i _ _ fun j h => by
    rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m1)) <;>
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m2)) <;>
      rfl

private theorem collectPeerCrossWord_eq {n : ℕ} (hm : PairMapWord n) (i : Fin n) (m1 m2 : ℕ) :
    collectPeerCrossWord hm i m1 m2 = AuthGMWSim.collectPeerCross (toPairMap hm) i m1 m2 :=
  foldl_peers_eq i _ _ (fun _ j h => by
    rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m1)) <;>
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) i j h (.queryMul m2)) <;>
      rfl) (true, fun _ => false)

private theorem collectPeerOpenWord_eq {n : ℕ} (κ w : ℕ) (hm : PairMapWord n) (r : Fin n) :
    collectPeerOpenWord κ w hm r = AuthGMWSim.collectPeerOpen κ w (toPairMap hm) r :=
  foldOptXorPeersWord_eq r _ _ fun j h => by
    dsimp only
    rw [pairReplyWord_eq hm h, pairReplyWord_eq hm h]
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap hm) r j h _) <;>
      cases authGMWExtractPairOpened _ (AuthGMWSim.pairReply (toPairMap hm) r j h _) <;> rfl

private theorem sacCommitCoinOkWord_eq {n c : ℕ} (κ w t : ℕ) (i : Fin n) (p : PartyState n)
    (mh : MultiHComWordState) :
    sacCommitCoinOkWord κ w t i p mh =
      AuthGMWSim.sacCommitCoinOk κ w t i (p.toPartyState c) (mh.toMultiHComState n) :=
  allPeersWord_eq i _ _ fun _ _ => by
    simp only [mhReplyWord_eq]
    rfl

private theorem sacOpenCoinOkWord_eq {n : ℕ} (κ w t : ℕ) (i : Fin n) (mh : MultiHComWordState) :
    sacOpenCoinOkWord κ w t i mh = AuthGMWSim.sacOpenCoinOk κ w t i (mh.toMultiHComState n) :=
  allPeersWord_eq i _ _ fun _ _ => by
    dsimp only
    rw [mhReplyWord_eq]

private theorem canFinalizeWord_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (st : HybridState n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    canFinalizeWord κ c C st mh hm w op =
      AuthGMWSim.canFinalizePure κ c C (st.toHybridState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := by
  have hsac : ∀ p : PartyState n,
      (if (wireOpAsAnd (some op)).isSome then allSacVerified κ p w else true) =
        (match op with
          | .gate (.and _ _) => authGMWAllSacVerified κ (p.toPartyState c) w
          | _ => true) := fun _ => by rcases op with _ | (_ | _ | _ | _) <;> rfl
  have hchk : ∀ {i j : Fin n} (hne : i ≠ j) (p : PartyState n), checkPeerWireWord κ i j p mh hm w op
      = AuthGMWSim.checkPeerWirePure κ i j hne (p.toPartyState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := fun hne p => by
    dsimp only [checkPeerWireWord, AuthGMWSim.checkPeerWirePure]
    rcases op with _ | (_ | _ | _ | _) <;>
      simp only [wireOpAsInput, wireOpAsAnd, mhReplyWord_eq, pairReplyWord_eq hm hne] <;> rfl
  have hp : ∀ i (p : PartyState n), partyCanFinalizeWord κ c C i p mh hm w op =
      AuthGMWSim.partyCanFinalizePure κ c C i (p.toPartyState c) (mh.toMultiHComState n)
        (toPairMap hm) w op := fun i p => by
    dsimp only [partyCanFinalizeWord, AuthGMWSim.partyCanFinalizePure]
    rw [hsac p, allPeersWord_eq i _ _ fun j h => hchk h p]
    rfl
  dsimp only [canFinalizeWord, AuthGMWSim.canFinalizePure]
  simp only [hp]
  rfl

private theorem syncChalReadyWord_eq {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) (mh : MultiHComWordState) (hm : PairMapWord n) :
    syncChalReadyWord κ sk mh hm =
      AuthGMWSim.syncChalReady κ sk hne (mh.toMultiHComState n) (toPairMap hm) := by
  simp only [syncChalReadyWord, AuthGMWSim.syncChalReady, mhReplyWord_eq, pairReplyWord_eq hm hne]

private theorem syncVerReadyWord_eq {n : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) (ch z : Bool) (mh : MultiHComWordState) (hm : PairMapWord n) :
    syncVerReadyWord κ sk ch z mh hm =
      AuthGMWSim.syncVerReady κ sk hne ch z (mh.toMultiHComState n) (toPairMap hm) := by
  simp only [syncVerReadyWord, AuthGMWSim.syncVerReady, mhReplyWord_eq, pairReplyWord_eq hm hne]

private theorem pivotSacVValWord_eq {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (mh : MultiHComWordState) (hm : PairMapWord n) (w w₁ w₂ t : ℕ) (e d : Bool) :
    pivotSacVValWord κ C h₀ mh hm w w₁ w₂ t e d =
      AuthGMWSim.pivotSacVVal κ C h₀ (mh.toMultiHComState n) (toPairMap hm) w w₁ w₂ t e d := by
  have hcr : ∀ (x y : Fin n → Bool) m1 m2 k, corruptExpectedCrossWord C x y hm m1 m2 k =
      AuthGMWSim.corruptExpectedCross C x y (toPairMap hm) m1 m2 k := fun x y m1 m2 k => by
    funext j
    dsimp only [corruptExpectedCrossWord, AuthGMWSim.corruptExpectedCross]
    by_cases h : k ≠ j
    · rw [ite_eq_left h, dite_eq_left h, pairMulShareWord_eq hm h, pairMulShareWord_eq hm h]
    · rw [ite_eq_right h, dite_eq_right h]
  simp only [pivotSacVValWord, AuthGMWSim.pivotSacVVal, sacDeltaCWord, sacDeltaZWord,
    AuthGMWSim.sacDeltaC, AuthGMWSim.sacDeltaZ, corruptMulDeltaWord, AuthGMWSim.corruptMulDelta,
    hcr]
  rfl

private theorem corruptWireVoteWord_eq {n : ℕ} (κ : ℕ) (h₀ j : Fin n) (mh : MultiHComWordState)
    (hm : PairMapWord n) (w : ℕ) (op : AuthGMWWireOp n) :
    corruptWireVoteWord κ h₀ j mh hm w op =
      AuthGMWSim.corruptWireVote κ h₀ j (mh.toMultiHComState n) (toPairMap hm) w op := by
  cases op with
  | gate _ => rfl
  | input owner =>
    dsimp only [corruptWireVoteWord, AuthGMWSim.corruptWireVote, extractCorruptInputWord,
      AuthGMWSim.extractCorruptInput]
    by_cases hne : owner ≠ h₀
    · simp only [dite_eq_left hne, pairMulShareWord_eq hm hne]
      rfl
    · simp only [dite_eq_right hne, pairMulShareWord, findPair?]
      rfl

/-! ### Simulated pairwise `HComMulWordState` backdoor: law equivalence and `PairWF` -/

private theorem wf_hmStepWord (role : Fin 2) (x : HComMulInput) (h : HComMulWordState)
    (hh : h.WF) : (hmStepWord role x h).WF :=
  HComMulWordState.wf_stepInput h hh role x

private theorem pairWF_update {n : ℕ} {hm : PairMapWord n} (hwf : PairWF hm)
    (e₀ : Fin (pairCount n)) {st : HComMulWordState} (hst : st.WF) :
    PairWF (Function.update hm e₀ st) := by
  intro e
  by_cases he : e = e₀
  · subst he
    rw [Function.update_self]
    exact hst
  · rw [Function.update_of_ne he]
    exact hwf e

private theorem pairWF_updPairWord {n : ℕ} {hm : PairMapWord n} (hwf : PairWF hm) (i j : Fin n)
    {g : Fin 2 → HComMulWordState → HComMulWordState}
    (hg : ∀ role s, s.WF → (g role s).WF) : PairWF (updPairWord i j g hm) := by
  dsimp only [updPairWord]
  cases findPair? i j with
  | none => exact hwf
  | some e₀ => exact pairWF_update hwf e₀ (hg _ _ (hwf e₀))

private theorem pairWF_applyPairPeersWord {n : ℕ} {hm : PairMapWord n} (hwf : PairWF hm)
    (i : Fin n) {g : Fin 2 → Fin n → HComMulWordState → HComMulWordState}
    (hg : ∀ role peer s, s.WF → (g role peer s).WF) : PairWF (applyPairPeersWord i g hm) := by
  intro e
  dsimp only [applyPairPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact hwf e
  | some role => exact hg role _ _ (hwf e)

private theorem wf_simPairRoutedWord {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) {s : HComMulWordState} (hwf : s.WF)
    {res : RoutedNetR HComMulOutput HComMulBackR × HComMulWordState}
    (hres : res ∈ (simPairRoutedWord κ C e subQ s).eval.support) : res.2.WF := by
  have hcm : ∀ coin mId cs, (simPairComputeMulWith κ C e coin mId cs s).WF := fun coin mId cs => by
    dsimp only [simPairComputeMulWith]
    repeat' (first | exact hwf | split)
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [simPairRoutedWord] at hres
    repeat' (split at hres)
    all_goals
      supp_cases hres
      first | exact hwf | exact HComMulWordState.wf_stepInput s hwf _ x
  · dsimp only [simPairRoutedWord, simPairBackdoorWord] at hres
    cases bq with
    | computeMul mId cs =>
      dsimp only at hres
      split at hres
      · supp_cases hres
        exact hcm _ mId cs
      · supp_cases hres
        exact hcm _ mId cs
    | _ =>
      dsimp only at hres
      supp_cases hres
      exact HComMulWordState.wf_stepBackdoorWith s hwf false _

private theorem eval_simPairBackdoorWord_computeMul_eq {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (mId : ℕ) (cs : Bool) (s : HComMulWordState) :
    (simPairBackdoorWord κ C e (.computeMul mId cs) s).eval =
      unifBool.eval.bind fun v => PMF.pure (.ack, simPairComputeMulWith κ C e v mId cs s) := by
  dsimp only [simPairBackdoorWord]
  by_cases h : (!s.corrupt0 && !s.corrupt1 && !(isPivot C (pair0 e) && isPad1MulId κ mId)) = true
  · simp only [h, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  · have hf : (!s.corrupt0 && !s.corrupt1 && !(isPivot C (pair0 e) && isPad1MulId κ mId)) = false :=
      Bool.eq_false_iff.mpr h
    have hirrel : ∀ v, simPairComputeMulWith κ C e v mId cs s =
        simPairComputeMulWith κ C e false mId cs s := fun v => by
      dsimp only [simPairComputeMulWith]
      rcases hc : (!s.corrupt0 && !s.corrupt1) <;>
        rcases hp : (isPivot C (pair0 e) && isPad1MulId κ mId) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, hirrel, PMF.bind_const]

private theorem eval_simPairBackdoorWord_computeMul {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (mId : ℕ) (cs : Bool) (s : HComMulWordState) :
    (simPairBackdoorWord κ C e (.computeMul mId cs) s).eval.map
        (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairBackdoor κ C e (.computeMul mId cs) s.toHComMulState).eval := by
  rw [eval_simPairBackdoorWord_computeMul_eq, PMF.map_bind]
  dsimp only [simPairComputeMulWith, AuthGMWSim.simPairBackdoor]
  rw [HComMulWordState.toHComMulState_cap, HComMulWordState.toHComMulState_canComputeMul]
  have hr0 : (s.toHComMulState.mulSlots mId).req 0 = s.req0.lookup mId := rfl
  have hr1 : (s.toHComMulState.mulSlots mId).req 1 = s.req1.lookup mId := rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  simp only [hr0, hr1, hsh, HComMulWordState.toHComMulState_bank_bits, HCom2WordState.bank,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases hcap : mId < s.cap
  · by_cases hok : ((s.flags.shares.lookup mId).isNone && s.canComputeMul mId) = true
    · simp only [hcap, decide_true, Bool.true_and, hok, ↓reduceIte]
      cases s.req0.lookup mId <;> cases s.req1.lookup mId <;>
        try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
      rename_i sp0 sp1
      by_cases hsp : sp0 = sp1
      · subst hsp
        simp only [↓reduceIte]
        cases s.hcomAnd.hcom.bank0.bits.lookup sp0.idA <;>
          cases s.hcomAnd.hcom.bank1.bits.lookup sp0.idB <;>
          try solve | simp [ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
        rename_i a b
        by_cases hempty : s.corruptSet = ∅
        · have hc := (HComMulWordState.corruptSet_eq_empty_iff s).mp hempty
          have he' : s.toHComMulState.corrupt = ∅ := hempty
          by_cases hpad : (isPivot C (pair0 e) && isPad1MulId κ mId) = true
          · simp only [he', hc, hpad, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply,
              id_eq, HComMulWordState.toHComMulState_addShares, PMF.bind_const]
            rfl
          · simp only [he', hc, hpad, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq,
              HComMulWordState.toHComMulState_addShares]
            rfl
        · have hc : (!s.corrupt0 && !s.corrupt1) = false :=
            Bool.eq_false_iff.mpr (mt (HComMulWordState.corruptSet_eq_empty_iff s).mpr hempty)
          have he' : s.toHComMulState.corrupt ≠ ∅ := hempty
          have hcm : (if s.corrupt0 = true then (cs, cs ^^ (a && b))
              else (cs ^^ (a && b), cs)) = s.toHComMulState.corruptMulShares a b cs := by
            simp only [HComMulState.corruptMulShares, HComMulWordState.toHComMulState,
              HComMulWordState.mem_corruptSet_zero]
          simp only [he', hc, Bool.false_eq_true, ↓reduceIte, hcm, ProbComp.eval_pure, PMF.pure_map,
            Prod.map_apply, id_eq, HComMulWordState.toHComMulState_addShares, PMF.bind_const]
          rfl
      · simp [hsp, ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
    · simp only [hcap, decide_true, Bool.true_and, hok, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
      rfl
  · simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_map, PMF.bind_const]
    rfl

private theorem eval_simPairRoutedWord_toHComMulState {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (s : HComMulWordState) (hwf : s.WF) :
    (simPairRoutedWord κ C e subQ s).eval.map (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairRouted κ C e subQ s.toHComMulState).eval := by
  have hbk : ∀ bq, (simPairBackdoorWord κ C e bq s).eval.map
      (Prod.map id HComMulWordState.toHComMulState) =
      (AuthGMWSim.simPairBackdoor κ C e bq s.toHComMulState).eval := fun bq => by
    cases bq with
    | computeMul mId cs => exact eval_simPairBackdoorWord_computeMul κ C e mId cs s
    | hcomAnd q => exact HComMulWordState.eval_stepBackdoor_toHComMulState (.hcomAnd q) s hwf
    | queryMul mId => exact HComMulWordState.eval_stepBackdoor_toHComMulState (.queryMul mId) s hwf
    | commitMulOut mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.commitMulOut mId j) s hwf
    | deliverMul mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.deliverMul mId j) s hwf
    | abortMul mId j =>
      exact HComMulWordState.eval_stepBackdoor_toHComMulState (.abortMul mId j) s hwf
  rcases subQ with ⟨i, x⟩ | bq
  · dsimp only [simPairRoutedWord, AuthGMWSim.simPairRouted]
    split_ifs
    · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => simp [ProbComp.eval_pure, PMF.pure_map]
      | some role =>
        simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        have h := HComMulWordState.stepInput_toHComMulState role x s
        exact congrArg PMF.pure (Prod.ext (congrArg Sum.inl (Prod.ext_iff.mp h).1)
          (Prod.ext_iff.mp h).2)
    · simp [ProbComp.eval_pure, PMF.pure_map]
  · dsimp only [simPairRoutedWord, AuthGMWSim.simPairRouted]
    rw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind, ← hbk bq, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => by simp [ProbComp.eval_pure, PMF.pure_map])

/-! ### `PairWF` preservation across outer-network handlers -/

private theorem allOut_ack_lift {n : ℕ}
    {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (h : AllOut (fun s' : AuthGMWSimWordState n => PairWF s'.hm) p) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      ((fun s' => (AuthGMWNetR.ack, s')) <$> p) := by
  intro y hy
  supp_cases hy
  exact h _ ‹_›

private theorem allOut_pure_ite {n : ℕ} {P : Prop} [Decidable P] {s s' : AuthGMWSimWordState n}
    (hwf : PairWF s.hm) (hf : PairWF s'.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (pure (.ack, if P then s else s') : ProbOracleComp (IdealNetSpec n) _) := by
  intro y hy
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
  split_ifs <;> assumption

private theorem pairWF_simStartWireBodyWord {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ)
    (op : AuthGMWWireOp n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    PairWF (simStartWireBodyWord κ i w op s).hm := by
  dsimp only [simStartWireBodyWord]
  cases wireOpAsInput (some op) with
  | some owner =>
    dsimp only
    split_ifs
    · exact pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _
    · exact pairWF_updPairWord hwf i owner fun role => wf_hmStepWord role _
    · exact hwf
  | none =>
    cases wireOpAsAnd (some op) with
    | some _ =>
      exact pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
        wf_hmStepWord role _ _ (wf_hmStepWord role _ _
          (HComMulWordState.wf_simProveAnd (wf_hmStepWord role _ _ hh) role _ _ _))
    | none => exact pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _

private theorem pairWF_simFinishInputWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    PairWF (simFinishInputWord κ c i w s).hm := by
  dsimp only [simFinishInputWord]
  repeat'
    first
    | exact hwf
    | exact pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _
    | exact pairWF_updPairWord (pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _)
        i _ fun role _ hh => HComMulWordState.wf_setBankOpened hh role _ _
    | split

private theorem pairWF_simFinishAndWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    PairWF (simFinishAndWord κ c i w s).hm := by
  dsimp only [simFinishAndWord]
  repeat'
    first
    | exact hwf
    | exact pairWF_applyPairPeersWord (pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
        HComMulWordState.wf_setBankOpened (wf_hmStepWord role _ _ hh) role _ _)
        i fun role _ => wf_hmStepWord role _
    | split

private theorem allOut_simSacStartWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun s' => PairWF s'.hm) (simSacStartWord κ c C i w t s) := by
  intro y hy
  dsimp only [simSacStartWord] at hy
  repeat' (split at hy)
  all_goals
    supp_cases hy
    first
    | exact hwf
    | exact pairWF_applyPairPeersWord hwf i fun role _ _ hh =>
        wf_hmStepWord role _ _ (wf_hmStepWord role _ _ (wf_hmStepWord role _ _ hh))

private theorem allOut_simSyncCommitMaskWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simSyncCommitMaskWord κ c C sk s) := by
  intro y hy
  dsimp only [simSyncCommitMaskWord] at hy
  repeat' (split at hy)
  all_goals
    supp_cases hy
    first
    | exact hwf
    | exact pairWF_updPairWord hwf sk.sender sk.verifier fun r => wf_hmStepWord r _

private theorem allOut_simSyncRespondWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simSyncRespondWord κ c C sk b s) := by
  intro y hy
  dsimp only [simSyncRespondWord] at hy
  repeat' (split at hy)
  all_goals
    supp_cases hy
    first
    | exact hwf
    | exact pairWF_updPairWord hwf sk.sender sk.verifier fun role _ hh =>
        HComMulWordState.wf_setBankOpened hh role _ _

private theorem allOut_simStartOpenWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i r : Fin n)
    (w : ℕ) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun s' => PairWF s'.hm) (simStartOpenWord κ c C i w r s) := by
  intro y hy
  dsimp only [simStartOpenWord] at hy
  repeat' (split at hy)
  all_goals
    supp_cases hy <;> first
      | exact hwf
      | exact pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _
      | exact pairWF_updPairWord hwf i r fun role => wf_hmStepWord role _

private theorem allOut_simSendOpenWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sender r : Fin n) (w : ℕ) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun s' => PairWF s'.hm) (simSendOpenWord κ c C sender w r s) := by
  intro y hy
  dsimp only [simSendOpenWord] at hy
  repeat' (split at hy)
  all_goals
    supp_cases hy
    first
    | exact hwf
    | exact pairWF_updPairWord hwf sender r fun role _ hh =>
        HComMulWordState.wf_setBankOpened hh role _ _

private theorem allOut_simNetWord_pairWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) {s : AuthGMWSimWordState n} (hwf : PairWF s.hm) :
    AllOut (fun y : AuthGMWNetR × AuthGMWSimWordState n => PairWF y.2.hm)
      (simNetWord κ c C q s) := by
  cases q with
  | initZero i =>
    intro y hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    dsimp only [simInitZeroWord]
    split_ifs <;> first
      | exact hwf
      | exact pairWF_applyPairPeersWord hwf i fun role _ => wf_hmStepWord role _
  | startWire i w op =>
    refine allOut_ack_lift fun y hy => ?_
    dsimp only [simStartWireWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      (try split_ifs) <;> first | exact hwf | exact pairWF_simStartWireBodyWord κ i w op hwf
  | finishInputShare i w => exact allOut_pure_ite hwf (pairWF_simFinishInputWord κ c i w hwf)
  | finishAndShare i w => exact allOut_pure_ite hwf (pairWF_simFinishAndWord κ c i w hwf)
  | sacStart i w t =>
    dsimp only [simNetWord]
    split_ifs
    · exact fun _ hy => (OracleComp.eq_of_mem_supportWith_pure hy) ▸ hwf
    · exact allOut_ack_lift (allOut_simSacStartWord_pairWF κ c C i w t hwf)
  | syncCommitMask sk => exact allOut_simSyncCommitMaskWord_pairWF κ c C sk hwf
  | syncRespond sk b => exact allOut_simSyncRespondWord_pairWF κ c C sk b hwf
  | startOpen i w r => exact allOut_ack_lift (allOut_simStartOpenWord_pairWF κ c C i r w hwf)
  | sendOpen sender w r =>
    exact allOut_ack_lift (allOut_simSendOpenWord_pairWF κ c C sender r w hwf)
  -- The remaining 11 outer-network handlers (4 pure, 7 monadic) never modify `s.hm`.
  | sacFinishProd | sacOpenV | sacVerify | syncVerify =>
    intro y hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    dsimp only [simSacFinishProdWord, simSacOpenVWord, simSacVerifyWord, simSyncVerifyWord]
    repeat' (first | exact hwf | split)
  | sacCommitCoin | sacOpenCoin | sacOpenD | syncChallenge
  | finalizeWire | finalizeOpen | abort =>
    intro y hy
    dsimp only [simNetWord, simSacCommitCoinWord, simSacOpenCoinWord, simSacOpenDWord,
      simSyncChallengeWord, simFinalizeWireWord, simFinalizeOpenWord, simAbortWord] at hy
    repeat' (split at hy)
    all_goals
      supp_cases hy
      exact hwf

/-! ### Outer-network branch-by-branch simulation along `toSimState c` -/

private theorem toSimState_simInitZeroWord {n c : ℕ} (κ : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (s : AuthGMWSimWordState n) :
    pure (.ack, (simInitZeroWord C i s).toSimState c) =
      AuthGMWSim.simNet κ c C (.initZero i) (s.toSimState c) := by
  dsimp only [simInitZeroWord, AuthGMWSim.simNet]
  refine (apply_ite (pureAck c) _ _ _).trans (if_congr Iff.rfl rfl
    ((apply_ite (pureAck c) _ _ _).trans (if_congr Iff.rfl ?_ rfl)))
  exact congrArg pure (Prod.ext rfl (AuthGMWSimState.ext (toHybridState_updParty_eq s.st i rfl) rfl
    (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
    rfl rfl rfl))

private theorem toSimState_simStartWireBodyWord {n c : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ)
    {op : AuthGMWWireOp n} (hop : op.inBounds c = true) (s : AuthGMWSimWordState n) :
    (simStartWireBodyWord κ i w op s).toSimState c =
      AuthGMWSim.simStartWireBody κ i w op (s.toSimState c) := by
  let p := s.st.party i
  let pCmd : PartyState n := { p with wire := { p.wire with wireCmd := (w, op) :: p.wire.wireCmd } }
  let pBase : PartyState n :=
    { pCmd with wire := { pCmd.wire with started := w :: pCmd.wire.started } }
  have hbase : pBase.toPartyState c =
      { p.toPartyState c with
        wireCmd := Function.update (p.toPartyState c).wireCmd w (some op)
        started := Function.update (p.toPartyState c).started w true } := by
    rw [show pBase.toPartyState c = _ from toPartyState_cons_started pCmd w,
      show pCmd.toPartyState c = _ from toPartyState_cons_wireCmd hop p]
  dsimp only [simStartWireBodyWord, AuthGMWSim.simStartWireBody]
  cases op with
  | input owner =>
    dsimp only [wireOpAsInput]
    refine (apply_ite (toSimState c) _ _ _).trans (if_congr Iff.rfl ?_ rfl)
    by_cases hio : i = owner
    · simp only [ite_eq_left hio, dite_eq_left hio]
      exact AuthGMWSimState.ext (toHybridState_updParty_eq s.st i hbase) rfl
        (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
        rfl rfl rfl
    · simp only [ite_eq_right hio, dite_eq_right hio]
      exact AuthGMWSimState.ext (toHybridState_updParty_eq s.st i hbase) rfl
        (toPairMap_updPairWord hio (fun role => toHComMulState_hmStepWord role _) _) rfl rfl rfl
  | gate g =>
    cases g with
    | and w₁ w₂ =>
      dsimp only [wireOpAsInput, wireOpAsAnd]
      refine AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i
          ((toPartyState_cons_locAnd pBase w _).trans (by
            rw [hbase]
            rfl)))
        (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
      dsimp only [toSimState]
      refine toPairMap_applyPairPeersWord i (fun role _ _ => ?_) _
      rw [toHComMulState_hmStepWord, toHComMulState_hmStepWord,
        HComMulWordState.toHComMulState_simProveAnd, toHComMulState_hmStepWord]
      rfl
    | const b | not w₁ | xor w₁ w₂ =>
      dsimp only [wireOpAsInput, wireOpAsAnd, localShareWord, mpGMWLocalShare, mpGMWGateOpen]
      refine AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i
          ((toPartyState_cons_share pBase w _).trans (by
            rw [hbase]
            rfl)))
        ((MultiHComWordState.toMultiHComState_cons_opened _ _ _ _).trans (congrArg
          (fun m => AuthGMWSim.mhSetOpened m _ _ _) (toMultiHComState_mhCommitWord _ _ _ _)))
        (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
        rfl rfl rfl

private theorem toSimState_simFinishInputWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) :
    (simFinishInputWord κ c i w s).toSimState c =
      AuthGMWSim.simFinishInput κ c i w (s.toSimState c) := by
  dsimp only [simFinishInputWord, AuthGMWSim.simFinishInput]
  refine (apply_ite (toSimState c) _ _ _).trans (if_congr Iff.rfl ?_ rfl)
  change _ = match (s.st.party i).wireCmdAt c w with | some (.input owner) => _ | _ => _
  rcases (s.st.party i).wireCmdAt c w with _ | (owner | _)
  · rfl
  · dsimp only [wireOpAsInput]
    by_cases hio : i = owner
    · simp only [ite_eq_left hio, dite_eq_left hio, collectPeerMulWord_eq]
      dsimp only [toSimState]
      cases AuthGMWSim.collectPeerMul (toPairMap s.hm) i (mpGMWMulId κ w .input) with
      | none => rfl
      | some maskXor =>
        exact AuthGMWSimState.ext (toHybridState_updShare s.st i w maskXor)
          (toMultiHComState_mhCommitWord _ _ _ _)
          (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _)
          rfl rfl rfl
    · simp only [ite_eq_right hio, dite_eq_right hio, pairReplyWord_eq s.hm hio]
      dsimp only [toSimState]
      cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i owner hio
          (.queryMul (mpGMWMulId κ w .input))) with
      | none => rfl
      | some r =>
        refine AuthGMWSimState.ext (toHybridState_updShare s.st i w r)
          (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
        dsimp only
        exact (toPairMap_updPairWord hio
          (gA := fun role h => AuthGMWSim.hmSetOpened h role (mpGMWPairLinIn κ w) false)
          (fun role h => HComMulWordState.toHComMulState_setBankOpened h role _ _) _).trans
          (congrArg (AuthGMWSim.updPair i owner hio _)
            (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _))
  · rfl

private theorem toSimState_simFinishAndWord {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (s : AuthGMWSimWordState n) :
    (simFinishAndWord κ c i w s).toSimState c =
      AuthGMWSim.simFinishAnd κ c i w (s.toSimState c) := by
  dsimp only [simFinishAndWord, AuthGMWSim.simFinishAnd]
  refine (apply_ite (toSimState c) _ _ _).trans
    (if_congr Iff.rfl (match_wireOpAsAnd_any_eq (toSimState c) _ rfl ?_) rfl)
  rw [collectPeerCrossWord_eq]
  refine (apply_ite (toSimState c) _ _ _).trans (if_congr Iff.rfl ?_ rfl)
  refine AuthGMWSimState.ext
    (toHybridState_updParty_eq s.st i (toPartyState_finishAnd _ _ _ _)) ?_ ?_ rfl rfl rfl
  · dsimp only [toSimState, mhSetOpenedWord]
    rw [MultiHComWordState.toMultiHComState_cons_opened, toMultiHComState_mhCommitWord,
      toMultiHComState_mhCommitCrossAllWord]
    rfl
  · dsimp only [toSimState]
    refine (toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _)
      _).trans ?_
    exact congrArg (AuthGMWSim.applyPairPeers i _)
      (toPairMap_applyPairPeersWord i (fun role _ _ => by
        rw [HComMulWordState.toHComMulState_setBankOpened, toHComMulState_hmStepWord]
        rfl) _)

private theorem toSimState_simSacStartBodyWord {n c : ℕ} (κ : ℕ) (i : Fin n) (w w₂ t : ℕ)
    (a : Bool) (s : AuthGMWSimWordState n) :
    (simSacStartBodyWord κ i w w₂ t a s).toSimState c =
      AuthGMWSim.simSacStartBody κ i w w₂ t a (s.toSimState c) := by
  dsimp only [simSacStartBodyWord, AuthGMWSim.simSacStartBody]
  refine AuthGMWSimState.ext
    (toHybridState_updParty_eq s.st i (toPartyState_cons_sacMask _ _ _))
    (toMultiHComState_mhCommitWord _ _ _ _) ?_ rfl rfl rfl
  dsimp only [toSimState]
  refine toPairMap_applyPairPeersWord i (fun role _ _ => ?_) _
  rw [toHComMulState_hmStepWord, toHComMulState_hmStepWord, toHComMulState_hmStepWord]

private theorem map_simSacStartWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacStartWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacStart i w t) (s.toSimState c) := by
  dsimp only [simSacStartWord, AuthGMWSim.simSac]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_eq _ _ (sim_map_pure s) fun _ w₂ => ?_) (sim_map_pure s))
  exact (apply_ite _ _ _ _).trans (if_congr Iff.rfl
    (by simp only [map_pure, toSimState_simSacStartBodyWord])
    (by simp only [map_bind, map_pure, toSimState_simSacStartBodyWord]))

private theorem toSimState_simSacFinishProdWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    pure ((simSacFinishProdWord κ c i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacFinishProd i w t) (s.toSimState c) := by
  dsimp only [simSacFinishProdWord, AuthGMWSim.simSac]
  refine (apply_ite (pureSim c) _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_eq (pureSim c) _ rfl fun _ _ => ?_) rfl)
  rw [collectPeerMulPairXorWord_eq]
  change pureSim c _ = match AuthGMWSim.collectPeerMulPairXor (toPairMap s.hm) i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
    | some _ => _ | none => _
  cases AuthGMWSim.collectPeerMulPairXor (toPairMap s.hm) i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
  | none => rfl
  | some _ =>
    exact congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st i (toPartyState_cons_sacProd _ _ _))
      (toMultiHComState_mhCommitWord _ _ _ _) rfl rfl rfl rfl)

private theorem map_simSacCommitCoinWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacCommitCoinWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacCommitCoin i w t) (s.toSimState c) := by
  dsimp only [simSacCommitCoinWord, AuthGMWSim.simSac]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_any_eq _ _ (sim_map_pure s) ?_) (sim_map_pure s))
  rw [sacCommitCoinOkWord_eq (c := c)]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s))
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)
  · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st i (toPartyState_cons_sacCoin _ _ _))
      (toMultiHComState_mhCommitWord _ _ _ _) rfl rfl rfl rfl))
  · simp only [map_bind, map_pure]
    exact bind_congr fun _ => congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st i (toPartyState_cons_sacCoin _ _ _))
      (toMultiHComState_mhCommitWord _ _ _ _) rfl rfl rfl rfl)

private theorem map_simSacOpenCoinWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacOpenCoinWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacOpenCoin i w t) (s.toSimState c) := by
  dsimp only [simSacOpenCoinWord, AuthGMWSim.simSac]
  rw [sacOpenCoinOkWord_eq]
  refine (apply_ite _ _ _ _).trans (ite_congr rfl (fun hg => ?_) (fun _ => sim_map_pure s))
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hcoin⟩, -⟩, -⟩ := hg
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)
  · simp only [map_bind, map_pure]
    refine bind_congr fun eBit => congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st i ?_)
      (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) rfl rfl rfl rfl)
    let p1 : PartyState n :=
      { s.st.party i with
        sac := { (s.st.party i).sac with coin := ((w, t), eBit) :: (s.st.party i).sac.coin } }
    have hupd : Function.update ((s.st.party i).toPartyState c).sacCoinCommitted (w, t) true =
        ((s.st.party i).toPartyState c).sacCoinCommitted := by
      rw [← show ((s.st.party i).toPartyState c).sacCoinCommitted (w, t) = true from hcoin,
        Function.update_eq_self]
    refine (toPartyState_cons_sacCoinOpened p1 (w, t)).trans ?_
    rw [show p1.toPartyState c = _ from toPartyState_cons_sacCoin (s.st.party i) (w, t) eBit, hupd]
    rfl
  · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st i (toPartyState_cons_sacCoinOpened _ _))
      (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) rfl rfl rfl rfl))

private theorem map_simSacOpenDWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSacOpenDWord κ c C i w t s =
      AuthGMWSim.simSac κ c C (.sacOpenD i w t) (s.toSimState c) := by
  dsimp only [simSacOpenDWord, AuthGMWSim.simSac]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_eq _ _ (sim_map_pure s) fun _ _ => ?_) (sim_map_pure s))
  rw [collectPeerMHOpenWord_eq]
  change _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacCoinIds n κ w t) with | some _ => _ | none => _
  cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i (mpGMWSacCoinIds n κ w t) with
  | none =>
    dsimp only
    exact sim_map_pure s
  | some _ =>
    dsimp only
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)
    · simp only [map_bind, map_pure]
      exact bind_congr fun _ => congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (toPartyState_cons_sacDOpen _ _ _))
        (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) rfl
        (ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _) rfl rfl)
    · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (toPartyState_cons_sacDOpen _ _ _))
        (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) rfl rfl rfl rfl))

private theorem toSimState_simSacOpenVWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    pure ((simSacOpenVWord κ c C i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacOpenV i w t) (s.toSimState c) := by
  dsimp only [simSacOpenVWord, AuthGMWSim.simSac]
  refine (apply_ite (pureSim c) _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_eq (pureSim c) _ rfl fun w₁ _ => ?_) rfl)
  rw [collectPeerMHOpenWord_eq]
  change pureSim c _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacDIds n κ w w₁ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)) with
    | some _ => _ | none => _
  cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacDIds n κ w w₁ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)) with
  | none => rfl
  | some _ =>
    dsimp only
    refine (apply_ite (pureSim c) _ _ _).trans (if_congr Iff.rfl ?_ ?_)
    · refine congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (toPartyState_cons_sacVOpen _ _ _)) ?_ rfl rfl ?_ rfl)
      · dsimp only [toSimState, mhSetOpenedWord]
        rw [MultiHComWordState.toMultiHComState_cons_opened, pivotSacVValWord_eq]
        rfl
      · dsimp only [toSimState]
        rw [pivotSacVValWord_eq]
        exact ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _
    · exact congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (toPartyState_cons_sacVOpen _ _ _))
        (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) rfl rfl rfl rfl)

private theorem toSimState_simSacVerifyWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    pure ((simSacVerifyWord κ c C i w t s).toSimState c) =
      AuthGMWSim.simSac κ c C (.sacVerify i w t) (s.toSimState c) := by
  dsimp only [simSacVerifyWord, AuthGMWSim.simSac]
  refine (apply_ite (pureSim c) _ _ _).trans (if_congr Iff.rfl
    (match_wireOpAsAnd_eq (pureSim c) _ rfl fun _ w₂ => ?_) rfl)
  rw [collectPeerMHOpenWord_eq]
  change pureSim c _ = match AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacVIds n κ w w₂ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)
        (((s.st.party i).sac.vOpen.lookup (w, t)).getD false)) with
    | some _ => _ | none => _
  cases AuthGMWSim.collectPeerMHOpen (s.mh.toMultiHComState n) i
      (mpGMWSacVIds n κ w w₂ t (((s.st.party i).sac.dOpen.lookup (w, t)).getD false)
        (((s.st.party i).sac.vOpen.lookup (w, t)).getD false)) with
  | none => rfl
  | some _ =>
    dsimp only
    exact (apply_ite (pureSim c) _ _ _).trans (if_congr Iff.rfl
      (congrArg pure (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st i (toPartyState_cons_sacVerified _ _))
        rfl rfl rfl rfl rfl))
      rfl)

private theorem toSimState_simSyncCommitBodyWord {n c : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.sender ≠ sk.verifier) (r : Bool) (s : AuthGMWSimWordState n) :
    (simSyncCommitBodyWord κ sk r s).toSimState c =
      AuthGMWSim.simSyncCommitBody κ sk hne r (s.toSimState c) :=
  AuthGMWSimState.ext
    (toHybridState_updParty_eq s.st sk.sender (toPartyState_cons_syncMask _ _ _))
    (toMultiHComState_mhCommitWord _ _ _ _)
    (toPairMap_updPairWord hne (fun role => toHComMulState_hmStepWord role _) _) rfl rfl rfl

private theorem toSimState_simSyncRespondBodyWord {n c : ℕ} (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.sender ≠ sk.verifier) (ch z : Bool) (s : AuthGMWSimWordState n) :
    (simSyncRespondBodyWord κ sk ch z s).toSimState c =
      AuthGMWSim.simSyncRespondBody κ sk hne ch z (s.toSimState c) := by
  dsimp only [simSyncRespondBodyWord, AuthGMWSim.simSyncRespondBody]
  refine AuthGMWSimState.ext (toHybridState_updSyncResp s.st sk z)
    (MultiHComWordState.toMultiHComState_cons_opened _ _ _ _) ?_ rfl rfl rfl
  dsimp only [toSimState]
  exact toPairMap_updPairWord hne
    (fun role h => HComMulWordState.toHComMulState_setBankOpened h role _ _) _

private theorem map_simSyncCommitMaskWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simSyncCommitMaskWord κ c C sk s =
      AuthGMWSim.simSync κ c C (.syncCommitMask sk) (s.toSimState c) := by
  dsimp only [simSyncCommitMaskWord, AuthGMWSim.simSync]
  by_cases hne : sk.sender ≠ sk.verifier
  · simp only [ite_eq_left hne, dite_eq_left hne, syncSlotReady_eq]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
      ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)) (net_map_pure _ _))
    · simp only [map_pure, Prod.map_apply, id_eq, toSimState_simSyncCommitBodyWord κ sk hne]
    · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
      exact bind_congr fun r => congrArg pure (Prod.ext rfl
        (toSimState_simSyncCommitBodyWord κ sk hne r s))
  · simp only [ite_eq_right hne, dite_eq_right hne]
    exact net_map_pure _ _

private theorem map_simSyncChallengeWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simSyncChallengeWord κ c C sk b s =
      AuthGMWSim.simSync κ c C (.syncChallenge sk b) (s.toSimState c) := by
  dsimp only [simSyncChallengeWord, AuthGMWSim.simSync]
  by_cases hne : sk.verifier ≠ sk.sender
  · simp only [ite_eq_left hne, dite_eq_left hne, syncChalReadyWord_eq κ sk hne]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
      ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_
        ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (net_map_pure _ _))))) (net_map_pure _ _))
    · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
        (toHybridState_updSyncCh s.st sk b) rfl rfl rfl rfl rfl)))
    · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
      exact bind_congr fun ch => congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
        (toHybridState_updSyncCh s.st sk ch) rfl rfl rfl rfl rfl))
  · simp only [ite_eq_right hne, dite_eq_right hne]
    exact net_map_pure _ _

private theorem map_simSyncRespondWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simSyncRespondWord κ c C sk b s =
      AuthGMWSim.simSync κ c C (.syncRespond sk b) (s.toSimState c) := by
  dsimp only [simSyncRespondWord, AuthGMWSim.simSync]
  by_cases hne : sk.sender ≠ sk.verifier
  · simp only [ite_eq_left hne, dite_eq_left hne]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (net_map_pure _ _))
    rw [show (s.toSimState c).st.pub.syncChallenge sk = s.st.pub.syncChallenge.lookup sk from rfl]
    cases s.st.pub.syncChallenge.lookup sk with
    | none =>
      dsimp only
      exact net_map_pure _ _
    | some ch =>
      dsimp only
      refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)
      · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
          (toHybridState_updSyncResp s.st sk b) rfl rfl rfl rfl rfl)))
      · simp only [syncSlotReady_eq, syncLocalBit_eq (c := c)]
        refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
          ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)) (net_map_pure _ _))
        · simp only [map_bind, map_pure, Prod.map_apply, id_eq]
          exact bind_congr fun z => congrArg pure (Prod.ext rfl
            (toSimState_simSyncRespondBodyWord κ sk hne ch z s))
        · exact (net_map_pure _ _).trans (congrArg pure (Prod.ext rfl
            (toSimState_simSyncRespondBodyWord κ sk hne ch _ s)))
  · simp only [ite_eq_right hne, dite_eq_right hne]
    exact net_map_pure _ _

private theorem toSimState_simSyncVerifyWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    pure (.ack, (simSyncVerifyWord κ c C sk s).toSimState c) =
      AuthGMWSim.simSync κ c C (.syncVerify sk) (s.toSimState c) := by
  dsimp only [simSyncVerifyWord, AuthGMWSim.simSync]
  by_cases hne : sk.verifier ≠ sk.sender
  · simp only [ite_eq_left hne, dite_eq_left hne]
    refine (apply_ite (pureAck c) _ _ _).trans (if_congr Iff.rfl ?_ rfl)
    change pureAck c (match s.st.pub.syncChallenge.lookup sk, s.st.pub.syncResponse.lookup sk with
        | some ch, some z => _ | _, _ => _) =
      match s.st.pub.syncChallenge.lookup sk, s.st.pub.syncResponse.lookup sk with
        | some ch, some z => _ | _, _ => _
    cases s.st.pub.syncChallenge.lookup sk <;> cases s.st.pub.syncResponse.lookup sk <;> try rfl
    rename_i ch z
    dsimp only
    rw [syncVerReadyWord_eq κ sk hne ch z]
    exact (apply_ite (pureAck c) _ _ _).trans (if_congr Iff.rfl
      (congrArg pure (Prod.ext rfl (AuthGMWSimState.ext
        (toHybridState_updParty_eq s.st _ (toPartyState_cons_syncVerified _ _))
        rfl rfl rfl rfl rfl))) rfl)
  · simp only [ite_eq_right hne, dite_eq_right hne]

private theorem toSimState_simSendOpenBodyWord {n c : ℕ} (κ : ℕ) (sender r : Fin n)
    (hne : sender ≠ r) (w : ℕ) (d : Bool) (s : AuthGMWSimWordState n) :
    (simSendOpenBodyWord κ sender r w d s).toSimState c =
      AuthGMWSim.simSendOpenBody κ sender r hne w d (s.toSimState c) := by
  dsimp only [simSendOpenBodyWord, AuthGMWSim.simSendOpenBody, HybridState.updOpen]
  refine AuthGMWSimState.ext
    (toHybridState_updParty_eq s.st sender (toPartyState_cons_openSent _ _)) rfl ?_ rfl rfl rfl
  dsimp only [toSimState]
  exact toPairMap_updPairWord hne
    (fun role h => HComMulWordState.toHComMulState_setBankOpened h role _ _) _

private theorem map_simStartOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simStartOpenWord κ c C i w r s =
      AuthGMWSim.simOpen κ c C (.startOpen i w r) (s.toSimState c) := by
  dsimp only [simStartOpenWord, AuthGMWSim.simOpen]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
    ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s)))
    ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s))))
  · exact (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext
      (toHybridState_updOpenReady s.st i w r) rfl rfl rfl rfl rfl))
  · rw [map_bind]
    refine bind_congr fun _ =>
      (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s))
    refine (sim_map_pure _).trans (congrArg pure (AuthGMWSimState.ext ?_ rfl ?_ rfl rfl rfl))
    · dsimp only [HybridState.updOpen, toSimState]
      exact (toHybridState_updOpenReady _ i w r).trans (congrArg (authGMWUpdOpenReady · i w r)
        (toHybridState_updParty_eq s.st i (toPartyState_cons_openStarted _ _)))
    · by_cases hir : i = r
      · simp only [ite_eq_left hir, dite_eq_left hir]
        exact toPairMap_applyPairPeersWord i (fun role _ => toHComMulState_hmStepWord role _) _
      · simp only [ite_eq_right hir, dite_eq_right hir]
        exact toPairMap_updPairWord hir (fun role => toHComMulState_hmStepWord role _) _

private theorem map_simSendOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simSendOpenWord κ c C i w r s =
      AuthGMWSim.simOpen κ c C (.sendOpen i w r) (s.toSimState c) := by
  dsimp only [simSendOpenWord, AuthGMWSim.simOpen]
  by_cases hne : i ≠ r
  · simp only [ite_eq_left hne, dite_eq_left hne]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl (sim_map_pure s)
      ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s))))
    rw [pairReplyWord_eq s.hm hne]
    change _ = match authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i r hne _) with
      | some _ => _ | none => _
    cases authGMWExtractMulShare (AuthGMWSim.pairReply (toPairMap s.hm) i r hne _) with
    | none =>
      dsimp only
      exact sim_map_pure s
    | some _ =>
      dsimp only
      refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
        ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ ?_)) ?_)
      · simp only [map_bind]
        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
        rw [map_pure, toSimState_simSendOpenBodyWord κ i r hne, pairMulShareWord_eq s.hm hne.symm]
        rfl
      · simp only [map_bind, map_pure]
        refine bind_congr fun d => congrArg pure ?_
        have hb := toSimState_simSendOpenBodyWord (c := c) κ i r hne w d s
        have hst := congrArg AuthGMWSimState.st hb
        have hhm := congrArg AuthGMWSimState.hm hb
        exact AuthGMWSimState.ext hst rfl hhm rfl rfl
          (ForMathlib.List.lookup_getD_cons_eq_functionUpdate _ _ _ _)
      · exact (sim_map_pure _).trans
          (congrArg pure (toSimState_simSendOpenBodyWord κ i r hne _ _ s))
  · simp only [ite_eq_right hne, dite_eq_right hne]
    exact sim_map_pure s

private theorem map_simFinalizeOpenWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    toSimState c <$> simFinalizeOpenWord κ c C w r s =
      AuthGMWSim.simOpen κ c C (.finalizeOpen w r) (s.toSimState c) := by
  dsimp only [simFinalizeOpenWord, AuthGMWSim.simOpen]
  refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl (sim_map_pure s)
    ((apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_ (sim_map_pure s))))
  rw [collectPeerOpenWord_eq]
  change _ = match AuthGMWSim.collectPeerOpen κ w (toPairMap s.hm) r with
    | some _ => _ | none => _
  cases AuthGMWSim.collectPeerOpen κ w (toPairMap s.hm) r with
  | none =>
    dsimp only
    exact sim_map_pure s
  | some _ =>
    dsimp only [HybridState.updOpen]
    simp only [map_bind, map_pure]
    exact bind_congr fun _ => bind_congr fun _ => congrArg pure (AuthGMWSimState.ext
      (toHybridState_updParty_eq s.st r (toPartyState_cons_opened _ _ _)) rfl rfl rfl rfl rfl)

private theorem map_simNetWord_startWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) {op : AuthGMWWireOp n} (hop : op.inBounds c = true) (s : AuthGMWSimWordState n) :
    Prod.map id (toSimState c) <$> simNetWord κ c C (.startWire i w op) s =
      AuthGMWSim.simNet κ c C (.startWire i w op) (s.toSimState c) := by
  dsimp only [simNetWord, simStartWireWord, AuthGMWSim.simNet]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, map_pure, Prod.map_apply, id_eq]
  · simp only [hi, ↓reduceIte, AuthGMWWireOp.depsReady_eq _ (fun _ => rfl), Functor.map_map]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_
      (by simp only [map_pure, Prod.map_apply, id_eq]))
    simp only [map_bind, map_pure]
    exact bind_congr fun _ => congrArg pure (Prod.ext rfl
      ((apply_ite (toSimState c) _ _ _).trans
        (if_congr Iff.rfl (toSimState_simStartWireBodyWord κ i w hop s) rfl)))

private theorem map_simNetWord_of_inBounds {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (s : AuthGMWSimWordState n)
    (hib : ∀ i w op, q = .startWire i w op → op.inBounds c = true) :
    Prod.map id (toSimState c) <$> simNetWord κ c C q s =
      AuthGMWSim.simNet κ c C q (s.toSimState c) := by
  cases q with
  | initZero i => exact (net_map_pure .ack _).trans (toSimState_simInitZeroWord κ C i s)
  | startWire i w op => exact map_simNetWord_startWire κ c C i w (hib i w op rfl) s
  | finishInputShare i w =>
    dsimp only [simNetWord, AuthGMWSim.simNet]
    rw [net_map_pure]
    exact congrArg (fun x => (pure (AuthGMWNetR.ack, x) : ProbOracleComp (IdealNetSpec n) _))
      ((apply_ite (toSimState c) _ _ _).trans
        (if_congr Iff.rfl rfl (toSimState_simFinishInputWord κ c i w s)))
  | finishAndShare i w =>
    dsimp only [simNetWord, AuthGMWSim.simNet]
    rw [net_map_pure]
    exact congrArg (fun x => (pure (AuthGMWNetR.ack, x) : ProbOracleComp (IdealNetSpec n) _))
      ((apply_ite (toSimState c) _ _ _).trans
        (if_congr Iff.rfl rfl (toSimState_simFinishAndWord κ c i w s)))
  | sacStart i w t => exact map_ack_ite s (map_simSacStartWord κ c C i w t s)
  | sacFinishProd i w t => exact map_pure_ite s (toSimState_simSacFinishProdWord κ c C i w t s)
  | sacCommitCoin i w t => exact map_ack_ite s (map_simSacCommitCoinWord κ c C i w t s)
  | sacOpenCoin i w t => exact map_ack_ite s (map_simSacOpenCoinWord κ c C i w t s)
  | sacOpenD i w t => exact map_ack_ite s (map_simSacOpenDWord κ c C i w t s)
  | sacOpenV i w t => exact map_pure_ite s (toSimState_simSacOpenVWord κ c C i w t s)
  | sacVerify i w t => exact map_pure_ite s (toSimState_simSacVerifyWord κ c C i w t s)
  | syncCommitMask sk => exact map_simSyncCommitMaskWord κ c C sk s
  | syncChallenge sk b => exact map_simSyncChallengeWord κ c C sk b s
  | syncRespond sk b => exact map_simSyncRespondWord κ c C sk b s
  | syncVerify sk =>
    rw [simNetWord, AuthGMWSim.simNet, net_map_pure]
    exact toSimState_simSyncVerifyWord κ c C sk s
  | finalizeWire w op =>
    dsimp only [simNetWord, simFinalizeWireWord, AuthGMWSim.simNet]
    cases pivot? C with
    | none => simp only [map_pure, Prod.map_apply, id_eq]
    | some _ =>
      rw [canFinalizeWord_eq, Functor.map_map]
      refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl ?_
        (by simp only [map_pure, Prod.map_apply, id_eq]))
      simp only [map_bind, map_pure, Prod.map_apply, id_eq, corruptWireVoteWord_eq]
      exact bind_congr fun _ => bind_congr fun _ => congrArg pure (Prod.ext rfl
        (AuthGMWSimState.ext (toHybridState_setReadyAll C w s.st) rfl rfl rfl rfl rfl))
  | startOpen i w r => exact map_ack_lift (map_simStartOpenWord κ c C i r w s)
  | sendOpen i w r => exact map_ack_lift (map_simSendOpenWord κ c C i r w s)
  | finalizeOpen w r => exact map_ack_lift (map_simFinalizeOpenWord κ c C r w s)
  | abort =>
    dsimp only [simNetWord, simAbortWord, AuthGMWSim.simNet]
    rw [Functor.map_map]
    refine (apply_ite _ _ _ _).trans (if_congr Iff.rfl
      ((apply_ite _ _ _ _).trans (if_congr Iff.rfl
        (by simp only [map_pure, Prod.map_apply, id_eq]) ?_))
      (by simp only [map_pure, Prod.map_apply, id_eq]))
    simp only [map_bind, map_pure, Prod.map_apply, id_eq]
    exact bind_congr fun _ => congrArg pure (Prod.ext rfl
      (AuthGMWSimState.ext (toHybridState_setAbortAll C s.st) rfl rfl rfl rfl rfl))

/-! ### Execution-machine step simulation and exact UC equivalence -/

private theorem simRun_simNetWord_map {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (s : AuthGMWSimWordState n) {sF : AuthGMWState n}
    (hcap : sF.cap = cap κ) :
    (AuthGMWSim.simRun cap C (simNetWord κ (cap κ) C q s) sF).map
        (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2.toSimState (cap κ), y.2))) =
      (AuthGMWSim.simRun cap C (AuthGMWSim.simNet κ (cap κ) C q (s.toSimState (cap κ))) sF).map
        (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2, y.2))) := by
  by_cases hbad : ∃ i w op, q = .startWire i w op ∧ op.inBounds (cap κ) = false
  · obtain ⟨i, w, op, rfl, hnb⟩ := hbad
    dsimp only [simNetWord, simStartWireWord, AuthGMWSim.simNet]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, AuthGMWSim.simRun_map, AuthGMWSim.simRun_pure, PMF.pure_map]
    · simp only [hi, ↓reduceIte, AuthGMWWireOp.depsReady_eq _ (fun _ => rfl)]
      let runW := fun p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n) =>
        (AuthGMWSim.simRun cap C ((fun s' => (AuthGMWNetR.ack, s')) <$> p) sF).map
          (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2.toSimState (cap κ), y.2)))
      let runA := fun p : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimState n) =>
        (AuthGMWSim.simRun cap C p sF).map
          (fun y => ((.inr (.inl y.1.1) : AuthGMWRealR n), (y.1.2, y.2)))
      refine (apply_ite runW _ _ _).trans ((if_congr Iff.rfl ?_ ?_).trans
        (apply_ite runA _ _ _).symm)
      · have hnv : wireVote i (sF.onBackdoor (.queryWire w op)).1 = false := by
          dsimp only [AuthGMWState.onBackdoor]
          split_ifs <;> simp [wireVote, hcap, hnb]
        simp only [runW, runA, AuthGMWSim.simRun_map, AuthGMWSim.simRun_bind,
          AuthGMWSim.simRun_back, PMF.pure_bind, hnv, Bool.false_eq_true, ↓reduceIte,
          AuthGMWSim.simRun_pure, PMF.pure_map]
      · simp only [runW, runA, AuthGMWSim.simRun_map, AuthGMWSim.simRun_pure, PMF.pure_map]
  · have hib : ∀ i w op, q = .startWire i w op → op.inBounds (cap κ) = true := fun i w op hq =>
      Bool.eq_true_of_not_eq_false fun hnb => hbad ⟨i, w, op, hq, hnb⟩
    rw [← map_simNetWord_of_inBounds κ (cap κ) C q s hib, AuthGMWSim.simRun_map, PMF.map_comp]
    rfl

private theorem simRun_preserves_cap {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (IdealNetSpec n) α) {sF : AuthGMWState n} {c : ℕ}
    (hcap : sF.cap = c) {a : α} {sF' : AuthGMWState n}
    (h : (a, sF') ∈ (AuthGMWSim.simRun cap C prog sF).support) : sF'.cap = c :=
  ProbOracleComp.runWith_invariant (idealNetOracle (fAuthGMW n cap) C) (fun s => s.cap = c)
    (fun q s hs _ s' hmem => by
      rcases q with ⟨i, x⟩ | bq
      · rw [idealNetOracle_inl] at hmem
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte, fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map] at hmem
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸
            (AuthGMWState.onInput_frame i x s).1.trans hs
        · simp only [hi, ↓reduceIte] at hmem
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hs
      · rw [idealNetOracle_inr] at hmem
        simp only [fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map] at hmem
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸
          (AuthGMWState.onBackdoor_fields bq s).1.trans hs)
    prog sF hcap a sF' h

private abbrev SimWordMachine (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fAuthGMW n cap).toProtocol (authGMWSimWord n cap) κ C

private abbrev SimMachine (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C

private def simWordInv (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : (SimWordMachine n cap κ C).State) : Prop :=
  PairWF (st.1 : AuthGMWSimWordState n).hm ∧ (st.2 : AuthGMWState n).cap = cap κ

private def simWordRep (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : (SimWordMachine n cap κ C).State) : (SimMachine n cap κ C).State :=
  ((st.1 : AuthGMWSimWordState n).toSimState (cap κ), (st.2 : AuthGMWState n))

private def StepSim {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWRealQ n)
    (st : (SimWordMachine n cap κ C).State) : Prop :=
  (∀ a st', (a, st') ∈ (Machine.closeEval (((SimWordMachine n cap κ C).handle q).run st)).support →
    simWordInv n cap κ C st') ∧
  (Machine.closeEval (((SimWordMachine n cap κ C).handle q).run st)).map
      (fun y => (y.1, simWordRep n cap κ C y.2)) =
    Machine.closeEval (((SimMachine n cap κ C).handle q).run (simWordRep n cap κ C st))

private theorem execMachine_step_sub_mh {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C (.inr (.inr (.sub 0 subQ))) st := by
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
      (.inr (.inr (.sub 0 subQ)))).run st) =
      let res := routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ
        (st.1 : AuthGMWSimWordState n).mh
      PMF.pure (.inr (.inr ⟨0, res.1⟩),
        (({ (st.1 : AuthGMWSimWordState n) with mh := res.2 }, st.2) :
          (SimWordMachine n cap κ C).State)) :=
    (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
      (.inr (.sub 0 subQ)) st.1 st.2).trans <|
    (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ st.2)).trans (PMF.pure_map _ _)
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle
      (.inr (.inr (.sub 0 subQ)))).run (simWordRep n cap κ C st)) =
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)).mh
      PMF.pure (.inr (.inr ⟨0, res.1⟩),
        (({ (st.1 : AuthGMWSimWordState n).toSimState (cap κ) with mh := res.2 }, st.2) :
          (SimMachine n cap κ C).State)) :=
    AuthGMWSim.closeEval_ideal_subNet_mh cap κ C subQ
      ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
  dsimp only [StepSim]
  rw [hL, hR]
  refine ⟨fun _ _ h => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2 ▸ hst, ?_⟩
  have hrouted : Prod.map id (MultiHComWordState.toMultiHComState n)
      (routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor subQ
        (st.1 : AuthGMWSimWordState n).mh) =
      routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        ((st.1 : AuthGMWSimWordState n).mh.toMultiHComState n) := by
    rcases subQ with ⟨i, x⟩ | bq
    · simp only [routedPure_inl]
      split_ifs
      · have h := (st.1 : AuthGMWSimWordState n).mh.stepInput_toMultiHComState i x
        exact Prod.ext (congrArg Sum.inl (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
      · rfl
    · simp only [routedPure_inr]
      have h := (st.1 : AuthGMWSimWordState n).mh.stepBackdoor_toMultiHComState bq
      exact Prod.ext (congrArg Sum.inr (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  exact (PMF.pure_map _ _).trans (congrArg PMF.pure (Prod.ext
    (congrArg (fun r => (Sum.inr (Sum.inr ⟨0, r⟩) : AuthGMWRealR n)) (Prod.ext_iff.mp hrouted).1)
    (Prod.ext (AuthGMWSimState.ext rfl (Prod.ext_iff.mp hrouted).2 rfl rfl rfl rfl) rfl)))

private theorem execMachine_step_sub_pair {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C (.inr (.inr (.sub e.succ subQ))) st := by
  let s : AuthGMWSimWordState n := st.1
  let sF : AuthGMWState n := st.2
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
      (.inr (.inr (.sub e.succ subQ)))).run st) =
      (simPairRoutedWord κ C e subQ (s.hm e)).eval.map fun res =>
        (.inr (.inr ⟨e.succ, res.1⟩),
          (({ s with hm := Function.update s.hm e res.2 }, sF) :
            (SimWordMachine n cap κ C).State)) := by
    refine (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
      (.inr (.sub e.succ subQ)) s sF).trans ?_
    change PMF.map (fun x : (AuthGMWRealR n × AuthGMWSimWordState n) × AuthGMWState n =>
        (x.1.1, x.1.2, x.2))
      (AuthGMWSim.simRun cap C
        (ProbOracleComp.sample (simPairRoutedWord κ C e subQ (s.hm e)) >>= fun res =>
          pure (.inr (.inr ⟨e.succ, res.1⟩), { s with hm := Function.update s.hm e res.2 })) sF) = _
    rw [AuthGMWSim.simRun_bind, AuthGMWSim.simRun_sample, PMF.bind_map, PMF.map_bind]
    simp only [Function.comp_apply, AuthGMWSim.simRun_pure, PMF.pure_map]
    rfl
  let g : RoutedNetR HComMulOutput HComMulBackR × HComMulState →
      AuthGMWRealR n × (SimMachine n cap κ C).State := fun res =>
    (.inr (.inr ⟨e.succ, res.1⟩),
      (({ s.toSimState (cap κ) with hm := Function.update (s.toSimState (cap κ)).hm e res.2 },
        sF) : (SimMachine n cap κ C).State))
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle
      (.inr (.inr (.sub e.succ subQ)))).run (simWordRep n cap κ C st)) =
      (AuthGMWSim.simPairRouted κ C e subQ ((s.toSimState (cap κ)).hm e)).eval.map g :=
    AuthGMWSim.closeEval_ideal_subNet_pair cap κ C e subQ (s.toSimState (cap κ)) sF
  dsimp only [StepSim]
  rw [hL, hR]
  refine ⟨fun _ _ h => ?_, ?_⟩
  · obtain ⟨res, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    exact ⟨pairWF_update hst.1 e (wf_simPairRoutedWord κ C e subQ (hst.1 e) hmem), hst.2⟩
  · calc
      PMF.map (fun y : AuthGMWRealR n × (SimWordMachine n cap κ C).State =>
            (y.1, simWordRep n cap κ C y.2))
          (PMF.map _ (simPairRoutedWord κ C e subQ (s.hm e)).eval)
          = PMF.map (g ∘ Prod.map id HComMulWordState.toHComMulState)
              (simPairRoutedWord κ C e subQ (s.hm e)).eval := by
            refine (PMF.map_comp _ _ _).trans (congrArg (fun f => PMF.map f _)
              (funext fun res => Prod.ext rfl (Prod.ext ?_ rfl)))
            exact AuthGMWSimState.ext rfl rfl (toPairMap_update s.hm e res.2) rfl rfl rfl
      _ = PMF.map g ((simPairRoutedWord κ C e subQ (s.hm e)).eval.map
            (Prod.map id HComMulWordState.toHComMulState)) := (PMF.map_comp _ _ _).symm
      _ = PMF.map g (AuthGMWSim.simPairRouted κ C e subQ ((s.toSimState (cap κ)).hm e)).eval :=
            congrArg (PMF.map g) (eval_simPairRoutedWord_toHComMulState κ C e subQ (s.hm e)
              (hst.1 e))

private theorem execMachine_step_party {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : (SimWordMachine n cap κ C).State)
    (hst : simWordInv n cap κ C st) : StepSim cap κ C (.inl (i, x)) st := by
  have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle (.inl (i, x))).run st) =
      if i ∈ C then PMF.pure (none, st)
      else PMF.pure ((AuthGMWState.onInput i x st.2).1,
        ((st.1, (AuthGMWState.onInput i x st.2).2) : (SimWordMachine n cap κ C).State)) := by
    refine (closeEval_execMachine_ideal_inl (fAuthGMW n cap) (authGMWSimWord n cap) κ C i x
      st).trans ?_
    by_cases hi : i ∈ C <;>
      simp only [hi, ↓reduceIte, fAuthGMW, StateT.run, ProbComp.eval_pure, PMF.pure_map] <;> rfl
  have hR : Machine.closeEval (((SimMachine n cap κ C).handle (.inl (i, x))).run
      (simWordRep n cap κ C st)) =
      if i ∈ C then PMF.pure (none, simWordRep n cap κ C st)
      else PMF.pure ((AuthGMWState.onInput i x st.2).1,
        (((st.1 : AuthGMWSimWordState n).toSimState (cap κ),
          (AuthGMWState.onInput i x st.2).2) : (SimMachine n cap κ C).State)) := by
    refine (AuthGMWSim.closeEval_ideal_party cap κ C i x
      ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2).trans ?_
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, simWordRep] <;> rfl
  dsimp only [StepSim]
  rw [hL, hR]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
    exact ⟨fun _ _ h => h.2 ▸ hst, trivial⟩
  · simp only [hi, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff]
    exact ⟨fun _ _ h => (Prod.mk.inj h).2 ▸ ⟨hst.1, (AuthGMWState.onInput_frame i x st.2).1.trans
      hst.2⟩, rfl⟩

private theorem execMachine_authGMWSimWord_step {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × AuthGMWInput n) ⊕ AuthGMWRealQ n)
    (st : (SimWordMachine n cap κ C).State) (hst : simWordInv n cap κ C st) :
    StepSim cap κ C q st := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨j, subQ⟩))
  · exact execMachine_step_party cap κ C i x st hst
  · have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle (.inr (.inl (i, x)))).run st) =
        PMF.pure (.inl none, st) :=
      (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
        (.inl (i, x)) st.1 st.2).trans <|
      (congrArg (PMF.map _)
        (ProbOracleComp.runWith_pure _ ((.inl none : AuthGMWRealR n), st.1) st.2)).trans
        (PMF.pure_map _ _)
    have hR : Machine.closeEval (((SimMachine n cap κ C).handle (.inr (.inl (i, x)))).run
        (simWordRep n cap κ C st)) = PMF.pure (.inl none, simWordRep n cap κ C st) :=
      AuthGMWSim.closeEval_ideal_routedParty cap κ C i x
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
    dsimp only [StepSim]
    rw [hL, hR]
    simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
    exact ⟨fun _ _ h => h.2 ▸ hst, trivial⟩
  · have hL : Machine.closeEval (((SimWordMachine n cap κ C).handle
        (.inr (.inr (.outer nq)))).run st) =
        (AuthGMWSim.simRun cap C (simNetWord κ (cap κ) C nq st.1) st.2).map
          fun ((rep, s'), sF') =>
            (.inr (.inl rep), ((s', sF') : (SimWordMachine n cap κ C).State)) :=
      (closeEval_execMachine_ideal_inr (fAuthGMW n cap) (authGMWSimWord n cap) κ C
        (.inr (.outer nq)) st.1 st.2).trans <|
      (congrArg (PMF.map _) (ProbOracleComp.runWith_map _
        (fun res : AuthGMWNetR × AuthGMWSimWordState n =>
          ((.inr (.inl res.1) : AuthGMWRealR n), res.2))
        (simNetWord κ (cap κ) C nq st.1) st.2)).trans (PMF.map_comp _ _ _)
    have hR : Machine.closeEval (((SimMachine n cap κ C).handle
        (.inr (.inr (.outer nq)))).run (simWordRep n cap κ C st)) =
        (AuthGMWSim.simRun cap C
          (AuthGMWSim.simNet κ (cap κ) C nq ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)))
          st.2).map fun ((rep, s'), sF') =>
            (.inr (.inl rep), ((s', sF') : (SimMachine n cap κ C).State)) :=
      AuthGMWSim.closeEval_ideal_net cap κ C nq
        ((st.1 : AuthGMWSimWordState n).toSimState (cap κ)) st.2
    dsimp only [StepSim]
    rw [hL, hR]
    refine ⟨fun _ _ h => ?_, ?_⟩
    · obtain ⟨⟨⟨r, sW'⟩, sF'⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact ⟨allOut_simNetWord_pairWF κ (cap κ) C nq hst.1 (r, sW')
          (ProbOracleComp.mem_support_of_mem _ hmem),
        simRun_preserves_cap cap C _ hst.2 hmem⟩
    · exact (PMF.map_comp _ _ _).trans (simRun_simNetWord_map cap κ C nq st.1 hst.2)
  · exact Fin.cases (fun subQ => execMachine_step_sub_mh cap κ C subQ st hst)
      (fun e subQ => execMachine_step_sub_pair cap κ C e subQ st hst) j subQ

end AuthGMWSimWordState

/-- Exact UC execution equivalence between `authGMWSimWord n cap` and `authGMWSim n cap` against
`fAuthGMW n cap`, for every party count `n : ℕ` (including `n = 0` and `n = 1`), capacity schedule
`cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input
`z`. -/
theorem eval_exec_authGMWSimWord_eq (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMW n cap).toProtocol (authGMWSimWord n cap) C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval := by
  let init₁ : (AuthGMWSimWordState.SimWordMachine n cap κ C).State :=
    (AuthGMWSimWordState.init n κ (cap κ) C,
      ({ cap := cap κ, canAbort := decide C.Nonempty } : AuthGMWState n))
  let init₂ : (AuthGMWSimWordState.SimMachine n cap κ C).State :=
    (AuthGMWSim.initState n κ (cap κ) C,
      ({ cap := cap κ, canAbort := decide C.Nonempty } : AuthGMWState n))
  have hinit₁ : (AuthGMWSimWordState.SimWordMachine n cap κ C).init.eval = PMF.pure init₁ := by
    simp only [init₁, AuthGMWSimWordState.SimWordMachine, execMachine, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, authGMWSimWord, fAuthGMW, IdealFunctionality.toProtocol,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (AuthGMWSimWordState.SimMachine n cap κ C).init.eval = PMF.pure init₂ :=
    AuthGMWSim.eval_ideal_init cap κ C
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((AuthGMWSimWordState.SimWordMachine n cap κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((AuthGMWSimWordState.SimMachine n cap κ C).handle q).run st))
    (AuthGMWSimWordState.simWordRep n cap κ C) (AuthGMWSimWordState.simWordInv n cap κ C)
    (fun q st h => (AuthGMWSimWordState.execMachine_authGMWSimWord_step cap κ C q st h).1)
    (fun q st h => (AuthGMWSimWordState.execMachine_authGMWSimWord_step cap κ C q st h).2)
    (Z κ z) init₁ ⟨AuthGMWSimWordState.pairWF_init n κ (cap κ) C, rfl⟩).trans ?_
  rw [show AuthGMWSimWordState.simWordRep n cap κ C init₁ = init₂ from
    Prod.ext (AuthGMWSimWordState.toSimState_init n κ (cap κ) C) rfl]

/-- Exact UC execution equivalence between `(fAuthGMWWord n cap, authGMWSimWord n cap)` and
`(fAuthGMW n cap, authGMWSim n cap)` for every party count `n : ℕ` (including `n = 0` and `n = 1`),
capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary input `z`. -/
theorem eval_exec_fAuthGMWWord_authGMWSimWord_eq (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fAuthGMWWord n cap).toProtocol (authGMWSimWord n cap) C Z κ z).eval =
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval :=
  (eval_exec_fAuthGMWWord_eq n cap (authGMWSimWord n cap) C Z κ z).trans
    (eval_exec_authGMWSimWord_eq n cap C Z κ z)

/-! ### Checked boundary witness -/

/- Boundary `n = 0`: both `eval_exec_authGMWSimWord_eq` and
`eval_exec_fAuthGMWWord_authGMWSimWord_eq` hold with empty party set. -/
private example
    (Z : Environment 0 (AuthGMWInput 0) AuthGMWOutput (AuthGMWRealQ 0) (AuthGMWRealR 0)) :
    (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z 0 []).eval ∧
    (exec (fAuthGMWWord 0 fun _ => 0).toProtocol (authGMWSimWord 0 fun _ => 0) ∅ Z 0 []).eval =
      (exec (fAuthGMW 0 fun _ => 0).toProtocol (authGMWSim 0 fun _ => 0) ∅ Z 0 []).eval :=
  ⟨eval_exec_authGMWSimWord_eq 0 _ ∅ Z 0 [],
    eval_exec_fAuthGMWWord_authGMWSimWord_eq 0 _ ∅ Z 0 []⟩

end Cslib.Crypto.Protocols.UC

end

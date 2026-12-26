/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.FoldConst
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Certificates for Pure `authGMWSimWord` Helpers

Certifies `ComputableInPolyTime` in composed `{γ : Type} {eg : γ ↪ List Bool}` form for
`AuthGMWSimWordState.init`, finite/unary simulator primitives, `MultiHComWordState`/
`HComMulWordState`/`PairMapWord` pure shadow helpers, and every deterministic peer collector,
readiness guard, corrupt-error vote, and pure simulator step in `AuthGMWSimWordState.Core` (#1212).

All certificates reuse the existing `AuthGMWWordState` state-codec and slot-layout certificates
(`AuthGMWWordState.StateCodec`), `ComputableInPolyTime.finFn`/`finFn_apply'`/`finFn_update`/
`foldlConst`/`sumElimWithInput`, `List.foldl_filter`, `MultiHComWordState`
(`computable_multiHComWord_{xorBits,stepInput,stepBackdoor}`), and `HComMulWordState`
(`computable_hcomMulWord_{setBankOpened,simProveAnd,canComputeMul,stepInput}`) step lemmas without
duplicating combinators; internal-only stepping-stone helpers stay `private`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_init`, `computable_pivot?`,
  `computable_isPivot`, `computable_isPad1MulId`, `computable_wireVote`, `computable_openVote`:
  initial word state and finite/unary simulator primitives (paired with
  `encAuthGMWSimWordState_*_polyTime` in `Core`).
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_mhBitWord`,
  `computable_mhCommitWord`, `computable_mhSetOpenedWord`, `computable_hmStepWord`,
  `computable_pairReplyWord`, `computable_pairMulShareWord`, `computable_updPairWord`,
  `computable_applyPairPeersWord`: shadow subroutine helpers.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_collectPeerMHOpenWord`,
  `computable_collectPeerOpenWord`, `computable_sacCommitCoinOkWord`,
  `computable_sacOpenCoinOkWord`, `computable_canFinalizeWord`,
  `computable_corruptWireVoteWord`: peer collectors, readiness checks, and corrupt-party votes.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.computable_simPairComputeMulWith`,
  `computable_simInitZeroWord`, `computable_simStartWireBodyWord`,
  `computable_simFinishInputWord`, `computable_simFinishAndWord`,
  `computable_simSacStartBodyWord`, `computable_simSacFinishProdWord`,
  `computable_simSacOpenVWord`, `computable_simSacVerifyWord`,
  `computable_simSyncCommitBodyWord`, `computable_simSyncRespondBodyWord`,
  `computable_simSyncVerifyWord`, `computable_simSendOpenBodyWord`,
  `computable_routedMultiHComWord`, `computable_routedPairInWord`: pure deterministic simulator
  transitions and routed subroutine steps.

## Scope and guarantees

All certificates live in this library's fixed-`n`, static-corruption, pull-based word-port UC model
(`Execution.lean`, `HetMultiSession.lean`, #1212); no equivalence with interactive Turing machine UC
[Canetti2020] is claimed. Outer oracle-PPT handler bounds and full simulator PPT composition remain
follow-up work under #1212.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

open Turing.MultiTapeTM
open AuthGMWSim (edgeParty edgeCorrupt roleShare pivot? isPivot isPad1MulId wireVote openVote)
open AuthGMWWordState (HybridState PartyState encHybridState encPartyState)
open scoped Cslib.Crypto.Protocols.UC AuthGMWWordState

/-! ### Pair-lookup and finite simulator primitives -/

private theorem computable_findPair_elim {n : ℕ} {γ β : Type} {eg : γ ↪ List Bool}
    {eb : β ↪ List Bool} {hm : γ → PairMapWord n} {i j : γ → Fin n}
    (dflt : γ → β) (f : Fin 2 → γ → HComMulWordState → β)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hdflt : ComputableInPolyTime dflt eg eb)
    (hf : ∀ role : Fin 2, ∀ e : Fin (pairCount n),
      ComputableInPolyTime (fun a => hm a e) eg encHComMulWordState →
      ComputableInPolyTime (fun a => f role a (hm a e)) eg eb) :
    ComputableInPolyTime
      (fun a => match findPair? (i a) (j a) with
        | some e => f (pairRoleOf (i a) (j a)) a (hm a e)
        | none => dflt a)
      eg eb := by
  refine (hi.prod hj).finite_cases
    (branch := fun (ij : Fin n × Fin n) a => match findPair? ij.1 ij.2 with
      | some e => f (pairRoleOf ij.1 ij.2) a (hm a e)
      | none => dflt a)
    fun ⟨i₀, j₀⟩ => ?_
  dsimp only [findPair?]
  by_cases hne : i₀ ≠ j₀
  · simp only [dite_eq_left hne]
    exact hf (pairRoleOf i₀ j₀) (findPair i₀ j₀ hne)
      ((ComputableInPolyTime.finFn_apply encHComMulWordState (findPair i₀ j₀ hne)).comp hhm)
  · simp only [dite_eq_right hne]
    exact hdflt

/-- `AuthGMWSim.pivot?` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_pivot? {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {C : γ → Finset (Fin n)} (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n)))) :
    ComputableInPolyTime (fun a => pivot? (C a)) eg (encSilentOption (encFinEnum (Fin n))) :=
  (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => pivot? S)).comp hC

/-- `AuthGMWSim.isPivot` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_isPivot {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {C : γ → Finset (Fin n)} {i : γ → Fin n}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => isPivot (C a) (i a)) eg encBool :=
  (ComputableInPolyTime.of_finite (fun p : Finset (Fin n) × Fin n => isPivot p.1 p.2)).comp
    (hC.prod hi)

/-- `AuthGMWSim.isPad1MulId` is polynomial-time from unary `κ` and binary `mId`. -/
@[scoped fun_prop] theorem computable_isPad1MulId {γ : Type} {eg : γ ↪ List Bool}
    {κ mId : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary) (hm : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun a => isPad1MulId (κ a) (mId a)) eg encBool := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  realize_ppt [isPad1MulId, mpGMWMulStride]

@[local fun_prop] private theorem computable_roleShare {γ : Type} {eg : γ ↪ List Bool}
    {r : γ → Fin 2} {uv : γ → Bool × Bool}
    (hr : ComputableInPolyTime r eg (encFinEnum (Fin 2)))
    (huv : ComputableInPolyTime uv eg (encProd encBool encBool)) :
    ComputableInPolyTime (fun a => roleShare (r a) (uv a)) eg encBool :=
  (ComputableInPolyTime.of_finite (fun p : Fin 2 × Bool × Bool => roleShare p.1 p.2)).comp
    (hr.prod huv)

/-- `AuthGMWSim.wireVote` is polynomial-time over `(authGMWBackPort n).reply`. -/
@[scoped fun_prop] theorem computable_wireVote {n : ℕ} [NeZero n] {γ : Type} {eg : γ ↪ List Bool}
    {i : γ → Fin n} {br : γ → AuthGMWBackR n}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hbr : ComputableInPolyTime br eg (authGMWBackPort n).reply) :
    ComputableInPolyTime (fun a => wireVote (i a) (br a)) eg encBool := by
  have := finite_authGMWBackR n
  exact (ComputableInPolyTime.of_finite
    (fun p : Fin n × AuthGMWBackR n => wireVote p.1 p.2)).comp (hi.prod hbr)

/-- `AuthGMWSim.openVote` is polynomial-time over `(authGMWBackPort n).reply`. -/
@[scoped fun_prop] theorem computable_openVote {n : ℕ} [NeZero n] {γ : Type} {eg : γ ↪ List Bool}
    {i : γ → Fin n} {br : γ → AuthGMWBackR n}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hbr : ComputableInPolyTime br eg (authGMWBackPort n).reply) :
    ComputableInPolyTime (fun a => openVote (i a) (br a)) eg encBool := by
  have := finite_authGMWBackR n
  exact (ComputableInPolyTime.of_finite
    (fun p : Fin n × AuthGMWBackR n => openVote p.1 p.2)).comp (hi.prod hbr)

/-! ### `AuthGMWSimWordState.init` -/

/-- `AuthGMWSimWordState.init` is polynomial-time from unary `κ`, binary `c`, and finite `C`. -/
@[scoped fun_prop] theorem computable_init {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {κ c : γ → ℕ} {C : γ → Finset (Fin n)}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n)))) :
    ComputableInPolyTime (fun a => init n (κ a) (c a) (C a)) eg (encAuthGMWSimWordState n) := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  have hhm : ComputableInPolyTime
      (fun a => fun e : Fin (pairCount n) =>
        HComMulWordState.init (1 + mpGMWPairStride (κ a) * c a) (edgeCorrupt (C a) e))
      eg (encFinFn (pairCount n) encHComMulWordState) :=
    ComputableInPolyTime.finFn fun e => by
      have hed : ComputableInPolyTime (fun a => edgeCorrupt (C a) e) eg
          (encFinite (Finset (Fin 2))) :=
        (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => edgeCorrupt S e)).comp hC
      have hc0 : ComputableInPolyTime (fun a => decide ((0 : Fin 2) ∈ edgeCorrupt (C a) e)) eg
          encBool :=
        (ComputableInPolyTime.of_finite (fun S : Finset (Fin 2) => decide ((0 : Fin 2) ∈ S))).comp
          hed
      have hc1 : ComputableInPolyTime (fun a => decide ((1 : Fin 2) ∈ edgeCorrupt (C a) e)) eg
          encBool :=
        (ComputableInPolyTime.of_finite (fun S : Finset (Fin 2) => decide ((1 : Fin 2) ∈ S))).comp
          hed
      realize_ppt [HComMulWordState.init, HComAndWordState.init, HCom2WordState.init,
        HComWordState.init, mpGMWPairStride]
  realize_ppt [init, MultiHComWordState.init, mpGMWMultiStride]

/-! ### Shadow subroutine and `PairMapWord` helpers -/

/-- `mhBitWord` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mhBitWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {mh : γ → MultiHComWordState} {k : γ → Fin n} {id : γ → ℕ}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hk : ComputableInPolyTime k eg (encFinEnum (Fin n)))
    (hid : ComputableInPolyTime id eg encNat) :
    ComputableInPolyTime (fun a => mhBitWord (mh a) (k a) (id a)) eg encBool := by
  realize_ppt [mhBitWord]

@[local fun_prop] private theorem computable_mhReplyWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {mh : γ → MultiHComWordState} {i : γ → Fin n} {x : γ → MultiHComInput n}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hx : ComputableInPolyTime x eg (encMultiHComInput n)) :
    ComputableInPolyTime (fun a => mhReplyWord (mh a) (i a) (x a))
      eg (encSilentOption (encMultiHComOutput n)) := by
  realize_ppt [mhReplyWord]

/-- `mhCommitWord` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mhCommitWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {mh : γ → MultiHComWordState} {i : γ → Fin n} {id : γ → ℕ} {b : γ → Bool}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hid : ComputableInPolyTime id eg encNat)
    (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun a => mhCommitWord (mh a) (i a) (id a) (b a))
      eg encMultiHComWordState := by
  realize_ppt [mhCommitWord]

/-- `mhSetOpenedWord` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mhSetOpenedWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {mh : γ → MultiHComWordState} {i : γ → Fin n} {ids : γ → List ℕ} {v : γ → Bool}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids eg (encList encNat))
    (hv : ComputableInPolyTime v eg encBool) :
    ComputableInPolyTime (fun a => mhSetOpenedWord (mh a) (i a) (ids a) (v a))
      eg encMultiHComWordState := by
  realize_ppt [mhSetOpenedWord]

@[local fun_prop] private theorem computable_mhCommitCrossAllWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ w : γ → ℕ} {i : γ → Fin n} {cross : γ → Fin n → Bool}
    {mh : γ → MultiHComWordState}
    (hκ : ComputableInPolyTime κ eg encUnary) (hw : ComputableInPolyTime w eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hc : ComputableInPolyTime cross eg (encFinFn n encBool))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState) :
    ComputableInPolyTime (fun a => mhCommitCrossAllWord (κ a) (w a) (i a) (cross a) (mh a))
      eg encMultiHComWordState := by
  refine ComputableInPolyTime.foldlConst (List.finRange n) hmh fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ × MultiHComWordState => j)
      (encProd eg encMultiHComWordState) (encFinEnum (Fin n)) := .const j
  have hcj : ComputableInPolyTime (fun p : γ × MultiHComWordState => cross p.1 j)
      (encProd eg encMultiHComWordState) encBool :=
    (ComputableInPolyTime.finFn_apply encBool j).comp (hc.comp (.fst _ _))
  realize_ppt

/-- `hmStepWord` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hmStepWord {γ : Type} {eg : γ ↪ List Bool}
    {role : γ → Fin 2} {x : γ → HComMulInput} {s : γ → HComMulWordState}
    (hr : ComputableInPolyTime role eg (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x eg encHComMulInput)
    (hs : ComputableInPolyTime s eg encHComMulWordState) :
    ComputableInPolyTime (fun a => hmStepWord (role a) (x a) (s a)) eg encHComMulWordState := by
  have hres : ComputableInPolyTime (fun a => (s a).stepInput (role a) (x a))
      eg (encProd (encSilentOption encHComMulOutput) encHComMulWordState) :=
    computable_hcomMulWord_stepInput.comp ((hr.prod hx).prod hs)
  realize_ppt [hmStepWord]

/-- `pairReplyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_pairReplyWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {hm : γ → PairMapWord n} {i j : γ → Fin n} {x : γ → HComMulInput}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hx : ComputableInPolyTime x eg encHComMulInput) :
    ComputableInPolyTime (fun a => pairReplyWord (hm a) (i a) (j a) (x a))
      eg (encSilentOption encHComMulOutput) := by
  refine computable_findPair_elim (fun _ => none)
    (fun role a st => (st.stepInput role (x a)).1) hhm hi hj (.const none) fun role _ hst => ?_
  have hstep : ComputableInPolyTime (fun a => (hm a _).stepInput role (x a))
      eg (encProd (encSilentOption encHComMulOutput) encHComMulWordState) :=
    computable_hcomMulWord_stepInput.comp (((ComputableInPolyTime.const role).prod hx).prod hst)
  realize_ppt

/-- `pairMulShareWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_pairMulShareWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {hm : γ → PairMapWord n} {i j : γ → Fin n} {mId : γ → ℕ}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hmId : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun a => pairMulShareWord (hm a) (i a) (j a) (mId a)) eg encBool :=
  computable_findPair_elim (fun _ => false)
    (fun role a st => match st.flags.shares.lookup (mId a) with
      | some uv => roleShare role uv | none => false)
    hhm hi hj (.const false) fun role _ hst => by
      have hr : ComputableInPolyTime (fun _ : γ => role) eg (encFinEnum (Fin 2)) := .const role
      realize_ppt

/-- `updPairWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_updPairWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {i j : γ → Fin n} {g : γ → Fin 2 → HComMulWordState → HComMulWordState}
    {hm : γ → PairMapWord n}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hg : ComputableInPolyTime (fun p : (γ × Fin 2) × HComMulWordState => g p.1.1 p.1.2 p.2)
      (encProd (encProd eg (encFinEnum (Fin 2))) encHComMulWordState) encHComMulWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState)) :
    ComputableInPolyTime (fun a => updPairWord (i a) (j a) (g a) (hm a))
      eg (encFinFn (pairCount n) encHComMulWordState) := by
  refine (hi.prod hj).finite_cases
    (branch := fun ij a => updPairWord ij.1 ij.2 (g a) (hm a)) fun ⟨i₀, j₀⟩ => ?_
  dsimp only [updPairWord, findPair?]
  by_cases hne : i₀ ≠ j₀
  · simp only [dite_eq_left hne]
    have hr : ComputableInPolyTime (fun _ : γ => pairRoleOf i₀ j₀) eg (encFinEnum (Fin 2)) :=
      .const _
    have hme : ComputableInPolyTime (fun a => hm a (findPair i₀ j₀ hne)) eg
        encHComMulWordState :=
      (ComputableInPolyTime.finFn_apply encHComMulWordState _).comp hhm
    have hv : ComputableInPolyTime (fun a => g a (pairRoleOf i₀ j₀) (hm a (findPair i₀ j₀ hne)))
        eg encHComMulWordState :=
      hg.comp (by
        realize_ppt : ComputableInPolyTime
          (fun a => ((a, pairRoleOf i₀ j₀), hm a (findPair i₀ j₀ hne)))
          eg (encProd (encProd eg (encFinEnum (Fin 2))) encHComMulWordState))
    have he : ComputableInPolyTime (fun _ : γ => findPair i₀ j₀ hne) eg
        (encFinEnum (Fin (pairCount n))) := .const _
    realize_ppt
  · simp only [dite_eq_right hne]
    exact hhm

/-- `applyPairPeersWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_applyPairPeersWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {i : γ → Fin n} {g : γ → Fin 2 → Fin n → HComMulWordState → HComMulWordState}
    {hm : γ → PairMapWord n}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hg : ComputableInPolyTime
        (fun p : (γ × Fin 2 × Fin n) × HComMulWordState => g p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd eg (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin n))))
        encHComMulWordState)
      encHComMulWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState)) :
    ComputableInPolyTime (fun a => applyPairPeersWord (i a) (g a) (hm a))
      eg (encFinFn (pairCount n) encHComMulWordState) := by
  refine ComputableInPolyTime.finFn fun e => ?_
  have hst : ComputableInPolyTime (fun a => hm a e) eg encHComMulWordState :=
    (ComputableInPolyTime.finFn_apply encHComMulWordState e).comp hhm
  refine hi.finite_cases (branch := fun i₀ a => applyPairPeersWord i₀ (g a) (hm a) e)
    fun i₀ => ?_
  dsimp only [applyPairPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i₀ with
  | none => exact hst
  | some role =>
    have hp : ComputableInPolyTime
        (fun a => ((a, role, edgeParty e (1 - role)), hm a e)) eg
        (encProd (encProd eg (encProd (encFinEnum (Fin 2)) (encFinEnum (Fin n))))
          encHComMulWordState) := by
      have hr : ComputableInPolyTime (fun _ : γ => role) eg (encFinEnum (Fin 2)) := .const role
      have hp' : ComputableInPolyTime (fun _ : γ => edgeParty e (1 - role)) eg
          (encFinEnum (Fin n)) := .const _
      realize_ppt
    exact hg.comp hp

/-! ### Pure peer collectors, readiness guards, and corrupt-error helpers -/

private theorem computable_optBoolCombine (op : Bool → Bool → Bool) :
    ComputableInPolyTime
      (fun p : Option Bool × Option Bool =>
        match p.1, p.2 with | some u1, some u2 => some (op u1 u2) | _, _ => none)
      (encProd (encSilentOption encBool) (encSilentOption encBool))
      (encSilentOption encBool) := .of_finite _

@[local fun_prop] private theorem computable_foldOptXorPeersWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {i : γ → Fin n} {f : γ → Fin n → Option Bool}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hf : ComputableInPolyTime (fun p : γ × Fin n => f p.1 p.2)
      (encProd eg (encFinEnum (Fin n))) (encSilentOption encBool)) :
    ComputableInPolyTime (fun a => foldOptXorPeersWord (i a) (f a)) eg
      (encSilentOption encBool) := by
  refine ComputableInPolyTime.foldlConst (List.finRange n) (.const (some false)) fun j _ => ?_
  have hj : ComputableInPolyTime (fun p : γ × Option Bool => j)
      (encProd eg (encSilentOption encBool)) (encFinEnum (Fin n)) := .const j
  have hfj : ComputableInPolyTime (fun p : γ × Option Bool => f p.1 j)
      (encProd eg (encSilentOption encBool)) (encSilentOption encBool) :=
    hf.comp ((ComputableInPolyTime.fst _ _).prod hj)
  have hcomb := computable_optBoolCombine (· ^^ ·)
  realize_ppt

@[local fun_prop] private theorem computable_allPeersWord {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {i : γ → Fin n} {P : γ → Fin n → Bool}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hP : ComputableInPolyTime (fun p : γ × Fin n => P p.1 p.2)
      (encProd eg (encFinEnum (Fin n))) encBool) :
    ComputableInPolyTime (fun a => allPeersWord (i a) (P a)) eg encBool := by
  refine ComputableInPolyTime.foldlConst (List.finRange n) (.const true) fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ × Bool => j)
      (encProd eg encBool) (encFinEnum (Fin n)) := .const j
  have hPj : ComputableInPolyTime (fun p : γ × Bool => P p.1 j) (encProd eg encBool) encBool :=
    hP.comp ((ComputableInPolyTime.fst _ _).prod hj)
  realize_ppt

/-- `collectPeerMHOpenWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_collectPeerMHOpenWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {mh : γ → MultiHComWordState} {i : γ → Fin n} {ids : γ → List ℕ}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids eg (encList encNat)) :
    ComputableInPolyTime (fun a => collectPeerMHOpenWord (mh a) (i a) (ids a))
      eg (encSilentOption encBool) := by
  realize_ppt [collectPeerMHOpenWord]

@[local fun_prop] private theorem computable_collectPeerMulWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {hm : γ → PairMapWord n} {i : γ → Fin n} {mId : γ → ℕ}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hmId : ComputableInPolyTime mId eg encNat) :
    ComputableInPolyTime (fun a => collectPeerMulWord (hm a) (i a) (mId a))
      eg (encSilentOption encBool) := by
  realize_ppt [collectPeerMulWord]

@[local fun_prop] private theorem computable_collectPeerMulPairXorWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {hm : γ → PairMapWord n} {i : γ → Fin n} {m1 m2 : γ → ℕ}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hm1 : ComputableInPolyTime m1 eg encNat) (hm2 : ComputableInPolyTime m2 eg encNat) :
    ComputableInPolyTime (fun a => collectPeerMulPairXorWord (hm a) (i a) (m1 a) (m2 a))
      eg (encSilentOption encBool) := by
  have hcomb := computable_optBoolCombine (· ^^ ·)
  realize_ppt [collectPeerMulPairXorWord]

@[local fun_prop] private theorem computable_collectPeerCrossWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {hm : γ → PairMapWord n} {i : γ → Fin n} {m1 m2 : γ → ℕ}
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hm1 : ComputableInPolyTime m1 eg encNat) (hm2 : ComputableInPolyTime m2 eg encNat) :
    ComputableInPolyTime (fun a => collectPeerCrossWord (hm a) (i a) (m1 a) (m2 a))
      eg (encProd encBool (encFinFn n encBool)) := by
  have hinit : ComputableInPolyTime (fun _ : γ => (true, fun _ : Fin n => false))
      eg (encProd encBool (encFinFn n encBool)) := .const _
  refine ComputableInPolyTime.foldlConst (List.finRange n) hinit fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ × (Bool × (Fin n → Bool)) => j)
      (encProd eg (encProd encBool (encFinFn n encBool))) (encFinEnum (Fin n)) := .const j
  have hstep : ComputableInPolyTime
      (fun p : (Bool × (Fin n → Bool)) × (Option Bool × Option Bool) =>
        match p.2.1, p.2.2 with
        | some u1, some u2 => (p.1.1, Function.update p.1.2 j (u1 ^^ u2))
        | _, _ => (false, p.1.2))
      (encProd (encProd encBool (encFinFn n encBool))
        (encProd (encSilentOption encBool) (encSilentOption encBool)))
      (encProd encBool (encFinFn n encBool)) := .of_finite _
  realize_ppt

/-- `collectPeerOpenWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_collectPeerOpenWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ w : γ → ℕ} {hm : γ → PairMapWord n} {r : γ → Fin n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hw : ComputableInPolyTime w eg encNat)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hr : ComputableInPolyTime r eg (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => collectPeerOpenWord (κ a) (w a) (hm a) (r a))
      eg (encSilentOption encBool) := by
  have hcomb := computable_optBoolCombine (fun pad d => d ^^ pad)
  realize_ppt [collectPeerOpenWord]

/-- `sacCommitCoinOkWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_sacCommitCoinOkWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ w t : γ → ℕ} {i : γ → Fin n} {p : γ → PartyState n}
    {mh : γ → MultiHComWordState}
    (hκ : ComputableInPolyTime κ eg encUnary) (hw : ComputableInPolyTime w eg encNat)
    (ht : ComputableInPolyTime t eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p eg (encPartyState n))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState) :
    ComputableInPolyTime
      (fun a => sacCommitCoinOkWord (κ a) (w a) (t a) (i a) (p a) (mh a)) eg encBool := by
  dsimp only [sacCommitCoinOkWord]
  refine computable_allPeersWord hi ?_
  have hj : ComputableInPolyTime (fun q : γ × Fin n => q.2)
      (encProd eg (encFinEnum (Fin n))) (encFinEnum (Fin n)) := .snd _ _
  realize_ppt

/-- `sacOpenCoinOkWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_sacOpenCoinOkWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ w t : γ → ℕ} {i : γ → Fin n} {mh : γ → MultiHComWordState}
    (hκ : ComputableInPolyTime κ eg encUnary) (hw : ComputableInPolyTime w eg encNat)
    (ht : ComputableInPolyTime t eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState) :
    ComputableInPolyTime
      (fun a => sacOpenCoinOkWord (κ a) (w a) (t a) (i a) (mh a)) eg encBool := by
  realize_ppt [sacOpenCoinOkWord]

@[local fun_prop] private theorem computable_checkPeerWireWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {i j : γ → Fin n} {p : γ → PartyState n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w : γ → ℕ}
    {op : γ → AuthGMWWireOp n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p eg (encPartyState n))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime
      (fun a => checkPeerWireWord (κ a) (i a) (j a) (p a) (mh a) (hm a) (w a) (op a))
      eg encBool := by
  realize_ppt [checkPeerWireWord]

@[local fun_prop] private theorem computable_partyCanFinalizeWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    {p : γ → PartyState n} {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n}
    {w : γ → ℕ} {op : γ → AuthGMWWireOp n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p eg (encPartyState n))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime
      (fun a => partyCanFinalizeWord (κ a) (c a) (C a) (i a) (p a) (mh a) (hm a) (w a) (op a))
      eg encBool := by
  have hCheck : ComputableInPolyTime
      (fun q : γ × Fin n =>
        checkPeerWireWord (κ q.1) (i q.1) q.2 (p q.1) (mh q.1) (hm q.1) (w q.1) (op q.1))
      (encProd eg (encFinEnum (Fin n))) encBool := by
    realize_ppt
  have hall : ComputableInPolyTime
      (fun a => allPeersWord (i a) fun j =>
        checkPeerWireWord (κ a) (i a) j (p a) (mh a) (hm a) (w a) (op a))
      eg encBool := computable_allPeersWord hi hCheck
  realize_ppt [partyCanFinalizeWord]

/-- `canFinalizeWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_canFinalizeWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {C : γ → Finset (Fin n)} {st : γ → HybridState n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w : γ → ℕ}
    {op : γ → AuthGMWWireOp n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hst : ComputableInPolyTime st eg (encHybridState n))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime
      (fun a => canFinalizeWord (κ a) (c a) (C a) (st a) (mh a) (hm a) (w a) (op a))
      eg encBool := by
  refine ComputableInPolyTime.foldlConst (List.finRange n) (.const true) fun i _ => ?_
  have hi : ComputableInPolyTime (fun _ : γ × Bool => i)
      (encProd eg encBool) (encFinEnum (Fin n)) := .const i
  realize_ppt

@[local fun_prop] private theorem computable_syncChalReadyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {sk : γ → AuthGMWSyncKey n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hsk : ComputableInPolyTime sk eg (encAuthGMWSyncKey n))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState)) :
    ComputableInPolyTime (fun a => syncChalReadyWord (κ a) (sk a) (mh a) (hm a)) eg encBool := by
  realize_ppt [syncChalReadyWord]

@[local fun_prop] private theorem computable_syncVerReadyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {sk : γ → AuthGMWSyncKey n} {ch z : γ → Bool}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hsk : ComputableInPolyTime sk eg (encAuthGMWSyncKey n))
    (hch : ComputableInPolyTime ch eg encBool) (hz : ComputableInPolyTime z eg encBool)
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState)) :
    ComputableInPolyTime
      (fun a => syncVerReadyWord (κ a) (sk a) (ch a) (z a) (mh a) (hm a)) eg encBool := by
  realize_ppt [syncVerReadyWord]

@[local fun_prop] private theorem computable_corruptExpectedCrossWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {C : γ → Finset (Fin n)} {x y : γ → Fin n → Bool}
    {hm : γ → PairMapWord n} {m1 m2 : γ → ℕ} {k j : γ → Fin n}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hx : ComputableInPolyTime x eg (encFinFn n encBool))
    (hy : ComputableInPolyTime y eg (encFinFn n encBool))
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hm1 : ComputableInPolyTime m1 eg encNat) (hm2 : ComputableInPolyTime m2 eg encNat)
    (hk : ComputableInPolyTime k eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n))) :
    ComputableInPolyTime
      (fun a => corruptExpectedCrossWord (C a) (x a) (y a) (hm a) (m1 a) (m2 a) (k a) (j a))
      eg encBool := by
  have hfin : ComputableInPolyTime
      (fun p : (Finset (Fin n) × (Fin n → Bool) × (Fin n → Bool)) × (Fin n × Fin n) =>
        if p.2.2 ∈ p.1.1 then
          if p.2.1 < p.2.2 then (p.1.2.1 p.2.1 && p.1.2.2 p.2.2) ^^ (p.1.2.2 p.2.1 && p.1.2.1 p.2.2)
          else false
        else false)
      (encProd (encProd (encFinite (Finset (Fin n)))
          (encProd (encFinFn n encBool) (encFinFn n encBool)))
        (encProd (encFinEnum (Fin n)) (encFinEnum (Fin n)))) encBool :=
    .of_finite _
  realize_ppt [corruptExpectedCrossWord]

@[local fun_prop] private theorem computable_corruptMulDeltaWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {C : γ → Finset (Fin n)} {x y z : γ → Fin n → Bool}
    {hm : γ → PairMapWord n} {m1 m2 : γ → ℕ}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hx : ComputableInPolyTime x eg (encFinFn n encBool))
    (hy : ComputableInPolyTime y eg (encFinFn n encBool))
    (hz : ComputableInPolyTime z eg (encFinFn n encBool))
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hm1 : ComputableInPolyTime m1 eg encNat) (hm2 : ComputableInPolyTime m2 eg encNat) :
    ComputableInPolyTime
      (fun a => corruptMulDeltaWord (C a) (x a) (y a) (z a) (hm a) (m1 a) (m2 a)) eg encBool := by
  have hfold : ComputableInPolyTime
      (fun a => (List.finRange n).foldl (fun acc k =>
        if decide (k ∈ C a) then
          acc ^^ (z a k ^^ ((x a k && y a k) ^^
            xorPeers k (corruptExpectedCrossWord (C a) (x a) (y a) (hm a) (m1 a) (m2 a) k)))
        else acc) false) eg encBool := by
    refine ComputableInPolyTime.foldlConst (List.finRange n) (.const false) fun k _ => ?_
    have hk : ComputableInPolyTime (fun _ : γ × Bool => k)
        (encProd eg encBool) (encFinEnum (Fin n)) := .const k
    have hxpe : ComputableInPolyTime
        (fun p : γ × Bool =>
          xorPeers k
            (corruptExpectedCrossWord (C p.1) (x p.1) (y p.1) (hm p.1) (m1 p.1) (m2 p.1) k))
        (encProd eg encBool) encBool :=
      AuthGMWWordState.computable_xorPeers (.const k)
        (ComputableInPolyTime.finFn fun j => by
          have hj : ComputableInPolyTime (fun _ : γ × Bool => j)
              (encProd eg encBool) (encFinEnum (Fin n)) := .const j
          realize_ppt)
    have hzk : ComputableInPolyTime (fun p : γ × Bool => z p.1 k) (encProd eg encBool) encBool :=
      (ComputableInPolyTime.finFn_apply encBool k).comp (hz.comp (.fst _ _))
    have hxk : ComputableInPolyTime (fun p : γ × Bool => x p.1 k) (encProd eg encBool) encBool :=
      (ComputableInPolyTime.finFn_apply encBool k).comp (hx.comp (.fst _ _))
    have hyk : ComputableInPolyTime (fun p : γ × Bool => y p.1 k) (encProd eg encBool) encBool :=
      (ComputableInPolyTime.finFn_apply encBool k).comp (hy.comp (.fst _ _))
    realize_ppt
  exact hfold.of_enc_eq fun a => congrArg encBool (by
    simp only [corruptMulDeltaWord, List.foldl_filter, decide_eq_true_eq])

private theorem computable_mhBitWord_finFn {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {mh : γ → MultiHComWordState} {slot : γ → ℕ}
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hslot : ComputableInPolyTime slot eg encNat) :
    ComputableInPolyTime (fun a k => mhBitWord (mh a) k (slot a)) eg (encFinFn n encBool) :=
  ComputableInPolyTime.finFn fun k => by
    have hk : ComputableInPolyTime (fun _ : γ => k) eg (encFinEnum (Fin n)) := .const k
    realize_ppt

@[local fun_prop] private theorem computable_sacDeltaZWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {C : γ → Finset (Fin n)}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w w₁ w₂ : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hw₁ : ComputableInPolyTime w₁ eg encNat) (hw₂ : ComputableInPolyTime w₂ eg encNat) :
    ComputableInPolyTime
      (fun a => sacDeltaZWord (κ a) (C a) (mh a) (hm a) (w a) (w₁ a) (w₂ a)) eg encBool := by
  have hx := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w₁ a) .share) eg encNat)
  have hy := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w₂ a) .share) eg encNat)
  have hz := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w a) .share) eg encNat)
  realize_ppt [sacDeltaZWord]

@[local fun_prop] private theorem computable_sacDeltaCWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {C : γ → Finset (Fin n)}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w w₂ t : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hw₂ : ComputableInPolyTime w₂ eg encNat) (ht : ComputableInPolyTime t eg encNat) :
    ComputableInPolyTime
      (fun a => sacDeltaCWord (κ a) (C a) (mh a) (hm a) (w a) (w₂ a) (t a)) eg encBool := by
  have hx := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w a) (.sacMask (t a))) eg encNat)
  have hy := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w₂ a) .share) eg encNat)
  have hz := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w a) (.sacProd (t a))) eg encNat)
  realize_ppt [sacDeltaCWord]

@[local fun_prop] private theorem computable_pivotSacVValWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {C : γ → Finset (Fin n)} {h₀ : γ → Fin n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w w₁ w₂ t : γ → ℕ}
    {e d : γ → Bool}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hh₀ : ComputableInPolyTime h₀ eg (encFinEnum (Fin n)))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat) (hw₁ : ComputableInPolyTime w₁ eg encNat)
    (hw₂ : ComputableInPolyTime w₂ eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (he : ComputableInPolyTime e eg encBool) (hd : ComputableInPolyTime d eg encBool) :
    ComputableInPolyTime
      (fun a => pivotSacVValWord (κ a) (C a) (h₀ a) (mh a) (hm a)
        (w a) (w₁ a) (w₂ a) (t a) (e a) (d a))
      eg encBool := by
  have hx : ComputableInPolyTime
      (fun a k => (mh a).xorBits k.val (mpGMWSacVIds n (κ a) (w a) (w₂ a) (t a) (e a) (d a)))
      eg (encFinFn n encBool) :=
    ComputableInPolyTime.finFn fun k => by
      have hk : ComputableInPolyTime (fun _ : γ => k.val) eg encNat := .const k.val
      realize_ppt
  realize_ppt [pivotSacVValWord]

@[local fun_prop] private theorem computable_extractCorruptInputWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {h₀ owner : γ → Fin n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w : γ → ℕ}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hh₀ : ComputableInPolyTime h₀ eg (encFinEnum (Fin n)))
    (how : ComputableInPolyTime owner eg (encFinEnum (Fin n)))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat) :
    ComputableInPolyTime
      (fun a => extractCorruptInputWord (κ a) (h₀ a) (owner a) (mh a) (hm a) (w a))
      eg encBool := by
  have hx := computable_mhBitWord_finFn (n := n) hmh (by realize_ppt : ComputableInPolyTime
    (fun a => mpGMWMultiSlot n (κ a) (w a) .share) eg encNat)
  realize_ppt [extractCorruptInputWord]

/-- `corruptWireVoteWord` is polynomial-time over `(authGMWInputPort n).query` for `n ≥ 1`. -/
@[scoped fun_prop] theorem computable_corruptWireVoteWord {n : ℕ} [NeZero n] {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {h₀ j : γ → Fin n}
    {mh : γ → MultiHComWordState} {hm : γ → PairMapWord n} {w : γ → ℕ}
    {op : γ → AuthGMWWireOp n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hh₀ : ComputableInPolyTime h₀ eg (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j eg (encFinEnum (Fin n)))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState)
    (hhm : ComputableInPolyTime hm eg (encFinFn (pairCount n) encHComMulWordState))
    (hw : ComputableInPolyTime w eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n)) :
    ComputableInPolyTime
      (fun a => corruptWireVoteWord (κ a) (h₀ a) (j a) (mh a) (hm a) (w a) (op a))
      eg (authGMWInputPort n).query := by
  have helim := authGMWWireOp_elim_poly n (eg := eg) (ed := (authGMWInputPort n).query)
    (fI := fun a owner =>
      (authGMWInputEquiv n).symm (.inl (w a, owner,
        if j a = owner then extractCorruptInputWord (κ a) (h₀ a) owner (mh a) (hm a) (w a)
        else false)))
    (fG := fun a g => (authGMWInputEquiv n).symm (.inr (.inl (w a, g))))
    ((computable_authGMWInputEquiv_symm n).comp (by realize_ppt))
    ((computable_authGMWInputEquiv_symm n).comp (by realize_ppt))
  exact (helim.comp (ComputableInPolyTime.id'.prod hop)).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases op a <;> rfl

/-! ### Pure deterministic simulator and subroutine transitions -/

/-- `simPairComputeMulWith` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simPairComputeMulWith {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {C : γ → Finset (Fin n)}
    {e : γ → Fin (pairCount n)} {coin : γ → Bool} {mId : γ → ℕ} {cs : γ → Bool}
    {s : γ → HComMulWordState}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (he : ComputableInPolyTime e eg (encFinEnum (Fin (pairCount n))))
    (hcoin : ComputableInPolyTime coin eg encBool) (hmId : ComputableInPolyTime mId eg encNat)
    (hcs : ComputableInPolyTime cs eg encBool)
    (hs : ComputableInPolyTime s eg encHComMulWordState) :
    ComputableInPolyTime
      (fun a => simPairComputeMulWith (κ a) (C a) (e a) (coin a) (mId a) (cs a) (s a))
      eg encHComMulWordState := by
  have hp0 : ComputableInPolyTime (fun a => pair0 (e a)) eg (encFinEnum (Fin n)) :=
    (ComputableInPolyTime.of_finite (pair0 (n := n))).comp he
  realize_ppt [simPairComputeMulWith]

/-- `simInitZeroWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simInitZeroWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    {s : γ → AuthGMWSimWordState n}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simInitZeroWord (C a) (i a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simInitZeroWord, mpGMWPairZero]

/-- `simStartWireBodyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simStartWireBodyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {i : γ → Fin n} {w : γ → ℕ}
    {op : γ → AuthGMWWireOp n} {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat)
    (hop : ComputableInPolyTime op eg (encAuthGMWWireOp n))
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simStartWireBodyWord (κ a) (i a) (w a) (op a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simStartWireBodyWord]

/-- `simFinishInputWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simFinishInputWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {i : γ → Fin n} {w : γ → ℕ}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simFinishInputWord (κ a) (c a) (i a) (w a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simFinishInputWord]

/-- `simFinishAndWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simFinishAndWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {i : γ → Fin n} {w : γ → ℕ}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simFinishAndWord (κ a) (c a) (i a) (w a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simFinishAndWord]

/-- `simSacStartBodyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSacStartBodyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {i : γ → Fin n} {w w₂ t : γ → ℕ} {aBit : γ → Bool}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat)
    (hw₂ : ComputableInPolyTime w₂ eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (ha : ComputableInPolyTime aBit eg encBool)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime
      (fun a => simSacStartBodyWord (κ a) (i a) (w a) (w₂ a) (t a) (aBit a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSacStartBodyWord]

/-- `simSacFinishProdWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSacFinishProdWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {i : γ → Fin n} {w t : γ → ℕ}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSacFinishProdWord (κ a) (c a) (i a) (w a) (t a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSacFinishProdWord]

/-- `simSacOpenVWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSacOpenVWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    {w t : γ → ℕ} {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSacOpenVWord (κ a) (c a) (C a) (i a) (w a) (t a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSacOpenVWord]

/-- `simSacVerifyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSacVerifyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {C : γ → Finset (Fin n)} {i : γ → Fin n}
    {w t : γ → ℕ} {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat) (ht : ComputableInPolyTime t eg encNat)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSacVerifyWord (κ a) (c a) (C a) (i a) (w a) (t a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSacVerifyWord]

/-- `simSyncCommitBodyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSyncCommitBodyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {sk : γ → AuthGMWSyncKey n} {r : γ → Bool}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hsk : ComputableInPolyTime sk eg (encAuthGMWSyncKey n))
    (hr : ComputableInPolyTime r eg encBool)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSyncCommitBodyWord (κ a) (sk a) (r a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSyncCommitBodyWord]

/-- `simSyncRespondBodyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSyncRespondBodyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {sk : γ → AuthGMWSyncKey n} {ch z : γ → Bool}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hsk : ComputableInPolyTime sk eg (encAuthGMWSyncKey n))
    (hch : ComputableInPolyTime ch eg encBool) (hz : ComputableInPolyTime z eg encBool)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSyncRespondBodyWord (κ a) (sk a) (ch a) (z a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSyncRespondBodyWord]

/-- `simSyncVerifyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSyncVerifyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ c : γ → ℕ} {C : γ → Finset (Fin n)}
    {sk : γ → AuthGMWSyncKey n} {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary) (hc : ComputableInPolyTime c eg encNat)
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hsk : ComputableInPolyTime sk eg (encAuthGMWSyncKey n))
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime (fun a => simSyncVerifyWord (κ a) (c a) (C a) (sk a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSyncVerifyWord]

/-- `simSendOpenBodyWord` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_simSendOpenBodyWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {κ : γ → ℕ} {sender r : γ → Fin n} {w : γ → ℕ} {d : γ → Bool}
    {s : γ → AuthGMWSimWordState n}
    (hκ : ComputableInPolyTime κ eg encUnary)
    (hsnd : ComputableInPolyTime sender eg (encFinEnum (Fin n)))
    (hr : ComputableInPolyTime r eg (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w eg encNat) (hd : ComputableInPolyTime d eg encBool)
    (hs : ComputableInPolyTime s eg (encAuthGMWSimWordState n)) :
    ComputableInPolyTime
      (fun a => simSendOpenBodyWord (κ a) (sender a) (r a) (w a) (d a) (s a))
      eg (encAuthGMWSimWordState n) := by
  realize_ppt [simSendOpenBodyWord]

/-- Pure routed `fMultiHComWord` subroutine step (session `0` of `simSubWord`) is polynomial-time
for fixed `n`. -/
@[scoped fun_prop] theorem computable_routedMultiHComWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {C : γ → Finset (Fin n)}
    {q : γ → RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)}
    {mh : γ → MultiHComWordState}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hq : ComputableInPolyTime q eg
      (encSum (encProd (encFinEnum (Fin n)) (encMultiHComInput n)) (encMultiHComBackdoor n)))
    (hmh : ComputableInPolyTime mh eg encMultiHComWordState) :
    ComputableInPolyTime
      (fun a => routedPure (C a) MultiHComWordState.stepInput MultiHComWordState.stepBackdoor
        (q a) (mh a))
      eg (encProd
        (encSum (encSilentOption (encMultiHComOutput n)) (encSilentOption (encMultiHComOutput n)))
        encMultiHComWordState) := by
  let fIn : γ → Fin n × MultiHComInput n →
      RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)) × MultiHComWordState :=
    fun a ix =>
      if ix.1 ∈ C a then
        let res := (mh a).stepInput ix.1 ix.2
        (.inl res.1, res.2)
      else (.inl none, mh a)
  let fBack : γ → MultiHComBackdoor n →
      RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)) × MultiHComWordState :=
    fun a bq =>
      let res := MultiHComWordState.stepBackdoor bq (mh a)
      (.inr res.1, res.2)
  have hIn : ComputableInPolyTime (fun p : γ × (Fin n × MultiHComInput n) => fIn p.1 p.2)
      (encProd eg (encProd (encFinEnum (Fin n)) (encMultiHComInput n)))
      (encProd
        (encSum (encSilentOption (encMultiHComOutput n)) (encSilentOption (encMultiHComOutput n)))
        encMultiHComWordState) := by
    dsimp only [fIn]
    realize_ppt
  have hBack : ComputableInPolyTime (fun p : γ × MultiHComBackdoor n => fBack p.1 p.2)
      (encProd eg (encMultiHComBackdoor n))
      (encProd
        (encSum (encSilentOption (encMultiHComOutput n)) (encSilentOption (encMultiHComOutput n)))
        encMultiHComWordState) := by
    dsimp only [fBack]
    realize_ppt
  exact (ComputableInPolyTime.sumElimWithInput hq hIn hBack).of_enc_eq fun a => by
    cases q a with
    | inl ix =>
      rcases ix with ⟨i, x⟩
      simp only [fIn, Sum.elim_inl, routedPure_inl]
    | inr bq =>
      simp only [fBack, Sum.elim_inr, routedPure_inr]

/-- Pure routed party-input branch of `simPairRoutedWord` on pairwise session `e` is
polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_routedPairInWord {n : ℕ} {γ : Type}
    {eg : γ ↪ List Bool} {C : γ → Finset (Fin n)} {e : γ → Fin (pairCount n)}
    {q : γ → Fin n × HComMulInput} {s : γ → HComMulWordState}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (he : ComputableInPolyTime e eg (encFinEnum (Fin (pairCount n))))
    (hq : ComputableInPolyTime q eg (encProd (encFinEnum (Fin n)) encHComMulInput))
    (hs : ComputableInPolyTime s eg encHComMulWordState) :
    ComputableInPolyTime
      (fun a =>
        if (q a).1 ∈ C a then
          match pairIndex (pair0 (e a)) (pair1 (e a)) (pair0_ne_pair1 (e a)) (q a).1 with
          | some role =>
            let res := (s a).stepInput role (q a).2
            ((.inl res.1 : RoutedNetR HComMulOutput HComMulBackR), res.2)
          | none => (.inl none, s a)
        else (.inl none, s a))
      eg (encProd (encSum (encSilentOption encHComMulOutput) encHComMulBackR)
        encHComMulWordState) := by
  refine (he.prod (ComputableInPolyTime.fst _ _ |>.comp hq)).finite_cases
    (branch := fun (ei : Fin (pairCount n) × Fin n) a =>
      if ei.2 ∈ C a then
        match pairIndex (pair0 ei.1) (pair1 ei.1) (pair0_ne_pair1 ei.1) ei.2 with
        | some role =>
          let res := (s a).stepInput role (q a).2
          ((.inl res.1 : RoutedNetR HComMulOutput HComMulBackR), res.2)
        | none => (.inl none, s a)
      else (.inl none, s a))
    fun ⟨e₀, i₀⟩ => ?_
  have hmem : ComputableInPolyTime (fun a => decide (i₀ ∈ C a)) eg encBool :=
    (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => decide (i₀ ∈ S))).comp hC
  cases pairIndex (pair0 e₀) (pair1 e₀) (pair0_ne_pair1 e₀) i₀ with
  | none =>
    simp only [ite_self]
    realize_ppt
  | some role =>
    have hstep : ComputableInPolyTime (fun a => (s a).stepInput role (q a).2)
        eg (encProd (encSilentOption encHComMulOutput) encHComMulWordState) :=
      computable_hcomMulWord_stepInput.comp
        (((ComputableInPolyTime.const role).prod ((ComputableInPolyTime.snd _ _).comp hq)).prod hs)
    realize_ppt

/-! ### Checked boundary and compositional usability witnesses -/

/- Boundary `n = 0`: `init` and `simInitZeroWord` (with empty `Fin 0` via constant `∅`) remain
polynomial-time without `[NeZero n]`. -/
private example :
    ComputableInPolyTime (fun p : ℕ × ℕ => init 0 p.1 p.2 ∅)
      (encProd encUnary encNat) (encAuthGMWSimWordState 0) :=
  computable_init (.fst _ _) (.snd _ _) (.const ∅)

/- Compositional `realize_ppt` synthesis across exported `@[scoped fun_prop]` certificates at
`n = 3`: simulates a composite `simInitZeroWord`, `simStartWireBodyWord`, `simSacStartBodyWord`,
`simSacFinishProdWord`, `simSacOpenVWord`, `simSacVerifyWord`, and `simSendOpenBodyWord` pipeline
in one shot. -/
private example (C : Finset (Fin 3)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × AuthGMWSimWordState 3 =>
        let s1 := simInitZeroWord C 0 p.2
        let s2 := simStartWireBodyWord p.1.1 0 0 (.gate (.and 0 0)) s1
        let s3 := simSacStartBodyWord p.1.1 0 0 0 0 false s2
        let s4 := simSacFinishProdWord p.1.1 p.1.2 0 0 0 s3
        let s5 := simSacOpenVWord p.1.1 p.1.2 C 0 0 0 s4
        let s6 := simSacVerifyWord p.1.1 p.1.2 C 0 0 0 s5
        simSendOpenBodyWord p.1.1 0 1 0 false s6)
      (encProd (encProd encUnary encNat) (encAuthGMWSimWordState 3))
      (encAuthGMWSimWordState 3) := by
  realize_ppt

/- `n = 3` (`NeZero 3`) certificate instantiation for `corruptWireVoteWord`, `canFinalizeWord`,
and `routedPure` on session `0`. -/
private example (C : Finset (Fin 3)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × AuthGMWSimWordState 3 =>
        (canFinalizeWord p.1.1 p.1.2 C p.2.st p.2.mh p.2.hm 0 (.input 0),
          corruptWireVoteWord p.1.1 0 2 p.2.mh p.2.hm 0 (.input 2),
          routedPure C MultiHComWordState.stepInput MultiHComWordState.stepBackdoor
            (.inr (.abort 0)) p.2.mh))
      (encProd (encProd encUnary encNat) (encAuthGMWSimWordState 3))
      (encProd encBool
        (encProd (authGMWInputPort 3).query
          (encProd (encSum (encSilentOption (encMultiHComOutput 3))
            (encSilentOption (encMultiHComOutput 3))) encMultiHComWordState))) := by
  realize_ppt

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Bounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.EncLen

/-!
# Encoded-State Growth Constants and `simNetWord` Bound for `authGMWSimWord`

Defines the fixed-`n` growth slope and constant for `authGMWSimWord` and proves the
state-independent additive encoded-state growth bound (`length_simNetWord_le`) for the outer
`simNetWord` handler (#1212). State-length decompositions, `HybridState` update growth, and slot and
opening-list bounds are reused from the `authGMWHybridWord` bounds; this module only adds the
simulator's shadow-table (`MultiHComWordState`, `HComMulWordState`) and per-handler accounting.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.simGrowthSlope`, `simGrowthConst`: fixed-`n`
  growth slope and growth constant.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.length_simNetWord_le`: state-independent
  additive state-growth bound for `simNetWord`.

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
open AuthGMWSim (IdealNetSpec edgeParty pivot?)
open AuthGMWWordState (HybridState wireOpAsInput wireOpAsAnd wireOpAsAnd_wireCmdAt_lt slotLenBound
  encHybridState length_encBoolRow length_encWire length_encSac length_encOpen length_encParty
  length_updParty_le length_updWire_le length_updSac_le length_updOpen_le length_updSyncCh_le
  length_updSyncResp_le length_updOpenReady_le length_setReadyAll_le length_setAbortAll_le
  len_ms_le len_ps_le len_mid_le len_zero_le len_goodIds_le good_linAnd good_sacIds good_pairLins
  good_syncIds syncKey_valid_parts)

/-! ### Growth constants -/

/-- Linear slope (in the decoded request length) of `authGMWSimWord`'s additive encoded-state
growth and step reply bound. -/
@[expose] def simGrowthSlope (n : ℕ) : ℕ :=
  131072 * (pairCount n + n + 1)

/-- Per-activation additive constant (independent of the current state and `PPTParam.replyBound`,
polynomial in `(κ, cap κ)` via `slotLenBound`) of `authGMWSimWord`'s encoded-state growth and
step reply bound. -/
@[expose] def simGrowthConst (n κ c : ℕ) : ℕ :=
  1048576 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1)

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encAuthGMWNetQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    authGMWNetQEquiv, Equiv.coe_fn_mk])

/-! ### Encoded-state length decomposition and component updates -/

/-- Bit-length decomposition of `encAuthGMWSimWordState`. -/
theorem length_encSimState {n : ℕ} (s : AuthGMWSimWordState n) :
    (encAuthGMWSimWordState n s).length =
      2 * (encHybridState n s.st).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) s.pivotSacD).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) s.pivotSacV).length +
      2 * (encList (encProd (encProd encNat (encFinEnum (Fin n))) encBool) s.pivotOpenD).length +
      2 * (encMultiHComWordState s.mh).length +
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + 5 := by
  enc_len [encAuthGMWSimWordState_apply, encAuthGMWSimWordStateFields]

private theorem le_add_zero (a : ℕ) : a ≤ a + 0 := Nat.le_add_right a 0

/-- Chains two additive growth steps. -/
private theorem le_add_trans {a b c d e : ℕ} (h₁ : b ≤ a + d) (h₂ : c ≤ b + e) :
    c ≤ a + (d + e) := by omega

/-- Combines component length increments on `st`, `mh`, and `hm` into an `encAuthGMWSimWordState`
bound. -/
theorem slen_mk3_le {n : ℕ} (s : AuthGMWSimWordState n) (st' : HybridState n)
    (mh' : MultiHComWordState) (hm' : PairMapWord n) {dSt dMH dHM : ℕ}
    (hSt : (encHybridState n st').length ≤ (encHybridState n s.st).length + dSt)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM) :
    (encAuthGMWSimWordState n { s with st := st', mh := mh', hm := hm' }).length ≤
      (encAuthGMWSimWordState n s).length + (2 * dSt + 2 * dMH + dHM) := by
  rw [length_encSimState, length_encSimState]; dsimp only; omega

private theorem slen_updPivotSacD_le {n : ℕ} (s : AuthGMWSimWordState n) (w t : ℕ) (d0 : Bool) :
    (encAuthGMWSimWordState n { s with pivotSacD := ((w, t), d0) :: s.pivotSacD }).length ≤
      (encAuthGMWSimWordState n s).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 18) := by
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

private theorem slen_updPivotSacV_le {n : ℕ} (s : AuthGMWSimWordState n) (w t : ℕ) (v0 : Bool) :
    (encAuthGMWSimWordState n { s with pivotSacV := ((w, t), v0) :: s.pivotSacV }).length ≤
      (encAuthGMWSimWordState n s).length +
        (16 * (encNat w).length + 8 * (encNat t).length + 18) := by
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

private theorem slen_updPivotOpenD_le {n : ℕ} (s : AuthGMWSimWordState n) (w : ℕ) (r : Fin n)
    (d : Bool) :
    (encAuthGMWSimWordState n { s with pivotOpenD := ((w, r), d) :: s.pivotOpenD }).length ≤
      (encAuthGMWSimWordState n s).length + (16 * (encNat w).length + 8 * n + 18) := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  rw [length_encSimState, length_encSimState]; dsimp only; enc_len [encList_cons]

/-! ### Shadow `MultiHComWordState` growth bounds -/

private theorem mhlen_commit_le {n id B : ℕ} (mh : MultiHComWordState) (i : Fin n) (b : Bool)
    (hid : (encNat id).length ≤ B) :
    (encMultiHComWordState (mhCommitWord mh i id b)).length ≤
      (encMultiHComWordState mh).length + (8 * B + 16 * n + 32) := by
  have hi := (length_encNat_le_self i.val).trans i.isLt.le
  dsimp only [mhCommitWord, MultiHComWordState.stepInput]
  split_ifs
  · rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
    dsimp only; enc_len
  · dsimp only; omega

private theorem mhlen_setOpened_le {n B : ℕ} (mh : MultiHComWordState) (i : Fin n) {ids : List ℕ}
    (v : Bool) (hids : (encList encNat ids).length ≤ B) :
    (encMultiHComWordState (mhSetOpenedWord mh i ids v)).length ≤
      (encMultiHComWordState mh).length + (8 * B + 16 * n + 18) := by
  have hi := (length_encNat_le_self i.val).trans i.isLt.le
  dsimp only [mhSetOpenedWord]
  rw [length_encMultiHComWordState, length_encMultiHComWordState, encList_cons]
  dsimp only; enc_len

private theorem mhlen_commitCrossAll_le {n : ℕ} (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComWordState) {B : ℕ}
    (hB : ∀ j : Fin n, (encNat (mpGMWMultiSlot n κ w (.cross j))).length ≤ B) :
    (encMultiHComWordState (mhCommitCrossAllWord κ w i cross mh)).length ≤
      (encMultiHComWordState mh).length + n * (8 * B + 16 * n + 32) := by
  have hfold : ∀ (l : List (Fin n)) (acc : MultiHComWordState),
      (encMultiHComWordState (l.foldl (fun acc j =>
        if i ≠ j then mhCommitWord acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j)
        else acc) acc)).length ≤
      (encMultiHComWordState acc).length + l.length * (8 * B + 16 * n + 32) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      split_ifs
      · exact (le_add_trans (mhlen_commit_le acc i (cross j) (hB j)) (ih _)).trans (by omega)
      · exact (ih acc).trans (by omega)
  simpa only [mhCommitCrossAllWord, List.length_finRange] using hfold (List.finRange n) mh

/-! ### Shadow `HComMulWordState` growth bounds -/

private theorem hmlen_stepInput_le (h : HComMulWordState) (role : Fin 2) (x : HComMulInput) {d : ℕ}
    (hx : (encHComMulInput x).length ≤ d) :
    (encHComMulWordState (hmStepWord role x h)).length ≤
      (encHComMulWordState h).length + (128 * d + 512) := by
  have h1 := HComMulWordState.length_stepInput_le (role, x) h
  have hr := ((length_encFinEnum_lt role).trans_eq (Nat.card_fin 2)).le
  have h2 : (hcomMulPartyPort.query (role, x)).length ≤ 2 * (encHComMulInput x).length + 5 := by
    change (encProd (encFinEnum (Fin 2)) encHComMulInput (role, x)).length ≤ _; enc_len
  dsimp only [hmStepWord] at h1 ⊢; omega

private theorem hmlen_commit_le {id B : ℕ} (h : HComMulWordState) (role : Fin 2) (b : Bool)
    (hid : (encNat id).length ≤ B) :
    (encHComMulWordState (hmStepWord role (.commit id b) h)).length ≤
      (encHComMulWordState h).length + (128 * (2 * B + 8) + 512) :=
  hmlen_stepInput_le h role _ (by rw [encHComMulInput_apply]; enc_len [encHComMulInput_toSum])

private theorem hmlen_reqMul_le {m B : ℕ} {sp : MulSpec} (h : HComMulWordState) (role : Fin 2)
    (hm : (encNat m).length ≤ B) (ha : (encNat sp.idA).length ≤ B) (hb : (encNat sp.idB).length ≤ B)
    (hu : (encNat sp.idU).length ≤ B) (hv : (encNat sp.idV).length ≤ B) :
    (encHComMulWordState (hmStepWord role (.reqMul m sp) h)).length ≤
      (encHComMulWordState h).length + (128 * (16 * B + 32) + 512) :=
  hmlen_stepInput_le h role _ (by
    rw [encHComMulInput_apply]; enc_len [encHComMulInput_toSum, encMulSpec_apply, encMulSpecFields])

private theorem hmlen_simProveAnd_le {a b d B : ℕ} (h : HComMulWordState) (role : Fin 2)
    (ha : (encNat a).length ≤ B) (hb : (encNat b).length ≤ B) (hd : (encNat d).length ≤ B) :
    (encHComMulWordState (HComMulWordState.simProveAnd role a b d h)).length ≤
      (encHComMulWordState h).length + (48 * B + 64) := by
  have hslot : (encAndSlotState (.pending a b)).length ≤
      2 * (encNat a).length + (encNat b).length + 6 := by
    simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr]
    enc_len
  dsimp only [HComMulWordState.simProveAnd]; split_ifs
  all_goals first
    | omega
    | (rw [length_encHComMulWordState, length_encHComMulWordState]; dsimp only
       enc_len [encHComAndWordState_apply, encHComAndWordStateFields, encList_cons, hslot])

private theorem hmlen_setBankOpened_le {B : ℕ} (h : HComMulWordState) (role : Fin 2)
    {ids : List ℕ} (v : Bool) (hids : (encList encNat ids).length ≤ B) :
    (encHComMulWordState (h.setBankOpened role ids v)).length ≤
      (encHComMulWordState h).length + (32 * B + 128) := by
  have h1 := length_encHComAndWordState_setBankOpened_le h.hcomAnd role ids v
  rw [length_encHComMulWordState, length_encHComMulWordState]
  dsimp only [HComMulWordState.setBankOpened]; omega

private theorem hmlen_updPair_le {n : ℕ} (hm : PairMapWord n) (i j : Fin n)
    (g : Fin 2 → HComMulWordState → HComMulWordState) {d : ℕ}
    (hg : ∀ role h, (encHComMulWordState (g role h)).length ≤ (encHComMulWordState h).length + d) :
    (encFinFn (pairCount n) encHComMulWordState (updPairWord i j g hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + 2 * d := by
  dsimp only [updPairWord]
  cases findPair? i j with
  | none => exact Nat.le_add_right _ _
  | some e => exact length_encFinFn_update_le _ hm e _ (hg _ _)

private theorem hmlen_applyPairPeers_le {n : ℕ} (hm : PairMapWord n) (i : Fin n)
    (g : Fin 2 → Fin n → HComMulWordState → HComMulWordState) {d : ℕ}
    (hg : ∀ role peer h,
      (encHComMulWordState (g role peer h)).length ≤ (encHComMulWordState h).length + d) :
    (encFinFn (pairCount n) encHComMulWordState (applyPairPeersWord i g hm)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + 2 * pairCount n * d := by
  rw [length_encFinFn, length_encFinFn]
  refine (Finset.sum_le_sum (g := fun e =>
      (2 * (encHComMulWordState (hm e)).length + 1) + 2 * d) fun e _ => ?_).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]; ring)
  dsimp only [applyPairPeersWord]
  rcases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with _ | role
  · exact Nat.le_add_right _ _
  · dsimp only; have := hg role (edgeParty e (1 - role)) (hm e); omega

private theorem hmlen_ite_le {n : ℕ} {P : Prop} [Decidable P] {hm h₁ h₂ : PairMapWord n}
    {d₁ d₂ : ℕ}
    (h1 : (encFinFn (pairCount n) encHComMulWordState h₁).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + d₁)
    (h2 : (encFinFn (pairCount n) encHComMulWordState h₂).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + d₂) :
    (encFinFn (pairCount n) encHComMulWordState (if P then h₁ else h₂)).length ≤
      (encFinFn (pairCount n) encHComMulWordState hm).length + (d₁ + d₂) := by
  split_ifs <;> omega

/-! ### Operand-dependent slot and opening-list length bounds -/

private theorem len_ms_share_of_lt {n κ c : ℕ} (hc : 0 < c) (w' : ℕ) :
    (encNat (mpGMWMultiSlot n κ w' .share)).length ≤ (encNat w').length + slotLenBound n κ c := by
  have hm := (length_encNat_mono (Nat.le_mul_of_pos_right (mpGMWMultiStride n κ) hc)).trans
    (Nat.le_add_right _ (encNat (1 + mpGMWPairStride κ * c)).length)
  change (encNat (w' * mpGMWMultiStride n κ + 0)).length ≤ _; rw [Nat.add_zero]
  refine (length_encNat_mul_le w' _).trans ?_; rw [slotLenBound]; omega

private theorem len_ps_share_of_lt {n κ c : ℕ} (hc : 0 < c) (w' : ℕ) :
    (encNat (mpGMWPairSlot κ w' .share)).length ≤ (encNat w').length + slotLenBound n κ c + 2 := by
  have hp := (length_encNat_mono ((Nat.le_mul_of_pos_right (mpGMWPairStride κ) hc).trans
    (Nat.le_add_left _ 1))).trans (Nat.le_add_left _ (encNat (mpGMWMultiStride n κ * c)).length)
  have h0 : (encNat 1).length = 1 := by decide
  change (encNat (1 + w' * mpGMWPairStride κ + 0)).length ≤ _; rw [Nat.add_zero]
  refine (length_encNat_add_le_add 1 (w' * mpGMWPairStride κ)).trans ?_
  have hm := length_encNat_mul_le w' (mpGMWPairStride κ)
  rw [slotLenBound]; omega

private theorem len_gateOpen_le {n κ c w : ℕ} {i : Fin n} {op : AuthGMWWireOp n}
    {ids : List ℕ} {b : Bool} (hw : w < c) (hgo : mpGMWGateOpen κ i w op = some (ids, b)) :
    (encList encNat ids).length ≤
      3 * (2 * ((encAuthGMWWireOp n op).length + slotLenBound n κ c) + 1) := by
  suffices h : ids.length ≤ 3 ∧ ∀ x ∈ ids,
      (encNat x).length ≤ (encAuthGMWWireOp n op).length + slotLenBound n κ c from
    (length_encList_le encNat ids h.2).trans (Nat.mul_le_mul_right _ h.1)
  have hS : (encNat (mpGMWMultiSlot n κ w .share)).length ≤ slotLenBound n κ c :=
    len_ms_le hw trivial
  have hop (w' : ℕ) := len_ms_share_of_lt (n := n) (κ := κ) (Nat.zero_lt_of_lt hw) w'
  rcases op with _ | (_ | w₁ | ⟨w₁, w₂⟩ | _) <;>
    simp only [mpGMWGateOpen, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hgo <;>
    obtain ⟨rfl, _⟩ := hgo <;>
    simp only [List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
  · omega
  · have h1 := hop w₁
    have hw1 := (length_encAuthGMWWireOp_gate_le n w₁ 0).1
    omega
  · have h1 := hop w₁
    have h2 := hop w₂
    have hw12 := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.1
    omega

/-! ### Additive state-growth combinators for `simNetWord` -/

section Combinators

variable {n κ c qlen : ℕ} {s s' : AuthGMWSimWordState n}

private abbrev GrowsTo {n : ℕ} (κ c qlen : ℕ) (s s' : AuthGMWSimWordState n) : Prop :=
  (encAuthGMWSimWordState n s').length ≤
    (encAuthGMWSimWordState n s).length + (simGrowthSlope n * qlen + simGrowthConst n κ c)

private theorem grows_self : GrowsTo κ c qlen s s := Nat.le_add_right _ _

private theorem grows_ite {P : Prop} [Decidable P] {t e : AuthGMWSimWordState n}
    (ht : P → GrowsTo κ c qlen s t) (he : ¬P → GrowsTo κ c qlen s e) :
    GrowsTo κ c qlen s (if P then t else e) :=
  iteInduction (motive := GrowsTo κ c qlen s) ht he

private theorem grows_of {d : ℕ}
    (h : (encAuthGMWSimWordState n s').length ≤ (encAuthGMWSimWordState n s).length + d)
    (hd : d ≤ 131072 * (pairCount n + n + 1) * qlen +
      524288 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) +
      131072 * (n * n) + 393216) : GrowsTo κ c qlen s s' := by
  refine h.trans (Nat.add_le_add_left (hd.trans ?_) _)
  unfold simGrowthSlope simGrowthConst
  have hnn : n * n ≤ (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) := by nlinarith
  have h11 : 1 ≤ (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) := by nlinarith
  nlinarith

private theorem grows_upd {st' : HybridState n} {mh' : MultiHComWordState} {hm' : PairMapWord n}
    {dSt dMH dHM : ℕ}
    (hSt : (encHybridState n st').length ≤ (encHybridState n s.st).length + dSt)
    (hMH : (encMultiHComWordState mh').length ≤ (encMultiHComWordState s.mh).length + dMH)
    (hHM : (encFinFn (pairCount n) encHComMulWordState hm').length ≤
      (encFinFn (pairCount n) encHComMulWordState s.hm).length + dHM)
    (hd : 2 * dSt + 2 * dMH + dHM ≤ 131072 * (pairCount n + n + 1) * qlen +
      524288 * (pairCount n + n + 1) * (n + slotLenBound n κ c + 1) +
      131072 * (n * n) + 393216) :
    GrowsTo κ c qlen s { s with st := st', mh := mh', hm := hm' } :=
  grows_of (slen_mk3_le s st' mh' hm' hSt hMH hHM) hd

variable [NeZero n] {lim : ℕ} {α : Type} {π : α → AuthGMWSimWordState n}

/-- Every supported result `y` of the lowered program grows the state `π y` within budget. -/
private abbrev SimGrows {n : ℕ} [NeZero n] {α : Type} (lim κ c qlen : ℕ)
    (s : AuthGMWSimWordState n) (π : α → AuthGMWSimWordState n)
    (prog : ProbOracleComp (IdealNetSpec n) α) : Prop :=
  ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith
    (WordInterface.net (authGMWIdealNetPort n)) lim prog), GrowsTo κ c qlen s (π y)

private theorem sg_pure {a : α} (h : GrowsTo κ c qlen s (π a)) :
    SimGrows lim κ c qlen s π (pure a) := fun _ hy =>
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ h

private theorem sg_ite {P : Prop} [Decidable P] {t e : ProbOracleComp (IdealNetSpec n) α}
    (ht : P → SimGrows lim κ c qlen s π t) (he : ¬P → SimGrows lim κ c qlen s π e) :
    SimGrows lim κ c qlen s π (if P then t else e) :=
  iteInduction (motive := SimGrows lim κ c qlen s π) ht he

private theorem sg_bind {β : Type} {p : ProbOracleComp (IdealNetSpec n) β}
    {k : β → ProbOracleComp (IdealNetSpec n) α} (hk : ∀ a, SimGrows lim κ c qlen s π (k a)) :
    SimGrows lim κ c qlen s π (p >>= k) :=
  fun y hy => let ⟨a, _, ha⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy; hk a y ha

private theorem sg_map {r : AuthGMWNetR}
    {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
    (hp : SimGrows lim κ c qlen s id p) :
    SimGrows lim κ c qlen s Prod.snd ((fun s' => (r, s')) <$> p) := fun y hy => by
  rw [map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at hy
  obtain ⟨s', hs', hret⟩ := hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hret]; exact hp s' hs'

private theorem sg_mono {q₁ q₂ : ℕ} {prog : ProbOracleComp (IdealNetSpec n) α}
    (h : SimGrows lim κ c q₁ s π prog) (hle : q₁ ≤ q₂) : SimGrows lim κ c q₂ s π prog := fun y hy =>
  (h y hy).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) _)

private theorem sg_honest {C : Finset (Fin n)} {i : Fin n} {q₁ q₂ : ℕ} {r : AuthGMWNetR}
    (h : GrowsTo κ c q₁ s s') (hle : q₁ ≤ q₂) :
    SimGrows lim κ c q₂ s Prod.snd (pure (r, if i ∈ C then s else s')) :=
  sg_mono (sg_pure (grows_ite (fun _ => grows_self) fun _ => h)) hle

end Combinators

/-! ### Per-handler growth proofs for `simNetWord` -/

private theorem grows_startWireAnd {n κ c w w₁ w₂ : ℕ} (hw : w < c) (i : Fin n)
    (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length) s
      (simStartWireBodyWord κ i w (.gate (.and w₁ w₂)) s) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length +
    slotLenBound n κ c + 2 := ⟨_, rfl⟩
  have hw12 := (length_encAuthGMWWireOp_gate_le n w₁ w₂).2.2
  have hop (w' : ℕ) := len_ps_share_of_lt (n := n) (κ := κ) (Nat.zero_lt_of_lt hw) w'
  have h1 : (encNat (mpGMWPairSlot κ w₁ .share)).length ≤ B := (hop w₁).trans (by omega)
  have h2 : (encNat (mpGMWPairSlot κ w₂ .share)).length ≤ B := (hop w₂).trans (by omega)
  have hps {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ) :
      (encNat (mpGMWPairSlot κ w sl)).length ≤ B := (len_ps_le (n := n) hw hsl).trans (by omega)
  have hmid {mid : AuthGMWMulId} (hm : mid.inBounds κ) :
      (encNat (mpGMWMulId κ w mid)).length ≤ B := (len_mid_le (n := n) hw hm).trans (by omega)
  dsimp only [simStartWireBodyWord, wireOpAsInput, wireOpAsAnd]
  refine grows_upd (length_updWire_le s.st i _
      (d := 20 * (encNat w).length + 4 * (encAuthGMWWireOp n (.gate (.and w₁ w₂))).length + 20)
      (by enc_len [length_encWire, encList_cons]))
    (mhlen_commit_le s.mh i _ (len_ms_le (sl := .locAnd) hw trivial))
    (hmlen_applyPairPeers_le s.hm i _ fun role _ h => le_add_trans (le_add_trans (le_add_trans
      (hmlen_commit_le h role _ (hps (sl := .locAnd) trivial))
      (hmlen_simProveAnd_le _ role h1 h2 (hps (sl := .locAnd) trivial)))
      (hmlen_reqMul_le (sp := mpGMWSpecAB κ w w₁ w₂) _ role (hmid (mid := .ab) trivial) h1 h2
        (hps (sl := .mulAB) trivial) (hps (sl := .mulAB) trivial)))
      (hmlen_reqMul_le (sp := mpGMWSpecBA κ w w₁ w₂) _ role (hmid (mid := .ba) trivial) h2 h1
        (hps (sl := .mulBA) trivial) (hps (sl := .mulBA) trivial))) ?_
  subst hB
  nlinarith only []

private theorem grows_startWireBody {n κ c w : ℕ} (hw : w < c) (i : Fin n)
    (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encAuthGMWWireOp n op).length) s
      (simStartWireBodyWord κ i w op s) := by
  cases hi : wireOpAsInput (some op) with
  | some owner =>
    dsimp only [simStartWireBodyWord]; rw [hi]
    have hreq (role : Fin 2) (h : HComMulWordState) :=
      hmlen_reqMul_le (sp := mpGMWSpecIn κ w) h role
        (len_mid_le (n := n) (κ := κ) (mid := .input) hw trivial) len_zero_le len_zero_le
        (len_ps_le (sl := .inShare) hw trivial) (len_ps_le (sl := .inShare) hw trivial)
    exact grows_ite (fun _ => grows_upd (length_updWire_le s.st i _
        (d := 12 * (encNat w).length + 4 * (encAuthGMWWireOp n op).length + 10)
        (by enc_len [length_encWire, encList_cons])) (le_add_zero _)
      (hmlen_ite_le (hmlen_applyPairPeers_le s.hm i _ fun role _ => hreq role)
        (hmlen_updPair_le s.hm i owner _ hreq)) (by nlinarith only [])) fun _ => grows_self
  | none =>
    cases ha : wireOpAsAnd (some op) with
    | some _ =>
      rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;>
        simp only [wireOpAsAnd, reduceCtorEq, Option.some.injEq] at ha
      exact grows_startWireAnd hw i s
    | none =>
      dsimp only [simStartWireBodyWord]; rw [hi, ha]
      have hmh1 (b : Bool) := mhlen_commit_le s.mh i b
        (len_ms_le (n := n) (κ := κ) (sl := .share) hw trivial)
      refine grows_upd (dMH := 8 * slotLenBound n κ c + 16 * n + 32 +
          (8 * (3 * (2 * ((encAuthGMWWireOp n op).length + slotLenBound n κ c) + 1)) + 16 * n + 18))
        (length_updWire_le s.st i _
          (d := 20 * (encNat w).length + 4 * (encAuthGMWWireOp n op).length + 20)
          (by enc_len [length_encWire, encList_cons])) ?_
        (hmlen_applyPairPeers_le s.hm i _ fun role _ h =>
          hmlen_commit_le h role _ (len_ps_le (n := n) (sl := .share) hw trivial))
        (by nlinarith only [])
      cases hgo : mpGMWGateOpen κ i w op with
      | none => exact (hmh1 _).trans (by omega)
      | some p => exact le_add_trans (hmh1 _) (mhlen_setOpened_le _ i p.2 (len_gateOpen_le hw hgo))

private theorem grows_simFinishInput {n κ c : ℕ} (i : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    GrowsTo κ c (encNat w).length s (simFinishInputWord κ c i w s) := by
  dsimp only [simFinishInputWord]
  refine grows_ite (fun hg => ?_) fun _ => grows_self
  have hw : w < c := by simp_all
  have hst (b : Bool) := length_updWire_le s.st i { (s.st.party i).wire with
    share := (w, b) :: (s.st.party i).wire.share } (d := 8 * (encNat w).length + 10)
    (by enc_len [length_encWire, encList_cons])
  have hmh (b : Bool) := mhlen_commit_le s.mh i b
    (len_ms_le (n := n) (κ := κ) (sl := .share) hw trivial)
  have hhm (b : Bool) := hmlen_applyPairPeers_le s.hm i _ fun role _ h =>
    hmlen_commit_le h role b (len_ps_le (n := n) (κ := κ) (sl := .share) hw trivial)
  cases wireOpAsInput ((s.st.party i).wireCmdAt c w) with
  | none => exact grows_self
  | some owner =>
    refine grows_ite (fun _ => ?_) fun _ => ?_
    · cases collectPeerMulWord s.hm i (mpGMWMulId κ w .input) with
      | none => exact grows_self
      | some v => exact grows_upd (hst v) (hmh v) (hhm v) (by nlinarith only [])
    · cases authGMWExtractMulShare
          (pairReplyWord s.hm i owner (.queryMul (mpGMWMulId κ w .input))) with
      | none => exact grows_self
      | some r =>
        exact grows_upd (hst r) (hmh r) (le_add_trans (hhm r)
          (hmlen_updPair_le _ i owner _ fun role h => hmlen_setBankOpened_le h role false
            (len_goodIds_le (good_pairLins (n := n) hw 0).1))) (by nlinarith only [])

private theorem grows_simFinishAnd {n κ c : ℕ} (i : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    GrowsTo κ c (encNat w).length s (simFinishAndWord κ c i w s) := by
  dsimp only [simFinishAndWord]
  refine grows_ite (fun hg => ?_) fun _ => grows_self
  have hw : w < c := by simp_all
  cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact grows_self
  | some _ =>
    refine grows_ite (fun _ => ?_) fun _ => grows_self
    have hcr := length_encBoolRow
      (collectPeerCrossWord s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).2
    have hlin : (encList encNat (mpGMWPairLinCross κ w)).length ≤
        3 * (2 * slotLenBound n κ c + 1) := length_encList_le _ _ (good_pairLins hw 0).2.1.2
    exact grows_upd
      (length_updWire_le s.st i _ (d := 16 * (encNat w).length + 12 * n + 20)
        (by enc_len [length_encWire, encList_cons]))
      (le_add_trans (le_add_trans
        (mhlen_commitCrossAll_le κ w i _ s.mh fun _ => len_ms_le hw trivial)
        (mhlen_commit_le _ i _ (len_ms_le (sl := .share) hw trivial)))
        (mhlen_setOpened_le _ i false (len_goodIds_le (good_linAnd hw i))))
      (le_add_trans
        (hmlen_applyPairPeers_le s.hm i _ fun role _ h => le_add_trans
          (hmlen_commit_le h role _ (len_ps_le (n := n) (sl := .cross) hw trivial))
          (hmlen_setBankOpened_le _ role false hlin))
        (hmlen_applyPairPeers_le _ i _ fun role _ h =>
          hmlen_commit_le h role _ (len_ps_le (n := n) (sl := .share) hw trivial)))
      (by nlinarith only [])

private theorem grows_simInitZero {n κ c qlen : ℕ} (C : Finset (Fin n)) (i : Fin n)
    (s : AuthGMWSimWordState n) : GrowsTo κ c qlen s (simInitZeroWord C i s) := by
  dsimp only [simInitZeroWord]
  exact grows_ite (fun _ => grows_self) fun _ => grows_ite (fun _ => grows_upd
    (length_updWire_le s.st i _ (d := 0) (by enc_len [length_encWire])) (le_add_zero _)
    (hmlen_applyPairPeers_le s.hm i _ fun role _ h =>
      hmlen_commit_le h role false (id := mpGMWPairZero) (B := 4) (by decide))
    (by nlinarith only [])) fun _ => grows_self

private theorem sg_simStartWire {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c ((encNat w).length + (encAuthGMWWireOp n op).length) s id
      (simStartWireWord κ c C i w op s) := by
  dsimp only [simStartWireWord]
  exact sg_ite (fun _ => sg_pure grows_self) fun _ => sg_ite (fun hg => sg_bind fun _ =>
    sg_pure (grows_ite (fun _ => grows_startWireBody (by simp_all) i op s) fun _ => grows_self))
    fun _ => sg_pure grows_self

private theorem grows_simSacStartBody {n κ c w w₂ t : ℕ} (hw : w < c) (h2 : w₂ < c)
    (ht : t < κ + 1) (i : Fin n) (a : Bool) (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encNat t).length) s
      (simSacStartBodyWord κ i w w₂ t a s) := by
  have hP := len_ps_le (n := n) (κ := κ) (sl := .sacMask t) hw ht
  have hS2 := len_ps_le (n := n) (κ := κ) (sl := .share) h2 trivial
  have hAY := len_ps_le (n := n) (κ := κ) (sl := .sacMulAY t) hw ht
  have hYA := len_ps_le (n := n) (κ := κ) (sl := .sacMulYA t) hw ht
  dsimp only [simSacStartBodyWord]
  exact grows_upd (length_updSac_le s.st i _
      (d := 16 * (encNat w).length + 8 * (encNat t).length + 20)
      (by enc_len [length_encSac, encList_cons]))
    (mhlen_commit_le s.mh i a (len_ms_le (sl := .sacMask t) hw ht))
    (hmlen_applyPairPeers_le s.hm i _ fun role _ h => le_add_trans (le_add_trans
      (hmlen_commit_le h role a hP)
      (hmlen_reqMul_le (sp := mpGMWSpecSacAY κ w w₂ t) _ role
        (len_mid_le (mid := .sacAY t) hw ht) hP hS2 hAY hAY))
      (hmlen_reqMul_le (sp := mpGMWSpecSacYA κ w w₂ t) _ role
        (len_mid_le (mid := .sacYA t) hw ht) hS2 hP hYA hYA)) (by nlinarith only [])

private theorem sg_simSacStart {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c ((encNat w).length + (encNat t).length) s id
      (simSacStartWord κ c C i w t s) := by
  dsimp only [simSacStartWord]
  refine sg_ite (fun hg => ?_) fun _ => sg_pure grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact sg_pure grows_self
  | some ws =>
    have hbody (a : Bool) :=
      grows_simSacStartBody hw (wireOpAsAnd_wireCmdAt_lt ha).2 ht i a s
    exact sg_ite (fun _ => sg_pure (hbody false)) fun _ => sg_bind fun a => sg_pure (hbody a)

private theorem grows_simSacFinishProd {n κ c : ℕ} (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encNat t).length) s (simSacFinishProdWord κ c i w t s) := by
  dsimp only [simSacFinishProdWord]
  refine grows_ite (fun hg => ?_) fun _ => grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact grows_self
  | some _ =>
    cases collectPeerMulPairXorWord s.hm i _ _ with
    | none => exact grows_self
    | some _ =>
      exact grows_upd (length_updSac_le s.st i _
          (d := 16 * (encNat w).length + 8 * (encNat t).length + 20)
          (by enc_len [length_encSac, encList_cons]))
        (mhlen_commit_le s.mh i _ (len_ms_le (sl := .sacProd t) hw ht)) (le_add_zero _)
        (by nlinarith only [])

private theorem sg_simSacCommitCoin {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c ((encNat w).length + (encNat t).length) s id
      (simSacCommitCoinWord κ c C i w t s) := by
  dsimp only [simSacCommitCoinWord]
  refine sg_ite (fun hg => ?_) fun _ => sg_pure grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact sg_pure grows_self
  | some _ =>
    have hmk (eBit : Bool) : GrowsTo κ c ((encNat w).length + (encNat t).length) s _ :=
      grows_upd (length_updSac_le s.st i { (s.st.party i).sac with
          coin := ((w, t), eBit) :: (s.st.party i).sac.coin }
          (d := 16 * (encNat w).length + 8 * (encNat t).length + 20)
          (by enc_len [length_encSac, encList_cons]))
        (mhlen_commit_le s.mh i eBit (len_ms_le (sl := .sacCoin t) hw ht)) (le_add_zero _)
        (by nlinarith only [])
    exact sg_ite (fun _ => sg_ite (fun _ => sg_pure (hmk false)) fun _ =>
      sg_bind fun e => sg_pure (hmk e)) fun _ => sg_pure grows_self

private theorem sg_simSacOpenCoin {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c ((encNat w).length + (encNat t).length) s id
      (simSacOpenCoinWord κ c C i w t s) := by
  dsimp only [simSacOpenCoinWord]
  refine sg_ite (fun hg => ?_) fun _ => sg_pure grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  have hmh (v : Bool) := mhlen_setOpened_le s.mh i v
    (len_goodIds_le (good_sacIds (n := n) (w₁ := 0) (w₂ := 0) hw ht).1)
  refine sg_ite (fun _ => sg_bind fun eBit => sg_pure ?_) fun _ => sg_pure ?_
  all_goals exact grows_upd (length_updSac_le s.st i _
      (d := 24 * (encNat w).length + 12 * (encNat t).length + 24)
      (by enc_len [length_encSac, encList_cons])) (hmh _) (le_add_zero _) (by nlinarith only [])

private theorem sg_simSacOpenD {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i : Fin n) (w t : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c ((encNat w).length + (encNat t).length) s id
      (simSacOpenDWord κ c C i w t s) := by
  dsimp only [simSacOpenDWord]
  refine sg_ite (fun hg => ?_) fun _ => sg_pure grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact sg_pure grows_self
  | some ws =>
    cases collectPeerMHOpenWord s.mh i (mpGMWSacCoinIds n κ w t) with
    | none => exact sg_pure grows_self
    | some peerE =>
      have hst (e : Bool) := length_updSac_le s.st i { (s.st.party i).sac with
        dOpen := ((w, t), e) :: (s.st.party i).sac.dOpen }
        (d := 16 * (encNat w).length + 8 * (encNat t).length + 20)
        (by enc_len [length_encSac, encList_cons])
      have hmh (e v : Bool) := mhlen_setOpened_le s.mh i v (len_goodIds_le
        ((good_sacIds (n := n) (w₂ := 0) hw ht).2.1 e (wireOpAsAnd_wireCmdAt_lt ha).1))
      refine sg_ite (fun _ => sg_bind fun d0 => sg_pure ?_) fun _ => sg_pure ?_
      · exact grows_of (le_add_trans (slen_mk3_le s _ _ s.hm (hst _) (hmh _ d0) (le_add_zero _))
          (slen_updPivotSacD_le { s with st := _, mh := _ } w t d0)) (by nlinarith only [])
      · exact grows_upd (hst _) (hmh _ _) (le_add_zero _) (by nlinarith only [])

private theorem grows_simSacOpenV {n κ c : ℕ} (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encNat t).length) s (simSacOpenVWord κ c C i w t s) := by
  dsimp only [simSacOpenVWord]
  refine grows_ite (fun hg => ?_) fun _ => grows_self
  obtain ⟨hw, ht⟩ : w < c ∧ t < κ + 1 := by simp_all
  cases ha : wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact grows_self
  | some ws =>
    dsimp only
    cases collectPeerMHOpenWord s.mh i _ with
    | none => exact grows_self
    | some peerD =>
      have hst (d : Bool) := length_updSac_le s.st i { (s.st.party i).sac with
        vOpen := ((w, t), d) :: (s.st.party i).sac.vOpen }
        (d := 16 * (encNat w).length + 8 * (encNat t).length + 20)
        (by enc_len [length_encSac, encList_cons])
      have hmh (e d v : Bool) := mhlen_setOpened_le s.mh i v (len_goodIds_le
        ((good_sacIds (n := n) (w₁ := 0) hw ht).2.2 e d (wireOpAsAnd_wireCmdAt_lt ha).2))
      refine grows_ite (fun _ => ?_) fun _ => ?_
      · exact grows_of (le_add_trans (slen_mk3_le s _ _ s.hm (hst _) (hmh _ _ _) (le_add_zero _))
          (slen_updPivotSacV_le { s with st := _, mh := _ } w t _)) (by nlinarith only [])
      · exact grows_upd (hst _) (hmh _ _ _) (le_add_zero _) (by nlinarith only [])

private theorem grows_simSacVerify {n κ c : ℕ} (C : Finset (Fin n)) (i : Fin n) (w t : ℕ)
    (s : AuthGMWSimWordState n) :
    GrowsTo κ c ((encNat w).length + (encNat t).length) s (simSacVerifyWord κ c C i w t s) := by
  dsimp only [simSacVerifyWord]
  refine grows_ite (fun _ => ?_) fun _ => grows_self
  cases wireOpAsAnd ((s.st.party i).wireCmdAt c w) with
  | none => exact grows_self
  | some _ =>
    dsimp only
    cases collectPeerMHOpenWord s.mh i _ with
    | none => exact grows_self
    | some _ =>
      exact grows_ite (fun _ => grows_upd (length_updSac_le s.st i _
          (d := 4 * (encNat w).length + 2 * (encNat t).length + 8)
          (by enc_len [length_encSac, encList_cons])) (le_add_zero _) (le_add_zero _)
        (by nlinarith only [])) fun _ => grows_self

private theorem sg_simSyncCommitMask {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encAuthGMWSyncKey n sk).length s Prod.snd
      (simSyncCommitMaskWord κ c C sk s) := by
  dsimp only [simSyncCommitMaskWord]
  refine sg_ite (fun _ => sg_ite (fun hg => ?_) fun _ => sg_pure grows_self)
    fun _ => sg_pure grows_self
  obtain ⟨hw, hr, hk, _, _⟩ := syncKey_valid_parts (by simp_all : sk.valid κ c = true)
  have hbody (r : Bool) : GrowsTo κ c (encAuthGMWSyncKey n sk).length s
      (simSyncCommitBodyWord κ sk r s) :=
    grows_upd (length_updParty_le s.st sk.sender _ (d := 8 * (encAuthGMWSyncKey n sk).length + 16)
        (by enc_len [length_encParty, encList_cons]))
      (mhlen_commit_le s.mh _ r (len_ms_le hw ⟨hk, hr⟩))
      (hmlen_updPair_le s.hm _ _ _ fun role h =>
        hmlen_commit_le h role r (len_ps_le (n := n) hw ⟨hk, hr⟩)) (by nlinarith only [])
  exact sg_ite (fun _ => sg_pure (hbody false)) fun _ => sg_bind fun r => sg_pure (hbody r)

private theorem sg_simSyncChallenge {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encAuthGMWSyncKey n sk).length s Prod.snd
      (simSyncChallengeWord κ c C sk b s) := by
  have hch (x : Bool) : GrowsTo κ c (encAuthGMWSyncKey n sk).length s
      { s with st := s.st.updSyncCh sk x } :=
    grows_upd (length_updSyncCh_le s.st sk x) (le_add_zero _) (le_add_zero _)
      (by nlinarith only [])
  dsimp only [simSyncChallengeWord]
  exact sg_ite (fun _ => sg_ite (fun _ => sg_ite (fun _ => sg_pure (hch b))
    fun _ => sg_ite (fun _ => sg_bind fun x => sg_pure (hch x)) fun _ => sg_pure grows_self)
    fun _ => sg_pure grows_self) fun _ => sg_pure grows_self

private theorem sg_simSyncRespond {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encAuthGMWSyncKey n sk).length s Prod.snd
      (simSyncRespondWord κ c C sk b s) := by
  dsimp only [simSyncRespondWord]
  refine sg_ite (fun _ => sg_ite (fun hg => ?_) fun _ => sg_pure grows_self)
    fun _ => sg_pure grows_self
  cases s.st.pub.syncChallenge.lookup sk with
  | none => exact sg_pure grows_self
  | some ch =>
    obtain ⟨hm, hp⟩ := good_syncIds (n := n) (by simp_all : sk.valid κ c = true) ch
    have hbody (z : Bool) : GrowsTo κ c (encAuthGMWSyncKey n sk).length s
        (simSyncRespondBodyWord κ sk ch z s) :=
      grows_upd (length_updSyncResp_le s.st sk z)
        (mhlen_setOpened_le s.mh _ z (len_goodIds_le hm))
        (hmlen_updPair_le s.hm _ _ _ fun role h =>
          hmlen_setBankOpened_le h role z (len_goodIds_le hp)) (by nlinarith only [])
    exact sg_ite (fun _ => sg_pure (grows_upd (length_updSyncResp_le s.st sk b) (le_add_zero _)
      (le_add_zero _) (by nlinarith only []))) fun _ => sg_ite (fun _ => sg_ite
        (fun _ => sg_bind fun z => sg_pure (hbody z)) fun _ => sg_pure (hbody _))
        fun _ => sg_pure grows_self

private theorem grows_simSyncVerify {n κ c : ℕ} (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (s : AuthGMWSimWordState n) :
    GrowsTo κ c (encAuthGMWSyncKey n sk).length s (simSyncVerifyWord κ c C sk s) := by
  dsimp only [simSyncVerifyWord]
  refine grows_ite (fun _ => grows_ite (fun _ => ?_) fun _ => grows_self) fun _ => grows_self
  cases s.st.pub.syncChallenge.lookup sk <;> cases s.st.pub.syncResponse.lookup sk <;> dsimp only
  iterate 3 exact grows_self
  exact grows_ite (fun _ => grows_upd (length_updParty_le s.st sk.verifier _
      (d := 4 * (encAuthGMWSyncKey n sk).length + 2)
      (by enc_len [length_encParty, encList_cons])) (le_add_zero _) (le_add_zero _)
    (by nlinarith only [])) fun _ => grows_self

private theorem sg_simStartOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encNat w).length s id (simStartOpenWord κ c C i w r s) := by
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  dsimp only [simStartOpenWord]
  refine sg_ite (fun _ => sg_ite (fun _ => sg_pure (grows_upd (length_updOpenReady_le s.st i w r)
      (le_add_zero _) (le_add_zero _) (by nlinarith only []))) fun _ => sg_pure grows_self)
    fun _ => sg_ite (fun hg => sg_bind fun _ => sg_ite (fun _ => sg_pure ?_)
      fun _ => sg_pure grows_self) fun _ => sg_pure grows_self
  have hw : w < c := by simp_all
  have hreq (k role : Fin 2) (h : HComMulWordState) :=
    hmlen_reqMul_le (sp := mpGMWSpecPad κ w k) h role
      (len_mid_le (n := n) (κ := κ) (mid := .pad k) hw trivial) len_zero_le len_zero_le
      (len_ps_le (sl := .pad k) hw trivial) (len_ps_le (sl := .pad k) hw trivial)
  exact grows_upd (le_add_trans
      (length_updOpen_le s.st i _ (d := 8 * (encNat w).length + 4 * n + 6)
        (by enc_len [length_encOpen, encList_cons])) (length_updOpenReady_le _ i w r))
    (le_add_zero _) (hmlen_ite_le
      (hmlen_applyPairPeers_le s.hm i _ fun role j => hreq (pairRoleOf r j) role)
      (hmlen_updPair_le s.hm i r _ (hreq (pairRoleOf r i)))) (by nlinarith only [])

private theorem sg_simSendOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (i r : Fin n) (w : ℕ) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encNat w).length s id (simSendOpenWord κ c C i w r s) := by
  dsimp only [simSendOpenWord]
  refine sg_ite (fun _ => sg_ite (fun _ => sg_pure grows_self) fun _ => sg_ite (fun hg => ?_)
    fun _ => sg_pure grows_self) fun _ => sg_pure grows_self
  have hw : w < c := by simp_all
  cases authGMWExtractMulShare (pairReplyWord s.hm i r _) with
  | none => exact sg_pure grows_self
  | some _ =>
    have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
    have hbody (d : Bool) : (encAuthGMWSimWordState n (simSendOpenBodyWord κ i r w d s)).length ≤
        (encAuthGMWSimWordState n s).length + _ := slen_mk3_le s _ s.mh _
      (length_updOpen_le s.st i { (s.st.party i).openSt with
          openSent := (w, r) :: (s.st.party i).openSt.openSent }
        (d := 8 * (encNat w).length + 4 * n + 6) (by enc_len [length_encOpen, encList_cons]))
      (le_add_zero _) (hmlen_updPair_le s.hm i r _ fun role h => hmlen_setBankOpened_le h role d
        (len_goodIds_le (good_pairLins (n := n) hw (pairRoleOf r i)).2.2))
    refine sg_ite (fun _ => sg_ite (fun _ => sg_bind fun _ => sg_bind fun _ =>
        sg_bind fun _ => sg_pure ?_) fun _ => sg_bind fun d => sg_pure ?_)
      fun _ => sg_pure ?_
    · exact grows_of (hbody _) (by nlinarith only [])
    · exact grows_of (le_add_trans (hbody d)
        (slen_updPivotOpenD_le (simSendOpenBodyWord κ i r w d s) w r d)) (by nlinarith only [])
    · exact grows_of (hbody _) (by nlinarith only [])

private theorem sg_simFinalizeOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (w : ℕ) (r : Fin n) (s : AuthGMWSimWordState n) :
    SimGrows lim κ c (encNat w).length s id (simFinalizeOpenWord κ c C w r s) := by
  dsimp only [simFinalizeOpenWord]
  refine sg_ite (fun _ => sg_pure grows_self) fun _ => sg_ite (fun _ => ?_)
    fun _ => sg_pure grows_self
  cases collectPeerOpenWord κ w s.hm r with
  | none => exact sg_pure grows_self
  | some _ =>
    exact sg_bind fun _ => sg_bind fun _ => sg_pure (grows_upd
      (length_updOpen_le s.st r _ (d := 8 * (encNat w).length + 10)
        (by enc_len [length_encOpen, encList_cons])) (le_add_zero _) (le_add_zero _)
      (by nlinarith only []))

/-- Every lowered activation of `simNetWord κ c C nq s` grows `encAuthGMWSimWordState n` by at
most `simGrowthSlope n * |(authGMWNetPort n).query nq| + simGrowthConst n κ c`, independently of
`s` and `lim`. -/
theorem length_simNetWord_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (nq : AuthGMWNetQ n) (s : AuthGMWSimWordState n) (y : AuthGMWNetR × AuthGMWSimWordState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort n)) lim (simNetWord κ c C nq s))) :
    (encAuthGMWSimWordState n y.2).length ≤
      (encAuthGMWSimWordState n s).length +
        (simGrowthSlope n * ((authGMWNetPort n).query nq).length + simGrowthConst n κ c) := by
  have hskip {q : ℕ} {r : AuthGMWNetR} {i : Fin n}
      {p : ProbOracleComp (IdealNetSpec n) (AuthGMWSimWordState n)}
      (hp : SimGrows lim κ c q s id p) : SimGrows lim κ c q s Prod.snd
        (if i ∈ C then pure (r, s) else (fun s' => (r, s')) <$> p) :=
    sg_ite (fun _ => sg_pure grows_self) fun _ => sg_map hp
  suffices hgw : SimGrows lim κ c (encAuthGMWNetQ n nq).length s Prod.snd
      (simNetWord κ c C nq s) from hgw y hy
  cases nq with
  | initZero i => exact sg_pure (grows_simInitZero C i s)
  | startWire i w op => exact sg_mono (sg_map (sg_simStartWire κ c lim C i w op s)) (by enc_netq)
  | finishInputShare i w => exact sg_honest (grows_simFinishInput i w s) (by enc_netq)
  | finishAndShare i w => exact sg_honest (grows_simFinishAnd i w s) (by enc_netq)
  | sacStart i w t => exact sg_mono (hskip (sg_simSacStart κ c lim C i w t s)) (by enc_netq)
  | sacFinishProd i w t => exact sg_honest (grows_simSacFinishProd i w t s) (by enc_netq)
  | sacCommitCoin i w t =>
    exact sg_mono (hskip (sg_simSacCommitCoin κ c lim C i w t s)) (by enc_netq)
  | sacOpenCoin i w t => exact sg_mono (hskip (sg_simSacOpenCoin κ c lim C i w t s)) (by enc_netq)
  | sacOpenD i w t => exact sg_mono (hskip (sg_simSacOpenD κ c lim C i w t s)) (by enc_netq)
  | sacOpenV i w t => exact sg_honest (grows_simSacOpenV C i w t s) (by enc_netq)
  | sacVerify i w t => exact sg_honest (grows_simSacVerify C i w t s) (by enc_netq)
  | syncCommitMask sk => exact sg_mono (sg_simSyncCommitMask κ c lim C sk s) (by enc_netq)
  | syncChallenge sk b => exact sg_mono (sg_simSyncChallenge κ c lim C sk b s) (by enc_netq)
  | syncRespond sk b => exact sg_mono (sg_simSyncRespond κ c lim C sk b s) (by enc_netq)
  | syncVerify sk => exact sg_mono (sg_pure (grows_simSyncVerify C sk s)) (by enc_netq)
  | finalizeWire w op =>
    refine sg_mono (q₁ := (encNat w).length) (sg_map ?_) (by enc_netq)
    dsimp only [simFinalizeWireWord]
    cases pivot? C with
    | none => exact sg_pure grows_self
    | some _ =>
      exact sg_ite (fun _ => sg_bind fun _ => sg_bind fun _ => sg_pure (grows_upd
        (length_setReadyAll_le C w s.st) (le_add_zero _) (le_add_zero _) (by nlinarith only [])))
        fun _ => sg_pure grows_self
  | startOpen i w r => exact sg_mono (sg_map (sg_simStartOpen κ c lim C i r w s)) (by enc_netq)
  | sendOpen i w r => exact sg_mono (sg_map (sg_simSendOpen κ c lim C i r w s)) (by enc_netq)
  | finalizeOpen w r => exact sg_mono (sg_map (sg_simFinalizeOpen κ c lim C w r s)) (by enc_netq)
  | abort =>
    exact sg_map (sg_ite (fun _ => sg_ite (fun _ => sg_pure grows_self) fun _ => sg_bind fun _ =>
      sg_pure (grows_upd ((length_setAbortAll_le C s.st).trans (le_add_zero _)) (le_add_zero _)
        (le_add_zero _) (by nlinarith only []))) fun _ => sg_pure grows_self)

end Cslib.Crypto.Protocols.UC.AuthGMWSimWordState

end

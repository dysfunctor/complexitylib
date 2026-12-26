/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.RangeFold
import CslibFrontier.Tactic.EncLen

/-!
# Encoded-Length Growth Bounds for `hComMulSimWord`

Proves the single-activation reply and encoded-state growth bounds for `hComMulSimWord`
(`HComMulSimWord.Core`, #1212). Because `lookupMulReq` filters `MulSpec` entries by
`MulSpec.inBounds c` and `MulOTWordState` stores four separate prepend-only tables normalized
to `mulOTLen κ`, the additive state growth depends only on the incoming query, `cap κ`,
and `κ`: it is independent of the starting state and of `PPTParam.replyBound`. Outgoing
request-cost bounds live in `HComMulSimWord.Cost`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.slotBits`, `netGrowth`, `slen`: binary length
  of the extended slot capacity `c + c * mulSlotStride κ`, per-activation growth budget, and
  encoded simulator-state length.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.length_stepInput_commit_le`,
  `length_stepInput_openLin_le`, `length_linYShift_le`, `length_linAShift_le`, `length_linB2_le`,
  `length_populateP1Step_prod_le`: encoded-length bounds for single `HComAndWordState` steps,
  linear-opening lists, and `populateP1Step`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.growth_simHandleWord`: single-activation reply
  and reply-bound-independent state-growth bounds for `simHandleWord`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model; no equivalence with
[Canetti2020] interactive Turing machines is claimed. These are length bounds only; the strict-PPT
certificate for `hComMulSimWord` is not proved here.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString
open Cslib.ForMathlib.List (foldl_range_growth)

/-! ### Core size metrics and binary-natural length helpers -/

/-- Encoded bit length of an `HComMulSimWordState`. -/
abbrev slen (s : HComMulSimWordState) : ℕ := (encHComMulSimWordState s).length

/-- Binary bit length of the extended `fHComAnd` slot bound `c + c * mulSlotStride κ`. -/
@[expose] def slotBits (c κ : ℕ) : ℕ := (encNat (c + c * mulSlotStride κ)).length

/-- Per-activation additive state-growth budget (independent of `PPTParam.replyBound`). -/
@[expose] def netGrowth (c κ : ℕ) : ℕ :=
  8192 * mulCheckReps κ * mulCheckReps κ * (slotBits c κ + 1)

private theorem length_encNat_le_slotBits {c κ x : ℕ} (h : x ≤ c + c * mulSlotStride κ) :
    (encNat x).length ≤ slotBits c κ :=
  length_encNat_mono h

/-- User slot and session indices below `c` encode in at most `slotBits c κ` bits. -/
theorem length_lt_c_le_slotBits {c κ x : ℕ} (h : x < c) : (encNat x).length ≤ slotBits c κ :=
  length_encNat_le_slotBits (by omega)

private theorem length_idx_le {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ) :
    (encNat mId).length ≤ slotBits c κ ∧ (encNat j).length ≤ slotBits c κ := by
  refine ⟨length_lt_c_le_slotBits hm, length_encNat_le_slotBits ?_⟩
  have hK : mulCheckReps κ ≤ mulSlotStride κ := by
    have := Nat.le_mul_of_pos_right (mulCheckReps κ) (show 0 < 2 * mulOTLen κ by
      unfold mulOTLen; omega)
    unfold mulSlotStride
    omega
  have hc := Nat.le_mul_of_pos_left (mulSlotStride κ) (Nat.zero_lt_of_lt hm)
  omega

/-- A budget linear in the monomials of `K = mulCheckReps κ` and `S = slotBits c κ` up to
`K * K * S` fits in `netGrowth c κ`. -/
private theorem le_netGrowth {c κ a b : ℕ}
    (h : a ≤ b + 2048 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
      2048 * (mulCheckReps κ * mulCheckReps κ) + 2048 * (mulCheckReps κ * slotBits c κ) +
      2048 * mulCheckReps κ + 2048 * slotBits c κ + 2048) : a ≤ b + netGrowth c κ := by
  have hK : 1 ≤ mulCheckReps κ := Nat.succ_pos _
  have hKK := Nat.le_mul_of_pos_left (mulCheckReps κ) hK
  have hS := Nat.le_mul_of_pos_left (slotBits c κ) hK
  have hKS := Nat.mul_le_mul_right (slotBits c κ) hKK
  have hG : netGrowth c κ = 8192 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
      8192 * (mulCheckReps κ * mulCheckReps κ) := by
    unfold netGrowth
    ring
  omega

/-- Case rule for a guarded handler body that looks up the recorded request of `mId`. -/
theorem reqGuard_induction {γ : Type} {motive : γ → Prop} {P : Prop} [Decidable P] {c mId : ℕ}
    {l : List (ℕ × MulSpec)} {f : MulSpec → γ} {b : γ}
    (h : P → ∀ sp, sp.inBounds c = true → motive (f sp)) (hb : motive b) :
    motive (if P then match lookupMulReq c l mId with
      | some sp => f sp
      | none => b else b) := by
  refine iteInduction (fun hP => ?_) fun _ => hb
  cases hr : lookupMulReq c l mId with
  | none => exact hb
  | some sp => exact h hP sp (lookupMulReq_inBounds hr)

/-- `reqGuard_induction` for a body that also needs one recorded bit. -/
theorem reqGuard_induction₂ {γ : Type} {motive : γ → Prop} {P : Prop} [Decidable P] {c mId : ℕ}
    {l : List (ℕ × MulSpec)} {o : Option Bool} {f : MulSpec → Bool → γ} {b : γ}
    (h : P → ∀ sp d, sp.inBounds c = true → motive (f sp d)) (hb : motive b) :
    motive (if P then match (generalizing := false) lookupMulReq c l mId, o with
      | some sp, some d => f sp d
      | _, _ => b else b) := by
  refine iteInduction (fun hP => ?_) fun _ => hb
  cases hr : lookupMulReq c l mId <;> cases o <;>
    first | exact hb | exact h hP _ _ (lookupMulReq_inBounds hr)

/-- `reqGuard_induction` for a body that also needs two recorded bits. -/
theorem reqGuard_induction₃ {γ : Type} {motive : γ → Prop} {P : Prop} [Decidable P] {c mId : ℕ}
    {l : List (ℕ × MulSpec)} {o o' : Option Bool} {f : MulSpec → Bool → Bool → γ} {b : γ}
    (h : P → ∀ sp d u, sp.inBounds c = true → motive (f sp d u)) (hb : motive b) :
    motive (if P then match (generalizing := false) lookupMulReq c l mId, o, o' with
      | some sp, some d, some u => f sp d u
      | _, _, _ => b else b) := by
  refine iteInduction (fun hP => ?_) fun _ => hb
  cases hr : lookupMulReq c l mId <;> cases o <;> cases o' <;>
    first | exact hb | exact h hP _ _ _ (lookupMulReq_inBounds hr)

/-- Case rule for branching on an `OpenPoll`. -/
theorem openPoll_induction {γ : Type} {motive : γ → Prop} {x : OpenPoll} {f : Bool → γ} {a w : γ}
    (ho : ∀ b, motive (f b)) (ha : motive a) (hw : motive w) :
    motive (match x with
      | .opened b => f b
      | .aborted => a
      | .waiting => w) := by
  cases x with
  | opened b => exact ho b
  | aborted => exact ha
  | waiting => exact hw

private theorem length_deriveA? {κ vShift : ℕ} {C : Finset (Fin 2)} {ot : MulOTWordState}
    {sid : MulOTSID} {es ys as : List Bool}
    (h : deriveA? κ vShift C ot sid es ys = some as) : as.length = mulCheckReps κ := by
  dsimp only [deriveA?] at h
  split_ifs at h
  cases hc : ot.choice.lookup sid <;> cases hm : ot.msgs.lookup sid <;>
    simp only [hc, hm, reduceCtorEq, Option.some.injEq] at h
  simp [← h, deriveA]

/-- An in-bounds `MulSpec` encodes in at most `7 * slotBits c κ + 3` bits. -/
theorem length_encMulSpec_of_inBounds {c κ : ℕ} {sp : MulSpec}
    (h : sp.inBounds c = true) : (encMulSpec sp).length ≤ 7 * slotBits c κ + 3 := by
  obtain ⟨ha, hb, hu, hv⟩ := mulSpec_bounds h
  have := length_lt_c_le_slotBits (κ := κ) ha
  have := length_lt_c_le_slotBits (κ := κ) hb
  have := length_lt_c_le_slotBits (κ := κ) hu
  have := length_lt_c_le_slotBits (κ := κ) hv
  enc_len [encMulSpec_apply]

private theorem length_encMulOTSID_of_bounds {c κ mId j : ℕ} {sp : MulSpec}
    (hsp : sp.inBounds c = true) (hm : mId < c) (hj : j < mulCheckReps κ) :
    (encMulOTSID ⟨sp, mId, j⟩).length ≤ 17 * slotBits c κ + 8 := by
  have h1 := length_encMulSpec_of_inBounds (κ := κ) hsp
  have h2 := length_idx_le hm hj
  enc_len [encMulOTSID_apply]

private theorem length_lookup_bits_le (l : List ((ℕ × ℕ) × List Bool)) {k : ℕ × ℕ} {es : List Bool}
    (h : l.lookup k = some es) :
    es.length ≤ (encList (encProd (encProd encNat encNat) encBits) l).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  enc_len [encList_append]

/-- Bound the encoded length of an updated simulator state by that of `s`, expanding both party
records and leaving the OT and `HComAndWordState` components atomic. -/
local macro "slen_omega" : tactic =>
  `(tactic| enc_len [slen, encHComMulSimWordState_apply, encMulP0SimWord_apply,
    encMulP1SimWord_apply, encChalTriple_apply])

/-! ### Growth of `HComAndWordState` updates -/

/-- Encoded-length growth of a single `HComAndWordState.stepInput` `.commit`. -/
theorem length_stepInput_commit_le (h : HComAndWordState) (i : Fin 2) (id : ℕ) (b : Bool) :
    (encHComAndWordState (h.stepInput i (.commit id b)).2).length ≤
      (encHComAndWordState h).length + 64 * (encNat id).length + 384 := by
  have hq : (hcomAndPartyPort.query (i, .commit id b)).length ≤ 2 * (encNat id).length + 6 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .commit id b)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encFinEnum_fin_apply, encHComAndInput_toSum]
  have hs := length_encHComAndWordState_stepInput_le (i, .commit id b) h
  dsimp only at hs
  omega

/-- Encoded-length growth of a single `HComAndWordState.stepInput` `.openLin`. -/
theorem length_stepInput_openLin_le (h : HComAndWordState) (i : Fin 2) (ids : List ℕ) :
    (encHComAndWordState (h.stepInput i (.openLin ids)).2).length ≤
      (encHComAndWordState h).length + 32 * (encList encNat ids).length + 352 := by
  have hq : (hcomAndPartyPort.query (i, .openLin ids)).length ≤
      (encList encNat ids).length + 5 := by
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, .openLin ids)).length ≤ _
    rw [length_encProd, encHComAndInput_apply]
    enc_len [encFinEnum_fin_apply, encHComAndInput_toSum]
  have hs := length_encHComAndWordState_stepInput_le (i, .openLin ids) h
  dsimp only at hs
  omega

/-- Encoded-length bound for `linYShift` from a uniform element bit-length bound `B`. -/
theorem length_linYShift_le {c κ mId j shift t B : ℕ} (e : Bool)
    (h1 : (encNat (slotMaskR c κ mId j (shift + t))).length ≤ B)
    (h2 : (encNat (slotR c κ mId)).length ≤ B) :
    (encList encNat (linYShift c κ mId j shift t e)).length ≤ 4 * B + 2 := by
  cases e <;> enc_len [linYShift, ↓reduceIte, Bool.false_eq_true]

/-- Encoded-length bound for `linAShift` from a uniform element bit-length bound `B`. -/
theorem length_linAShift_le {c κ mId j shift t B : ℕ} (e : Bool)
    (h1 : (encNat (slotMaskU c κ mId j (shift + t + 1))).length ≤ B)
    (h2 : (encNat (slotMaskU c κ mId j 0)).length ≤ B) :
    (encList encNat (linAShift c κ mId j shift t e)).length ≤ 4 * B + 2 := by
  cases e <;> enc_len [linAShift, ↓reduceIte, Bool.false_eq_true]

/-- Encoded-length bound for `linB2` from a uniform element bit-length bound `B`. -/
theorem length_linB2_le {c κ mId j t B : ℕ} (e y : Bool)
    (h1 : (encNat (slotRecvV c κ mId j (mulCheckReps κ + t + 1))).length ≤ B)
    (h2 : (encNat (slotRecvV c κ mId j 0)).length ≤ B)
    (h3 : (encNat (slotChoiceC c κ mId j)).length ≤ B) :
    (encList encNat (linB2 c κ mId j t e y)).length ≤ 6 * B + 3 := by
  cases e <;> cases y <;>
    enc_len [linB2, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.singleton_append]

/-- Encoded-length growth of `setBitsRangeWord` over `k` slots bounded in `B` bits. -/
private theorem length_setBitsRangeWord_le (sender : Fin 2) (base : ℕ) (bs : List Bool)
    (k : ℕ) {B : ℕ} (hB : ∀ t < k, (encNat (base + t)).length ≤ B) (h : HComAndWordState) :
    (encHComAndWordState (setBitsRangeWord sender base bs k h)).length ≤
      (encHComAndWordState h).length + k * (32 * B + 40) :=
  foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht =>
    (length_encHComAndWordState_setBankBit_le acc sender (base + t) (bs.getD t false)).trans (by
      have := hB t ht
      omega)) h

private theorem length_commitZerosRangeWord_le {c κ : ℕ} (party : Fin 2) (base : ℕ) {k : ℕ}
    (hk : k ≤ mulOTLen κ) (hB : ∀ t < k, base + t ≤ c + c * mulSlotStride κ)
    (h : HComAndWordState) :
    (encHComAndWordState (commitZerosRangeWord party base k h)).length ≤
      (encHComAndWordState h).length + 128 * (mulCheckReps κ * slotBits c κ) +
        64 * slotBits c κ + 768 * mulCheckReps κ + 384 := by
  have hfold := foldl_range_growth (fun x => (encHComAndWordState x).length)
    (fun acc t => (acc.stepInput party (.commit (base + t) false)).2)
    (d := 64 * slotBits c κ + 384) (fun acc t ht =>
      (length_stepInput_commit_le acc party (base + t) false).trans (by
        have := length_encNat_le_slotBits (hB t ht)
        omega)) h
  have hmul := Nat.mul_le_mul_right (64 * slotBits c κ + 384) hk
  have hexp : mulOTLen κ * (64 * slotBits c κ + 384) =
      128 * (mulCheckReps κ * slotBits c κ) + 64 * slotBits c κ + 768 * mulCheckReps κ + 384 := by
    unfold mulOTLen
    ring
  dsimp only [commitZerosRangeWord] at hfold ⊢
  omega

private theorem length_setOpenedPairWord_le {c κ mId j shift : ℕ} (es ys as : List Bool)
    (hm : mId < c) (hj : j < mulCheckReps κ) (hsh : shift ≤ mulCheckReps κ)
    (h : HComAndWordState) :
    (encHComAndWordState (setOpenedPairWord c κ mId j shift es ys as (mulCheckReps κ) h)).length ≤
      (encHComAndWordState h).length + 256 * (mulCheckReps κ * slotBits c κ) +
        208 * mulCheckReps κ := by
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine (foldl_range_growth (d := 256 * slotBits c κ + 208)
    (fun x => (encHComAndWordState x).length) _ (fun acc t ht => ?_) h).trans
    (le_of_eq (by ring))
  have hY := length_linYShift_le (shift := shift) (t := t) (es.getD t false)
    (length_encNat_le_slotBits (slotMaskR_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotR_lt hm).le)
  have hA := length_linAShift_le (shift := shift) (t := t) (es.getD t false)
    (length_encNat_le_slotBits (slotMaskU_lt hm hj (by omega)).le)
    (length_encNat_le_slotBits (slotMaskU_lt hm hj (by omega)).le)
  have h1 := length_encHComAndWordState_setBankOpened_le acc 0
    (linYShift c κ mId j shift t (es.getD t false)) (ys.getD t false)
  exact (length_encHComAndWordState_setBankOpened_le _ 0 _ _).trans (by omega)

private theorem length_check2Outcome_le {c κ mId j : ℕ} (C : Finset (Fin 2)) (ch : Bool)
    (vs es : List Bool) (hm : mId < c) (hj : j < mulCheckReps κ) (h : HComAndWordState) :
    (encHComAndWordState (check2Outcome c κ C mId j ch vs es h).2).length ≤
      (encHComAndWordState h).length + 192 * (mulCheckReps κ * slotBits c κ) +
        448 * mulCheckReps κ := by
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hB2 : ∀ t < mulCheckReps κ, ∀ e y,
      (encList encNat (linB2 c κ mId j t e y)).length ≤ 6 * slotBits c κ + 3 := fun t ht e y =>
    length_linB2_le e y
      (length_encNat_le_slotBits (slotRecvV_lt hm hj (by omega)).le)
      (length_encNat_le_slotBits (slotRecvV_lt hm hj (by omega)).le)
      (length_encNat_le_slotBits (slotChoiceC_lt hm hj).le)
  have hexp : (encHComAndWordState h).length + mulCheckReps κ * (192 * slotBits c κ + 448) =
      (encHComAndWordState h).length + 192 * (mulCheckReps κ * slotBits c κ) +
        448 * mulCheckReps κ := by ring
  rw [← hexp]
  dsimp only [check2Outcome]
  split_ifs
  · cases checkRecvWord c κ mId j (mulCheckReps κ) es vs ch (mulCheckReps κ) h with
    | waiting | failed => exact Nat.le_add_right _ _
    | passed ys =>
      refine foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht => ?_) h
      have := hB2 t ht (es.getD t false) (ys.getD t false)
      exact (length_stepInput_openLin_le acc 1 _).trans (by omega)
  · cases checkRecvHonestWord c κ mId j (mulCheckReps κ) es (mulCheckReps κ) h with
    | waiting | failed => exact Nat.le_add_right _ _
    | passed ys as =>
      refine foldl_range_growth (fun x => (encHComAndWordState x).length) _ (fun acc t ht => ?_) h
      have := hB2 t ht (es.getD t false) (ys.getD t false)
      exact (length_encHComAndWordState_setBankOpened_le acc 1 _ _).trans (by omega)

private theorem length_beaverLin_le {c κ mId id : ℕ} (hm : mId < c) (hid : id < c) (b : Bool) :
    ∀ ids ∈ [linD c κ mId id, linE c κ mId id, linCheckU c κ mId id b, linCheckV c κ mId id b],
      (encList encNat ids).length ≤ 4 * (mulCheckReps κ * slotBits c κ) + 2 * mulCheckReps κ +
        4 * slotBits c κ + 2 := by
  intro ids hids
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hI : id ≤ c + c * mulSlotStride κ := by omega
  have hR := (slotR_lt (κ := κ) hm).le
  have hC : ∀ j < mulCheckReps κ, slotChoiceC c κ mId j ≤ c + c * mulSlotStride κ :=
    fun j hj => (slotChoiceC_lt hm hj).le
  have hU : ∀ j < mulCheckReps κ, slotMaskU c κ mId j 0 ≤ c + c * mulSlotStride κ :=
    fun j hj => (slotMaskU_lt hm hj (by omega)).le
  have hV : ∀ j < mulCheckReps κ, slotRecvV c κ mId j 0 ≤ c + c * mulSlotStride κ :=
    fun j hj => (slotRecvV_lt hm hj (by omega)).le
  refine (length_encList_le_mul encNat (n := 2 * mulCheckReps κ + 2) (b := slotBits c κ) ?_
    fun x hx => length_encNat_le_slotBits ?_).trans (le_of_eq (by ring))
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hids
    rcases hids with rfl | rfl | rfl | rfl <;> cases b
  all_goals first
    | simp [linD, linE, linCheckU, linCheckV]; done
    | simp [linE, linCheckU, linCheckV]; omega
    | simp [linD, linE, linCheckU, linCheckV] at hx; grind

/-- Encoded-length growth when a Beaver opening list for session `mId` is recorded as opened. -/
private theorem length_setBeaverOpened_le {c κ mId id : ℕ} (hm : mId < c) (hid : id < c)
    (b : Bool) (h : HComAndWordState) (i : Fin 2) (v : Bool) {ids : List ℕ}
    (hids : ids ∈ [linD c κ mId id, linE c κ mId id, linCheckU c κ mId id b,
      linCheckV c κ mId id b]) :
    (encHComAndWordState (h.setBankOpened i ids v)).length ≤ (encHComAndWordState h).length +
      128 * (mulCheckReps κ * slotBits c κ) + 64 * mulCheckReps κ + 128 * slotBits c κ + 104 := by
  have := length_beaverLin_le hm hid b ids hids
  exact (length_encHComAndWordState_setBankOpened_le h i ids v).trans (by omega)

/-- Encoded-length growth of one `populateP1Step` on `(MulP1SimWord × HComAndWordState)`. -/
theorem length_populateP1Step_prod_le (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState) (acc : MulP1SimWord × HComAndWordState) (j : ℕ) {B : ℕ}
    (hC : (encNat (slotChoiceC c κ mId j)).length ≤ B)
    (hV : ∀ t < mulOTLen κ, (encNat (slotRecvV c κ mId j 0 + t)).length ≤ B) :
    (encProd encMulP1SimWord encHComAndWordState
      (populateP1Step c κ mId sp cs ot acc j)).length ≤
      (encProd encMulP1SimWord encHComAndWordState acc).length +
        (64 * (encNat mId).length + 32 * (encNat j).length + 8 * mulOTLen κ + 64 +
          (mulOTLen κ + 1) * (32 * B + 40)) := by
  have haux (vs : List Bool) (hvs : vs.length = mulOTLen κ) :
      (encProd encMulP1SimWord encHComAndWordState
        ({ acc.1 with
            choice := ((mId, j), cs.getD j false) :: acc.1.choice
            recvV := ((mId, j), vs) :: acc.1.recvV },
          setBitsRangeWord 1 (slotRecvV c κ mId j 0) vs (mulOTLen κ)
            (acc.2.setBankBit 1 (slotChoiceC c κ mId j) (cs.getD j false)))).length ≤
        (encProd encMulP1SimWord encHComAndWordState acc).length +
          (64 * (encNat mId).length + 32 * (encNat j).length + 8 * mulOTLen κ + 64 +
            (mulOTLen κ + 1) * (32 * B + 40)) := by
    have hh1 := length_encHComAndWordState_setBankBit_le acc.2 1
      (slotChoiceC c κ mId j) (cs.getD j false)
    have hh2 := length_setBitsRangeWord_le 1 (slotRecvV c κ mId j 0) vs (mulOTLen κ) hV
      (acc.2.setBankBit 1 (slotChoiceC c κ mId j) (cs.getD j false))
    rw [Nat.succ_mul (mulOTLen κ)]
    enc_len [encMulP1SimWord_apply]
  dsimp only [populateP1Step]
  cases ot.msgs.lookup ⟨sp, mId, j⟩ with
  | some msgs => exact haux _ (by simp only [fitOTMessages_select, List.length_ofFn])
  | none => exact haux _ List.length_replicate

private theorem length_populateP1ChoicesWord_le {c κ mId : ℕ} (sp : MulSpec) (cs : List Bool)
    (ot : MulOTWordState) (p1a : MulP1SimWord) (h : HComAndWordState) (hm : mId < c) :
    let res := populateP1ChoicesWord c κ mId sp cs ot (mulCheckReps κ) (p1a, h)
    2 * (encMulP1SimWord res.1).length + (encHComAndWordState res.2).length ≤
      2 * (encMulP1SimWord p1a).length + (encHComAndWordState h).length +
        64 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
        160 * (mulCheckReps κ * slotBits c κ) + 96 * (mulCheckReps κ * mulCheckReps κ) +
        152 * mulCheckReps κ := by
  have hpop := foldl_range_growth
    (fun x : MulP1SimWord × HComAndWordState =>
      (encProd encMulP1SimWord encHComAndWordState x).length)
    (populateP1Step c κ mId sp cs ot) (k := mulCheckReps κ)
    (d := 96 * slotBits c κ + 8 * mulOTLen κ + 64 + (mulOTLen κ + 1) * (32 * slotBits c κ + 40))
    (fun acc j hj => by
      have hL := length_idx_le hm hj
      have hs := length_populateP1Step_prod_le c κ mId sp cs ot acc j (B := slotBits c κ)
        (length_encNat_le_slotBits (slotChoiceC_lt hm hj).le)
        (fun t ht => by
          simpa [slotRecvV] using length_encNat_le_slotBits (slotRecvV_lt hm hj ht).le)
      omega) (p1a, h)
  have hd : mulCheckReps κ * (96 * slotBits c κ + 8 * mulOTLen κ + 64 +
      (mulOTLen κ + 1) * (32 * slotBits c κ + 40)) =
      64 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
        160 * (mulCheckReps κ * slotBits c κ) + 96 * (mulCheckReps κ * mulCheckReps κ) +
        152 * mulCheckReps κ := by
    unfold mulOTLen
    ring
  rw [length_encProd, length_encProd, hd] at hpop
  dsimp only [populateP1ChoicesWord] at hpop ⊢
  omega

/-! ### Support of lowered queries and sampled bit vectors -/

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComMulIdealNetSpec α) :
    FunctionOracleComp (WordInterface.net hcomMulIdealNetPort).Channel α :=
  ProbOracleComp.lowerWith (WordInterface.net hcomMulIdealNetPort) b p

/-- Every ideal-network reply word of length at most `lim` decodes to a reply of length at most
`R`. -/
private abbrev ReplyBound (lim R : ℕ) : Prop :=
  ∀ u : List Bool, u.length ≤ lim →
    (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R

private theorem length_reply_of_mem_low {lim R : ℕ} (hR : ReplyBound lim R)
    {q : RoutedNetQ 2 HComMulInput HComMulBackdoor} {r : RoutedNetR HComMulOutput HComMulBackR}
    (hr : r ∈ OracleComp.support (low lim (ProbOracleComp.query q))) :
    (hcomMulIdealNetPort.reply r).length ≤ R := by
  obtain ⟨u, hu, hdec⟩ :=
    (WordInterface.net hcomMulIdealNetPort).exists_word_of_mem_support_lowerWith_query lim _ hr
  exact hdec ▸ hR u hu

private theorem length_toAnd?_le (o : Option HComMulOutput) :
    (encSilentOption encHComAndOutput (o.bind HComMulOutput.toAnd?)).length ≤
      (encSilentOption encHComMulOutput o).length := by
  cases o with
  | none => rfl
  | some a =>
    cases a with
    | mulShare _ _ => simp [HComMulOutput.toAnd?]
    | committed _ | openedLin _ _ | andVerified _ _ _ _ | aborted =>
      simp only [Option.bind_some, HComMulOutput.toAnd?, encSilentOption_some, List.length_cons]
      rw [encHComAndOutput_apply, encHComMulOutput_apply]
      enc_len [encHComAndOutput_toSum, encHComMulOutput_toSum, encUnit_apply]

private theorem length_qIdealParty_toAnd_le {lim R : ℕ} (hR : ReplyBound lim R) {i : Fin 2}
    {x : HComMulInput} {o : Option HComMulOutput}
    (ho : o ∈ OracleComp.support (low lim (qIdealParty i x))) :
    (encSilentOption encHComAndOutput (o.bind HComMulOutput.toAnd?)).length ≤ R := by
  obtain ⟨r, hr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp ho
  cases r with
  | inr _ =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    exact Nat.zero_le _
  | inl o' =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret]
    have h := length_reply_of_mem_low hR hr
    change (encSum (encSilentOption encHComMulOutput) encHComMulBackR (.inl o')).length ≤ R at h
    have h' := length_toAnd?_le o'
    enc_len at h ⊢

private theorem length_qIdealHComBack_le {lim R : ℕ} (hR : ReplyBound lim R)
    {bq : HComAndBackdoor} {o : Option HComAndOutput}
    (ho : o ∈ OracleComp.support (low lim (qIdealHComBack bq))) :
    (encSilentOption encHComAndOutput o).length ≤ R := by
  obtain ⟨br, hbr, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp ho
  obtain ⟨r, hr, hret2⟩ := WordInterface.mem_lowerWith_bind_iff.mp hbr
  rcases r with _ | (o' | _ | _) <;>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret2] at hret <;>
    rw [WordInterface.eq_of_mem_lowerWith_pure hret] <;> try exact Nat.zero_le _
  have h := length_reply_of_mem_low hR hr
  change (encSum (encSilentOption encHComMulOutput) encHComMulBackR
    (.inr (.hcomAnd o'))).length ≤ R at h
  rw [length_encSum, Sum.elim_inr, encHComMulBackR_apply] at h
  enc_len [encHComMulBackR_toSum] at h ⊢

/-- Bind over `sampleOrPure K o` while retaining that the sampled or supplied vector has length
`K`. -/
private theorem allOut_sampleOrPure_bind {α : Type} {P : α → Prop} {K : ℕ}
    {o : Option (List Bool)} {f : List Bool → ProbOracleComp HComMulIdealNetSpec α}
    (ho : ∀ xs, o = some xs → xs.length = K) (h : ∀ bs, bs.length = K → AllOut P (f bs)) :
    AllOut P (sampleOrPure K o >>= f) := by
  intro y hy
  obtain ⟨bs, hbs, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  refine h bs ?_ y hy
  cases o with
  | some xs => exact OracleComp.eq_of_mem_supportWith_pure hbs ▸ ho xs rfl
  | none =>
    have hs : bs ∈ (ProbComp.eval (uniformBits K)).support :=
      (congrArg (bs ∈ ·) (ProbOracleComp.support_sample (uniformBits K))).mp hbs
    rw [eval_uniformBits, uniformList, PMF.mem_support_map_iff] at hs
    obtain ⟨_, -, rfl⟩ := hs
    exact List.length_ofFn

private theorem allOut_uniformBits_bind {α : Type} {P : α → Prop} {K : ℕ}
    {f : List Bool → ProbOracleComp HComMulIdealNetSpec α}
    (h : ∀ bs, bs.length = K → AllOut P (f bs)) :
    AllOut P (ProbOracleComp.sample (uniformBits K) >>= f) :=
  allOut_sampleOrPure_bind (o := none) (fun _ h => by cases h) h

/-! ### Subroutine growth bounds -/

/-- Reply and state growth of a subroutine-`0` activation whose query word has length `n`. -/
private abbrev Sub0OK (lim R n : ℕ) (s : HComMulSimWordState)
    (p : ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimWordState)) : Prop :=
  ∀ y ∈ OracleComp.support (low lim p),
    ((hcomMulSubRoutedNetPort 0).reply y.1).length ≤ slen s + 16 * n + R + 40 ∧
      slen y.2 ≤ slen s + 32 * n + 192

private theorem sub0OK_pure {lim R n : ℕ} {s s' : HComMulSimWordState} {o : Option HComAndOutput}
    {r : RoutedNetR HComAndOutput (Option HComAndOutput)}
    (hr : ((hcomMulSubRoutedNetPort 0).reply r).length =
      (encSilentOption encHComAndOutput o).length + 1)
    (ho : (encSilentOption encHComAndOutput o).length ≤ slen s + 16 * n + R + 39)
    (hs : slen s' ≤ slen s + 32 * n + 192) : Sub0OK lim R n s (pure (r, s')) := by
  intro y hy
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  exact ⟨by dsimp only; omega, hs⟩

private theorem sub0OK_bind {α : Type} {lim R n : ℕ} {s : HComMulSimWordState}
    {p : ProbOracleComp HComMulIdealNetSpec α} {f : α → ProbOracleComp HComMulIdealNetSpec _}
    (h : ∀ a ∈ OracleComp.support (low lim p), Sub0OK lim R n s (f a)) :
    Sub0OK lim R n s (p >>= f) := by
  intro y hy
  obtain ⟨a, ha, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  exact h a ha y hy

private theorem sub0OK_ite {P : Prop} [Decidable P] {lim R n : ℕ} {s : HComMulSimWordState}
    {a b : ProbOracleComp HComMulIdealNetSpec _} (ha : Sub0OK lim R n s a)
    (hb : Sub0OK lim R n s b) : Sub0OK lim R n s (if P then a else b) :=
  iteInduction (motive := (Sub0OK lim R n s ·)) (fun _ => ha) fun _ => hb

private theorem slen_setHCom_le (s : HComMulSimWordState) {h' : HComAndWordState} {d : ℕ}
    (hh : (encHComAndWordState h').length ≤ (encHComAndWordState s.hcom).length + d) :
    slen { s with hcom := h' } ≤ slen s + d := by
  enc_len [slen, encHComMulSimWordState_apply]

private theorem growth_sub0Party (c lim : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComAndInput)
    (s : HComMulSimWordState) {R : ℕ} (hR : ReplyBound lim R) :
    Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length s
      (simSub0PartyWord c C i x s) := by
  have hq : ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length =
    (hcomAndPartyPort.query (i, x)).length + 1 := rfl
  have hst := slen_setHCom_le s (by
    simpa only [Nat.add_assoc] using length_encHComAndWordState_stepInput_le (i, x) s.hcom)
  have hrp : (encSilentOption encHComAndOutput (s.hcom.stepInput i x).1).length ≤
      16 * (hcomAndPartyPort.query (i, x)).length + 36 :=
    length_encHComAndWordState_reply_stepInput_le (i, x) s.hcom
  have hok {o : Option HComAndOutput}
      (ho : (encSilentOption encHComAndOutput o).length ≤ slen s +
        16 * ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length + R + 39) :
      Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length s
        (pure (.inl o, s)) := sub0OK_pure rfl ho (by omega)
  have hmut : Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inl (i, x))).length s
      (pure (.inl none, { s with hcom := (s.hcom.stepInput i x).2 })) :=
    sub0OK_pure rfl (Nat.zero_le _) (by omega)
  have hrep := hok (hrp.trans (by omega))
  dsimp only [simSub0PartyWord]
  refine sub0OK_ite (hok (Nat.zero_le _)) ?_
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ _ => exact sub0OK_ite (sub0OK_bind fun _ _ => hmut) hmut
  | queryCommit _ | queryOpen _ =>
    exact sub0OK_ite (sub0OK_bind fun _ ho =>
      hok ((length_qIdealParty_toAnd_le hR ho).trans (by omega))) hrep
  | queryAnd _ _ _ =>
    have hab : (encSilentOption encHComAndOutput (some .aborted)).length ≤ 16 := by decide
    exact sub0OK_ite (sub0OK_ite (sub0OK_bind fun _ ho =>
      hok ((length_qIdealParty_toAnd_le hR ho).trans (by omega)))
      (sub0OK_bind fun _ _ => sub0OK_ite (hok (hab.trans (by omega))) (hok (Nat.zero_le _)))) hrep

private theorem growth_sub0Back (c lim : ℕ) (C : Finset (Fin 2)) (bq : HComAndBackdoor)
    (s : HComMulSimWordState) {R : ℕ} (hR : ReplyBound lim R) :
    Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length s
      (simSub0BackWord c C bq s) := by
  have hq : ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length =
    (hcomAndBackPort.query bq).length + 1 := rfl
  have hst := slen_setHCom_le s (by
    simpa only [Nat.add_assoc] using length_encHComAndWordState_stepBackdoor_le bq s.hcom)
  have hrp : (encSilentOption encHComAndOutput (s.hcom.stepBackdoor bq).1).length ≤
      (encHComAndWordState s.hcom).length + 16 * (hcomAndBackPort.query bq).length + 36 :=
    length_encHComAndWordState_reply_stepBackdoor_le bq s.hcom
  have hhc : (encHComAndWordState s.hcom).length ≤ slen s := by
    enc_len [slen, encHComMulSimWordState_apply]
  have hmut : Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length s
      (pure (.inr none, { s with hcom := (s.hcom.stepBackdoor bq).2 })) :=
    sub0OK_pure rfl (Nat.zero_le _) (by omega)
  have hfwd : Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length s
      (qIdealHComBack bq >>= fun o => pure (.inr o, s)) := sub0OK_bind fun _ ho =>
    sub0OK_pure rfl ((length_qIdealHComBack_le hR ho).trans (by omega)) (by omega)
  have hrep : Sub0OK lim R ((hcomMulSubRoutedNetPort 0).query (.inr bq)).length s
      (pure (.inr (s.hcom.stepBackdoor bq).1, s)) :=
    sub0OK_pure rfl (hrp.trans (by omega)) (by omega)
  rcases bq with ⟨_, _ | _ | _ | _ | _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals first
    | exact sub0OK_ite hfwd hrep
    | exact sub0OK_ite (sub0OK_bind fun _ _ => hmut) hmut
    | exact sub0OK_bind fun _ _ => hmut

/-- Reply and state growth of a subroutine-`1` activation whose query word has length `n`. -/
private abbrev Sub1OK (κ n : ℕ) (s : HComMulSimWordState)
    (y : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimWordState) : Prop :=
  ((hcomMulSubRoutedNetPort 1).reply y.1).length ≤ mulOTLen κ + 20 ∧
    slen y.2 ≤ slen s + 24 * n + 24 * mulOTLen κ + 24

private theorem slen_setOT_le (s : HComMulSimWordState) {ot' : MulOTWordState} {d : ℕ}
    (ho : (encMulOTWordState ot').length ≤ (encMulOTWordState s.ot).length + d) :
    slen { s with ot := ot' } ≤ slen s + 2 * d := by
  enc_len [slen, encHComMulSimWordState_apply]

private theorem sub1OK_pure {κ n : ℕ} {s s' : HComMulSimWordState}
    {r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply}
    (hr : ((hcomMulSubRoutedNetPort 1).reply r).length ≤ mulOTLen κ + 20)
    (hs : slen s' ≤ slen s + 24 * n + 24 * mulOTLen κ + 24) :
    AllOut (Sub1OK κ n s) (pure (r, s') : ProbOracleComp HComMulIdealNetSpec _) :=
  allOut_pure ⟨hr, hs⟩

private theorem growth_sub1Back (c κ : ℕ) (C : Finset (Fin 2))
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) (s : HComMulSimWordState) :
    AllOut (Sub1OK κ ((hcomMulSubRoutedNetPort 1).query (.inr bq)).length s)
      (simSub1BackWord c κ C bq s) := by
  have hsid : (encMulOTSID bq.ssid).length ≤
      ((hcomMulSubRoutedNetPort 1).query (.inr bq)).length := by
    change _ ≤ (true :: encSubSessionBackdoor MulOTSID _ encMulOTSID
      fotBoolBackPort.query bq).length
    enc_len [encSubSessionBackdoor_apply]
  have hrep (r : OTBackdoorReply) :
      ((hcomMulSubRoutedNetPort 1).reply (.inr r)).length ≤ mulOTLen κ + 20 :=
    (Nat.succ_le_succ (length_mulOTBackPort_reply_le r)).trans (by omega)
  dsimp only [simSub1BackWord]
  refine allOut_ite ?_ (sub1OK_pure (hrep _) ?_)
  · cases s.ot.choice.lookup bq.ssid with
    | none => exact sub1OK_pure (hrep _) (by omega)
    | some c' =>
      refine allOut_bind fun v0 => ?_
      have hmap (o : Option ChalTriple) :
          ∀ xs, o.map (deriveV (mulCheckReps κ) v0 c') = some xs → xs.length = mulCheckReps κ := by
        rintro xs hxs
        rcases Option.map_eq_some_iff.mp hxs with ⟨tr, -, rfl⟩
        simp [deriveV]
      refine allOut_sampleOrPure_bind (hmap _) fun v1 h1 =>
        allOut_sampleOrPure_bind (hmap _) fun v2 h2 => sub1OK_pure (hrep _) ?_
      have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
      enc_len [slen, encHComMulSimWordState_apply, encMulOTWordState_apply, encOTBitsMsgs_apply]
  · exact (slen_setOT_le s (by
      simpa only [Nat.add_assoc] using s.ot.length_stepBack_le bq)).trans (by omega)

private theorem growth_sub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor)) (s : HComMulSimWordState) :
    AllOut (Sub1OK κ ((hcomMulSubRoutedNetPort 1).query subQ).length s)
      (simSub1Word c κ C subQ s) := by
  rcases subQ with ⟨i, req⟩ | bq
  · have hsid : (encMulOTSID req.ssid).length ≤
        ((hcomMulSubRoutedNetPort 1).query (.inl (i, req))).length := by
      change _ ≤ (false :: encProd (encFinEnum (Fin 2))
        (encSubSessionInput MulOTSID _ encMulOTSID encOTBitsInput) (i, req)).length
      enc_len [encSubSessionInput_apply]
    have hot := s.ot.length_stepIn_le (mulOTLen κ) true i req
    simp only [↓reduceIte, Nat.add_assoc] at hot
    refine allOut_ite (sub1OK_pure ((Nat.succ_le_succ
      (s.ot.length_reply_stepIn_le _ true i req)).trans (by omega))
      ((slen_setOT_le s hot).trans ?_)) (sub1OK_pure (Nat.le_add_left 1 _) (by omega))
    change _ ≤ slen s + 24 * ((hcomMulSubRoutedNetPort 1).query (.inl (i, req))).length +
      24 * mulOTLen κ + 24
    omega
  · exact growth_sub1Back c κ C bq s

/-! ### Outer `MulNetQ` growth bounds -/

/-- Every output of an outer handler program run from state `s` replies with at most
`slen s + mulCheckReps κ + 2` bits and grows the encoded state by at most `netGrowth c κ`. -/
private abbrev NetOK (c κ : ℕ) (s : HComMulSimWordState)
    (p : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)) : Prop :=
  AllOut (fun y => (encMulNetR y.1).length ≤ slen s + mulCheckReps κ + 2 ∧
    slen y.2 ≤ slen s + netGrowth c κ) p

private theorem netOK_ack {c κ : ℕ} {s s' : HComMulSimWordState}
    (hs : slen s' ≤ slen s + 2048 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
      2048 * (mulCheckReps κ * mulCheckReps κ) + 2048 * (mulCheckReps κ * slotBits c κ) +
      2048 * mulCheckReps κ + 2048 * slotBits c κ + 2048) : NetOK c κ s (pure (.ack, s')) :=
  allOut_pure ⟨(show (encMulNetR .ack).length ≤ 2 by decide).trans (by omega), le_netGrowth hs⟩

private theorem netOK_stay {c κ : ℕ} {s : HComMulSimWordState} : NetOK c κ s (pure (.ack, s)) :=
  netOK_ack (by omega)

private theorem netOK_chalNone {c κ : ℕ} {s : HComMulSimWordState} :
    NetOK c κ s (pure (.challenge none, s)) :=
  allOut_pure ⟨(show (encMulNetR (.challenge none)).length ≤ 2 by decide).trans (by omega),
    Nat.le_add_right _ _⟩

private theorem netOK_chalSome {c κ : ℕ} {s s' : HComMulSimWordState} {es : List Bool}
    (hes : es.length ≤ slen s + mulCheckReps κ)
    (hs : slen s' ≤ slen s + 2048 * (mulCheckReps κ * mulCheckReps κ * slotBits c κ) +
      2048 * (mulCheckReps κ * mulCheckReps κ) + 2048 * (mulCheckReps κ * slotBits c κ) +
      2048 * mulCheckReps κ + 2048 * slotBits c κ + 2048) :
    NetOK c κ s (pure (.challenge (some es), s')) :=
  allOut_pure ⟨by
    rw [encMulNetR_apply]
    enc_len [encMulNetR_toSum], le_netGrowth hs⟩

/-- Conditional rule keeping the guard as a hypothesis of the first branch. -/
private theorem netOK_ite {c κ : ℕ} {s : HComMulSimWordState} {P : Prop} [Decidable P]
    {a b : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)}
    (ha : P → NetOK c κ s a) (hb : NetOK c κ s b) : NetOK c κ s (if P then a else b) :=
  iteInduction (motive := (NetOK c κ s ·)) ha fun _ => hb

private theorem netOK_abort0 {α : Type} {c κ mId : ℕ} {s : HComMulSimWordState}
    {p : ProbOracleComp HComMulIdealNetSpec α} (hm : mId < c) :
    NetOK c κ s (p >>= fun _ =>
      pure (.ack, { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } })) :=
  allOut_bind fun _ => netOK_ack (by
    have := length_lt_c_le_slotBits (κ := κ) hm
    slen_omega)

private theorem netOK_abort1 {α : Type} {c κ mId : ℕ} {s : HComMulSimWordState}
    {p : ProbOracleComp HComMulIdealNetSpec α} (hm : mId < c) :
    NetOK c κ s (p >>= fun _ =>
      pure (.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })) :=
  allOut_bind fun _ => netOK_ack (by
    have := length_lt_c_le_slotBits (κ := κ) hm
    slen_omega)

/-- Output-share emission reaches the same reply and state on both corruption branches. -/
private theorem netOK_emitShare {α β γ : Type} {c κ : ℕ} {s : HComMulSimWordState} {P : Prop}
    [Decidable P] {y : MulNetR × HComMulSimWordState} {q : ProbOracleComp HComMulIdealNetSpec α}
    {q₁ q₁' : ProbOracleComp HComMulIdealNetSpec β} {q₂ q₂' : ProbOracleComp HComMulIdealNetSpec γ}
    (h : NetOK c κ s (pure y)) :
    NetOK c κ s (if P then q >>= fun _ => q₁ >>= fun _ => q₂ >>= fun _ => pure y
      else q₁' >>= fun _ => q₂' >>= fun _ => pure y) :=
  allOut_ite (allOut_bind fun _ => allOut_bind fun _ => allOut_bind fun _ => h)
    (allOut_bind fun _ => allOut_bind fun _ => h)

private theorem length_eager_stepIn_le {c κ mId j : ℕ} {sp : MulSpec}
    (hsp : sp.inBounds c = true) (hm : mId < c) (hj : j < mulCheckReps κ) (i : Fin 2)
    (inp : OTInput (List Bool)) (ot : MulOTWordState) :
    (encMulOTWordState (ot.stepIn (mulOTLen κ) true i ⟨⟨sp, mId, j⟩, inp⟩).2).length ≤
      (encMulOTWordState ot).length + 136 * slotBits c κ + 24 * mulCheckReps κ + 86 := by
  have h := ot.length_stepIn_le (mulOTLen κ) true i ⟨⟨sp, mId, j⟩, inp⟩
  have hsid := length_encMulOTSID_of_bounds hsp hm hj
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  simp only [↓reduceIte] at h
  omega

private theorem growth_initR (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetOK c κ s (simInitRWord c κ C mId s) := by
  dsimp only [simInitRWord]
  refine netOK_ite (fun hg => allOut_bind fun r => ?_) netOK_stay
  have hm : mId < c := by simp_all
  cases extractMulReq r 0 with
  | none => exact netOK_stay
  | some sp =>
    refine netOK_ite (fun hsp => netOK_ack ?_) netOK_stay
    have := length_lt_c_le_slotBits (κ := κ) hm
    have := length_encMulSpec_of_inBounds (κ := κ) hsp
    have := length_encNat_le_slotBits (slotR_lt (κ := κ) hm).le
    have := length_stepInput_commit_le s.hcom 0 (slotR c κ mId) false
    slen_omega

private theorem growth_startOT0 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (pure (.ack, simStartOT0Pure c κ C mId j s)) := by
  dsimp only [simStartOT0Pure]
  split_ifs with hg
  · obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
    cases hr : lookupMulReq c s.p0.req mId with
    | none => exact netOK_stay
    | some sp =>
      refine netOK_ack ?_
      have := length_idx_le hm hj
      have := length_eager_stepIn_le (lookupMulReq_inBounds hr) hm hj 0
        (.send ⟨List.replicate (mulOTLen κ) false, List.replicate (mulOTLen κ) false⟩) s.ot
      have := length_commitZerosRangeWord_le 0 (slotMaskR c κ mId j 0) (k := 2 * mulCheckReps κ)
        (Nat.le_succ _) (fun t ht => (slotMaskR_lt hm hj ht).le) s.hcom
      have := length_commitZerosRangeWord_le 0 (slotMaskU c κ mId j 0) le_rfl
        (fun t ht => (slotMaskU_lt hm hj ht).le)
        (commitZerosRangeWord 0 (slotMaskR c κ mId j 0) (2 * mulCheckReps κ) s.hcom)
      slen_omega
  · exact netOK_stay

private theorem growth_respondChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) : NetOK c κ s (simRespondChal1Word c κ C mId j es s) := by
  dsimp only [simRespondChal1Word]
  refine netOK_ite (fun hg => ?_) netOK_stay
  obtain ⟨hm, hj, hes⟩ : mId < c ∧ j < mulCheckReps κ ∧ es.length = mulCheckReps κ := by simp_all
  cases lookupMulReq c s.p0.req mId with
  | none => exact netOK_stay
  | some sp =>
    refine allOut_uniformBits_bind fun ys hys =>
      allOut_sampleOrPure_bind (fun _ => length_deriveA?) fun as has => netOK_ack ?_
    have := length_idx_le hm hj
    have := length_setOpenedPairWord_le es ys as hm hj (Nat.zero_le _) s.hcom
    slen_omega

private theorem growth_sendChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simSendChal2Word c κ C mId j s) := by
  dsimp only [simSendChal2Word]
  refine netOK_ite (fun hg => ?_) netOK_chalNone
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  cases hc : s.p0.chal2.lookup (mId, j) with
  | some es =>
    have := length_lookup_bits_le s.p0.chal2 hc
    exact netOK_chalSome (by slen_omega) (by omega)
  | none =>
    refine netOK_ite (fun _ => ?_) netOK_chalNone
    cases lookupMulReq c s.p0.req mId with
    | none => exact netOK_chalNone
    | some sp =>
      refine netOK_ite (fun _ => allOut_uniformBits_bind fun es hes =>
        allOut_uniformBits_bind fun ys hys => allOut_sampleOrPure_bind (fun _ => length_deriveA?)
          fun as has => netOK_chalSome (by omega) ?_) netOK_chalNone
      have := length_idx_le hm hj
      have := length_setOpenedPairWord_le es ys as hm hj le_rfl s.hcom
      slen_omega

private theorem growth_verifyChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simVerifyChal2Word c κ C mId j s) := by
  dsimp only [simVerifyChal2Word]
  refine netOK_ite (fun hg => ?_) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  have := length_idx_le hm hj
  cases s.chal2Data.lookup (mId, j) with
  | none => exact netOK_stay
  | some tr =>
    dsimp only
    cases verifyB2SimWord c κ mId j tr (mulCheckReps κ) s.hcom with
    | waiting => exact netOK_stay
    | passed _ => exact netOK_ack (by slen_omega)
    | failed => exact allOut_bind fun _ => netOK_ack (by slen_omega)

private theorem growth_openD (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetOK c κ s (simOpenDWord c κ C mId s) := by
  dsimp only [simOpenDWord]
  exact reqGuard_induction (motive := NetOK c κ s) (fun hg sp hsp => allOut_bind fun _ =>
    netOK_ite (fun _ => allOut_bind fun d => netOK_ack (by
      have hm : mId < c := by simp_all
      have := length_lt_c_le_slotBits (κ := κ) hm
      have := length_setBeaverOpened_le (κ := κ) hm (mulSpec_bounds hsp).1 false s.hcom 0 d
        (ids := linD c κ mId sp.idA) (by simp)
      slen_omega)) netOK_stay) netOK_stay

private theorem growth_commitU (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simCommitUWord c κ C mId s) := by
  dsimp only [simCommitUWord]
  refine reqGuard_induction₂ (motive := NetOK c κ s) (fun hg sp d hsp => ?_) netOK_stay
  refine allOut_bind fun _ => netOK_ite (fun _ => ?_) netOK_stay
  refine openPoll_induction (motive := NetOK c κ s) (fun e => ?_)
    (netOK_abort0 (by simp_all)) netOK_stay
  exact netOK_emitShare (netOK_ack (by
    have hm : mId < c := by simp_all
    have := length_lt_c_le_slotBits (κ := κ) hm
    have := length_setBeaverOpened_le (κ := κ) hm (mulSpec_bounds hsp).2.2.1 e s.hcom 0 (d && e)
      (ids := linCheckU c κ mId sp.idU e) (by simp)
    slen_omega))

private theorem growth_finish0 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simFinish0Word c κ C mId s) := by
  dsimp only [simFinish0Word]
  refine reqGuard_induction₃ (motive := NetOK c κ s) (fun hg sp d uSim _ => ?_) netOK_stay
  have hm : mId < c := by simp_all
  have := length_lt_c_le_slotBits (κ := κ) hm
  rcases classifyOpen (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
    _ | (_ | _) | _
  · exact netOK_stay
  · exact allOut_bind fun _ => netOK_ack (by slen_omega)
  · exact netOK_abort0 hm
  · exact netOK_abort0 hm

private theorem growth_startOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simStartOT1Word c κ C mId j s) := by
  dsimp only [simStartOT1Word]
  refine netOK_ite (fun hg => allOut_bind fun r => ?_) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  cases extractMulReq r 1 with
  | none => exact netOK_stay
  | some sp =>
    refine netOK_ite (fun hsp => netOK_ack ?_) netOK_stay
    have := length_idx_le hm hj
    have := length_encMulSpec_of_inBounds (κ := κ) hsp
    have := length_eager_stepIn_le hsp hm hj 1 (.choose false) s.ot
    slen_omega

private theorem growth_commitOT1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simCommitOT1Word c κ C mId j s) := by
  dsimp only [simCommitOT1Word]
  refine netOK_ite (fun hg => ?_) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  cases lookupMulReq c s.p1.req mId with
  | none => exact netOK_stay
  | some sp =>
    dsimp only
    rcases classifyOT (mulOTLen κ) (s.ot.recvOut (mulOTLen κ) ⟨sp, mId, j⟩) with _ | (_ | _) | _
    · exact netOK_stay
    · exact netOK_stay
    · refine netOK_ack ?_
      have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
      have hz : (List.replicate (mulOTLen κ) false).length = mulOTLen κ := List.length_replicate
      have := length_idx_le hm hj
      have := length_encNat_le_slotBits (slotChoiceC_lt hm hj).le
      have := length_stepInput_commit_le s.hcom 1 (slotChoiceC c κ mId j) false
      have := length_commitZerosRangeWord_le 1 (slotRecvV c κ mId j 0) le_rfl
        (fun t ht => (slotRecvV_lt hm hj ht).le)
        (s.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
      slen_omega
    · exact netOK_abort1 hm

private theorem growth_check0Com (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simCheck0ComWord c κ C mId j s) := by
  dsimp only [simCheck0ComWord]
  refine netOK_ite (fun hg => netOK_ite (fun _ => ?_) netOK_stay) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  have := length_idx_le hm hj
  have hp1 : NetOK c κ s
      (pure (.ack, { s with p1 := { s.p1 with ready0 := (mId, j) :: s.p1.ready0 } })) :=
    netOK_ack (by slen_omega)
  refine netOK_ite (fun _ => ?_) hp1
  cases lookupMulReq c s.p1.req mId with
  | none => exact hp1
  | some sp =>
    refine allOut_bind fun cs => netOK_ack ?_
    have hpop := length_populateP1ChoicesWord_le (κ := κ) sp cs s.ot
      { s.p1 with ready0 := (mId, j) :: s.p1.ready0 } s.hcom hm
    have hp1a : (encMulP1SimWord { s.p1 with ready0 := (mId, j) :: s.p1.ready0 }).length ≤
        (encMulP1SimWord s.p1).length + 12 * slotBits c κ + 6 := by
      enc_len [encMulP1SimWord_apply]
    dsimp only at hpop hp1a
    enc_len [slen, encHComMulSimWordState_apply]

private theorem growth_sendChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simSendChal1Word c κ C mId j s) := by
  dsimp only [simSendChal1Word]
  refine netOK_ite (fun hg => ?_) netOK_chalNone
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  cases hc : s.p1.chal1.lookup (mId, j) with
  | some es =>
    have := length_lookup_bits_le s.p1.chal1 hc
    exact netOK_chalSome (by slen_omega) (by omega)
  | none =>
    refine netOK_ite (fun _ => allOut_uniformBits_bind fun es hes =>
      netOK_chalSome (by omega) ?_) netOK_chalNone
    have := length_idx_le hm hj
    slen_omega

private theorem growth_verifyChal1 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simVerifyChal1Word c κ C mId j s) := by
  dsimp only [simVerifyChal1Word]
  refine netOK_ite (fun hg => ?_) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  have := length_idx_le hm hj
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;>
    cases s.p1.chal1.lookup (mId, j) <;> dsimp only
  case some.some.some ch vs es =>
    cases check1Outcome c κ C mId j ch vs es s.hcom with
    | waiting => exact netOK_stay
    | opened _ => exact netOK_ack (by slen_omega)
    | aborted => exact allOut_bind fun _ => netOK_ack (by slen_omega)
  all_goals exact netOK_stay

private theorem growth_respondChal2 (c κ : ℕ) (C : Finset (Fin 2)) (mId j : ℕ) (es : List Bool)
    (s : HComMulSimWordState) : NetOK c κ s (simRespondChal2Word c κ C mId j es s) := by
  dsimp only [simRespondChal2Word]
  refine netOK_ite (fun hg => ?_) netOK_stay
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := by simp_all
  have := length_idx_le hm hj
  cases s.p1.choice.lookup (mId, j) <;> cases s.p1.recvV.lookup (mId, j) <;> dsimp only
  case some.some ch vs =>
    have := length_check2Outcome_le C ch vs es hm hj s.hcom
    cases (check2Outcome c κ C mId j ch vs es s.hcom).1 with
    | waiting => exact netOK_stay
    | opened _ => exact netOK_ack (by slen_omega)
    | aborted => exact allOut_bind fun _ => netOK_ack (by slen_omega)
  all_goals exact netOK_stay

private theorem growth_openE (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (s : HComMulSimWordState) :
    NetOK c κ s (simOpenEWord c κ C mId s) := by
  dsimp only [simOpenEWord]
  exact reqGuard_induction (motive := NetOK c κ s) (fun hg sp hsp => allOut_bind fun _ =>
    netOK_ite (fun _ => allOut_bind fun d => netOK_ack (by
      have hm : mId < c := by simp_all
      have := length_lt_c_le_slotBits (κ := κ) hm
      have := length_setBeaverOpened_le (κ := κ) hm (mulSpec_bounds hsp).2.1 false s.hcom 1 d
        (ids := linE c κ mId sp.idB) (by simp)
      slen_omega)) netOK_stay) netOK_stay

private theorem growth_commitV (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simCommitVWord c κ C mId s) := by
  dsimp only [simCommitVWord]
  refine reqGuard_induction₂ (motive := NetOK c κ s) (fun hg sp d hsp => ?_) netOK_stay
  refine allOut_bind fun _ => netOK_ite (fun _ => ?_) netOK_stay
  refine openPoll_induction (motive := NetOK c κ s) (fun e => ?_)
    (netOK_abort1 (by simp_all)) netOK_stay
  exact netOK_emitShare (netOK_ack (by
    have hm : mId < c := by simp_all
    have := length_lt_c_le_slotBits (κ := κ) hm
    have := length_setBeaverOpened_le (κ := κ) hm (mulSpec_bounds hsp).2.2.2 e s.hcom 1 false
      (ids := linCheckV c κ mId sp.idV e) (by simp)
    slen_omega))

private theorem growth_finish1 (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ)
    (s : HComMulSimWordState) : NetOK c κ s (simFinish1Word c κ C mId s) := by
  dsimp only [simFinish1Word]
  refine reqGuard_induction₃ (motive := NetOK c κ s) (fun hg sp e vSim _ => ?_) netOK_stay
  have hm : mId < c := by simp_all
  have := length_lt_c_le_slotBits (κ := κ) hm
  exact openPoll_induction (motive := NetOK c κ s)
    (fun _ => allOut_bind fun _ => netOK_ack (by slen_omega)) (netOK_abort1 hm) netOK_stay

private theorem growth_abortParty (c κ : ℕ) (C : Finset (Fin 2)) (mId : ℕ) (p : Fin 2)
    (s : HComMulSimWordState) : NetOK c κ s (simAbortPartyWord c C mId p s) := by
  dsimp only [simAbortPartyWord]
  refine netOK_ite (fun _ => netOK_ite (fun hg => allOut_bind fun r => ?_) netOK_stay)
    (netOK_ite (fun hg => allOut_bind fun r => ?_) netOK_stay) <;>
    cases r <;> first
      | exact netOK_ite (fun _ => netOK_abort0 (by simp_all)) netOK_stay
      | exact netOK_ite (fun _ => netOK_abort1 (by simp_all)) netOK_stay
      | exact netOK_stay

private theorem growth_simNetWord (c κ : ℕ) (C : Finset (Fin 2)) (nq : MulNetQ)
    (s : HComMulSimWordState) : NetOK c κ s (simNetWord c κ C nq s) := by
  cases nq with
  | initR m => exact growth_initR c κ C m s
  | startOT0 m j => exact growth_startOT0 c κ C m j s
  | startOT1 m j => exact growth_startOT1 c κ C m j s
  | commitOT1 m j => exact growth_commitOT1 c κ C m j s
  | check0Com m j => exact growth_check0Com c κ C m j s
  | sendChal1 m j => exact growth_sendChal1 c κ C m j s
  | respondChal1 m j es => exact growth_respondChal1 c κ C m j es s
  | verifyChal1 m j => exact growth_verifyChal1 c κ C m j s
  | sendChal2 m j => exact growth_sendChal2 c κ C m j s
  | respondChal2 m j es => exact growth_respondChal2 c κ C m j es s
  | verifyChal2 m j => exact growth_verifyChal2 c κ C m j s
  | openD m => exact growth_openD c κ C m s
  | openE m => exact growth_openE c κ C m s
  | commitU m => exact growth_commitU c κ C m s
  | commitV m => exact growth_commitV c κ C m s
  | finish0 m => exact growth_finish0 c κ C m s
  | finish1 m => exact growth_finish1 c κ C m s
  | abortParty m p => exact growth_abortParty c κ C m p s

/-! ### Activation-level growth bound -/

/-- Routing a subroutine query through `hcomMulRealNetPort` does not shorten its word. -/
theorem length_realQuery_sub_ge (j : Fin 2)
    (subQ : RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j)) :
    ((hcomMulSubRoutedNetPort j).query subQ).length ≤
      (hcomMulRealNetPort.query (.inr (.sub j subQ))).length := by
  change _ ≤ (true :: true :: encProd (encFinite (Fin 2)) encBits
    (j, (hcomMulSubRoutedNetPort j).query subQ)).length
  enc_len

private theorem length_realReply_sub_le (j : Fin 2)
    (subR : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j)) :
    (hcomMulRealNetPort.reply (.inr (.inr ⟨j, subR⟩))).length ≤
      ((hcomMulSubRoutedNetPort j).reply subR).length + 5 := by
  have hj : (encFinite (Fin 2) j).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinite_lt j
  change (true :: true :: encProd (encFinite (Fin 2)) encBits
    (j, (hcomMulSubRoutedNetPort j).reply subR)).length ≤ _
  enc_len

private theorem exists_of_mem_low_map {α β : Type} {lim : ℕ} {f : α → β}
    {p : ProbOracleComp HComMulIdealNetSpec α} {b : β}
    (h : b ∈ OracleComp.support (low lim (f <$> p))) :
    ∃ a ∈ OracleComp.support (low lim p), f a = b := by
  rw [map_eq_pure_bind, WordInterface.mem_lowerWith_bind_iff] at h
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha, (WordInterface.eq_of_mem_lowerWith_pure hb).symm⟩

/-- Single-activation reply and state-growth bounds for `simHandleWord`. `R` bounds the length of
every ideal-network reply decoded from a word of length at most `p.replyBound`; the state growth
depends on neither `R` nor `p.replyBound`. -/
theorem growth_simHandleWord (cap : ℕ → ℕ) (p : PPTParam 2)
    (q : RoutedNetQ 2 HComMulInput HComMulCompNetQ) (s : HComMulSimWordState) {R : ℕ}
    (hR : ∀ u : List Bool, u.length ≤ p.replyBound →
      (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R)
    {y : RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulIdealNetPort)
      p.replyBound (simHandleWord cap p.secParam p.corrupted q s))) :
    (hcomMulRealNetPort.reply y.1).length ≤
        slen s + 64 * (hcomMulRealNetPort.query q).length + R +
          netGrowth (cap p.secParam) p.secParam ∧
      slen y.2 ≤ slen s + 64 * (hcomMulRealNetPort.query q).length +
        netGrowth (cap p.secParam) p.secParam := by
  have hL : mulOTLen p.secParam = 2 * mulCheckReps p.secParam + 1 := rfl
  have hG : 2048 * mulCheckReps p.secParam + 2048 ≤ 0 + netGrowth (cap p.secParam) p.secParam :=
    le_netGrowth (by omega)
  match q, hy with
  | .inl _, hy =>
    rw [WordInterface.eq_of_mem_lowerWith_pure hy]
    have h0 : (hcomMulRealNetPort.reply (.inl none)).length = 1 := rfl
    dsimp only
    exact ⟨by omega, by omega⟩
  | .inr (.outer nq), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    obtain ⟨hr, hs⟩ := growth_simNetWord (cap p.secParam) p.secParam p.corrupted nq s _
      (ProbOracleComp.support_lowerWith_subset _ _ _ hz)
    have h0 : (hcomMulRealNetPort.reply (.inr (.inl r))).length = (encMulNetR r).length + 2 := rfl
    dsimp only at hr hs ⊢
    exact ⟨by omega, by omega⟩
  | .inr (.sub 0 subQ), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    have hq := length_realQuery_sub_ge 0 subQ
    have hrep := length_realReply_sub_le 0 r
    have h0 : Sub0OK p.replyBound R ((hcomMulSubRoutedNetPort 0).query subQ).length s
        (simSub0Word (cap p.secParam) p.corrupted subQ s) := by
      rcases subQ with ⟨i, x⟩ | bq
      · exact growth_sub0Party _ _ _ i x s hR
      · exact growth_sub0Back _ _ _ bq s hR
    obtain ⟨hr, hs⟩ := h0 _ hz
    dsimp only at hr hs ⊢
    exact ⟨by omega, by omega⟩
  | .inr (.sub 1 subQ), hy =>
    obtain ⟨⟨r, s'⟩, hz, rfl⟩ := exists_of_mem_low_map hy
    have hq := length_realQuery_sub_ge 1 subQ
    have hrep := length_realReply_sub_le 1 r
    obtain ⟨hr, hs⟩ := growth_sub1 (cap p.secParam) p.secParam p.corrupted subQ s _
      (ProbOracleComp.support_lowerWith_subset _ _ _ hz)
    dsimp only at hr hs ⊢
    exact ⟨by omega, by omega⟩

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Core
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Exact UC Execution Equivalence for `stringOTSimWord`

Proves that the computable word-state straight-line simulator `stringOTSimWord len`
(`SimWord.Core`) induces the exact same UC execution distribution as the abstract simulator
`stringOTSim len` (`SimCore.lean`) against `(fotFixedLen len).toProtocol`, for every length
schedule `len`, static corruption set `C : Finset (Fin 2)`, environment `Z`, security parameter
`κ`, and auxiliary input `z`.

Because `StringOTSimWordState.toSimState` commutes with every activation on arbitrary states
(including off-trace decoded states, via `recvFromSent` alias resolution in `setSentCipher`), no
reachable-state invariant is required beyond the exact `PMF` correspondence `RunEq` on
`ProbOracleComp.runWith`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_stringOTSimWord_eq`: exact distributional equality
  `(exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z).eval =`
  `(exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval`.

## Scope and guarantees

Operates inside this library's two-party, static-corruption, pull-based UC model; no equivalence
with interactive Turing machine UC is claimed.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

open Cslib.BitString
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.ForMathlib.List (lookup_getD_cons_eq_functionUpdate)
open Cslib.Probability

/-! ### State-abstraction commutation lemmas -/

private theorem toSimState_default (N : ℕ) :
    ({} : StringOTSimWordState).toSimState N = ({} : StringOTSimState N) := by
  simp only [StringOTSimWordState.toSimState, StringOTSimWordState.effectiveRecvCipher,
    revSet_nil, revVal_nil, Option.map_none]
  rfl

private theorem toSimState_sub_cons (N : ℕ) (s : StringOTSimWordState) (sid : ℕ)
    (v : OTState Bool) :
    ({ s with sub := (sid, v) :: s.sub } : StringOTSimWordState).toSimState N =
      { s.toSimState N with sub := Function.update (s.toSimState N).sub sid v } := by
  dsimp only [StringOTSimWordState.toSimState, StringOTSimWordState.effectiveRecvCipher]
  congr 1
  exact lookup_getD_cons_eq_functionUpdate sid v {} s.sub

private theorem toSimState_setSentCipher (N : ℕ) {s : StringOTSimWordState}
    (hs : s.sentCipher = none) (c : StringOTCipher) :
    (s.setSentCipher c).toSimState N = { s.toSimState N with sentCipher := some c } := by
  dsimp only [StringOTSimWordState.setSentCipher, StringOTSimWordState.toSimState,
    StringOTSimWordState.effectiveRecvCipher]
  cases s.recvFromSent <;> simp only [Bool.false_eq_true, ↓reduceIte, hs] <;> rfl

private theorem toSimState_recordRev {N : ℕ} (s : StringOTSimWordState) (b : Bool) (idx : Fin N)
    (bit : Bool) :
    (s.recordRev b idx.val bit).toSimState N = (s.toSimState N).recordRev b idx bit := by
  cases b <;>
    simp only [StringOTSimWordState.recordRev, StringOTSimState.recordRev,
      StringOTSimWordState.toSimState, revSet_cons, revVal_cons, Bool.false_eq_true, ↓reduceIte] <;>
    rfl

private theorem allDelivered_eq (N : ℕ) (s : StringOTSimWordState) :
    s.allDelivered N = (s.toSimState N).allDelivered := by
  apply Bool.eq_iff_iff.mpr
  simp only [StringOTSimWordState.allDelivered, StringOTSimState.allDelivered,
    StringOTSimWordState.toSimState, List.all_eq_true, List.mem_range, List.mem_finRange,
    forall_const]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

private theorem extractMsgs_eq (N l M : ℕ) (s : StringOTSimWordState) (c : StringOTCipher) :
    s.extractMsgs N l M c = (s.toSimState N).extractMsgs l M c := by
  simp only [StringOTSimWordState.extractMsgs, StringOTSimState.extractMsgs,
    StringOTSimWordState.toSimState, List.map_range_eq_ofFn]

/-! ### `RunEq` combinators over `ProbOracleComp.runWith` -/

private def RunEq {R : Type} (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (sF : FixedLenOTState)
    (pW : ProbOracleComp IdealNetSpec (R × StringOTSimWordState))
    (pA : ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))) : Prop :=
  (ProbOracleComp.runWith (stringOTIdealOracle len C) pW sF).map
      (Prod.map (fun p => (p.1, p.2.toSimState (stringOTCount len κ))) id) =
    ProbOracleComp.runWith (stringOTIdealOracle len C) pA sF

private theorem runEq_pure {R : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState} {r : R} {sW : StringOTSimWordState}
    {sA : StringOTSimState (stringOTCount len κ)}
    (h : sW.toSimState (stringOTCount len κ) = sA) :
    RunEq len κ C sF (pure (r, sW)) (pure (r, sA)) := by
  simp only [RunEq, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq, h]

private theorem runEq_bind {R α : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState} (m : ProbOracleComp IdealNetSpec α)
    {kW : α → ProbOracleComp IdealNetSpec (R × StringOTSimWordState)}
    {kA : α → ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    (h : ∀ a sF', RunEq len κ C sF' (kW a) (kA a)) :
    RunEq len κ C sF (m >>= kW) (m >>= kA) := by
  dsimp only [RunEq] at h ⊢
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun p => h p.1 p.2)

private theorem runEq_sample_map {R α β : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState} (pW : ProbComp α) (pA : ProbComp β) (f : α → β)
    (hf : pW.eval.map f = pA.eval)
    {kW : α → ProbOracleComp IdealNetSpec (R × StringOTSimWordState)}
    {kA : β → ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    (hk : ∀ a ∈ pW.eval.support, RunEq len κ C sF (kW a) (kA (f a))) :
    RunEq len κ C sF (ProbOracleComp.sample pW >>= kW) (ProbOracleComp.sample pA >>= kA) := by
  dsimp only [RunEq] at hk ⊢
  rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, ← hf,
    PMF.map_bind, PMF.bind_map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => hk a ha

private theorem runEq_sampleBool {R : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState}
    {kW : Bool → ProbOracleComp IdealNetSpec (R × StringOTSimWordState)}
    {kA : Bool → ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    (hk : ∀ b, RunEq len κ C sF (kW b) (kA b)) :
    RunEq len κ C sF (ProbOracleComp.sample unifBool >>= kW)
      (ProbOracleComp.sample (ProbComp.uniform Bool) >>= kA) :=
  runEq_sample_map unifBool (ProbComp.uniform Bool) id
    (by rw [eval_unifBool, ProbComp.eval_uniform, PMF.map_id]) fun b _ => hk b

private theorem runEq_ite {R : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState} {P Q : Prop} {d1 : Decidable P} {d2 : Decidable Q}
    {tW eW : ProbOracleComp IdealNetSpec (R × StringOTSimWordState)}
    {tA eA : ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    (hPQ : P ↔ Q) (ht : P → RunEq len κ C sF tW tA) (he : ¬ P → RunEq len κ C sF eW eA) :
    RunEq len κ C sF (@ite _ P d1 tW eW) (@ite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left (hPQ.mp h)]; exact ht h
  · rw [ite_eq_right h, ite_eq_right (mt hPQ.mpr h)]; exact he h

private theorem runEq_dite {R : Type} {len : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sF : FixedLenOTState} {P Q : Prop} {d1 : Decidable P} {d2 : Decidable Q}
    {tW eW : ProbOracleComp IdealNetSpec (R × StringOTSimWordState)}
    {tA : Q → ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    {eA : ¬ Q → ProbOracleComp IdealNetSpec (R × StringOTSimState (stringOTCount len κ))}
    (hPQ : P ↔ Q) (ht : (h : P) → RunEq len κ C sF tW (tA (hPQ.mp h)))
    (he : (h : ¬ P) → RunEq len κ C sF eW (eA (mt hPQ.mpr h))) :
    RunEq len κ C sF (@ite _ P d1 tW eW) (@dite _ Q d2 tA eA) := by
  by_cases h : P
  · rw [ite_eq_left h, dite_eq_left (hPQ.mp h)]; exact ht h
  · rw [ite_eq_right h, dite_eq_right (mt hPQ.mpr h)]; exact he h

private theorem length_of_mem_support_sampleAff {N : ℕ} {rev : List (ℕ × Bool)} {r : List Bool}
    (hr : r ∈ (sampleAffWord N rev).eval.support) : r.length = N := by
  simp only [sampleAffWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact length_completeAff N rev _

/-! ### Per-handler exact equivalence -/

private theorem runEq_simReadCipherCorruptRecv (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (seed0 seed1 : List Bool) {s : StringOTSimWordState}
    (hs : s.sentCipher = none) :
    RunEq len κ C sF (simReadCipherCorruptRecvWord len κ seed0 seed1 s)
      (simReadCipherCorruptRecv len κ seed0 seed1 (s.toSimState (stringOTCount len κ))) := by
  have h0 := isSurjWord_eq_true_iff false (len κ) (stringOTHashInput len κ) seed0 s.rev0
  have h1 := isSurjWord_eq_true_iff true (len κ) (stringOTHashInput len κ) seed1 s.rev1
  have hset := toSimState_setSentCipher (stringOTCount len κ) hs
  unfold simReadCipherCorruptRecvWord simReadCipherCorruptRecv
  dsimp only
  have hand {a b : Bool} {P Q : Prop} (ha : a = true ↔ P) (hb : b = true ↔ Q) :
      (a && b) = true ↔ P ∧ Q := by simp only [Bool.and_eq_true, ha, hb]
  have hn {b : Bool} {P : Prop} (hb : b = true ↔ P) : (!b) = true ↔ ¬ P := by
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hb]
  have step (b : Bool) (rev : List (ℕ × Bool)) (sF' : FixedLenOTState)
      (mk : List Bool → List Bool → StringOTCipher) :=
    runEq_sample_map (R := RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) (C := C) (sF := sF')
      (sampleAffWord (stringOTCount len κ) rev)
      (ProbComp.sampleFinset (affSet (revSet _ rev) (revVal _ rev)) (affSet_nonempty _ _))
      (ofList (stringOTCount len κ))
      (by
        rw [sampleAffWord, ProbComp.eval_sampleFinset]
        exact eval_completeAff_map_ofList _ rev)
      (kW := fun r => ProbOracleComp.sample (uniformBits (len κ)) >>= fun ct =>
        pure (.inr (.inl (.cipher (some (mk r ct)))),
          { s.setSentCipher (mk r ct) with extracted := some (b, r) }))
      (kA := fun r => ProbOracleComp.sample (uniformBits (len κ)) >>= fun ct =>
        pure (.inr (.inl (.cipher (some (mk (List.ofFn r) ct)))),
          { s.toSimState _ with
            sentCipher := some (mk (List.ofFn r) ct), extracted := some (b, r) }))
      fun r hr => runEq_bind _ fun ct _ => by
        rw [ofFn_ofList (length_of_mem_support_sampleAff hr)]
        exact runEq_pure <|
          congrArg (fun t => { t with extracted := some (b, ofList _ r) }) (hset (mk r ct))
  refine runEq_ite (hand h0 h1) ?_ fun _ =>
    runEq_ite (hand (hn h0) h1) ?_ fun _ => runEq_ite (hand h0 (hn h1)) ?_ ?_
  · exact fun _ => runEq_bind _ fun _ _ => runEq_bind _ fun _ _ => runEq_pure <|
      congrArg (fun t => { t with extracted := none }) (hset _)
  · exact fun _ => runEq_bind _ fun m sF' => step false s.rev0 sF' fun r ct =>
      { seed0, seed1, ct0 := maskMsg false (len κ) (stringOTHashInput len κ) m seed0 r,
        ct1 := ct }
  · exact fun _ => runEq_bind _ fun m sF' => step true s.rev1 sF' fun r ct =>
      { seed0, seed1, ct0 := ct,
        ct1 := maskMsg true (len κ) (stringOTHashInput len κ) m seed1 r }
  · exact fun _ => runEq_bind _ fun _ _ => runEq_bind _ fun _ _ => runEq_pure (hset _)

private theorem runEq_simReadCipher (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (s : StringOTSimWordState) :
    RunEq len κ C sF (simReadCipherWord len κ C s)
      (simReadCipher len κ C (s.toSimState (stringOTCount len κ))) := by
  unfold simReadCipherWord simReadCipher
  dsimp only
  refine runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun h => ?_
  have hs : s.sentCipher = none := by
    cases hsc : s.sentCipher with
    | none => rfl
    | some _ => simp [hsc] at h
  refine runEq_bind _ fun st _ => runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ => ?_
  refine runEq_bind _ fun seed0 _ => runEq_bind _ fun seed1 _ => runEq_ite Iff.rfl ?_ ?_
  · intro _
    exact runEq_bind _ fun _ _ => runEq_bind _ fun _ _ =>
      runEq_pure (toSimState_setSentCipher (stringOTCount len κ) hs _)
  · intro _
    exact runEq_simReadCipherCorruptRecv len κ C _ seed0 seed1 hs

private theorem runEq_simDeliverCipher (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (s : StringOTSimWordState) :
    RunEq len κ C sF (simDeliverCipherWord len κ C s)
      (simDeliverCipher len κ C (s.toSimState (stringOTCount len κ))) := by
  unfold simDeliverCipherWord simDeliverCipher
  dsimp only
  refine runEq_ite Iff.rfl (fun _ => ?_) (fun _ => runEq_pure rfl)
  rcases s with ⟨sub, sc, rc, rfs, oa, id, ia, r0, r1, ext⟩
  cases sc with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact runEq_pure rfl
  | some c =>
    simp only [Option.isSome_some, ↓reduceIte]
    refine runEq_ite (by rw [allDelivered_eq]; rfl) ?_ (fun _ => runEq_pure rfl)
    intro _
    exact runEq_bind _ fun _ _ => runEq_pure rfl

private theorem runEq_simDeliverSubCorruptRecv (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (sid : ℕ) (hsid : sid < stringOTCount len κ)
    (s : StringOTSimWordState) :
    RunEq len κ C sF (simDeliverSubCorruptRecvWord len κ sid s)
      (simDeliverSubCorruptRecv len κ sid hsid (s.toSimState (stringOTCount len κ))) := by
  let idx : Fin (stringOTCount len κ) := ⟨sid, hsid⟩
  unfold simDeliverSubCorruptRecvWord simDeliverSubCorruptRecvSomeWord
    simDeliverSubCorruptRecvNoneExtWord simDeliverSubCorruptRecvSetBit simDeliverSubCorruptRecv
  dsimp only
  rw [show (s.toSimState (stringOTCount len κ)).sub = s.subAt from rfl]
  cases hc : (s.subAt sid).receiverChoice with
  | none => exact runEq_pure rfl
  | some b =>
    refine runEq_bind _ fun st _ => runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ => ?_
    have hrev : revSet (stringOTCount len κ) (s.revList b) =
        (s.toSimState (stringOTCount len κ)).rev b := by cases b <;> rfl
    have hval : revVal (stringOTCount len κ) (s.revList b) =
        (s.toSimState (stringOTCount len κ)).val b := by cases b <;> rfl
    have hset (bit : Bool) :
        let st1 := s.recordRev b sid bit
        let pW : OTState Bool :=
          { st1.subAt sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
        let stA := (s.toSimState (stringOTCount len κ)).recordRev b idx bit
        let pA : OTState Bool :=
          { stA.sub sid with senderMsgs := some ⟨bit, bit⟩, delivered := true }
        ({ st1 with sub := (sid, pW) :: st1.sub } : StringOTSimWordState).toSimState
            (stringOTCount len κ) =
          { stA with sub := Function.update stA.sub sid pA } := by
      dsimp only
      rw [toSimState_sub_cons, toSimState_recordRev (idx := idx)]
      cases b <;> rfl
    rw [show (s.toSimState (stringOTCount len κ)).sentCipher = s.sentCipher from rfl]
    cases hsc : s.sentCipher with
    | none => exact runEq_sampleBool fun bit => runEq_pure (hset bit)
    | some c =>
      rw [show (s.toSimState (stringOTCount len κ)).extracted =
        s.extracted.map fun p => (p.1, ofList (stringOTCount len κ) p.2) from rfl]
      rcases hext : s.extracted with _ | ⟨b0, r_ext⟩
      · dsimp only [Option.map_none]
        have hsurj : isSurjWord b (len κ) (stringOTHashInput len κ) (c.seed b)
              ((sid, false) :: s.revList b) = true ↔
            IsSurjOn (branchMat b (len κ) (stringOTHashInput len κ)
              (block (ofList (len κ * stringOTHashInput len κ) (c.seed b))))
              (insert idx ((s.toSimState (stringOTCount len κ)).rev b)) := by
          rw [isSurjWord_eq_true_iff, revSet_cons (idx := idx), hrev]
        refine runEq_ite hsurj (fun _ => runEq_sampleBool fun bit => runEq_pure (hset bit))
          fun _ => runEq_bind _ fun mb _ => ?_
        have hcons : (rref (branchEqs b (len κ) (stringOTHashInput len κ) (c.seed b) (c.ct b) mb
              (s.revList b))).consistent = true ↔
            (fibSet (branchMat b (len κ) (stringOTHashInput len κ)
              (block (ofList (len κ * stringOTHashInput len κ) (c.seed b))))
              ((s.toSimState (stringOTCount len κ)).rev b)
              ((s.toSimState (stringOTCount len κ)).val b)
              (ofList (len κ) (c.ct b) + ofList (len κ) mb)).Nonempty := by
          rw [rref_branchEqs_consistent_iff, hrev, hval]
        refine runEq_dite hcons (fun hct => ?_) (fun _ => runEq_pure rfl)
        refine runEq_sample_map _ _ (ofList (stringOTCount len κ)) ?_ fun rb _ => runEq_pure ?_
        · rw [ProbComp.eval_sampleFinset]
          simpa only [hrev, hval] using eval_completeFib_map_ofList b (len κ)
            (stringOTHashInput len κ) (c.seed b) (c.ct b) mb (s.revList b) hct
        · exact congrArg (fun t => { t with extracted := some (b, ofList _ rb) })
            (hset (rb.getD sid false))
      · dsimp only [Option.map_some]
        refine runEq_ite Iff.rfl (fun _ => runEq_pure (hset (r_ext.getD sid false))) fun _ =>
          runEq_sampleBool fun bit => runEq_pure (hset bit)

private theorem runEq_simDeliverSub (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (sid : ℕ) (s : StringOTSimWordState) :
    RunEq len κ C sF (simDeliverSubWord len κ C sid s)
      (simDeliverSub len κ C sid (s.toSimState (stringOTCount len κ))) := by
  have hsub := toSimState_sub_cons (stringOTCount len κ) s sid
    { s.subAt sid with delivered := true }
  unfold simDeliverSubWord simDeliverSub
  dsimp only
  refine runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ =>
    runEq_dite Iff.rfl (fun hsid => ?_) fun _ =>
      runEq_ite Iff.rfl (fun _ => runEq_pure hsub) (fun _ => runEq_pure rfl)
  refine runEq_ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
  · refine runEq_ite Iff.rfl
      (fun _ => runEq_ite Iff.rfl (fun _ => runEq_pure hsub) (fun _ => runEq_pure rfl))
      fun _ => runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ =>
        runEq_bind _ fun st _ => runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ => ?_
    have hrc : (s.toSimState (stringOTCount len κ)).recvCipher = s.effectiveRecvCipher := rfl
    have heff : ({ s with sub := (sid, { s.subAt sid with delivered := true }) :: s.sub } :
        StringOTSimWordState).effectiveRecvCipher = s.effectiveRecvCipher := rfl
    refine runEq_ite (by rw [allDelivered_eq, hsub]; rfl) (fun _ => ?_) (fun _ => runEq_pure hsub)
    rw [heff, hrc]
    dsimp only at hsub
    cases hc : s.effectiveRecvCipher with
    | none =>
      dsimp only
      rw [hrc, hc] at hsub
      exact runEq_pure hsub
    | some c =>
      dsimp only
      rw [hrc, hc] at hsub
      rw [extractMsgs_eq, hsub]
      exact runEq_bind _ fun _ _ => runEq_bind _ fun _ _ =>
        runEq_pure (congrArg (fun t => { t with idealDelivered := true }) hsub)
  · refine runEq_ite Iff.rfl
      (fun _ => runEq_simDeliverSubCorruptRecv len κ C sF sid hsid s) fun _ =>
      runEq_bind _ fun st _ => runEq_ite Iff.rfl (fun _ => ?_) (fun _ => runEq_pure rfl)
    have hal := (allDelivered_eq (stringOTCount len κ)
      { s with sub := (sid, { s.subAt sid with delivered := true }) :: s.sub }).trans
      (congrArg StringOTSimState.allDelivered hsub)
    refine runEq_ite (by simp only [hal]; rfl) ?_ (fun _ => runEq_pure hsub)
    intro _
    exact runEq_bind _ fun _ _ => runEq_pure
      (congrArg (fun t => { t with idealDelivered := true }) hsub)

private theorem runEq_simHandleWord (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sF : FixedLenOTState) (q : RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (s : StringOTSimWordState) :
    RunEq len κ C sF (simHandleWord len κ C q s)
      ((stringOTSim len κ C).handle q (s.toSimState (stringOTCount len κ))) := by
  rcases q with _ | (⟨⟩ | ⟨⟩ | c | ⟨⟩) | ⟨sid, ⟨i, x⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  · exact runEq_pure rfl
  · exact runEq_simReadCipher len κ C sF s
  · exact runEq_simDeliverCipher len κ C sF s
  · have hs1 : ({ s with recvCipher := some c, recvFromSent := false } :
        StringOTSimWordState).toSimState (stringOTCount len κ) =
        { s.toSimState (stringOTCount len κ) with recvCipher := some c } := by
      simp only [StringOTSimWordState.toSimState, StringOTSimWordState.effectiveRecvCipher,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    have hal := (allDelivered_eq (stringOTCount len κ)
      { s with recvCipher := some c, recvFromSent := false }).trans
      (congrArg StringOTSimState.allDelivered hs1)
    dsimp only [simHandleWord, stringOTSim]
    refine runEq_ite Iff.rfl (fun _ => runEq_ite (by simp only [hal]; rfl) ?_
      (fun _ => runEq_pure hs1)) (fun _ => runEq_pure rfl)
    intro _
    rw [extractMsgs_eq, hs1]
    exact runEq_bind _ fun _ _ => runEq_bind _ fun _ _ =>
      runEq_pure (congrArg (fun t => { t with idealDelivered := true }) hs1)
  · dsimp only [simHandleWord, stringOTSim]
    refine runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ =>
      runEq_ite (by simp only [allDelivered_eq]; rfl) (fun _ => runEq_pure rfl) fun _ =>
        runEq_ite Iff.rfl (fun _ => runEq_bind _ fun _ _ => runEq_pure rfl)
          (fun _ => runEq_pure rfl)
  · dsimp only [simHandleWord, stringOTSim]
    exact runEq_ite Iff.rfl (fun _ => runEq_pure (toSimState_sub_cons _ s sid _))
      (fun _ => runEq_pure rfl)
  · dsimp only [simHandleWord, stringOTSim]
    exact runEq_ite Iff.rfl (fun _ => runEq_bind _ fun _ _ => runEq_pure rfl)
      (fun _ => runEq_pure rfl)
  · exact runEq_simDeliverSub len κ C sF sid s
  · have hsub := toSimState_sub_cons (stringOTCount len κ) s sid
      { s.subAt sid with aborted := true }
    dsimp only [simHandleWord, stringOTSim]
    exact runEq_ite Iff.rfl (fun _ => runEq_pure rfl) fun _ =>
      runEq_ite Iff.rfl (fun _ => runEq_bind _ fun _ _ =>
        runEq_pure (congrArg (fun t => { t with idealAborted := true }) hsub))
        (fun _ => runEq_pure hsub)

private theorem execMachine_stringOTSimWord_step (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput (List Bool)) ⊕ RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
    (st : (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len) κ C).State) :
    (Machine.closeEval (((execMachine (fotFixedLen len).toProtocol
        (stringOTSimWord len) κ C).handle q).run st)).map
      (fun y => (y.1, Prod.map (StringOTSimWordState.toSimState (stringOTCount len κ)) id y.2)) =
    Machine.closeEval (((execMachine (fotFixedLen len).toProtocol
      (stringOTSim len) κ C).handle q).run
        (Prod.map (StringOTSimWordState.toSimState (stringOTCount len κ)) id st)) := by
  let repM : (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len) κ C).State →
      (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).State :=
    Prod.map (StringOTSimWordState.toSimState (stringOTCount len κ)) id
  rcases st with ⟨sW, sF⟩
  let sA : StringOTSimState (stringOTCount len κ) := sW.toSimState (stringOTCount len κ)
  rcases q with ⟨i, x⟩ | q'
  · by_cases hi : i ∈ C
    · have hL := closeEval_execMachine_ideal_inl_of_mem (fotFixedLen len) (stringOTSimWord len)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_mem (fotFixedLen len) (stringOTSim len)
        κ hi x (sA, sF)
      exact (congrArg (PMF.map fun y => (y.1, repM y.2)) hL).trans
        ((PMF.pure_map _ _).trans hR.symm)
    · have hL := closeEval_execMachine_ideal_inl_of_notMem (fotFixedLen len) (stringOTSimWord len)
        κ hi x (sW, sF)
      have hR := closeEval_execMachine_ideal_inl_of_notMem (fotFixedLen len) (stringOTSim len)
        κ hi x (sA, sF)
      exact (congrArg (PMF.map fun y => (y.1, repM y.2)) hL).trans
        ((PMF.map_comp _ _ _).trans hR.symm)
  · have hL := closeEval_execMachine_ideal_inr (fotFixedLen len) (stringOTSimWord len)
      κ C q' sW sF
    have hR := closeEval_execMachine_ideal_inr (fotFixedLen len) (stringOTSim len) κ C q' sA sF
    have hL' := congrArg (PMF.map fun y => (y.1, repM y.2)) hL
    rw [PMF.map_comp] at hL'
    have hrun := runEq_simHandleWord len κ C sF q' sW
    dsimp only [RunEq] at hrun
    have hmap := congrArg (PMF.map fun x :
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR ×
          StringOTSimState (stringOTCount len κ)) × FixedLenOTState =>
        (x.1.1, (x.1.2, x.2))) hrun
    rw [PMF.map_comp] at hmap
    exact hL'.trans (hmap.trans hR.symm)

end Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

namespace Cslib.Crypto.Protocols.UC

open StringOTSimWord.Internal

/-- Exact UC execution equivalence between the computable word-state simulator
`stringOTSimWord len` and the abstract simulator `stringOTSim len` against
`(fotFixedLen len).toProtocol`, for every length schedule `len`, static corruption set `C`,
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_stringOTSimWord_eq (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSim len) C Z κ z).eval := by
  let repM : (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len) κ C).State →
      (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).State :=
    Prod.map (StringOTSimWordState.toSimState (stringOTCount len κ)) id
  let sF : FixedLenOTState := { msgLen := len κ }
  let init₁ : (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len) κ C).State := ({}, sF)
  let init₂ : (execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).State := ({}, sF)
  have hinit {Q R : Type} (A : Adversary 2 Q R _ _)
      (st : (execMachine (fotFixedLen len).toProtocol A κ C).State)
      (h : (A κ C).init.eval = PMF.pure st.1) (h2 : st.2 = sF) :
      (execMachine (fotFixedLen len).toProtocol A κ C).init.eval = PMF.pure st := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      fotFixedLen, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, h]
    exact congrArg PMF.pure (Prod.ext rfl h2.symm)
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit (stringOTSimWord len) init₁ (ProbComp.eval_pure _) rfl,
    hinit (stringOTSim len) init₂ (ProbComp.eval_pure _) rfl,
    PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine (fotFixedLen len).toProtocol (stringOTSimWord len) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fotFixedLen len).toProtocol (stringOTSim len) κ C).handle q).run st))
    repM (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q st _ => execMachine_stringOTSimWord_step len κ C q st)
    (Z κ z) init₁ trivial).trans ?_
  rw [show repM init₁ = init₂ from Prod.ext (toSimState_default _) rfl]

end Cslib.Crypto.Protocols.UC

end

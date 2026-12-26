/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.NetPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Assembly for `hComMulHybridWord` and `hComMulWordProtocol`

Certifies uniform strict polynomial time for the word-port
multiplication hybrid protocol over `fHComAndWord` and `fMulOTWord` (#1212), building on the
association-list definitions and UC execution equivalences of `HComMulProtocolWord.Hybrid` and the
per-handler oracle-PPT realizations of `HComMulProtocolWord.NetPPT`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulHybridWord_isPPT`: uniform strict-PPT certificate for
  `hComMulHybridWord cap` over
  `(hcomMulPartyPort, HComMulSimWord.mulNetPort, HComMulSimWord.hcomMulSubPartyPort)`.
* `Cslib.Crypto.Protocols.UC.hComMulWordIdealSubs_isPPT`: uniform strict-PPT certificates for both
  word-port ideal subroutines in `hComMulWordIdealSubs cap`.
* `Cslib.Crypto.Protocols.UC.hComMulWordProtocol_isPPT`: uniform strict-PPT certification of
  `hComMulWordProtocol cap` over `(hcomMulPartyPort, HComMulSimWord.hcomMulCompNetPort)` via
  `StepPolyBounded.parFinDep` and `StepPolyBounded.isPPT_comp`.

## Scope and guarantees

All certificates here target this library's static-corruption, pull-based word-port UC
execution model (`Protocol.IsPPT`, `HetMultiHybridProtocol.IsPPT`), which tracks additive
encoded-state growth per activation
(`PPTCertificate`) and assumes poly-time binary output `encNat (cap κ)` from unary `encUnary κ`.
The exact UC execution equivalence against `hComMulProtocol` (`eval_exec_hComMulWordProtocol_eq`) is
established in `HComMulProtocolWord.Hybrid`. Completing simulator strict-PPT certification and
`WordRealize` against `fHComMulWord` remains open under #1212, and no equivalence with ITM-based
UC [Canetti2020] is formalized.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM
open Cslib.Probability
open HComMulProtoWordInternal
open HComMulSimWord

/-! ### Bit-length helpers and uniform growth/cost bounds -/

private abbrev slen (s : HComMulHybridWordState) : ℕ :=
  (encHComMulHybridWordState s).length

private abbrev mBits (c κ : ℕ) : ℕ :=
  (encNat (c + c * mulSlotStride κ)).length

private abbrev mulStateGrowth (c κ : ℕ) : ℕ :=
  160 * mBits c κ + 64 * κ + 256

private abbrev mulPerQueryCost (c κ : ℕ) : ℕ :=
  8 * (κ + 2) * (mBits c κ + 2) + 80 * mBits c κ + 16 * κ + 128

private theorem encNat_lt_c_le {c κ x : ℕ} (hx : x < c) : (encNat x).length ≤ mBits c κ :=
  length_encNat_mono (by omega)

private theorem encNat_lt_reps_le {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ) :
    (encNat j).length ≤ mBits c κ := by
  have hc : 1 ≤ c := by omega
  have hL : 1 ≤ 2 * mulOTLen κ := by unfold mulOTLen; omega
  have hs : mulCheckReps κ ≤ mulSlotStride κ := by
    unfold mulSlotStride
    have := Nat.le_mul_of_pos_right (mulCheckReps κ) hL
    omega
  have hcs : mulSlotStride κ ≤ c * mulSlotStride κ := Nat.le_mul_of_pos_left _ hc
  exact length_encNat_mono (by omega)

private theorem mulSpec_enc_bounds {c κ : ℕ} {sp : MulSpec} (h : sp.inBounds c = true) :
    (encNat sp.idA).length ≤ mBits c κ ∧ (encNat sp.idB).length ≤ mBits c κ ∧
      (encNat sp.idU).length ≤ mBits c κ ∧ (encNat sp.idV).length ≤ mBits c κ := by
  obtain ⟨hA, hB, hU, hV⟩ := mulSpec_bounds h
  exact ⟨encNat_lt_c_le hA, encNat_lt_c_le hB, encNat_lt_c_le hU, encNat_lt_c_le hV⟩

private theorem length_encMulSpec_le {c κ : ℕ} {sp : MulSpec} (h : sp.inBounds c = true) :
    (encMulSpec sp).length ≤ 16 * mBits c κ + 8 := by
  obtain ⟨hA, hB, hU, hV⟩ := mulSpec_enc_bounds (κ := κ) h
  enc_len [encMulSpec_apply]

/-! ### Party-`0` and party-`1` state-encoding growth bounds -/

private theorem slen_p0_bits (s : HComMulHybridWordState) (k : ℕ) (b : Bool) :
    slen { s with p0 := { s.p0 with bits := (k, b) :: s.p0.bits } } ≤
      slen s + 16 * (encNat k).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_req (s : HComMulHybridWordState) (mId : ℕ) (sp : MulSpec) :
    slen { s with p0 := { s.p0 with req := (mId, sp) :: s.p0.req } } ≤
      slen s + 16 * (encNat mId).length + 8 * (encMulSpec sp).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply]

private theorem slen_p0_rBit (s : HComMulHybridWordState) (mId : ℕ) (R : Bool) :
    slen { s with p0 := { s.p0 with rBit := (mId, R) :: s.p0.rBit } } ≤
      slen s + 16 * (encNat mId).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_otData (s : HComMulHybridWordState) (mId j : ℕ) (rM uM : List Bool) :
    slen { s with p0 := { s.p0 with otData := ((mId, j), rM, uM) :: s.p0.otData } } ≤
      slen s + 32 * (encNat mId).length + 16 * (encNat j).length + 16 * rM.length +
        8 * uM.length + 96 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply]

private theorem slen_p0_chal1Done (s : HComMulHybridWordState) (mId j : ℕ) :
    slen { s with p0 := { s.p0 with chal1Done := (mId, j) :: s.p0.chal1Done } } ≤
      slen s + 16 * (encNat mId).length + 8 * (encNat j).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply]

private theorem slen_p0_chal2 (s : HComMulHybridWordState) (mId j : ℕ) (es : List Bool) :
    slen { s with p0 := { s.p0 with chal2 := ((mId, j), es) :: s.p0.chal2 } } ≤
      slen s + 32 * (encNat mId).length + 16 * (encNat j).length + 8 * es.length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply]

private theorem slen_p0_sessOk_or_abort (s : HComMulHybridWordState) (mId j : ℕ) (ok : Bool)
    (aborted' : List ℕ)
    (hab : (encList encNat aborted').length ≤
      (encList encNat s.p0.aborted).length + 2 * (encNat mId).length + 2) :
    slen { s with p0 := { s.p0 with
        sessOk := ((mId, j), ok) :: s.p0.sessOk
        aborted := aborted' } } ≤
      slen s + 40 * (encNat mId).length + 16 * (encNat j).length + 96 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_beaverD (s : HComMulHybridWordState) (mId : ℕ) (d : Bool) :
    slen { s with p0 := { s.p0 with beaverD := (mId, d) :: s.p0.beaverD } } ≤
      slen s + 16 * (encNat mId).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_bits_beaverU (s : HComMulHybridWordState) (idU mId : ℕ) (u : Bool) :
    slen { s with p0 := { s.p0 with
        bits := (idU, u) :: s.p0.bits
        beaverU := (mId, u) :: s.p0.beaverU } } ≤
      slen s + 16 * (encNat idU).length + 16 * (encNat mId).length + 96 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_outShare (s : HComMulHybridWordState) (mId : ℕ) (u : Bool) :
    slen { s with p0 := { s.p0 with outShare := (mId, u) :: s.p0.outShare } } ≤
      slen s + 16 * (encNat mId).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply, encBool_apply]

private theorem slen_p0_aborted (s : HComMulHybridWordState) (mId : ℕ) :
    slen { s with p0 := { s.p0 with aborted := mId :: s.p0.aborted } } ≤
      slen s + 8 * (encNat mId).length + 32 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP0WordState_apply]

private theorem slen_p1_bits (s : HComMulHybridWordState) (k : ℕ) (b : Bool) :
    slen { s with p1 := { s.p1 with bits := (k, b) :: s.p1.bits } } ≤
      slen s + 16 * (encNat k).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_req (s : HComMulHybridWordState) (mId : ℕ) (sp : MulSpec) :
    slen { s with p1 := { s.p1 with req := (mId, sp) :: s.p1.req } } ≤
      slen s + 16 * (encNat mId).length + 8 * (encMulSpec sp).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply]

private theorem slen_p1_choice (s : HComMulHybridWordState) (mId j : ℕ) (ch : Bool) :
    slen { s with p1 := { s.p1 with choice := ((mId, j), ch) :: s.p1.choice } } ≤
      slen s + 32 * (encNat mId).length + 16 * (encNat j).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_recvV (s : HComMulHybridWordState) (mId j : ℕ) (vs : List Bool) :
    slen { s with p1 := { s.p1 with recvV := ((mId, j), vs) :: s.p1.recvV } } ≤
      slen s + 32 * (encNat mId).length + 16 * (encNat j).length + 8 * vs.length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply]

private theorem slen_p1_ready0 (s : HComMulHybridWordState) (mId j : ℕ) :
    slen { s with p1 := { s.p1 with ready0 := (mId, j) :: s.p1.ready0 } } ≤
      slen s + 16 * (encNat mId).length + 8 * (encNat j).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply]

private theorem slen_p1_chal1 (s : HComMulHybridWordState) (mId j : ℕ) (es : List Bool) :
    slen { s with p1 := { s.p1 with chal1 := ((mId, j), es) :: s.p1.chal1 } } ≤
      slen s + 32 * (encNat mId).length + 16 * (encNat j).length + 8 * es.length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply]

private theorem slen_p1_check1Ok_or_abort (s : HComMulHybridWordState) (mId j : ℕ) (ok : Bool)
    (aborted' : List ℕ)
    (hab : (encList encNat aborted').length ≤
      (encList encNat s.p1.aborted).length + 2 * (encNat mId).length + 2) :
    slen { s with p1 := { s.p1 with
        check1Ok := ((mId, j), ok) :: s.p1.check1Ok
        aborted := aborted' } } ≤
      slen s + 40 * (encNat mId).length + 16 * (encNat j).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_check2Ok_or_abort (s : HComMulHybridWordState) (mId j : ℕ) (ok : Bool)
    (aborted' : List ℕ)
    (hab : (encList encNat aborted').length ≤
      (encList encNat s.p1.aborted).length + 2 * (encNat mId).length + 2) :
    slen { s with p1 := { s.p1 with
        check2Ok := ((mId, j), ok) :: s.p1.check2Ok
        aborted := aborted' } } ≤
      slen s + 40 * (encNat mId).length + 16 * (encNat j).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_beaverE (s : HComMulHybridWordState) (mId : ℕ) (e : Bool) :
    slen { s with p1 := { s.p1 with beaverE := (mId, e) :: s.p1.beaverE } } ≤
      slen s + 16 * (encNat mId).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_bits_beaverV (s : HComMulHybridWordState) (idV mId : ℕ) (v : Bool) :
    slen { s with p1 := { s.p1 with
        bits := (idV, v) :: s.p1.bits
        beaverV := (mId, v) :: s.p1.beaverV } } ≤
      slen s + 16 * (encNat idV).length + 16 * (encNat mId).length + 64 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_outShare (s : HComMulHybridWordState) (mId : ℕ) (v : Bool) :
    slen { s with p1 := { s.p1 with outShare := (mId, v) :: s.p1.outShare } } ≤
      slen s + 16 * (encNat mId).length + 48 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply, encBool_apply]

private theorem slen_p1_aborted (s : HComMulHybridWordState) (mId : ℕ) :
    slen { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } } ≤
      slen s + 8 * (encNat mId).length + 24 := by
  enc_len [slen, encHComMulHybridWordState_apply, encMulP1WordState_apply]

/-! ### State-growth invariant across party and network steps -/

private abbrev StateGrowOK {α : Type} (G : ℕ) (s : HComMulHybridWordState)
    (p : ProbOracleComp MulPartySpec (α × HComMulHybridWordState)) : Prop :=
  AllOut (fun y => slen y.2 ≤ slen s + G) p

private theorem grow_stay {α : Type} {G : ℕ} {s : HComMulHybridWordState} (a : α) :
    StateGrowOK G s (pure (a, s)) :=
  allOut_pure (Nat.le_add_right _ _)

private theorem grow_uniformBits {α : Type} {G : ℕ} {s : HComMulHybridWordState} (k : ℕ)
    {f : List Bool → ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    (hf : ∀ bs, bs.length = k → StateGrowOK G s (f bs)) :
    StateGrowOK G s (ProbOracleComp.sample (BitString.uniformBits k) >>= f) := fun y hy => by
  obtain ⟨bs, hbs, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  have hs : bs ∈ (ProbComp.eval (BitString.uniformBits k)).support :=
    (congrArg (bs ∈ ·) (ProbOracleComp.support_sample (BitString.uniformBits k))).mp hbs
  rw [BitString.eval_uniformBits, BitString.uniformList, PMF.mem_support_map_iff] at hs
  obtain ⟨_, -, rfl⟩ := hs
  exact hf _ List.length_ofFn y hy

private theorem grow_ite {α : Type} {P : Prop} [Decidable P] {G : ℕ} {s : HComMulHybridWordState}
    {a b : ProbOracleComp MulPartySpec (α × HComMulHybridWordState)}
    (ha : P → StateGrowOK G s a) (hb : StateGrowOK G s b) :
    StateGrowOK G s (if P then a else b) :=
  iteInduction ha fun _ => hb

private theorem grow_partyHandle (c κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (hComMulPartyHandleWord c C i x s) := by
  dsimp only [hComMulPartyHandleWord, mulStateGrowth]
  refine grow_ite (fun _ => grow_stay none) (match x with
    | .commit id b => grow_ite (fun hg => allOut_bind fun _ => grow_ite (fun _ => allOut_pure (by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have := encNat_lt_c_le (κ := κ) hg.1
        exact (slen_p0_bits s id b).trans (by omega)))
        (allOut_pure (by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          have := encNat_lt_c_le (κ := κ) hg.1
          exact (slen_p1_bits s id b).trans (by omega)))) (grow_stay none)
    | .openLin _ => grow_ite (fun _ => allOut_bind fun _ => grow_stay none) (grow_stay none)
    | .queryCommit _ => grow_ite (fun _ => allOut_bind fun _ => grow_stay _) (grow_stay none)
    | .queryOpen _ => grow_ite (fun _ => allOut_bind fun _ => grow_stay _) (grow_stay none)
    | .proveAnd _ _ _ => grow_ite (fun _ => allOut_bind fun _ => grow_stay none) (grow_stay none)
    | .queryAnd _ _ _ => grow_ite (fun _ => allOut_bind fun _ => grow_stay _) (grow_stay none)
    | .reqMul mId sp => grow_ite (fun hg => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        have hm' := encNat_lt_c_le (κ := κ) hg.1
        have hsp' := length_encMulSpec_le (κ := κ) hg.2
        exact grow_ite (fun _ => grow_ite
          (fun _ => allOut_pure ((slen_p0_req s mId sp).trans (by omega))) (grow_stay none))
          (grow_ite (fun _ => allOut_pure ((slen_p1_req s mId sp).trans (by omega)))
            (grow_stay none))) (grow_stay none)
    | .queryMul _ => grow_ite (fun _ => grow_ite
        (fun _ => by cases List.lookup _ s.p0.outShare <;> exact grow_stay _)
        (by cases List.lookup _ s.p1.outShare <;> exact grow_stay _)) (grow_stay none))

private theorem grow_initR (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetInitRWord c κ mId s) := by
  dsimp only [mulNetInitRWord, mulStateGrowth]
  refine grow_ite (fun hg => allOut_bind fun R => allOut_bind fun _ => allOut_pure ?_)
    (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have := encNat_lt_c_le (κ := κ) hg.1.1.1
  exact (slen_p0_rBit s mId R).trans (by omega)

private theorem grow_startOT0 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetStartOT0Word c κ mId j s) := by
  dsimp only [mulNetStartOT0Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    try exact grow_stay MulNetR.ack
  refine grow_uniformBits _ fun rM hrM => grow_uniformBits _ fun uM huM =>
    allOut_bind fun _ => allOut_bind fun _ => allOut_bind fun _ => allOut_pure ?_
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hm' := encNat_lt_c_le (κ := κ) hm
  have hj' := encNat_lt_reps_le hm hj
  change rM.length = 2 * mulCheckReps κ at hrM
  change uM.length = mulOTLen κ at huM
  have hreps : mulCheckReps κ = κ + 1 := rfl
  exact (slen_p0_otData s mId j rM uM).trans (by omega)

private theorem grow_respondChal1 (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetRespondChal1Word c κ mId j es s) := by
  dsimp only [mulNetRespondChal1Word, mulStateGrowth]
  refine grow_ite (fun hg => allOut_bind fun _ => allOut_pure ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1.1.1.1
  have hj' := encNat_lt_reps_le hg.1.1.1.1.1 hg.1.1.1.1.2
  exact (slen_p0_chal1Done s mId j).trans (by omega)

private theorem grow_sendChal2 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetSendChal2Word c κ mId j s) := by
  dsimp only [mulNetSendChal2Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay (MulNetR.challenge none))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1, hg.1.2⟩
  cases List.lookup (mId, j) s.p0.chal2 with
  | some es => exact grow_stay (MulNetR.challenge (some es))
  | none =>
    refine grow_ite (fun _ => allOut_bind fun _ => allOut_bind fun _ =>
      grow_ite (fun _ => grow_uniformBits _ fun es hes => allOut_bind fun _ => allOut_pure ?_)
        (grow_stay (MulNetR.challenge none))) (grow_stay (MulNetR.challenge none))
    have hm' := encNat_lt_c_le (κ := κ) hm
    have hj' := encNat_lt_reps_le hm hj
    change es.length = mulCheckReps κ at hes
    have hreps : mulCheckReps κ = κ + 1 := rfl
    exact (slen_p0_chal2 s mId j es).trans (by omega)

private theorem grow_verifyLoopRes {G : ℕ} {s passSt failSt : HComMulHybridWordState}
    (prog : ProbOracleComp MulPartySpec CheckLoopRes)
    (hPass : slen passSt ≤ slen s + G) (hFail : slen failSt ≤ slen s + G) :
    StateGrowOK G s (prog >>= fun res => match res with
      | .waiting => pure (MulNetR.ack, s)
      | .passed _ => pure (MulNetR.ack, passSt)
      | .failed => pure (MulNetR.ack, failSt)) := by
  refine allOut_bind fun res => ?_
  cases res with
  | waiting => exact grow_stay MulNetR.ack
  | passed _ => exact allOut_pure hPass
  | failed => exact allOut_pure hFail

private theorem grow_chalGuard {c κ mId j : ℕ} {s : HComMulHybridWordState} {c1 c2 : Bool}
    {prog : ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState)}
    (hProg : (encNat mId).length ≤ mBits c κ → (encNat j).length ≤ mBits c κ →
      StateGrowOK (mulStateGrowth c κ) s prog) :
    StateGrowOK (mulStateGrowth c κ) s
      (if (((mId < c && j < mulCheckReps κ) && c1) && c2) then prog
      else pure (MulNetR.ack, s)) := by
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  exact hProg (encNat_lt_c_le hg.1.1.1) (encNat_lt_reps_le hg.1.1.1 hg.1.1.2)

private theorem grow_verifyChal2 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetVerifyChal2Word c κ mId j s) := by
  refine grow_chalGuard (c := c) (κ := κ) (mId := mId) (j := j) fun hm' hj' => ?_
  cases List.lookup mId s.p0.rBit <;> cases List.lookup (mId, j) s.p0.otData <;>
    cases List.lookup (mId, j) s.p0.chal2 <;> try exact grow_stay MulNetR.ack
  refine grow_verifyLoopRes _
    ((slen_p0_sessOk_or_abort s mId j true s.p0.aborted (by omega)).trans ?_)
    ((slen_p0_sessOk_or_abort s mId j false (mId :: s.p0.aborted) (by enc_len)).trans ?_)
  · dsimp only [mulStateGrowth]
    omega
  · dsimp only [mulStateGrowth]
    omega

private theorem grow_openD (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetOpenDWord c κ mId s) := by
  dsimp only [mulNetOpenDWord, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1.1
  cases lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    try exact grow_stay MulNetR.ack
  case some.some sp R =>
    dsimp only
    cases List.lookup sp.idA s.p0.bits with
    | none => exact grow_stay MulNetR.ack
    | some a =>
      exact allOut_bind fun _ => allOut_pure ((slen_p0_beaverD s mId (a ^^ R)).trans (by omega))

private theorem grow_commitOpenBranch {G : ℕ} {s abortSt : HComMulHybridWordState}
    {P : Prop} [Decidable P] (party : Fin 2) (lin1 : List ℕ) (id2 : ℕ)
    (valFn : Bool → Bool) (lin2 : Bool → List ℕ) (okSt : Bool → HComMulHybridWordState)
    (hOk : ∀ e, slen (okSt e) ≤ slen s + G) (hAb : slen abortSt ≤ slen s + G) :
    StateGrowOK G s (if P then do
      let oe ← qHComAnd party (.queryOpen lin1)
      match oe with
      | some (.openedLin _ e) =>
        let _ ← qHComAnd party (.commit id2 (valFn e))
        let _ ← qHComAnd party (.openLin (lin2 e))
        pure (MulNetR.ack, okSt e)
      | some .aborted => pure (MulNetR.ack, abortSt)
      | _ => pure (MulNetR.ack, s)
    else pure (MulNetR.ack, s)) := by
  refine grow_ite (fun _ => allOut_bind fun oe => ?_) (grow_stay MulNetR.ack)
  cases oe with
  | none => exact grow_stay MulNetR.ack
  | some out =>
    cases out with
    | openedLin _ e => exact allOut_bind fun _ => allOut_bind fun _ => allOut_pure (hOk e)
    | aborted => exact allOut_pure hAb
    | _ => exact grow_stay MulNetR.ack

private theorem grow_commitU (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetCommitUWord c κ mId s) := by
  dsimp only [mulNetCommitUWord, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1
  cases hreq : lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    cases List.lookup mId s.p0.beaverD <;> try exact grow_stay MulNetR.ack
  case some.some.some sp R d =>
    have hU' := encNat_lt_c_le (κ := κ) (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.2.1
    exact grow_commitOpenBranch 0 (linE c κ mId sp.idB) sp.idU _
      (fun e => linCheckU c κ mId sp.idU e) _
      (fun _ => (slen_p0_bits_beaverU s sp.idU mId _).trans (by omega))
      ((slen_p0_aborted s mId).trans (by omega))

private theorem grow_finish0 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetFinish0Word c κ mId s) := by
  dsimp only [mulNetFinish0Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1
  cases lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.beaverD <;>
    cases List.lookup mId s.p0.beaverU <;> try exact grow_stay MulNetR.ack
  refine allOut_bind fun ov => ?_
  cases ov with
  | none => exact grow_stay MulNetR.ack
  | some out =>
    cases out with
    | openedLin _ b =>
      cases b
      · exact allOut_pure ((slen_p0_outShare s mId _).trans (by omega))
      · exact allOut_pure ((slen_p0_aborted s mId).trans (by omega))
    | aborted => exact allOut_pure ((slen_p0_aborted s mId).trans (by omega))
    | _ => exact grow_stay MulNetR.ack

private theorem grow_startOT1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetStartOT1Word c κ mId j s) := by
  dsimp only [mulNetStartOT1Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases lookupMulReq c s.p1.req mId with
  | none => exact grow_stay MulNetR.ack
  | some _ =>
    refine allOut_bind fun ch => allOut_bind fun _ => allOut_pure ?_
    have hm' := encNat_lt_c_le (κ := κ) hm
    have hj' := encNat_lt_reps_le hm hj
    exact (slen_p1_choice s mId j ch).trans (by omega)

private theorem grow_commitOT1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetCommitOT1Word c κ mId j s) := by
  dsimp only [mulNetCommitOT1Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  have hm' := encNat_lt_c_le (κ := κ) hm
  have hj' := encNat_lt_reps_le hm hj
  cases lookupMulReq c s.p1.req mId <;> cases List.lookup (mId, j) s.p1.choice <;>
    try exact grow_stay MulNetR.ack
  refine allOut_bind fun out => ?_
  cases out with
  | none => exact grow_stay MulNetR.ack
  | some o =>
    cases o with
    | aborted => exact allOut_pure ((slen_p1_aborted s mId).trans (by omega))
    | delivered vs =>
      refine grow_ite (fun hlen => allOut_bind fun _ => allOut_bind fun _ => allOut_pure ?_)
        (grow_stay MulNetR.ack)
      have hL : mulOTLen κ = 2 * κ + 3 := rfl
      exact (slen_p1_recvV s mId j vs).trans (by omega)

private theorem grow_check0Com (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetCheck0ComWord c κ mId j s) := by
  dsimp only [mulNetCheck0ComWord, mulStateGrowth]
  refine grow_ite (fun hg => allOut_bind fun _ => allOut_bind fun _ => allOut_bind fun _ =>
    grow_ite (fun _ => allOut_pure ?_) (grow_stay MulNetR.ack)) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1.1.1
  have hj' := encNat_lt_reps_le hg.1.1.1.1 hg.1.1.1.2
  exact (slen_p1_ready0 s mId j).trans (by omega)

private theorem grow_sendChal1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetSendChal1Word c κ mId j s) := by
  dsimp only [mulNetSendChal1Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay (MulNetR.challenge none))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1, hg.1.2⟩
  cases List.lookup (mId, j) s.p1.chal1 with
  | some es => exact grow_stay (MulNetR.challenge (some es))
  | none =>
    refine grow_ite (fun _ => grow_uniformBits _ fun es hes => allOut_pure ?_)
      (grow_stay (MulNetR.challenge none))
    have hm' := encNat_lt_c_le (κ := κ) hm
    have hj' := encNat_lt_reps_le hm hj
    change es.length = mulCheckReps κ at hes
    have hreps : mulCheckReps κ = κ + 1 := rfl
    exact (slen_p1_chal1 s mId j es).trans (by omega)

private theorem grow_verifyChal1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetVerifyChal1Word c κ mId j s) := by
  refine grow_chalGuard (c := c) (κ := κ) (mId := mId) (j := j) fun hm' hj' => ?_
  cases List.lookup (mId, j) s.p1.choice <;> cases List.lookup (mId, j) s.p1.recvV <;>
    cases List.lookup (mId, j) s.p1.chal1 <;> try exact grow_stay MulNetR.ack
  refine grow_verifyLoopRes _
    ((slen_p1_check1Ok_or_abort s mId j true s.p1.aborted (by omega)).trans ?_)
    ((slen_p1_check1Ok_or_abort s mId j false (mId :: s.p1.aborted) (by enc_len)).trans ?_)
  · dsimp only [mulStateGrowth]
    omega
  · dsimp only [mulStateGrowth]
    omega

private theorem grow_respondChal2 (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetRespondChal2Word c κ mId j es s) := by
  dsimp only [mulNetRespondChal2Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1.1.1.1
  have hj' := encNat_lt_reps_le hg.1.1.1.1.1 hg.1.1.1.1.2
  cases List.lookup (mId, j) s.p1.choice <;> cases List.lookup (mId, j) s.p1.recvV <;>
    try exact grow_stay MulNetR.ack
  refine allOut_bind fun res => ?_
  cases res with
  | waiting => exact grow_stay MulNetR.ack
  | passed _ =>
    exact allOut_bind fun _ => allOut_pure
      ((slen_p1_check2Ok_or_abort s mId j true s.p1.aborted (by omega)).trans (by omega))
  | failed =>
    exact allOut_pure ((slen_p1_check2Ok_or_abort s mId j false (mId :: s.p1.aborted)
      (by enc_len)).trans (by omega))

private theorem grow_openE (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetOpenEWord c κ mId s) := by
  dsimp only [mulNetOpenEWord, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1.1
  cases lookupMulReq c s.p1.req mId with
  | none => exact grow_stay MulNetR.ack
  | some sp =>
    dsimp only
    cases List.lookup sp.idB s.p1.bits with
    | none => exact grow_stay MulNetR.ack
    | some _ =>
      exact allOut_bind fun _ => allOut_pure ((slen_p1_beaverE s mId _).trans (by omega))

private theorem grow_commitV (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetCommitVWord c κ mId s) := by
  dsimp only [mulNetCommitVWord, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1
  cases hreq : lookupMulReq c s.p1.req mId <;> cases List.lookup mId s.p1.beaverE <;>
    try exact grow_stay MulNetR.ack
  case some.some sp _ =>
    have hV' := encNat_lt_c_le (κ := κ) (mulSpec_bounds (lookupMulReq_inBounds hreq)).2.2.2
    exact grow_commitOpenBranch 1 (linD c κ mId sp.idA) sp.idV _
      (fun d => linCheckV c κ mId sp.idV d) _ (fun _ => (slen_p1_bits_beaverV s
        sp.idV mId _).trans (by omega)) ((slen_p1_aborted s mId).trans (by omega))

private theorem grow_finish1 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetFinish1Word c κ mId s) := by
  dsimp only [mulNetFinish1Word, mulStateGrowth]
  refine grow_ite (fun hg => ?_) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1.1
  cases lookupMulReq c s.p1.req mId <;> cases List.lookup mId s.p1.beaverE <;>
    cases List.lookup mId s.p1.beaverV <;> try exact grow_stay MulNetR.ack
  have hab : StateGrowOK (160 * mBits c κ + 64 * κ + 256) s
      (pure (MulNetR.ack, { s with p1 := { s.p1 with aborted := mId :: s.p1.aborted } })) :=
    allOut_pure ((slen_p1_aborted s mId).trans (by omega))
  refine allOut_bind fun od => allOut_bind fun ou => ?_
  cases od with
  | none =>
    cases ou with
    | some b => cases b <;> first | exact hab | exact grow_stay MulNetR.ack
    | none => exact grow_stay MulNetR.ack
  | some a =>
    cases a with
    | openedLin _ d =>
      cases ou with
      | some b =>
        cases b with
        | openedLin _ w =>
          exact grow_ite (fun _ => allOut_pure ((slen_p1_outShare s mId _).trans (by omega))) hab
        | aborted => exact hab
        | _ => exact grow_stay MulNetR.ack
      | none => exact grow_stay MulNetR.ack
    | aborted => exact hab
    | _ =>
      cases ou with
      | some b => cases b <;> first | exact hab | exact grow_stay MulNetR.ack
      | none => exact grow_stay MulNetR.ack

private theorem grow_abort0 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetAbort0Word c mId s) := by
  dsimp only [mulNetAbort0Word, mulStateGrowth]
  refine grow_ite (fun hg => grow_ite (fun _ => allOut_pure ?_)
    (grow_stay MulNetR.ack)) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1
  exact (slen_p0_aborted s mId).trans (by omega)

private theorem grow_abort1 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (mulNetAbort1Word c mId s) := by
  dsimp only [mulNetAbort1Word, mulStateGrowth]
  refine grow_ite (fun hg => grow_ite (fun _ => allOut_pure ?_)
    (grow_stay MulNetR.ack)) (grow_stay MulNetR.ack)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hm' := encNat_lt_c_le (κ := κ) hg.1
  exact (slen_p1_aborted s mId).trans (by omega)

private theorem grow_netP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (hComMulNetP0Word c κ C q s) := by
  dsimp only [hComMulNetP0Word]
  refine grow_ite (fun _ => by cases q <;> exact grow_stay _) ?_
  cases q with
  | initR mId => exact grow_initR c κ mId s
  | startOT0 mId j => exact grow_startOT0 c κ mId j s
  | respondChal1 mId j _ => exact grow_respondChal1 c κ mId j _ s
  | sendChal2 mId j => exact grow_sendChal2 c κ mId j s
  | verifyChal2 mId j => exact grow_verifyChal2 c κ mId j s
  | openD mId => exact grow_openD c κ mId s
  | commitU mId => exact grow_commitU c κ mId s
  | finish0 mId => exact grow_finish0 c κ mId s
  | abortParty mId _ => exact grow_abort0 c κ mId s
  | _ => exact grow_stay _

private theorem grow_netP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (hComMulNetP1Word c κ C q s) := by
  dsimp only [hComMulNetP1Word]
  refine grow_ite (fun _ => by cases q <;> exact grow_stay _) ?_
  cases q with
  | startOT1 mId j => exact grow_startOT1 c κ mId j s
  | commitOT1 mId j => exact grow_commitOT1 c κ mId j s
  | check0Com mId j => exact grow_check0Com c κ mId j s
  | sendChal1 mId j => exact grow_sendChal1 c κ mId j s
  | verifyChal1 mId j => exact grow_verifyChal1 c κ mId j s
  | respondChal2 mId j _ => exact grow_respondChal2 c κ mId j _ s
  | openE mId => exact grow_openE c κ mId s
  | commitV mId => exact grow_commitV c κ mId s
  | finish1 mId => exact grow_finish1 c κ mId s
  | abortParty mId _ => exact grow_abort1 c κ mId s
  | _ => exact grow_stay _

private theorem netHandle_lift {c κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {s : HComMulHybridWordState}
    {P : ProbOracleComp MulPartySpec (MulNetR × HComMulHybridWordState) → Prop}
    (h0 : P (hComMulNetP0Word c κ C q s)) (h1 : P (hComMulNetP1Word c κ C q s)) :
    P (hComMulNetHandleWord c κ C q s) := by
  dsimp only [hComMulNetHandleWord]
  cases q with
  | initR _ | startOT0 _ _ | respondChal1 _ _ _ | sendChal2 _ _ | verifyChal2 _ _
  | openD _ | commitU _ | finish0 _ => exact h0
  | startOT1 _ _ | commitOT1 _ _ | check0Com _ _ | sendChal1 _ _ | verifyChal1 _ _
  | respondChal2 _ _ _ | openE _ | commitV _ | finish1 _ => exact h1
  | abortParty _ p => fin_cases p <;> [exact h0; exact h1]

private theorem grow_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    StateGrowOK (mulStateGrowth c κ) s (hComMulNetHandleWord c κ C q s) :=
  netHandle_lift (grow_netP0 c κ C q s) (grow_netP1 c κ C q s)

/-! ### `PPTCertificate` and uniform strict PPT for `hComMulHybridWord` & `hComMulWordIdealSubs` -/

private theorem hComMulHybridWord_handle_oppt {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    let iE := WordInterface.protocol hcomMulPartyPort mulNetPort
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (hComMulHybridWord cap) mulPartyIface iE
        (fun _ _ => WordCodec.ofDecoder hcomMulHybridWordStateDecoder) x.1 x.2.1 x.2.2) := by
  let iE := WordInterface.protocol hcomMulPartyPort mulNetPort
  let eC := WordCodec.callEnc (ch := iE.Channel) 2
  have hpd := hcomMulPartyPort.queryDecoder.computableInPolyTime
  have hnd := mulNetPort.queryDecoder.computableInPolyTime
  have hsd := hcomMulHybridWordStateDecoder.computableInPolyTime
  have hencS : ComputableInPolyTime encHComMulHybridWordState encHComMulHybridWordState encBits :=
    .of_eq fun _ => rfl
  have hInl : IsOraclePPTOn eC (encProd encBits encBits) fun call =>
      (fun res => (hcomMulPartyPort.reply res.1, encHComMulHybridWordState res.2)) <$>
        mulLow call.param.replyBound
          (let q := hcomMulPartyPort.queryDecoder.decode call.request.payload
           hComMulPartyHandleWord (cap call.param.secParam) call.param.corrupted q.1 q.2
             (hcomMulHybridWordStateDecoder.decode call.stateWord)) :=
    ((oppt_hComMulPartyHandleWord hcap).preprocess (input := eC)
      (((WordCodec.call_param_pt (n := 2) (ch := iE.Channel)).prod
        (hsd.comp (WordCodec.call_sw_pt (n := 2) (ch := iE.Channel)))).prod
        (hpd.comp (WordCodec.call_pay_pt (n := 2) (ch := iE.Channel))))).map
      (((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime hcomMulPartyPort.reply hcomMulPartyPort.reply encBits).comp
        (.fst _ _)).prod (hencS.comp (.snd _ _)))
  have hInr : IsOraclePPTOn eC (encProd encBits encBits) fun call =>
      (fun res => (mulNetPort.reply res.1, encHComMulHybridWordState res.2)) <$>
        mulLow call.param.replyBound
          (hComMulNetHandleWord (cap call.param.secParam) call.param.secParam call.param.corrupted
            (mulNetPort.queryDecoder.decode call.request.payload)
            (hcomMulHybridWordStateDecoder.decode call.stateWord)) :=
    ((oppt_hComMulNetHandleWord hcap).preprocess (input := eC)
      (((WordCodec.call_param_pt (n := 2) (ch := iE.Channel)).prod
        (hsd.comp (WordCodec.call_sw_pt (n := 2) (ch := iE.Channel)))).prod
        (hnd.comp (WordCodec.call_pay_pt (n := 2) (ch := iE.Channel))))).map
      (((ComputableInPolyTime.of_eq fun _ => rfl :
          ComputableInPolyTime mulNetPort.reply mulNetPort.reply encBits).comp
        (.fst _ _)).prod (hencS.comp (.snd _ _)))
  have hcall := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun call : WordCodec.Call 2 iE.Channel => call.request.channel)
    (branch := fun ch call => match ch with
      | .inl () =>
        (fun res => (hcomMulPartyPort.reply res.1, encHComMulHybridWordState res.2)) <$>
          mulLow call.param.replyBound
            (let q := hcomMulPartyPort.queryDecoder.decode call.request.payload
             hComMulPartyHandleWord (cap call.param.secParam) call.param.corrupted q.1 q.2
               (hcomMulHybridWordStateDecoder.decode call.stateWord))
      | .inr () =>
        (fun res => (mulNetPort.reply res.1, encHComMulHybridWordState res.2)) <$>
          mulLow call.param.replyBound
            (hComMulNetHandleWord (cap call.param.secParam) call.param.secParam
              call.param.corrupted (mulNetPort.queryDecoder.decode call.request.payload)
              (hcomMulHybridWordStateDecoder.decode call.stateWord)))
    (WordCodec.call_ch_pt (n := 2) (ch := iE.Channel)) fun ch => by
      rcases ch with ⟨⟩ | ⟨⟩; exacts [hInl, hInr]
  refine (hcall.preprocess (WordCodec.callEnc_of_handler 2)).congr
    fun ⟨p, ⟨ch, w⟩, sw⟩ _ _ _ => ?_
  rcases ch with ⟨⟩ | ⟨⟩ <;> rfl

private theorem hComMulHybridWordCert_growth_poly {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PolyBounded (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => mulStateGrowth (cap pair.1.secParam) pair.1.secParam) := by
  have hκ : ComputableInPolyTime (fun pair : PPTParam 2 × List Bool => pair.1.secParam)
      (encProd (encPPTParam 2) encBits) encUnary := by realize_ppt
  have hc : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => (encNat (mulExtCap cap pair.1.secParam)).length) :=
    ((computable_mulExtCap hcap).comp hκ).polyBounded_length
  have hκb : PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => pair.1.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using hκ.polyBounded_length
  exact (((PolyBounded.const 160).mul hc).add ((PolyBounded.const 64).mul hκb)).add (.const 256)

private theorem grow_preserve_tail {G : ℕ} {R : Type} (replyFn : R → List Bool)
    (p : PPTParam 2) (s : HComMulHybridWordState)
    (prog : HComMulHybridWordState → ProbOracleComp MulPartySpec (R × HComMulHybridWordState))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      ((fun r => (replyFn r.1, encHComMulHybridWordState r.2)) <$>
        ProbOracleComp.lowerWith mulPartyIface p.replyBound
          (prog (hcomMulHybridWordStateDecoder.decode (encHComMulHybridWordState s)))))
    (hgrow : ∀ s' y, y ∈ OracleComp.support (prog s') → slen y.2 ≤ slen s' + G) :
    res.2.length ≤ ((WordCodec.ofDecoder hcomMulHybridWordStateDecoder).enc s).length + G := by
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  exact (hgrow _ y (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).trans
    (Nat.add_le_add_right (Nat.le_of_eq (congrArg (fun t => (encHComMulHybridWordState t).length)
      (hcomMulHybridWordStateDecoder.decode_enc s))) _)

private noncomputable def hComMulHybridWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (hComMulHybridWord cap) mulPartyIface
      (WordInterface.protocol hcomMulPartyPort mulNetPort) where
  codec _ _ := WordCodec.ofDecoder hcomMulHybridWordStateDecoder
  init := by
    have hinit : ComputableInPolyTime (fun _ : PPTParam 2 => ({} : HComMulHybridWordState))
        (encPPTParam 2) encHComMulHybridWordState := .const ({} : HComMulHybridWordState)
    exact (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => rfl
  handle := hComMulHybridWord_handle_oppt hcap
  normalize := WordCodec.computable_normalize_ofDecoder hcomMulHybridWordStateDecoder
  growth p _ := mulStateGrowth (cap p.secParam) p.secParam
  growth_poly := hComMulHybridWordCert_growth_poly hcap
  preserve p req s res hres := by
    rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
    · dsimp only [wordHandle, hComMulHybridWord, StateT.run,
        WordInterface.protocol, WordInterface.sum, WordInterface.net] at hres
      exact grow_preserve_tail hcomMulPartyPort.reply p s _ res hres
        (grow_partyHandle (cap p.secParam) p.secParam p.corrupted _ _)
    · dsimp only [wordHandle, hComMulHybridWord, StateT.run,
        WordInterface.protocol, WordInterface.sum, WordInterface.net] at hres
      exact grow_preserve_tail mulNetPort.reply p s _ res hres
        (grow_netHandle (cap p.secParam) p.secParam p.corrupted _)

/-- In the two-party word-port UC model over
`(hcomMulPartyPort, HComMulSimWord.mulNetPort, HComMulSimWord.hcomMulSubPartyPort)`,
`hComMulHybridWord cap` is uniform strict PPT whenever `cap` is computable in polynomial time from
unary `κ` to binary `encNat`. -/
theorem hComMulHybridWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulHybridWord cap).IsPPT hcomMulPartyPort mulNetPort hcomMulSubPartyPort :=
  ⟨hComMulHybridWordCert hcap⟩

/-- Each word-state ideal subroutine in `hComMulWordIdealSubs cap` (`fHComAndWord (mulExtCap cap)`
on session `0`, `fMulOTWord mulOTLen` on session `1`) is uniform strict PPT whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem hComMulWordIdealSubs_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (j : Fin 2) :
    (hComMulWordIdealSubs cap j).IsPPT (hcomMulSubPartyPort j) (hcomMulSubBackPort j) := by
  fin_cases j <;> dsimp only [hComMulWordIdealSubs]
  · exact (fHComAndWord_isPPT (computable_mulExtCap hcap)).toProtocol
  · exact (fMulOTWord_isPPT (computable_mulOTLen_unary .id')).toProtocol

/-! ### Query-budget and per-activation `requestCost` bounds -/

private abbrev QOk (c κ : ℕ) : ℕ ⊕ HetSubSessionCall 2 2 HComMulSubIn → Prop :=
  Sum.elim (fun _ => True) fun q => mulPartyIface.requestCost (.inr q) ≤ mulPerQueryCost c κ

private def mulStepOK (c κ qb : ℕ) {α : Type} (p : ProbOracleComp MulPartySpec α) : Prop :=
  OracleComp.IsQueryBounded p qb ∧ OracleComp.QueriesSatisfy (QOk c κ) p

private theorem mulStepOK_pure {c κ qb : ℕ} {α : Type} (a : α) :
    mulStepOK c κ qb (pure a) :=
  ⟨.pure a qb, .pure a⟩

private theorem mulStepOK_pure0 {c κ : ℕ} {α : Type} (a : α) :
    mulStepOK c κ 0 (pure a) :=
  ⟨.pure a 0, .pure a⟩

private theorem mulStepOK_mono {c κ qb qb' : ℕ} {α : Type} {p : ProbOracleComp MulPartySpec α}
    (h : mulStepOK c κ qb p) (hle : qb ≤ qb') : mulStepOK c κ qb' p :=
  ⟨h.1.mono hle, h.2⟩

private theorem mulStepOK_ite {P : Prop} [Decidable P] {c κ qb : ℕ} {α : Type}
    {a b : ProbOracleComp MulPartySpec α} (ha : P → mulStepOK c κ qb a)
    (hb : mulStepOK c κ qb b) :
    mulStepOK c κ qb (if P then a else b) :=
  iteInduction ha fun _ => hb

private theorem mulStepOK_bind {c κ qb₁ qb₂ qb : ℕ} {α β : Type}
    {p : ProbOracleComp MulPartySpec α} {f : α → ProbOracleComp MulPartySpec β}
    (hp : mulStepOK c κ qb₁ p) (hf : ∀ a, mulStepOK c κ qb₂ (f a)) (hadd : qb₁ + qb₂ ≤ qb) :
    mulStepOK c κ qb (p >>= f) :=
  ⟨(hp.1.bind fun a => (hf a).1).mono hadd, hp.2.bind fun a => (hf a).2⟩

private theorem mulStepOK_sample_bind {c κ qb : ℕ} {α β : Type}
    {s : ProbComp α} (hs : s.IsQueryBounded 1)
    {f : α → ProbOracleComp MulPartySpec β} (hf : ∀ a, mulStepOK c κ qb (f a)) :
    mulStepOK c κ (qb + 1) (ProbOracleComp.sample s >>= f) :=
  mulStepOK_bind
    ⟨Machine.isQueryBounded_sample hs, ProbOracleComp.QueriesSatisfy.sample s⟩
    hf (Nat.add_comm 1 qb).le

private theorem mulStepOK_uniformBits_bind {c κ qb k : ℕ} {α : Type}
    {f : List Bool → ProbOracleComp MulPartySpec α}
    (hf : ∀ bs, bs.length = k → mulStepOK c κ qb (f bs)) :
    mulStepOK c κ (qb + 1) (ProbOracleComp.sample (BitString.uniformBits k) >>= f) := by
  rw [BitString.uniformBits, ProbOracleComp.sample_map, bind_map_left]
  exact mulStepOK_sample_bind (OracleComp.IsCostBounded.query (cost := fun _ => 1) (2 ^ k - 1))
    fun r => hf _ (BitString.length_lowBits k r.val)

private theorem requestCost_qHComAnd_id_le {c κ id : ℕ} (hid : id < c + c * mulSlotStride κ)
    (party : Fin 2) (b : Bool) :
    ∀ x ∈ [HComAndInput.commit id b, HComAndInput.queryCommit id],
      mulPartyIface.requestCost (.inr ⟨0, party, x⟩) ≤ mulPerQueryCost c κ := by
  have hi : (encFinEnum (Fin 2) party).length ≤ 1 := by
    have := Nat.le_of_lt_succ party.isLt
    enc_len [encFinEnum_fin_apply]
  have hid' : (encNat id).length ≤ mBits c κ := length_encNat_mono hid.le
  have hpad : 80 * mBits c κ + 16 * κ + 128 ≤ mulPerQueryCost c κ := by
    dsimp only [mulPerQueryCost]; omega
  intro x hx
  simp only [WordInterface.requestCost, hetMultiPartyInterface, hcomMulSubPartyPort,
    hcomAndPartyPort, WordPort.party, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl
  · refine le_trans ?_ hpad
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (party, .commit id b)).length + 1 ≤ _
    enc_len [encHComAndInput_apply, encHComAndInput_toSum, encBool_apply]
  · refine le_trans ?_ hpad
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (party, .queryCommit id)).length + 1 ≤ _
    enc_len [encHComAndInput_apply, encHComAndInput_toSum]

private theorem requestCost_qHComAnd_list_le {c κ : ℕ} (party : Fin 2) {ids : List ℕ}
    (hlen : ids.length ≤ mulOTLen κ) (hmem : ∀ x ∈ ids, x < c + c * mulSlotStride κ) :
    ∀ x ∈ [HComAndInput.openLin ids, HComAndInput.queryOpen ids],
      mulPartyIface.requestCost (.inr ⟨0, party, x⟩) ≤ mulPerQueryCost c κ := by
  have hi : (encFinEnum (Fin 2) party).length ≤ 1 := by
    have := Nat.le_of_lt_succ party.isLt
    enc_len [encFinEnum_fin_apply]
  have hids : (encList encNat ids).length ≤ mulOTLen κ * (2 * mBits c κ + 1) :=
    Turing.MultiTapeTM.length_encList_le_mul encNat hlen
      fun x hx => length_encNat_mono (hmem x hx).le
  have hexp : mulOTLen κ * (2 * mBits c κ + 1) ≤ 4 * (κ + 2) * (mBits c κ + 2) := by
    have hL : mulOTLen κ = 2 * κ + 3 := rfl
    have := Nat.mul_le_mul (show mulOTLen κ ≤ 2 * (κ + 2) by omega)
      (show 2 * mBits c κ + 1 ≤ 2 * (mBits c κ + 2) by omega)
    nlinarith
  have hids' : (encList encNat ids).length ≤ 4 * (κ + 2) * (mBits c κ + 2) :=
    hids.trans hexp
  have hbase : 4 * (κ + 2) * (mBits c κ + 2) + 128 ≤ mulPerQueryCost c κ := by
    have h48 : 4 * (κ + 2) * (mBits c κ + 2) ≤ 8 * (κ + 2) * (mBits c κ + 2) := by
      rw [Nat.mul_assoc 4, Nat.mul_assoc 8]
      exact Nat.mul_le_mul_right _ (by omega)
    have hpad : 8 * (κ + 2) * (mBits c κ + 2) + 128 ≤ mulPerQueryCost c κ := by
      dsimp only [mulPerQueryCost]; omega
    omega
  intro x hx
  simp only [WordInterface.requestCost, hetMultiPartyInterface, hcomMulSubPartyPort,
    hcomAndPartyPort, WordPort.party, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl
  · refine le_trans ?_ hbase
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (party, .openLin ids)).length + 1 ≤ _
    enc_len [encHComAndInput_apply, encHComAndInput_toSum]
  · refine le_trans ?_ hbase
    change (encProd (encFinEnum (Fin 2)) encHComAndInput (party, .queryOpen ids)).length + 1 ≤ _
    enc_len [encHComAndInput_apply, encHComAndInput_toSum]

private theorem requestCost_qOT_le {c κ mId j : ℕ} {sp : MulSpec} (hm : mId < c)
    (hj : j < mulCheckReps κ) (hsp : sp.inBounds c = true) (party : Fin 2)
    (inp : OTInput (List Bool))
    (hinp : ∀ msgs, inp = OTInput.send msgs →
      msgs.m₀.length ≤ mulOTLen κ ∧ msgs.m₁.length ≤ mulOTLen κ) :
    mulPartyIface.requestCost
        (.inr ⟨1, party, { ssid := { spec := sp, mId := mId, rep := j }, input := inp }⟩) ≤
      mulPerQueryCost c κ := by
  have hi : (encFinEnum (Fin 2) party).length ≤ 1 := by
    have := Nat.le_of_lt_succ party.isLt
    enc_len [encFinEnum_fin_apply]
  have hm' := encNat_lt_c_le (κ := κ) hm
  have hj' := encNat_lt_reps_le hm hj
  have hspec := length_encMulSpec_le (κ := κ) hsp
  have hsid : (encMulOTSID { spec := sp, mId := mId, rep := j }).length ≤ 36 * mBits c κ + 24 := by
    enc_len [encMulOTSID_apply]
  have hL : mulOTLen κ = 2 * κ + 3 := rfl
  have hot : (encOTBitsInput inp).length ≤ 6 * κ + 16 := by
    rcases inp with msgs | b | _
    · obtain ⟨h0, h1⟩ := hinp msgs rfl
      have hm0 := length_encOTBitsMsgs msgs
      change (encSum encOTBitsMsgs (encSilentOption encBool) (.inl msgs)).length ≤ _
      enc_len
    · change (encSum encOTBitsMsgs (encSilentOption encBool) (.inr (some b))).length ≤ _
      enc_len [encBool_apply]
    · change (encSum encOTBitsMsgs (encSilentOption encBool) (.inr none)).length ≤ _
      enc_len
  have hpad : 80 * mBits c κ + 16 * κ + 128 ≤ mulPerQueryCost c κ := by
    dsimp only [mulPerQueryCost]; omega
  refine le_trans ?_ hpad
  simp only [WordInterface.requestCost, hetMultiPartyInterface, hcomMulSubPartyPort, mulOTPartyPort,
    WordPort.party, subSessionInputPort, fotBitsIn, WordPort.ofDecoder]
  change (encProd (encFinEnum (Fin 2)) (encSubSessionInput MulOTSID (OTInput (List Bool))
    encMulOTSID encOTBitsInput)
    (party, ({ ssid := { spec := sp, mId := mId, rep := j }, input := inp } :
      SubSessionInput MulOTSID (OTInput (List Bool))))).length + 1 ≤ _
  enc_len [encSubSessionInput_apply]

private theorem mulStepOK_qHComAnd_bind {c κ qb : ℕ} {α : Type} (party : Fin 2)
    (x : HComAndInput) {f : Option HComAndOutput → ProbOracleComp MulPartySpec α}
    (hx : mulPartyIface.requestCost (.inr ⟨0, party, x⟩) ≤ mulPerQueryCost c κ)
    (hf : ∀ o, mulStepOK c κ qb (f o)) :
    mulStepOK c κ (qb + 1) (qHComAnd party x >>= f) :=
  mulStepOK_bind
    ⟨OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec) (cost := fun _ => 1)
        (Sum.inr ⟨0, party, x⟩),
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simpa [QOk] using hx, fun _ => .pure _⟩⟩
    hf (Nat.add_comm 1 qb).le

private theorem mulStepOK_qOT_bind {c κ qb : ℕ} {α : Type} (party : Fin 2) (sid : MulOTSID)
    (x : OTInput (List Bool))
    {f : Option (OTOutput (List Bool)) → ProbOracleComp MulPartySpec α}
    (hx : mulPartyIface.requestCost
      (.inr ⟨1, party, { ssid := sid, input := x }⟩) ≤ mulPerQueryCost c κ)
    (hf : ∀ o, mulStepOK c κ qb (f o)) :
    mulStepOK c κ (qb + 1) (qOT party sid x >>= f) :=
  mulStepOK_bind
    ⟨OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec) (cost := fun _ => 1)
        (Sum.inr ⟨1, party, { ssid := sid, input := x }⟩),
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by simpa [QOk] using hx, fun _ => .pure _⟩⟩
    hf (Nat.add_comm 1 qb).le

/-! ### Reusable loop and linear-list cost lemmas -/

private theorem mulStepOK_commitList {c κ : ℕ} (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool)
    (k : ℕ) (hslot : ∀ t < k, slotFn t < c + c * mulSlotStride κ) :
    mulStepOK c κ k (commitListLoop party slotFn bs k) := by
  induction k with
  | zero => exact mulStepOK_pure ()
  | succ k ih =>
    simp only [commitListLoop]
    exact mulStepOK_bind (ih fun t ht => hslot t (Nat.lt_succ_of_lt ht))
      (fun _ => mulStepOK_qHComAnd_bind party _ (requestCost_qHComAnd_id_le
        (hslot k (Nat.lt_succ_self k)) party _ _ List.mem_cons_self) fun _ => mulStepOK_pure0 ())
      le_rfl

private theorem mulStepOK_pollCommits {c κ : ℕ} (party : Fin 2) (slotFn : ℕ → ℕ) (k : ℕ)
    (hslot : ∀ t < k, slotFn t < c + c * mulSlotStride κ) :
    mulStepOK c κ k (pollCommitsLoop party slotFn k) := by
  induction k with
  | zero => exact mulStepOK_pure true
  | succ k ih =>
    simp only [pollCommitsLoop]
    refine mulStepOK_bind (ih fun t ht => hslot t (Nat.lt_succ_of_lt ht)) (fun _ => ?_) le_rfl
    exact mulStepOK_ite (fun _ => mulStepOK_pure false) (mulStepOK_qHComAnd_bind party _
      (requestCost_qHComAnd_id_le (hslot k (Nat.lt_succ_self k)) party true _
        (List.mem_cons_of_mem _ List.mem_cons_self))
      fun _ => mulStepOK_pure0 _)

private theorem mulStepOK_openCheckPair {c κ : ℕ} (linY linA : ℕ → Bool → List ℕ) (es : List Bool)
    (k : ℕ)
    (hY : ∀ t < k, ∀ e, (linY t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linY t e, x < c + c * mulSlotStride κ)
    (hA : ∀ t < k, ∀ e, (linA t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linA t e, x < c + c * mulSlotStride κ) :
    mulStepOK c κ (2 * k) (openCheckPairLoop linY linA es k) := by
  induction k with
  | zero => exact mulStepOK_pure ()
  | succ k ih =>
    simp only [openCheckPairLoop]
    refine mulStepOK_bind (qb₂ := 2) (ih (fun t ht => hY t (Nat.lt_succ_of_lt ht))
      fun t ht => hA t (Nat.lt_succ_of_lt ht)) (fun _ => ?_) ?_
    · refine mulStepOK_qHComAnd_bind 0 _ ?_ fun _ => mulStepOK_qHComAnd_bind 0 _ ?_ fun _ =>
        mulStepOK_pure0 ()
      · exact requestCost_qHComAnd_list_le 0 (hY k (Nat.lt_succ_self k) _).1
          (hY k (Nat.lt_succ_self k) _).2 _ List.mem_cons_self
      · exact requestCost_qHComAnd_list_le 0 (hA k (Nat.lt_succ_self k) _).1
          (hA k (Nat.lt_succ_self k) _).2 _ List.mem_cons_self
    · omega

private theorem mulStepOK_checkRecv {c κ : ℕ} (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) (k : ℕ)
    (hY : ∀ t < k, ∀ e, (linY t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linY t e, x < c + c * mulSlotStride κ)
    (hA : ∀ t < k, ∀ e, (linA t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linA t e, x < c + c * mulSlotStride κ) :
    mulStepOK c κ (2 * k) (checkRecvLoop linY linA vShift es vs ch k) := by
  induction k with
  | zero => exact mulStepOK_pure (CheckLoopRes.passed [])
  | succ k ih =>
    simp only [checkRecvLoop]
    refine mulStepOK_bind (qb₂ := 2) (ih (fun t ht => hY t (Nat.lt_succ_of_lt ht))
      fun t ht => hA t (Nat.lt_succ_of_lt ht)) (fun res => ?_) ?_
    · cases res with
      | waiting => exact mulStepOK_pure (qb := 2) (CheckLoopRes.waiting)
      | failed => exact mulStepOK_pure (qb := 2) (CheckLoopRes.failed)
      | passed _ =>
        refine mulStepOK_qHComAnd_bind 1 _ ?_ fun oy =>
          mulStepOK_qHComAnd_bind 1 _ ?_ fun oa => ?_
        · exact requestCost_qHComAnd_list_le 1 (hY k (Nat.lt_succ_self k) _).1
            (hY k (Nat.lt_succ_self k) _).2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact requestCost_qHComAnd_list_le 1 (hA k (Nat.lt_succ_self k) _).1
            (hA k (Nat.lt_succ_self k) _).2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases oy with _ | (_ | ⟨_, _⟩ | _ | _) <;>
            rcases oa with _ | (_ | ⟨_, _⟩ | _ | _) <;>
            first
            | exact mulStepOK_pure0 _
            | exact mulStepOK_ite (fun _ => mulStepOK_pure0 _) (mulStepOK_pure0 _)
    · omega

private theorem linB2_ok {c κ mId j k : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (hk : k < mulCheckReps κ) (e y : Bool) :
    (linB2 c κ mId j k e y).length ≤ mulOTLen κ ∧
      ∀ x ∈ linB2 c κ mId j k e y, x < c + c * mulSlotStride κ := by
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine ⟨by cases e <;> cases y <;> simp [linB2] <;> omega, fun x hx => ?_⟩
  simp only [linB2, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact slotRecvV_lt hm hj (by omega)
  · split_ifs at hx with he
    · cases List.mem_singleton.mp hx; exact slotRecvV_lt hm hj (by omega)
    · cases hx
  · split_ifs at hx with hy
    · cases List.mem_singleton.mp hx; exact slotChoiceC_lt hm hj
    · cases hx

private theorem mulStepOK_openB2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (es ys : List Bool) (k : ℕ) (hk : k ≤ mulCheckReps κ) :
    mulStepOK c κ k (openB2Loop c κ mId j es ys k) := by
  induction k with
  | zero => exact mulStepOK_pure ()
  | succ k ih =>
    simp only [openB2Loop]
    refine mulStepOK_bind (ih (Nat.le_of_succ_le hk)) (fun _ => ?_) le_rfl
    have hb := linB2_ok hm hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      (es.getD k false) (ys.getD k false)
    exact mulStepOK_qHComAnd_bind 1 _
      (requestCost_qHComAnd_list_le 1 hb.1 hb.2 _ List.mem_cons_self) fun _ => mulStepOK_pure0 ()

private theorem mulStepOK_verifyB2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (R : Bool) (rMasks uMasks es : List Bool) (k : ℕ) (hk : k ≤ mulCheckReps κ) :
    mulStepOK c κ k (verifyB2Loop c κ mId j R rMasks uMasks es k) := by
  induction k with
  | zero => exact mulStepOK_pure (CheckLoopRes.passed [])
  | succ k ih =>
    simp only [verifyB2Loop]
    refine mulStepOK_bind (ih (Nat.le_of_succ_le hk)) (fun res => ?_) le_rfl
    cases res with
    | waiting => exact mulStepOK_pure CheckLoopRes.waiting
    | failed => exact mulStepOK_pure CheckLoopRes.failed
    | passed _ =>
      have hb := linB2_ok hm hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        (es.getD k false) (rMasks.getD (mulCheckReps κ + k) false ^^ (es.getD k false && R))
      refine mulStepOK_qHComAnd_bind 0 _
        (requestCost_qHComAnd_list_le 0 hb.1 hb.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
        fun ob => ?_
      rcases ob with _ | (_ | _ | _ | _) <;> try exact mulStepOK_pure0 _
      exact mulStepOK_ite (fun _ => mulStepOK_pure0 _) (mulStepOK_pure0 _)

private theorem linY1_ok {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linY1 c κ mId j t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linY1 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine ⟨by cases e <;> simp [linY1] <;> omega, fun x hx => ?_⟩
  cases e <;> simp only [linY1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  · subst hx; exact slotMaskR_lt hm hj (by omega)
  · rcases hx with rfl | rfl; exacts [slotMaskR_lt hm hj (by omega), slotR_lt hm]

private theorem linA1_ok {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linA1 c κ mId j t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linA1 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine ⟨by cases e <;> simp [linA1] <;> omega, fun x hx => ?_⟩
  cases e <;> simp only [linA1, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  · subst hx; exact slotMaskU_lt hm hj (by omega)
  · rcases hx with rfl | rfl; exacts [slotMaskU_lt hm hj (by omega), slotMaskU_lt hm hj (by omega)]

private theorem linY2_ok {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linY2 c κ mId j t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linY2 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine ⟨by cases e <;> simp [linY2] <;> omega, fun x hx => ?_⟩
  cases e <;> simp only [linY2, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  · subst hx; exact slotMaskR_lt hm hj (by omega)
  · rcases hx with rfl | rfl; exacts [slotMaskR_lt hm hj (by omega), slotR_lt hm]

private theorem linA2_ok {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulCheckReps κ) (e : Bool) :
    (linA2 c κ mId j t e).length ≤ mulOTLen κ ∧
      ∀ x ∈ linA2 c κ mId j t e, x < c + c * mulSlotStride κ := by
  have : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  refine ⟨by cases e <;> simp [linA2] <;> omega, fun x hx => ?_⟩
  cases e <;> simp only [linA2, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  · subst hx; exact slotMaskU_lt hm hj (by omega)
  · rcases hx with rfl | rfl; exacts [slotMaskU_lt hm hj (by omega), slotMaskU_lt hm hj (by omega)]

private theorem linB_ok {c κ mId id : ℕ} (hm : mId < c) (hid : id < c) (b : Bool) :
    ∀ ids ∈ [linD c κ mId id, linE c κ mId id, linCheckU c κ mId id b, linCheckV c κ mId id b],
      ids.length ≤ mulOTLen κ ∧ ∀ x ∈ ids, x < c + c * mulSlotStride κ := by
  have hL : mulOTLen κ = 2 * mulCheckReps κ + 1 := rfl
  have hK : mulCheckReps κ = κ + 1 := rfl
  have hpos : 0 < mulOTLen κ := by omega
  have hid_lt : id < c + c * mulSlotStride κ := Nat.lt_of_lt_of_le hid (Nat.le_add_right _ _)
  intro ids hids
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hids
  rcases hids with rfl | rfl | rfl | rfl
  · refine ⟨by simp [linD]; omega, fun x hx => ?_⟩
    rcases (by simpa [linD] using hx : x = slotR c κ mId ∨ x = id) with rfl | rfl
    exacts [slotR_lt hm, hid_lt]
  · refine ⟨by simp [linE]; omega, fun x hx => ?_⟩
    simp only [linE, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl; exacts [slotChoiceC_lt hm hj, hid_lt]
  · refine ⟨by cases b <;> simp [linCheckU] <;> omega, fun x hx => ?_⟩
    cases b <;> simp only [linCheckU, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with ⟨j, hj, rfl⟩ | rfl
      exacts [slotMaskU_lt hm hj hpos, hid_lt]
    · rcases hx with (⟨j, hj, rfl⟩ | rfl) | rfl
      exacts [slotMaskU_lt hm hj hpos, slotR_lt hm, hid_lt]
  · refine ⟨by cases b <;> simp [linCheckV] <;> omega, fun x hx => ?_⟩
    cases b <;> simp only [linCheckV, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_range, List.mem_singleton, List.not_mem_nil, or_false] at hx
    · rcases hx with ⟨j, hj, rfl⟩ | rfl
      exacts [slotRecvV_lt hm hj hpos, hid_lt]
    · rcases hx with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | rfl
      exacts [slotRecvV_lt hm hj hpos, slotChoiceC_lt hm hj, hid_lt]

private theorem requestCost_linB {c κ mId id : ℕ} (hm : mId < c) (hid : id < c) (b : Bool)
    (party : Fin 2) {ids : List ℕ}
    (hmem : ids ∈ [linD c κ mId id, linE c κ mId id, linCheckU c κ mId id b,
      linCheckV c κ mId id b]) :
    mulPartyIface.requestCost (.inr ⟨0, party, .openLin ids⟩) ≤ mulPerQueryCost c κ ∧
      mulPartyIface.requestCost (.inr ⟨0, party, .queryOpen ids⟩) ≤ mulPerQueryCost c κ :=
  let h := linB_ok hm hid b ids hmem
  ⟨requestCost_qHComAnd_list_le party h.1 h.2 _ List.mem_cons_self,
    requestCost_qHComAnd_list_le party h.1 h.2 _
      (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-! ### Per-command `mulStepOK` for `hComMulNetHandleWord` and party-handle `IsCostBounded` -/

private theorem mulStepOK_initR (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetInitRWord c κ mId s) := by
  dsimp only [mulNetInitRWord]
  refine mulStepOK_ite (fun hg => mulStepOK_sample_bind unifBool_isQueryBounded fun _ =>
    mulStepOK_mono (mulStepOK_qHComAnd_bind 0 _ (requestCost_qHComAnd_id_le
      (slotR_lt (by simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.1.1))
      0 _ _ List.mem_cons_self) fun _ => mulStepOK_pure0 _)
      (by omega)) (mulStepOK_pure _)

private theorem mulStepOK_startOT0 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetStartOT0Word c κ mId j s) := by
  dsimp only [mulNetStartOT0Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases hreq : lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    (dsimp only; try exact mulStepOK_pure _)
  case some.some sp R =>
    refine mulStepOK_uniformBits_bind fun rM hrM => mulStepOK_uniformBits_bind fun uM huM =>
      mulStepOK_bind (mulStepOK_commitList 0 (slotMaskR c κ mId j) rM (2 * mulCheckReps κ)
        fun t ht => slotMaskR_lt hm hj ht) (fun _ =>
        mulStepOK_bind (mulStepOK_commitList 0 (slotMaskU c κ mId j) uM (mulOTLen κ)
          fun t ht => slotMaskU_lt hm hj ht) (fun _ =>
          mulStepOK_qOT_bind 0 { spec := sp, mId := mId, rep := j }
            (.send { m₀ := uM, m₁ := List.zipWith (fun x1 x2 => x1 ^^ x2) uM (R :: rM) })
            (requestCost_qOT_le hm hj (lookupMulReq_inBounds hreq) 0 _ fun msgs hmsg => by
              cases hmsg
              exact ⟨huM.le, by simp only [List.length_zipWith, huM]; omega⟩)
            fun _ => mulStepOK_pure0 _) le_rfl) ?_
    have hL : mulOTLen κ = 2 * κ + 3 := rfl
    have hK : mulCheckReps κ = κ + 1 := rfl
    omega

private theorem mulStepOK_startOT1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetStartOT1Word c κ mId j s) := by
  dsimp only [mulNetStartOT1Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases hreq : lookupMulReq c s.p1.req mId with
  | none => exact mulStepOK_pure _
  | some sp =>
    exact mulStepOK_sample_bind unifBool_isQueryBounded fun ch =>
      mulStepOK_mono (mulStepOK_qOT_bind 1 { spec := sp, mId := mId, rep := j } (.choose ch)
        (requestCost_qOT_le hm hj (lookupMulReq_inBounds hreq) 1 _ fun _ h => by cases h)
        fun _ => mulStepOK_pure0 _) (by omega)

private theorem mulStepOK_commitOT1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetCommitOT1Word c κ mId j s) := by
  dsimp only [mulNetCommitOT1Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases hreq : lookupMulReq c s.p1.req mId <;> cases List.lookup (mId, j) s.p1.choice <;>
    (dsimp only; try exact mulStepOK_pure _)
  case some.some sp _ =>
    refine mulStepOK_mono (mulStepOK_qOT_bind (qb := mulOTLen κ + 1) 1
      { spec := sp, mId := mId, rep := j } .query
      (requestCost_qOT_le hm hj (lookupMulReq_inBounds hreq) 1 _ fun _ h => by cases h)
      fun out => ?_) ?_
    · rcases out with _ | (vs | _) <;> try exact mulStepOK_pure (qb := mulOTLen κ + 1) _
      refine mulStepOK_ite (fun _ => mulStepOK_qHComAnd_bind 1 _ (requestCost_qHComAnd_id_le
        (slotChoiceC_lt hm hj) 1 _ _ List.mem_cons_self) fun _ =>
        mulStepOK_bind (mulStepOK_commitList 1 (slotRecvV c κ mId j) vs (mulOTLen κ)
          fun t ht => slotRecvV_lt hm hj ht) (fun _ => mulStepOK_pure0 _) le_rfl)
        (mulStepOK_pure (qb := mulOTLen κ + 1) _)
    · have hL : mulOTLen κ = 2 * κ + 3 := rfl
      omega

private theorem mulStepOK_check0Com (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetCheck0ComWord c κ mId j s) := by
  dsimp only [mulNetCheck0ComWord]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1.1, hg.1.1.1.2⟩
  refine mulStepOK_mono (mulStepOK_qHComAnd_bind 1 _ (requestCost_qHComAnd_id_le
    (slotR_lt hm) 1 true _ (List.mem_cons_of_mem _ List.mem_cons_self)) fun _ =>
    mulStepOK_bind (mulStepOK_pollCommits 1 (slotMaskR c κ mId j) (2 * mulCheckReps κ)
      fun t ht => slotMaskR_lt hm hj ht) (fun _ =>
      mulStepOK_bind (mulStepOK_pollCommits 1 (slotMaskU c κ mId j) (mulOTLen κ)
        fun t ht => slotMaskU_lt hm hj ht)
        (fun _ => mulStepOK_ite (fun _ => mulStepOK_pure0 _) (mulStepOK_pure0 _))
        le_rfl) le_rfl) ?_
  have hL : mulOTLen κ = 2 * κ + 3 := rfl
  have hK : mulCheckReps κ = κ + 1 := rfl
  omega

private theorem mulStepOK_sendChal1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetSendChal1Word c κ mId j s) := by
  dsimp only [mulNetSendChal1Word]
  refine mulStepOK_ite (fun _ => ?_) (mulStepOK_pure _)
  cases List.lookup (mId, j) s.p1.chal1 with
  | some _ => exact mulStepOK_pure _
  | none =>
    exact mulStepOK_ite (fun _ => mulStepOK_mono (mulStepOK_sample_bind
      (BitString.uniformBits_isQueryBounded _) fun _ => mulStepOK_pure0 _) (by omega))
      (mulStepOK_pure _)

private theorem mulStepOK_respondChal1 (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetRespondChal1Word c κ mId j es s) := by
  dsimp only [mulNetRespondChal1Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1.1.1, hg.1.1.1.1.2⟩
  refine mulStepOK_mono (mulStepOK_bind (mulStepOK_openCheckPair (linY1 c κ mId j)
    (linA1 c κ mId j) es (mulCheckReps κ) (fun t ht => linY1_ok hm hj ht)
    fun t ht => linA1_ok hm hj ht) (fun _ => mulStepOK_pure0 _) le_rfl) ?_
  have hK : mulCheckReps κ = κ + 1 := rfl
  omega

private theorem mulStepOK_verifyChal1 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetVerifyChal1Word c κ mId j s) := by
  dsimp only [mulNetVerifyChal1Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases List.lookup (mId, j) s.p1.choice <;> cases List.lookup (mId, j) s.p1.recvV <;>
    cases List.lookup (mId, j) s.p1.chal1 <;> (dsimp only; try exact mulStepOK_pure _)
  refine mulStepOK_mono (mulStepOK_bind (mulStepOK_checkRecv (linY1 c κ mId j)
    (linA1 c κ mId j) 0 _ _ _ (mulCheckReps κ) (fun t ht => linY1_ok hm hj ht)
    fun t ht => linA1_ok hm hj ht)
    (fun res => by cases res <;> exact mulStepOK_pure0 _) le_rfl) ?_
  have hK : mulCheckReps κ = κ + 1 := rfl
  omega

private theorem mulStepOK_sendChal2 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetSendChal2Word c κ mId j s) := by
  dsimp only [mulNetSendChal2Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1, hg.1.2⟩
  cases List.lookup (mId, j) s.p0.chal2 with
  | some _ => exact mulStepOK_pure _
  | none =>
    refine mulStepOK_ite (fun _ => mulStepOK_mono (mulStepOK_qHComAnd_bind 0 _
      (requestCost_qHComAnd_id_le (slotChoiceC_lt hm hj) 0 true _
        (List.mem_cons_of_mem _ List.mem_cons_self)) fun _ =>
      mulStepOK_bind (mulStepOK_pollCommits 0 (slotRecvV c κ mId j) (mulOTLen κ)
        fun t ht => slotRecvV_lt hm hj ht) (fun _ =>
        mulStepOK_ite (fun _ => mulStepOK_sample_bind (BitString.uniformBits_isQueryBounded _)
          fun es => mulStepOK_bind (mulStepOK_openCheckPair (linY2 c κ mId j) (linA2 c κ mId j) es
            (mulCheckReps κ) (fun t ht => linY2_ok hm hj ht) fun t ht => linA2_ok hm hj ht)
            (fun _ => mulStepOK_pure0 _) le_rfl)
          (mulStepOK_pure _)) le_rfl) ?_) (mulStepOK_pure _)
    have hL : mulOTLen κ = 2 * κ + 3 := rfl
    have hK : mulCheckReps κ = κ + 1 := rfl
    omega

private theorem mulStepOK_respondChal2 (c κ mId j : ℕ) (es : List Bool)
    (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetRespondChal2Word c κ mId j es s) := by
  dsimp only [mulNetRespondChal2Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1.1.1, hg.1.1.1.1.2⟩
  cases List.lookup (mId, j) s.p1.choice <;> cases List.lookup (mId, j) s.p1.recvV <;>
    (dsimp only; try exact mulStepOK_pure _)
  refine mulStepOK_mono (mulStepOK_bind (qb₂ := mulCheckReps κ) (qb := 3 * mulCheckReps κ)
    (mulStepOK_checkRecv (linY2 c κ mId j) (linA2 c κ mId j)
      (mulCheckReps κ) es _ _ (mulCheckReps κ) (fun t ht => linY2_ok hm hj ht)
      fun t ht => linA2_ok hm hj ht) (fun res => ?_) ?_) ?_
  · cases res with
    | waiting => exact mulStepOK_pure (qb := mulCheckReps κ) _
    | failed => exact mulStepOK_pure (qb := mulCheckReps κ) _
    | passed ys =>
      exact mulStepOK_bind (mulStepOK_openB2 hm hj es ys (mulCheckReps κ) le_rfl)
        (fun _ => mulStepOK_pure0 _) le_rfl
  · omega
  · have hK : mulCheckReps κ = κ + 1 := rfl
    omega

private theorem mulStepOK_verifyChal2 (c κ mId j : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetVerifyChal2Word c κ mId j s) := by
  dsimp only [mulNetVerifyChal2Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hm, hj⟩ : mId < c ∧ j < mulCheckReps κ := ⟨hg.1.1.1, hg.1.1.2⟩
  cases List.lookup mId s.p0.rBit <;> cases List.lookup (mId, j) s.p0.otData <;>
    cases List.lookup (mId, j) s.p0.chal2 <;> (dsimp only; try exact mulStepOK_pure _)
  refine mulStepOK_mono (mulStepOK_bind (mulStepOK_verifyB2 hm hj _ _ _ _ (mulCheckReps κ) le_rfl)
    (fun res => by cases res <;> exact mulStepOK_pure0 _) le_rfl) ?_
  have hK : mulCheckReps κ = κ + 1 := rfl
  omega

private theorem mulStepOK_openD (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetOpenDWord c κ mId s) := by
  dsimp only [mulNetOpenDWord]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    (dsimp only; try exact mulStepOK_pure _)
  case some.some sp _ =>
    cases List.lookup sp.idA s.p0.bits with
    | none => exact mulStepOK_pure _
    | some _ =>
      have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
      exact mulStepOK_mono (mulStepOK_qHComAnd_bind 0 _
        (requestCost_linB hg.1.1.1 hsp.1 false 0 List.mem_cons_self).1
        fun _ => mulStepOK_pure0 _) (by omega)

private theorem mulStepOK_openE (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetOpenEWord c κ mId s) := by
  dsimp only [mulNetOpenEWord]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p1.req mId <;> try exact mulStepOK_pure _
  case some sp =>
    dsimp only
    cases List.lookup sp.idB s.p1.bits <;> try exact mulStepOK_pure _
    have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
    exact mulStepOK_mono (mulStepOK_qHComAnd_bind 1 _
      (requestCost_linB hg.1.1.1 hsp.2.1 false 1
        (List.mem_cons_of_mem _ List.mem_cons_self)).1
      fun _ => mulStepOK_pure0 _) (by omega)

private theorem mulStepOK_commitBranch {c κ : ℕ} {s abortSt : HComMulHybridWordState}
    {P : Prop} [Decidable P] (party : Fin 2) (lin1 : List ℕ) (id2 : ℕ)
    (valFn : Bool → Bool) (lin2 : Bool → List ℕ) (okSt : Bool → HComMulHybridWordState)
    (h1 : mulPartyIface.requestCost (.inr ⟨0, party, .queryOpen lin1⟩) ≤ mulPerQueryCost c κ)
    (hId : id2 < c + c * mulSlotStride κ)
    (h2 : ∀ e, mulPartyIface.requestCost (.inr ⟨0, party, .openLin (lin2 e)⟩) ≤
      mulPerQueryCost c κ) :
    mulStepOK c κ (4 * κ + 8) (if P then do
      let oe ← qHComAnd party (.queryOpen lin1)
      match oe with
      | some (.openedLin _ e) =>
        let _ ← qHComAnd party (.commit id2 (valFn e))
        let _ ← qHComAnd party (.openLin (lin2 e))
        pure (MulNetR.ack, okSt e)
      | some .aborted => pure (MulNetR.ack, abortSt)
      | _ => pure (MulNetR.ack, s)
    else pure (MulNetR.ack, s)) := by
  refine mulStepOK_ite (fun _ => mulStepOK_mono (mulStepOK_qHComAnd_bind (qb := 2) party _ h1
    fun oe => ?_) (by omega)) (mulStepOK_pure _)
  cases oe with
  | none => exact mulStepOK_pure (qb := 2) _
  | some out =>
    cases out with
    | openedLin _ e =>
      exact mulStepOK_qHComAnd_bind (qb := 1) party _
        (requestCost_qHComAnd_id_le hId party _ _ List.mem_cons_self) fun _ =>
        mulStepOK_qHComAnd_bind (qb := 0) party _ (h2 e) fun _ => mulStepOK_pure0 _
    | _ => exact mulStepOK_pure (qb := 2) _

private theorem mulStepOK_commitU (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetCommitUWord c κ mId s) := by
  dsimp only [mulNetCommitUWord]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.rBit <;>
    cases List.lookup mId s.p0.beaverD <;> (dsimp only; try exact mulStepOK_pure _)
  case some.some.some sp _ _ =>
    have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
    exact mulStepOK_commitBranch 0 (linE c κ mId sp.idB) sp.idU _
      (fun e => linCheckU c κ mId sp.idU e) _
      (requestCost_linB hg.1.1 hsp.2.1 false 0 (List.mem_cons_of_mem _ List.mem_cons_self)).2
      (by omega) fun e => (requestCost_linB hg.1.1 hsp.2.2.1 e 0
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1

private theorem mulStepOK_commitV (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetCommitVWord c κ mId s) := by
  dsimp only [mulNetCommitVWord]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p1.req mId <;> cases List.lookup mId s.p1.beaverE <;>
    (dsimp only; try exact mulStepOK_pure _)
  case some.some sp _ =>
    have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
    exact mulStepOK_commitBranch 1 (linD c κ mId sp.idA) sp.idV _
      (fun d => linCheckV c κ mId sp.idV d) _
      (requestCost_linB hg.1.1 hsp.1 false 1 List.mem_cons_self).2 (by omega) fun d =>
      (requestCost_linB hg.1.1 hsp.2.2.2 d 1 (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1

private theorem mulStepOK_finish0 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetFinish0Word c κ mId s) := by
  dsimp only [mulNetFinish0Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p0.req mId <;> cases List.lookup mId s.p0.beaverD <;>
    cases List.lookup mId s.p0.beaverU <;> (dsimp only; try exact mulStepOK_pure _)
  case some.some.some sp d _ =>
    have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
    exact mulStepOK_mono (mulStepOK_qHComAnd_bind (qb := 0) 0 _
      (requestCost_linB hg.1.1 hsp.2.2.2 d 0 (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
      fun ov => by
        cases ov with
        | none => exact mulStepOK_pure0 _
        | some out =>
          cases out with
          | openedLin _ b => cases b <;> exact mulStepOK_pure0 _
          | _ => exact mulStepOK_pure0 _)
      (by omega)

private theorem mulStepOK_finish1 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetFinish1Word c κ mId s) := by
  dsimp only [mulNetFinish1Word]
  refine mulStepOK_ite (fun hg => ?_) (mulStepOK_pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  cases hreq : lookupMulReq c s.p1.req mId <;> cases List.lookup mId s.p1.beaverE <;>
    cases List.lookup mId s.p1.beaverV <;> (dsimp only; try exact mulStepOK_pure _)
  case some.some.some sp e _ =>
    have hsp := mulSpec_bounds (lookupMulReq_inBounds hreq)
    refine mulStepOK_mono (mulStepOK_qHComAnd_bind (qb := 1) 1 _
      (requestCost_linB hg.1.1 hsp.1 false 1 List.mem_cons_self).2
      fun od => mulStepOK_qHComAnd_bind (qb := 0) 1 _
        (requestCost_linB hg.1.1 hsp.2.2.1 e 1
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        fun ou => by
          rcases od with _ | (_ | ⟨_, _⟩ | _ | _) <;>
            rcases ou with _ | (_ | ⟨_, _⟩ | _ | _) <;>
            first
            | exact mulStepOK_pure0 _
            | exact mulStepOK_ite (fun _ => mulStepOK_pure0 _) (mulStepOK_pure0 _)) (by omega)

private theorem mulStepOK_abort0 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetAbort0Word c mId s) := by
  dsimp only [mulNetAbort0Word]
  exact mulStepOK_ite (fun _ => mulStepOK_ite (fun _ => mulStepOK_pure _)
    (mulStepOK_pure _)) (mulStepOK_pure _)

private theorem mulStepOK_abort1 (c κ mId : ℕ) (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (mulNetAbort1Word c mId s) := by
  dsimp only [mulNetAbort1Word]
  exact mulStepOK_ite (fun _ => mulStepOK_ite (fun _ => mulStepOK_pure _)
    (mulStepOK_pure _)) (mulStepOK_pure _)

private theorem mulStepOK_netP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (hComMulNetP0Word c κ C q s) := by
  dsimp only [hComMulNetP0Word]
  refine mulStepOK_ite (fun _ => by cases q <;> exact mulStepOK_pure _) ?_
  cases q with
  | initR mId => exact mulStepOK_initR c κ mId s
  | startOT0 mId j => exact mulStepOK_startOT0 c κ mId j s
  | respondChal1 mId j _ => exact mulStepOK_respondChal1 c κ mId j _ s
  | sendChal2 mId j => exact mulStepOK_sendChal2 c κ mId j s
  | verifyChal2 mId j => exact mulStepOK_verifyChal2 c κ mId j s
  | openD mId => exact mulStepOK_openD c κ mId s
  | commitU mId => exact mulStepOK_commitU c κ mId s
  | finish0 mId => exact mulStepOK_finish0 c κ mId s
  | abortParty mId _ => exact mulStepOK_abort0 c κ mId s
  | _ => exact mulStepOK_pure _

private theorem mulStepOK_netP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (hComMulNetP1Word c κ C q s) := by
  dsimp only [hComMulNetP1Word]
  refine mulStepOK_ite (fun _ => by cases q <;> exact mulStepOK_pure _) ?_
  cases q with
  | startOT1 mId j => exact mulStepOK_startOT1 c κ mId j s
  | commitOT1 mId j => exact mulStepOK_commitOT1 c κ mId j s
  | check0Com mId j => exact mulStepOK_check0Com c κ mId j s
  | sendChal1 mId j => exact mulStepOK_sendChal1 c κ mId j s
  | verifyChal1 mId j => exact mulStepOK_verifyChal1 c κ mId j s
  | respondChal2 mId j _ => exact mulStepOK_respondChal2 c κ mId j _ s
  | openE mId => exact mulStepOK_openE c κ mId s
  | commitV mId => exact mulStepOK_commitV c κ mId s
  | finish1 mId => exact mulStepOK_finish1 c κ mId s
  | abortParty mId _ => exact mulStepOK_abort1 c κ mId s
  | _ => exact mulStepOK_pure _

private theorem mulStepOK_netHandle (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ)
    (s : HComMulHybridWordState) :
    mulStepOK c κ (4 * κ + 8) (hComMulNetHandleWord c κ C q s) :=
  netHandle_lift (mulStepOK_netP0 c κ C q s) (mulStepOK_netP1 c κ C q s)

private theorem isCostBounded_of_mulStepOK {c κ qb : ℕ} {α : Type}
    {p : ProbOracleComp MulPartySpec α} (h : mulStepOK c κ qb p) :
    OracleComp.IsCostBounded mulPartyIface.requestCost p (qb * mulPerQueryCost c κ) := by
  have hcb : ∀ {n : ℕ} {prog : ProbOracleComp MulPartySpec α},
      OracleComp.IsQueryBounded prog n →
      OracleComp.QueriesSatisfy (QOk c κ) prog →
      OracleComp.IsCostBounded mulPartyIface.requestCost prog (n * mulPerQueryCost c κ) := by
    intro n prog hqb hsat
    induction hqb with
    | pure a m => exact .pure a (m * mulPerQueryCost c κ)
    | liftBind q cont m _ ih =>
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsat
      dsimp only at hcont
      cases q with
      | inl k =>
        exact (OracleComp.IsCostBounded.liftBind (Sum.inl k) cont _ fun a =>
          ih a (hcont a)).mono (by
            simp only [Sum.elim_inl, add_zero]
            exact Nat.mul_le_mul_right _ (Nat.le_succ m))
      | inr x =>
        dsimp only [QOk, Sum.elim_inr] at hq
        rw [Nat.add_mul, Nat.one_mul]
        exact (OracleComp.IsCostBounded.liftBind (Sum.inr x) cont _ fun a =>
          ih a (hcont a)).mono (Nat.add_le_add_left hq _)
  exact hcb h.1 h.2

private theorem isCostBounded_qHComAnd_branch {β : Type}
    {cost : (ℕ ⊕ HetSubSessionCall 2 2 HComMulSubIn) → ℕ}
    {P : Prop} [Decidable P] (B : ℕ) (party : Fin 2) (y : HComAndInput)
    (hy : cost (.inr ⟨0, party, y⟩) ≤ B)
    {cont : Option HComAndOutput → ProbOracleComp MulPartySpec β}
    (hcont : ∀ o, OracleComp.IsCostBounded cost (cont o) 0) (fallback : β) :
    OracleComp.IsCostBounded cost (if P then qHComAnd party y >>= cont else pure fallback) B := by
  by_cases h : P <;> simp only [h, ↓reduceIte]
  · exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec MulPartySpec) (cost := cost)
      (Sum.inr ⟨0, party, y⟩)).mono hy).bind hcont
  · exact (OracleComp.IsCostBounded.pure fallback 0).mono (Nat.zero_le B)

private theorem party_qHComAnd_cost_le {i : Fin 2} {y : HComAndInput} {x : HComMulInput}
    (hlen : (encHComAndInput y).length ≤ (encHComMulInput x).length + 8) :
    mulPartyIface.requestCost (.inr ⟨0, i, y⟩) ≤
      (hcomMulPartyPort.query (i, x)).length + 32 := by
  have hi : (encFinEnum (Fin 2) i).length ≤ 1 := by
    have := Nat.le_of_lt_succ i.isLt
    enc_len [encFinEnum_fin_apply]
  simp only [WordInterface.requestCost, hetMultiPartyInterface, hcomMulSubPartyPort,
    hcomAndPartyPort, WordPort.party, WordPort.ofDecoder]
  change (encProd (encFinEnum (Fin 2)) encHComAndInput (i, y)).length + 1 ≤
    (encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length + 32
  enc_len

private theorem cb_partyHandle (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : HComMulInput)
    (s : HComMulHybridWordState) :
    OracleComp.IsCostBounded mulPartyIface.requestCost (hComMulPartyHandleWord c C i x s)
      ((hcomMulPartyPort.query (i, x)).length + 32) := by
  dsimp only [hComMulPartyHandleWord]
  by_cases hiC : i ∈ C
  · simp only [hiC, ↓reduceIte]; exact .pure _ _
  simp only [hiC, ↓reduceIte]
  cases x with
  | commit _ _ =>
    exact isCostBounded_qHComAnd_branch _ i _ (party_qHComAnd_cost_le (by
      enc_len [encHComAndInput_apply, encHComAndInput_toSum, encHComMulInput_apply,
        encHComMulInput_toSum])) (fun _ => by
          by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte] <;> exact .pure _ 0) _
  | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ | queryAnd _ _ _ =>
    exact isCostBounded_qHComAnd_branch _ i _ (party_qHComAnd_cost_le (by
      enc_len [encHComAndInput_apply, encHComAndInput_toSum, encHComMulInput_apply,
        encHComMulInput_toSum])) (fun _ => .pure _ 0) _
  | reqMul _ _ => dsimp only; split_ifs <;> exact .pure _ _
  | queryMul _ =>
    dsimp only
    split_ifs <;>
      first
      | exact .pure _ _
      | (cases List.lookup _ s.p0.outShare <;> exact .pure _ _)
      | (cases List.lookup _ s.p1.outShare <;> exact .pure _ _)

/-! ### Uniform strict-PPT certification of `hComMulWordProtocol` -/

private noncomputable def hComMulCompBudget (cap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool) : ℕ :=
  (4 * p.secParam + 8) *
      (8 * (p.secParam + 2) * ((encNat (mulExtCap cap p.secParam)).length + 2) +
        80 * (encNat (mulExtCap cap p.secParam)).length + 16 * p.secParam + 128) +
    (hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode w)).length +
    (hcomMulCompNetPort.query (hcomMulCompNetPort.queryDecoder.decode w)).length + 32

private theorem computable_portQueryLen {Q R : Type} (port : WordPort Q R) :
    ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool => (port.query (port.queryDecoder.decode x.2)).length)
      (encProd (encPPTParam 2) encBits) encUnary :=
  ComputableInPolyTime.length_bits.comp
    (port.queryDecoder.computableInPolyTime.encoding_comp.comp (.snd _ _))

private theorem computable_hComMulCompBudget {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool => hComMulCompBudget cap x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
  have _ := computable_mulExtCap hcap
  have _ := ComputableInPolyTime.encoding_length encNat
  have _ := computable_portQueryLen hcomMulPartyPort
  have _ := computable_portQueryLen hcomMulCompNetPort
  unfold hComMulCompBudget
  realize_ppt

private theorem stepPoly_mulSub_arm {In Out NetQ NetR : Type}
    {M : Protocol 2 In Out NetQ NetR} {p : WordPort (Fin 2 × In) (Option Out)}
    {bPort : WordPort NetQ NetR}
    (d : PPTCertificate (fun κ C => corruptRouter C (M κ C)) WordInterface.empty
      (WordInterface.protocol p (WordPort.sum p bPort)))
    {a b : ℕ} (ha : a ≤ 192) (hb : b ≤ 192)
    (hd : ∀ (pt : PPTParam 2) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty pt.replyBound
        (((corruptRouter pt.corrupted (M pt.secParam pt.corrupted)).handle q).run s)) →
      ((WordInterface.protocol p (WordPort.sum p bPort)).reply q y.1).length ≤
        ((d.codec pt.secParam pt.corrupted).enc s).length +
          a * ((WordInterface.protocol p (WordPort.sum p bPort)).request q).length + b ∧
      ((d.codec pt.secParam pt.corrupted).enc y.2).length ≤
        ((d.codec pt.secParam pt.corrupted).enc s).length +
          a * ((WordInterface.protocol p (WordPort.sum p bPort)).request q).length + b) :
    StepPolyBounded d 192 1 := by
  intro pt q s y hy
  obtain ⟨hr, hs⟩ := hd pt q s y hy
  have hmul := Nat.mul_le_mul_right
    ((WordInterface.protocol p (WordPort.sum p bPort)).request q).length ha
  rw [Nat.pow_one]
  exact ⟨by omega, by omega⟩

private theorem stepPoly_mulSub {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (certs : (j : Fin 2) → PPTCertificate
        (fun κ C => corruptRouter C (hComMulWordIdealSubs cap j κ C))
        WordInterface.empty
        (WordInterface.exec (hcomMulSubPartyPort j) (hcomMulSubRoutedNetPort j))),
      ∀ j : Fin 2, StepPolyBounded (certs j) 192 1 := by
  obtain ⟨d0, hd0⟩ := fHComAndWord_exists_linear_cert (computable_mulExtCap hcap)
  obtain ⟨d1, hd1⟩ := fMulOTWord_exists_linear_cert (computable_mulOTLen_unary .id')
  let d0' : PPTCertificate (fun κ C => corruptRouter C (hComMulWordIdealSubs cap 0 κ C))
      WordInterface.empty
      (WordInterface.exec (hcomMulSubPartyPort 0) (hcomMulSubRoutedNetPort 0)) := d0
  let d1' : PPTCertificate (fun κ C => corruptRouter C (hComMulWordIdealSubs cap 1 κ C))
      WordInterface.empty
      (WordInterface.exec (hcomMulSubPartyPort 1) (hcomMulSubRoutedNetPort 1)) := d1
  refine ⟨fun j => match j with | ⟨0, _⟩ => d0' | ⟨1, _⟩ => d1', fun j => ?_⟩
  fin_cases j
  · exact stepPoly_mulSub_arm d0 (by omega) (by omega) hd0
  · exact stepPoly_mulSub_arm d1 (by omega) (by omega) hd1

/-- In the composed two-party word-port UC model over
`(hcomMulPartyPort, HComMulSimWord.hcomMulCompNetPort)`, `hComMulWordProtocol cap` is uniform
strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem hComMulWordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hComMulWordProtocol cap).IsPPT hcomMulPartyPort hcomMulCompNetPort := by
  obtain ⟨certs, hspb⟩ := stepPoly_mulSub hcap
  refine (StepPolyBounded.parFinDep hspb).isPPT_comp
    ((hComMulHybridWordCert hcap).hetMultiHybridWrap hcomMulSubRoutedNetPort)
    (fun p b w => by
      rw [PPTCertificate.hetMultiHybridWrap_growth, PPTCertificate.hetMultiHybridWrap_growth]
      exact Nat.le_refl _)
    (hComMulCompBudget cap) (computable_hComMulCompBudget hcap)
    fun p req s => ?_
  refine isCostBounded_pkgMultiHybridWrap_handle hcomMulPartyPort hcomMulSubPartyPort
    hcomMulSubRoutedNetPort (fun j r => ⟨j, r⟩) hcomMulCompNetPort
    (hComMulHybridWord cap p.secParam p.corrupted) (hComMulCompBudget cap p req.2) req s ?_ ?_ ?_
  · intro _
    have hlen : (hcomMulPartyPort.query ((WordPort.finDecoder 2).decode (undelimit req.2),
        hcomMulIn.queryDecoder.decode (dropDelimited req.2))).length =
        (hcomMulPartyPort.query (hcomMulPartyPort.queryDecoder.decode req.2)).length := rfl
    refine (cb_partyHandle (cap p.secParam) p.corrupted _ _ s).mono ?_
    dsimp only [hComMulCompBudget]
    rw [hlen]
    omega
  · intro nq _ _
    refine (isCostBounded_of_mulStepOK (mulStepOK_netHandle (cap p.secParam) p.secParam
      p.corrupted nq s)).mono ?_
    dsimp only [hComMulCompBudget, mulPerQueryCost, mulExtCap, mBits]
    omega
  · intro j sq _ hdec
    have hsub : ((hcomMulSubRoutedNetPort j).query sq).length ≤
        (hcomMulCompNetPort.query (.sub j sq)).length := by
      change _ ≤ (true :: encProd (encFinite (Fin 2)) encBits
        (j, (hcomMulSubRoutedNetPort j).query sq)).length
      enc_len
    dsimp only [hComMulCompBudget]
    rw [hdec]
    omega

/-! ### Checked non-vacuity and concrete capacity witnesses -/

private example :
    let cap : ℕ → ℕ := fun _ => 4
    (hComMulHybridWord cap).IsPPT hcomMulPartyPort mulNetPort hcomMulSubPartyPort ∧
      (hComMulWordProtocol cap).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      ∀ j : Fin 2, (hComMulWordIdealSubs cap j).IsPPT
        (hcomMulSubPartyPort j) (hcomMulSubBackPort j) := by
  have hcap : ComputableInPolyTime (fun _ : ℕ => 4) encUnary encNat := .const 4
  exact ⟨hComMulHybridWord_isPPT hcap, hComMulWordProtocol_isPPT hcap,
    hComMulWordIdealSubs_isPPT hcap⟩

private example :
    let cap : ℕ → ℕ := fun κ => κ + 1
    (hComMulHybridWord cap).IsPPT hcomMulPartyPort mulNetPort hcomMulSubPartyPort ∧
      (hComMulWordProtocol cap).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      ∀ j : Fin 2, (hComMulWordIdealSubs cap j).IsPPT
        (hcomMulSubPartyPort j) (hcomMulSubBackPort j) := by
  have hcap : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encNat := by realize_ppt
  exact ⟨hComMulHybridWord_isPPT hcap, hComMulWordProtocol_isPPT hcap,
    hComMulWordIdealSubs_isPPT hcap⟩

end Cslib.Crypto.Protocols.UC

end

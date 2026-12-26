/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.OTCommitment
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.World
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.LinearSolve
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.WordRealize
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
meta import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core

/-!
# Tests for OT commitment binding, extraction, equivocation, opening, and sender-program growth

Concrete boundary, sharpness, and counterexample witnesses for:
1. `Accepts`, `doubleOpens`, and `bindingGame` (`k = 0` succeeds with prob `1`; `k = 1` attains
   `1/2`; `mixedSender` at `k = 2` has extraction error `1/2` vs double-opening `1/4`).
2. `extractPairs` (empty, tied, strict majority) and `equivocate` / `equivocatePairs` (duplicated
   slots, honest answer/opening correlation, wrong-parity rejection).
3. `openPairs` rejection across all malformed length, parity, and selected-bit directions.
4. `senderIdeal` / `receiverIdeal` world transitions including zero-round release and withholding.
5. `SenderProgram.PolyTime` state-growth counterexample (`doubling` / `doubling_excluded`):
   polytime individual callbacks can still cause exponential state growth under iteration, showing
   why the per-step additive state-growth hypothesis cannot be dropped.
6. `HCom.LinearSolve` (`gf2Consistent`, `gf2ConsistentBitString`, `sampleGF2Affine`) and word-state
   simulator `hComSim0Word` boundary `#guard` witnesses, `strictMajorityWord`/`linVecWord`
   checks, and `RealizesWithin` realization of `fHComWord`.
7. Computational emulation of `fHComWord` by `hComProtocol0Word`: the three strict-PPT certificates
   (hybrid protocol, ideal functionality, and simulator) and the emulation theorems at one capacity,
   zero error unless exactly the committer is corrupted, honest-run completeness, and an environment
   that reads its auxiliary input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OTCommitment

open Cslib.Probability Cslib.Crypto.Protocols.MPC OTCommitment Cslib.Crypto.Protocols.Commitment
open scoped ENNReal

/-! ### 1. Acceptance, double-opening sharpness, and extraction gap -/

example : Accepts (fun _ : Fin 2 => true) (fun _ => true) true
    (opening true (fun _ => false)) := by
  intro i
  simp [opening]

example : ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
    (opening true (fun _ => false)) ∧
    ¬ Accepts (fun _ : Fin 1 => true) (fun _ => false) true
      (opening false (fun _ => false)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h 0).2
    simp [opening] at this
  · have := (h 0).1
    simp [opening] at this

private noncomputable def zeroSender : Sender Unit where
  choose _ _ := pure (fun _ => false, ())
  receive _ _ := ()

private def twoOpenings (k : ℕ) : Option (Opening k × Opening k) :=
  some (opening false (fun _ => false), opening true (fun _ => false))

example : doubleOpens (fun _ : Fin 1 => false) (fun _ => false) (twoOpenings 1) = true ∧
    doubleOpens (fun _ : Fin 1 => true) (fun _ => false) (twoOpenings 1) = false := by
  simp [doubleOpens, twoOpenings, Accepts, opening]

-- With `k = 0` calls the attack succeeds with prob 1; with `k = 1` it attains `1/2`.
example : bindingGame zeroSender 0 (pure ()) (fun _ => pure (twoOpenings 0)) true = 1 ∧
    bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) true = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨by simp [bindingGame, senderRun, twoOpenings, doubleOpens, Accepts,
    PMF.bind_const, PMF.pure_apply], ?_⟩
  have hgame : bindingGame zeroSender 1 (pure ()) (fun _ => pure (twoOpenings 1)) =
      (PMF.uniformOfFintype (Fin 1 → Bool)).map (fun c => !(c 0)) := by
    simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
      senderRun, zeroSender, transfer_eq, PMF.map]
    congr 1 with c : 1
    cases h : c 0 <;>
      simp [doubleOpens, twoOpenings, Accepts, opening, Fin.forall_fin_one, Fin.cons, h]
    rfl
  rw [hgame, PMF.uniformOfFintype_map_apply]
  have hc : Nat.card {c : Fin 1 → Bool // (!(c 0)) = true} = 1 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hc]
  simp

private noncomputable def mixedSender : Sender Unit where
  choose remaining _ := pure (table (remaining == 0) false, ())
  receive _ _ := ()

private def claimOne (k : ℕ) : Option (Bool × Opening k) :=
  some (true, opening true (fun _ => false))

-- At `k = 2`, `mixedSender` opens to `true` in the real world with prob `1/2`, double-opens with
-- prob `1/4`, and always aborts under the tie-false ideal extractor (`k = 0` also separates them).
example : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ()))
      (some true, (), ()) = (2 : ℝ≥0∞)⁻¹ ∧
    (senderIdeal mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) .idle).map Prod.fst =
      pure (Phased.Observation.receipt, Phased.Observation.aborted, (), ()) ∧
    bindingGame mixedSender 2 (pure ())
      (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) true =
      (2 : ℝ≥0∞)⁻¹ ^ 2 ∧
    realOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (some true, (), ()) ∧
    simulatedOpening mixedSender 0 (pure ()) (fun _ => pure (claimOne 0, ())) =
      pure (none, (), ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hr : realOpening mixedSender 2 (pure ()) (fun _ => pure (claimOne 2, ())) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map
          (fun c => (if c 0 then none else some true, (), ())) := by
      simp only [realOpening, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [openResult, claimOne, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [hr, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool //
        (if c 0 then none else some true, (), ()) = (some true, (), ())} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat,
      Nat.reducePow]
    rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4,
      ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_inv (by norm_num)]
    norm_num
  · rw [senderIdeal_run]
    let ts : Fin 2 → Fin 4 → Bool :=
      Fin.cons (table false false) (Fin.cons (table true false) Fin.elim0)
    have ht : senderTables mixedSender 2 () = pure (ts, ()) := by
      simp only [senderTables_succ, senderTables_zero, mixedSender, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
      rfl
    have he : extract ts = false := by decide
    have hresult (c : Fin 2 → Bool) : openResult c
        (fun i => ts i (boolPairToFin4 (false, c i))) (claimOne 2) ≠ some false := by
      simp only [openResult, claimOne]
      split <;> simp
    simp [simulatedOpening, ht, he, hresult, PMF.bind_const]
  · have he : bindingGame mixedSender 2 (pure ())
        (fun _ => pure (some (opening false (fun _ => false), opening true (fun _ => false)))) =
        (PMF.uniformOfFintype (Fin 2 → Bool)).map (fun c => (!(c 0)) && (!(c 1))) := by
      simp only [bindingGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        senderRun, mixedSender, transfer_eq, PMF.map]
      congr 1 with c : 1
      cases h₀ : c 0 <;> cases h₁ : c 1 <;>
        simp [doubleOpens, Accepts, opening, table, Fin.forall_fin_two,
          Fin.cons, Fin.tail, h₀, h₁, fin4ToBoolPair_boolPairToFin4] <;> rfl
    rw [he, PMF.uniformOfFintype_map_apply]
    have hc : Nat.card {c : Fin 2 → Bool // ((!(c 0)) && (!(c 1))) = true} = 1 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hc]
    norm_num [← ENNReal.inv_pow]
  · simp [realOpening, senderRun, openResult, claimOne, Accepts, PMF.bind_const]
  · have he : extract (k := 0) Fin.elim0 = false := by decide
    simp [simulatedOpening, senderTables_zero, he, openResult, claimOne, Accepts, PMF.bind_const]

/-! ### 2. `extractPairs`, `equivocatePairs`, and `openPairs` malformed-length checks -/

example : extractPairs [] = false ∧
    extractPairs [(false, false), (false, true)] = false ∧
    extractPairs [(false, false), (false, true), (true, false)] = true ∧
    equivocatePairs true [(3, false), (2, false)] = [(true, false), (false, true)] ∧
    openPairs [false, true] [true, true] (some (true, [(true, false), (false, true)])) =
      some true ∧
    openPairs [false] [false] (some (true, [(false, false)])) = none ∧
    openPairs [true] [false] (some (true, [(false, true)])) = none ∧
    openPairs [] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false, false] [false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false, false] (some (false, [(false, false)])) = none ∧
    openPairs [false] [false] (some (false, [])) = none ∧
    openPairs [false] [false] (some (false, [(false, false), (false, false)])) = none := by decide

/-! ### 3. Honest answer/opening correlation and zero-round ideal-world transitions -/

private noncomputable def fixedReceiver (j : Fin 4) : Receiver Unit where
  choose _ _ := pure (j, ())
  receive _ _ := pure ()

example (j : Fin 4) :
    ((receiverIdeal (fixedReceiver j) true 1 () (fun _ _ => pure (true, ()))
      (fun τ _ _ observed pairs => pure
        (observed, (τ 0).2, pairs.map (fun o => o 0 (fin4ToBoolPair j).2))) .idle).map
      Prod.fst).map (fun (_, _, _, _, _, out) => out) =
        (PMF.uniformOfFintype Bool).map (fun r =>
          (Phased.Observation.opened true, table true r j, some (table true r j))) := by
  rw [receiverIdeal_eq_real]
  simp only [receiverReal, receiverCommit_zero, receiverCommit_succ, fixedReceiver, transfer_eq,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    ↓reduceIte, PMF.map, PMF.bind_bind, Function.comp_def]
  apply congrArg ((PMF.uniformOfFintype Bool).bind)
  funext r
  fin_cases j <;> cases r <;> rfl

example (b : Bool) :
    ((receiverIdeal (fixedReceiver 3) b 0 () (fun _ _ => pure (true, ()))
      (fun _ _ _ observed _ => pure observed) .idle).map Prod.fst).map
        (fun (_, observed, _, _, _, out) => (observed, out)) = pure (.opened b, .opened b) ∧
    ((receiverIdeal (fixedReceiver 2) b 0 () (fun _ _ => pure (false, true))
      (fun _ _ later observed pairs => pure (later, observed, pairs.isSome)) .idle).map
      Prod.fst).map (fun (_, observed, _, _, _, out) => (observed, out)) =
        pure (.aborted, true, .aborted, false) := by
  rw [receiverIdeal_eq_real, receiverIdeal_eq_real]
  simp [receiverReal, receiverCommit_zero]

/-! ### 4. Per-step additive state-growth counterexample for `SenderProgram.PolyTime` -/

section SenderProgramGrowthCounterexample

open Cslib Turing.MultiTapeTM

-- Efficient individual callbacks can still yield exponential state growth under iteration.
private def doubling (st : List Bool) (_ : Unit) : List Bool := st ++ st

example : ComputableInPolyTime (fun st => doubling st ()) encBits encBits := by
  unfold doubling
  fun_prop

private noncomputable def keepState (_ : ℕ) (st : List Bool) :
    ProbComp ((Fin 4 → Bool) × List Bool) := pure (table false false, st)

example : IsPPTOn (encProd encUnary encBits)
    (encProd (encFinEnum (Fin 4 → Bool)) encBits) (fun p => keepState p.1 p.2) := by
  unfold keepState
  ppt

private theorem doubling_excluded : ¬ ∃ growth : ℕ,
    ∀ k st t middle, (t, middle) ∈ (ProbComp.eval (keepState k st)).support →
      (encBits (doubling middle ())).length ≤ (encBits st).length + growth := by
  rintro ⟨growth, h⟩
  have hg := h 0 (List.replicate (growth + 1) false) (table false false)
    (List.replicate (growth + 1) false) (by simp [keepState])
  simp only [doubling, encBits_apply, List.length_append, List.length_replicate] at hg
  omega

end SenderProgramGrowthCounterexample

section HComLinearSolve

open Cslib Cslib.Crypto.Protocols.UC.HCom Cslib.BitString Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC (encGF2AffineEqs)

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, false], false)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 2 eqs = false ∧ ¬ (linSol 2 eqs).Nonempty ∧
      ProbComp.eval (sampleGF2Affine 2 wEqs) = PMF.pure none := by
  intro eqs wEqs
  have hnot : ¬ (linSol 2 eqs).Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_linSol_iff] at hx
    have h1 := hx _ (List.mem_cons_self ..)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact Bool.false_ne_true (h2.symm.trans h1)
  have heq : (wEqs.map fun p => (ofList 2 p.1, p.2)) = eqs := by decide
  refine ⟨Bool.eq_false_iff.mpr (mt (gf2ConsistentBitString_eq_true_iff 2 eqs).mp hnot), hnot, ?_⟩
  exact eval_sampleGF2Affine_eq_pure_none (heq ▸ Finset.not_nonempty_iff_eq_empty.mp hnot)

example :
    let eqs : List (BitString 2 × Bool) :=
      [(ofList 2 [true, false], true), (ofList 2 [true, true], false)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 2 eqs = true ∧ (linSol 2 eqs).card = 1 ∧
      ofList 2 [true, true] ∈ linSol 2 eqs ∧
      ∃ hne : (linSol 2 eqs).Nonempty,
        ProbComp.eval (sampleGF2Affine 2 wEqs) =
          (Cslib.Probability.PMF.uniformOfFinset (linSol 2 eqs) hne).map
            fun x => some (List.ofFn x) := by
  intro eqs wEqs
  have hmem : ofList 2 [true, true] ∈ linSol 2 eqs := by decide
  have heq : (wEqs.map fun p => (ofList 2 p.1, p.2)) = eqs := by decide
  have hne : (linSol 2 (wEqs.map fun p => (ofList 2 p.1, p.2))).Nonempty :=
    ⟨ofList 2 [true, true], heq ▸ hmem⟩
  refine ⟨(gf2ConsistentBitString_eq_true_iff 2 eqs).mpr (heq ▸ hne), by decide, hmem,
    heq ▸ hne, ?_⟩
  rw [eval_sampleGF2Affine_of_nonempty hne]
  congr 2

example :
    let eqs : List (BitString 3 × Bool) := [(ofList 3 [true, false, true], true)]
    let wEqs := eqs.map fun p => (List.ofFn p.1, p.2)
    gf2ConsistentBitString 3 eqs = true ∧ (linSol 3 eqs).card = 4 ∧
      ofList 3 [false, true, true] ∈ linSol 3 eqs ∧
      ProbComp.eval (sampleGF2Affine 3 wEqs) (some [false, true, true]) = (4 : ℝ≥0∞)⁻¹ := by
  intro eqs wEqs
  have hmem : ofList 3 [false, true, true] ∈ linSol 3 eqs := by decide
  have heq : (wEqs.map fun p => (ofList 3 p.1, p.2)) = eqs := by decide
  have hne : (linSol 3 (wEqs.map fun p => (ofList 3 p.1, p.2))).Nonempty :=
    ⟨ofList 3 [false, true, true], heq ▸ hmem⟩
  have hcard : (linSol 3 eqs).card = 4 := by decide
  refine ⟨(gf2ConsistentBitString_eq_true_iff 3 eqs).mpr (heq ▸ hne), hcard, hmem, ?_⟩
  rw [eval_sampleGF2Affine_of_nonempty hne, PMF.map_apply,
    tsum_eq_single (ofList 3 [false, true, true])]
  · have hof : some [false, true, true] = some (List.ofFn (ofList 3 [false, true, true])) :=
      congrArg some (ofFn_ofList (by simp)).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hof), Cslib.Probability.PMF.uniformOfFinset_apply, heq,
      ite_eq_left_of_eq_true _ _ (eq_true hmem), hcard]
    norm_num
  · intro x hx
    rw [ite_eq_right_of_eq_false]
    apply eq_false
    intro h
    apply hx
    have hof : List.ofFn x = [false, true, true] := Option.some.inj h.symm
    rw [← hof, ofList_ofFn]

example :
    let enc := encProd encUnary encGF2AffineEqs
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Consistent p.1 p.2)
      enc encBool ∧
    IsPPTOn enc (encSilentOption encBits)
      (fun p : ℕ × List (List Bool × Bool) => sampleGF2Affine p.1 p.2) := by
  intro enc
  refine ⟨?_, ?_⟩
  · fun_prop
  · ppt

end HComLinearSolve

/-! ### 5. Word-state simulator `hComSim0Word` -/

section HComSimWord

set_option linter.hashCommand false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom
open scoped NNReal

/-- Run a probabilistic program with every coin equal to zero. -/
meta def runZero {α : Type} (p : ProbComp α) : α :=
  OracleComp.interpret (m := Id) (fun n => (0 : Fin (n + 1))) p

/-- State of a corrupted verifier's OT session `0` at choice bit `δ`, after slot `0` with masked bit
`true` has been opened to `v` with tag bit `t` in that session. -/
meta def opened (δ v t : Bool) : HComSimWordState :=
  { committerSetup := true
    sub := { choice := [(0, δ)] }
    sentD := [(0, true)]
    openEqs := [(0, ⟨[true], v, t⟩)] }

/-- The delivered main bit of session `0` with zero coins. -/
meta def deliveredMain (s : HComSimWordState) : Option (List Bool) :=
  ((runZero (s.subCorruptVerifier 1 1 0 (.inr .deliver))).2.delQ.lookup 0).map fun q => q.main

-- The recorded opening determines the delivered bit: `Q[0] = t ⊕ (δ ∧ (d ⊕ v))`.
#guard [false, true].all fun δ => [false, true].all fun v => [false, true].all fun t =>
  deliveredMain (opened δ v t) == some [t ^^ (δ && (true ^^ v))]

-- An unconstrained session is delivered from the coins, a session outside `{0, …, 4κ - 1}` or
-- without a choice bit is not delivered.
#guard deliveredMain { opened true true true with openEqs := [] } == some [false]
#guard deliveredMain { opened true true true with sub := {} } == none
#guard (runZero ((opened true true true).subCorruptVerifier 1 1 4 (.inr .deliver))).2 ==
  opened true true true

-- Contradictory constraints cannot arise from `openTagLoopWord`; the sampler still answers.
#guard deliveredMain { opened false true true with
  openEqs := [(0, ⟨[true], true, true⟩), (0, ⟨[true], true, false⟩)] } == some []

-- Opening the same slot again repeats the recorded tag bit in session `0` and draws the others.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, true)] [] [(0, ⟨[true], true, true⟩)]
  4)).1 == [(3, false), (2, false), (1, false), (0, true)]

-- After delivery the tag bit is determined by the delivered output.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, false)] [(0, ⟨true, [true], [false]⟩)] []
  1)).1 == [(0, false)]

-- The codec restores a state in which every kind of field is populated.
#guard
  let s := { opened true false true with
    setupResp := some ([[true]], ([false], [[true, false]]))
    sentOpen := [([0, 2], (true, [false]))]
    delQ := [(1, ⟨true, [true], [false]⟩)]
    chalEs := some [[true]], recvD := [(3, false)], recvOpen := [([3], true)], aborted := true
    deltaKnown := [true, false], deltaVals := [false], extractedU := some [true] }
  hComSimWordStateDecoder.decode (encHComSimWordState s) == s

-- The strict majority needs more than half of the entries.
example :
    strictMajorityWord [[true], [false], [true]] = some [true] ∧
      strictMajorityWord [[true], [false]] = none ∧ strictMajorityWord [] = none := by
  decide

-- Slots outside the capacity and repeated slots cancel in the indicator word.
example : linVecWord 3 [0, 2, 5, 2] = [true, false, false] := by
  decide

-- `startCommitterSetup` fills exactly the `4κ` sessions, keeps existing messages, and is inert
-- when committer `0` is corrupted.
example :
    let s : HComSimWordState := { sub := { msgs := [(1, ([true, true], [false, false]))] } }
    let s' := (s.netStartCommitterSetup 1 1 ∅).2
    (s'.sub.toSub 2 0).ot.senderMsgs = some ⟨[false, false], [false, false]⟩ ∧
      (s'.sub.toSub 2 1).ot.senderMsgs = some ⟨[true, true], [false, false]⟩ ∧
      (s'.sub.toSub 2 4).ot.senderMsgs = none ∧
      (s.netStartCommitterSetup 1 1 {0}).2 = s :=
  ⟨rfl, rfl, rfl, rfl⟩

-- The interpretation reads the head entry of a duplicated key and pads short bit strings.
example :
    let s : HComSimWordState :=
      { sentD := [(0, true), (0, false)], deltaKnown := [false, true], extractedU := some [true] }
    (s.toSimState 2 1).sentD 0 = some true ∧ (s.toSimState 2 1).sentD 1 = none ∧
      (s.toSimState 2 1).deltaKnown = {1} ∧
      (s.toSimState 2 1).extractedU = some ![true, false] := by
  decide

/-- The word-state simulator compiles for a computable capacity schedule. -/
def sim : HComSim := hComSim0Word fun κ => κ + 1

-- `hComSim0Word` is a simulator for the word-state functionality, with the concrete error
-- `(κ + 1) · 2⁻ᵏ` and the call budget of `hComSim0`.
example (cap : ℕ → ℕ) :
    RealizesWithin (hComProtocol0 cap) (fHComWord 0 cap) (compSimPoly (4 * Polynomial.X + 3))
      (fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComSim0Word cap, hComSim0Word_polyBounded cap, fun C Z _ _ κ z => by
      rw [advantage, eval_exec_fHComWord_hComSim0Word_eq]
      exact advantage_hCom0_dummy_le cap C Z κ z⟩

end HComSimWord

/-! ### 7. Computational emulation of `fHComWord` by `hComProtocol0Word` -/

section HComWordRealize

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom Turing.MultiTapeTM
open scoped NNReal

/-- A capacity schedule other than the identity. -/
private def cap (κ : ℕ) : ℕ := 2 * κ + 3

private theorem computable_cap : ComputableInPolyTime cap encUnary encUnary := by
  unfold cap
  realize_ppt

-- The certificates of the hybrid protocol, the ideal functionality, and the simulator, and the
-- emulation theorems share their ports and their capacity hypothesis.
example {Q R : Type} (control : WordPort Q R) :
    (hComHybrid0Word cap).IsPPT Decoder.nat hcomPartyPort hComNetPort fotFixedLenPartyPort ∧
      (fHComWord 0 cap).IsPPT hcomPartyPort hcomBackPort ∧
      (hComSim0Word cap).IsPPT (hComTarget Q R).network (hComSource control).network ∧
      Computational.ConcreteEmulates (hComRuntimeSource control) (hComRuntimeTarget control)
        (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol (fun _ b => b)
        (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) ∧
      Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
        (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol ∧
      Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
        (hComProtocol0Word cap) (fHCom 0 cap).toProtocol :=
  ⟨hComHybrid0Word_isPPT computable_cap,
    fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp computable_cap),
    hComSim0Word_isPPT computable_cap, hComWord_concreteEmulates computable_cap control,
    hComWord_emulatesOn_fHComWord_admissible computable_cap control,
    hComWord_emulatesOn_admissible computable_cap control⟩

-- The simulation has zero error unless exactly the committer is corrupted.
example {C : Finset (Fin 2)} (hC : C ≠ {0})
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0Word cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z κ z).eval := by
  rw [eval_exec_hComProtocol0Word_eq, eval_exec_fHComWord_hComSim0Word_eq]
  exact eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (by decide +revert) Z κ z

-- For a corrupted committer and any adversary the error is below `1 / 64` at `κ = 10`.
example {Q R : Type} (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (Z : Environment 2 HComInput HComOutput Q R) (z : List Bool) :
    advantage (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol A
      (compSim (hComSim0Word cap) A) {0} Z 10 z < (64 : ℝ≥0)⁻¹ :=
  (advantage_hComProtocol0Word_compSim_le cap A {0} Z 10 z).trans_lt (by norm_num)

-- The protocol is not vacuous: an honest run commits slots `0` and `4` and opens their XOR.
example (b₀ b₁ : Bool) (z : List Bool) :
    (exec (hComProtocol0Word cap) (dummyAdversary 2 _ _) ∅ (hCom0HonestEnv 0 4 b₀ b₁) 1 z).eval =
      PMF.pure true := by
  rw [eval_exec_hComProtocol0Word_eq]
  exact eval_exec_hCom0HonestEnv cap b₀ b₁ 1 z (by decide) (by decide) (by decide)

-- The dummy adversary is admitted, and both asymptotic witnesses apply to a strict-PPT environment
-- that reads its auxiliary input, for every corruption set.
example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR)
    let Z : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR) := fun _ z => pure (z.headD false)
    Computational.Close (exec (hComProtocol0Word cap) D C Z)
        (exec (fHComWord 0 cap).toProtocol (hComSim0Word cap) C Z) ∧
      Computational.Close (exec (hComProtocol0Word cap) D C Z)
        (exec (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) D) C Z) := by
  intro D Z
  have hZ : Z.IsPPT hcomPartyPort hComRealNetPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  exact ⟨(hComWordDummyWitness computable_cap).close C Z ⟨hZ, trivial⟩,
    (hComWordWitness computable_cap hComRealNetPort hComSource_eligible_dummy).close C Z
      ⟨hZ, trivial⟩⟩

end HComWordRealize

end CslibFrontierTests.Crypto.OTCommitment

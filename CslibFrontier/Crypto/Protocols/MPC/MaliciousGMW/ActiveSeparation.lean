/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.UniformRelabel

/-!
# Active Separation, Mandatory `F_CT` Counterexample, and `SharedMul` Instantiations

This module instantiates the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid compiler step
(`CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW`) on `twoPartyMulProtocol` and
`multiPartyMulProtocol`, and proves two negative separations demonstrating why uncompiled and
coin-tossing-free protocols fail malicious security (compare
`CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation` for the UC-model
2-party AND active-OT-table-flip break):

## Main definitions

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.twoPartyAndFunctionality`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.twoPartyAndOptFunctionality`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.twoPartyAndProtocol`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.twoPartyAndSim`: concrete 2-party Boolean AND
  protocol in the `ot14Spec`-hybrid model built directly on `twoPartyMulProtocol`'s coin sampler
  and OT multiplication step.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.otFlipAdversary`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.biasedCoinAdversary`: concrete active adversaries
  witnessing the uncompiled OT-flip attack and the `F_CT`-omission coin-fixing attack.

## Main results

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_twoPartyMul_malicious_secure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_multiPartyMul_malicious_secure`: idealized
  `(F_CT, F_Com, F_ZK^Ω)`-hybrid malicious-with-abort security for `twoPartyMulProtocol` and
  `multiPartyMulProtocol m` (assuming `Ω` authenticates `sharedMulWorld 2` outputs to `F_ZK^Ω`
  as modeled in `HybridModel.lean`).
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.perfectSemiHonestPrivate_twoPartyAnd`: exact
  semi-honest privacy of `twoPartyAndProtocol`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.uncompiled_twoPartyAnd_advantage_eq_one`: without the
  compiler, `otFlipAdversary` achieves distinguishing advantage `1` against every `AbortSimulator`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.noCT_breaks_twoPartyMul`: without `F_CT`,
  `biasedCoinAdversary` achieves distinguishing advantage at least `1 / 2` against every
  `AbortSimulator`.

## Scope

* All positive security theorems here live in the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid model
  of `CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.HybridModel` rather than plain-model or
  OT-hybrid GMW87 (`#1212`).

## References

* O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), Chapter 7, doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Probability
open scoped ENNReal NNReal

/-! ### Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid Instantiations on `SharedMul` -/

/-- Lifted `OptFunctionality` for 2-party shared multiplication with default refusal
`(false, false)`. -/
@[expose] noncomputable def twoPartyMulOptFunctionality :
    OptFunctionality (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool) :=
  OptFunctionality.ofTotalFunctionality (fun _ => (false, false)) (sharedMulFunctionality 2)

/-- Exact idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid malicious-with-abort security of
`twoPartyMulProtocol` in `ot14World` for `sharedMulFunctionality 2` (background: [Goldreich2004],
Chapter 7). -/
theorem idealHybrid_twoPartyMul_malicious_secure :
    PerfectMaliciousSecure .withAbort 2 (idealHybridRealModel twoPartyMulProtocol ot14World)
      twoPartyMulOptFunctionality :=
  idealHybrid_perfectMaliciousSecure twoPartyMulProtocol ot14World (sharedMulFunctionality 2)
    _ (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyMulSim
    (fun I _ => perfectSemiHonestPrivate_twoPartyMul I)

/-- Exact idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid malicious-with-abort security of
`multiPartyMulProtocol m` in `sharedMulWorld 2` for `sharedMulFunctionality m` (background:
[Goldreich2004], Chapter 7; assumes `sharedMulWorld 2` authenticates its outputs to `F_ZK^Ω` as
modeled in `HybridModel.lean`). -/
theorem idealHybrid_multiPartyMul_malicious_secure (m : ℕ) [NeZero m] :
    PerfectMaliciousSecure .withAbort m
      (idealHybridRealModel (multiPartyMulProtocol m) (sharedMulWorld 2))
      (OptFunctionality.ofTotalFunctionality (fun _ => (false, false))
        (sharedMulFunctionality m)) :=
  idealHybrid_perfectMaliciousSecure (multiPartyMulProtocol m) (sharedMulWorld 2)
    (sharedMulFunctionality m) _ (optAgreesOnSome_ofTotalFunctionality _ _)
    (multiPartyMulSim m) (fun I _ => perfectSemiHonestPrivate_multiPartyMul m I)

/-! ### Concrete 2-Party AND Protocol Built on `twoPartyMulProtocol` -/

/-- Ideal 2-party Boolean conjunction functionality delivering `x 0 && x 1` to both parties. -/
@[expose] def twoPartyAndFunctionality :
    Functionality 2 (fun _ => Bool) (fun _ => Bool) :=
  Functionality.ofDeterministic (fun x _ => x 0 && x 1)

/-- Lifted `OptFunctionality` for 2-party AND with default refusal input `false`. -/
@[expose] noncomputable def twoPartyAndOptFunctionality :
    OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofTotalFunctionality (fun _ => false) twoPartyAndFunctionality

/-- Schedule for `twoPartyAndProtocol`: one `ot14Spec` multiplication round followed by
share-opening messages `0 → 1` and `1 → 0`. -/
abbrev twoPartyAndSchedule : Schedule 2 ot14Spec :=
  [.oracle () (Function.Embedding.refl (Fin 2)),
   .message 0 1 Bool,
   .message 1 0 Bool]

/-- Map each party's input bit into a 2-party multiplication pair for `twoPartyAndProtocol`. -/
@[expose] def andToMulPair (i : Fin 2) (b : Bool) : Bool × Bool :=
  Fin.cases (b, false) (fun _ => (false, b)) i

/-- `ot14Spec` query builder for `twoPartyAndProtocol`. -/
@[expose] def twoPartyAndQuery (s : Fin (ot14Spec.arity ()))
    (st : Bool × Fin.cases Bool (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    ot14Spec.Query () s :=
  let (x, c) := st
  twoPartyMulQuery s (andToMulPair s x, c)

/-- Share-opening message sent from party `0` to party `1` in `twoPartyAndProtocol`. -/
@[expose] def twoPartyAndSend0
    (st : (Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) (0 : Fin 2)) ×
      (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received 0) : Bool :=
  let ((_, c₀), _) := st
  c₀

/-- Share-opening message sent from party `1` to party `0` in `twoPartyAndProtocol`. -/
@[expose] def twoPartyAndSend1
    (st : ((Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) (1 : Fin 2)) ×
        (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received 1) ×
      (Round.message (spec := ot14Spec) (0 : Fin 2) (1 : Fin 2) Bool).Received 1) : Bool :=
  let ((_, otRecv), _) := st
  otRecv (1 : Fin 2) rfl

/-- Local output reconstruction for party `i` in `twoPartyAndProtocol`. -/
@[expose] def twoPartyAndOutput (i : Fin 2)
    (st : (((Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) i) ×
        (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received i) ×
      (Round.message (spec := ot14Spec) (0 : Fin 2) (1 : Fin 2) Bool).Received i) ×
      (Round.message (spec := ot14Spec) (1 : Fin 2) (0 : Fin 2) Bool).Received i) : Bool :=
  match i, st with
  | ⟨0, _⟩, ((((_, c₀), _), _), msg10) => xor c₀ (msg10 rfl)
  | ⟨1, _⟩, (((_, otRecv), msg01), _) => xor (msg01 rfl) (otRecv (1 : Fin 2) rfl)

/-- Concrete 2-party AND-gate protocol in the `ot14Spec`-hybrid model built directly on
`twoPartyMulProtocol`'s coin sampler and OT multiplication step plus share reconstruction. -/
@[expose] noncomputable def twoPartyAndProtocol :
    Protocol 2 ot14Spec twoPartyAndSchedule
      (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) (fun _ => Bool) where
  sampleCoins := twoPartyMulSampleCoins
  steps :=
    .oracle twoPartyAndQuery
      (.message twoPartyAndSend0
        (.message twoPartyAndSend1
          (.done twoPartyAndOutput)))

private def twoPartyAndView (i : Fin 2) (xi y c₀ : Bool) :
    PartyView (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) twoPartyAndSchedule i where
  input := xi
  coins := twoPartyMulCoins c₀ i
  received :=
    (twoPartyMulReceived i (xor c₀ y),
     Round.deliverMessage c₀ i,
     Round.deliverMessage (xor c₀ y) i,
     ())

/-- Semi-honest coalition simulator for `twoPartyAndProtocol`. -/
noncomputable def twoPartyAndSim (I : Finset (Fin 2)) :
    CoalitionSimulator twoPartyAndSchedule
      (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) (fun _ => Bool) I :=
  fun xI yI => do
    let c₀ ← ProbComp.uniform Bool
    return fun i => twoPartyAndView i.val (xI i) (yI i) c₀

private theorem twoPartyAnd_residual_eq (a b c₀ : Bool) :
    twoPartyMulResidual (fin4ToBoolPair (boolPairToFin4 (false, b))) (a, false) c₀ =
      xor c₀ (a && b) := by
  rw [fin4ToBoolPair_boolPairToFin4]
  cases a <;> cases b <;> cases c₀ <;> rfl

private theorem evalWith_twoPartyAndProtocol (x : Fin 2 → Bool) :
    twoPartyAndProtocol.evalWith ot14World x =
      (PMF.uniformOfFintype Bool).map fun c₀ =>
        (fun i => twoPartyAndView i (x i) (x 0 && x 1) c₀, fun _ => x 0 && x 1) := by
  rw [Protocol.evalWith_eq, show ProbComp.eval (OracleComp.pi twoPartyAndProtocol.sampleCoins) =
    (PMF.uniformOfFintype Bool).map twoPartyMulCoins from eval_pi_twoPartyMulCoins]
  simp only [pmf_norm, twoPartyAndProtocol, ot14World, Steps.evalWith_oracle,
    Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt]
  refine congrArg (PMF.map · (PMF.uniformOfFintype Bool)) (funext fun c₀ => ?_)
  have hres : ot14Answer (fun s => twoPartyAndQuery s
      (x ((Function.Embedding.refl (Fin 2)) s),
        twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s))) 1 =
      xor c₀ (x 0 && x 1) := by
    change twoPartyMulResidual (fin4ToBoolPair (boolPairToFin4 (false, x 1))) (x 0, false) c₀ = _
    exact twoPartyAnd_residual_eq (x 0) (x 1) c₀
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · refine Round.received_oracle_ext fun s _ => ?_
        fin_cases s <;> first | rfl | contradiction
      · exact Round.received_message_eq_of_ne (by decide) _ _
      · exact Round.received_message_ext fun _ => hres
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · refine Round.received_oracle_ext fun s _ => ?_
        fin_cases s <;> first | contradiction | exact hres
      · exact Round.received_message_ext fun _ => rfl
      · exact Round.received_message_eq_of_ne (by decide) _ _
  · fin_cases i <;>
      · simp only [twoPartyAndOutput, twoPartyAndSend0, twoPartyAndSend1, Round.deliverMessage,
          Round.deliverOracle]
        rw [hres]
        cases c₀ <;> cases (x 0 && x 1) <;> rfl

/-- Exact semi-honest privacy of `twoPartyAndProtocol`. -/
theorem perfectSemiHonestPrivate_twoPartyAnd :
    PerfectSemiHonestPrivate twoPartyAndProtocol ot14World
      twoPartyAndFunctionality twoPartyAndSim := by
  intro I x
  simp only [idealJoint, twoPartyAndFunctionality, Functionality.ofDeterministic, twoPartyAndSim,
    pure_bind, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform, Protocol.realJoint,
    evalWith_twoPartyAndProtocol, PMF.map_comp]
  rfl

/-! ### Active OT-Input-Flipping Attack Against Uncompiled `twoPartyAndProtocol` -/

private def otFlipQuery (c₀ : Bool) (s : Fin (ot14Spec.arity ()))
    (hs : Function.Embedding.refl (Fin 2) s ∈ ({0} : Finset (Fin 2))) :
    Option (ot14Spec.Query () s) :=
  Fin.cases
    (fun _ => some (fun idx => !(twoPartyAndQuery 0 (false, c₀) idx)))
    (fun j hj => absurd hj (by fin_cases j; decide)) s hs

/-- Active OT-input-flipping adversary at `C = {0}` against uncompiled `twoPartyAndProtocol`. -/
noncomputable def otFlipAdversary :
    UncompiledAdversary twoPartyAndProtocol ({0} : Finset (Fin 2)) Unit where
  State := Bool
  init _ rC := PMF.pure (rC ⟨0, by decide⟩)
  strategy :=
    .oracle
      (fun c₀ => PMF.pure (fun _ => true, fun s hs => (otFlipQuery c₀ s hs).map (·, ()), c₀))
      (fun _ => PMF.pure ())
      (fun c₀ _ => PMF.pure c₀)
      (.message
        (fun c₀ => PMF.pure (fun _ => true, fun _ => some (c₀, ()), c₀))
        (fun _ => PMF.pure ())
        (fun c₀ _ => PMF.pure c₀)
        (.message
          (fun c₀ => PMF.pure (fun _ => true, fun h => absurd h.1 (by decide), c₀))
          (fun _ => PMF.pure ())
          (fun c₀ _ => PMF.pure c₀)
          (.done fun _ => PMF.pure (fun _ => true, ()))))

/-- Concrete attack input `(false, false)` for the active 2PC AND separation. -/
@[expose] def andAttackInput : Fin 2 → Bool := fun _ => false

/-- Distinguisher checking whether honest party `1` outputs `some true`. -/
@[expose] noncomputable def andAttackDistinguisher :
    ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit → Game :=
  fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some true))

private theorem uncompiled_otFlip_eval :
    (uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipAdversary andAttackInput).bind andAttackDistinguisher = PMF.pure true := by
  rw [uncompiledRealExec_eq, show ProbComp.eval (OracleComp.pi twoPartyAndProtocol.sampleCoins) =
    (PMF.uniformOfFintype Bool).map twoPartyMulCoins from eval_pi_twoPartyMulCoins,
    PMF.bind_map, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun c₀ _ => ?_).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def]
  rw [show otFlipAdversary.init (({0} : Finset (Fin 2)).restrict andAttackInput)
      (({0} : Finset (Fin 2)).restrict (twoPartyMulCoins c₀)) = PMF.pure c₀ from rfl]
  dsimp only [otFlipAdversary, twoPartyAndProtocol]
  rw [PMF.pure_bind, execSteps_oracle, PMF.pure_bind]
  dsimp only
  simp only [verifyUncompiled_eq]
  split_ifs with hall
  · have hq : (fun s => (resolveGuard (Function.Embedding.refl (Fin 2) s ∈ ({0} : Finset (Fin 2)))
        (twoPartyAndQuery s (andAttackInput (Function.Embedding.refl (Fin 2) s),
          twoPartyMulCoins c₀ (Function.Embedding.refl (Fin 2) s)))
        (fun hs => (otFlipQuery c₀ s hs).map (·, ()))
        (fun _ _ => true)).get (hall.2 s)) =
        Fin.cases (fun idx => !(twoPartyAndQuery 0 (false, c₀) idx))
          (fun _ => twoPartyAndQuery 1 (false, ())) := by
      funext s; fin_cases s <;> rfl
    rw [hq]
    have h01 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ∧ (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by
      decide
    simp only [ot14World, ProbComp.eval_pure, PMF.pure_bind, execSteps_message, execSteps_done,
      PMF.pure_map, verifyUncompiled_eq, allCorruptTrue_eq_true_iff, resolveGuard,
      twoPartyAndSend1, h01, false_and, not_false_eq_true, implies_true, and_true,
      Option.isSome_some, Option.get_some, ↓reduceDIte, ↓reduceIte]
    refine (congrArg (PMF.bind · andAttackDistinguisher) (dite_eq_left ?_)).trans ?_
    · exact ⟨trivial, rfl⟩
    · simp only [PMF.pure_bind, andAttackDistinguisher, twoPartyAndOutput]
      cases c₀ <;> rfl
  · exfalso
    refine hall ⟨by simp, fun s => ?_⟩
    fin_cases s <;> rfl

/-- Under `twoPartyAndOptFunctionality` on `andAttackInput` with coalition `{0}`, every
`AbortSimulator` triggers `andAttackDistinguisher` with probability `0`. -/
theorem ideal_twoPartyAnd_andAttackDistinguisher_eq_pure_false
    (S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit) :
    (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S
      andAttackInput).bind andAttackDistinguisher = PMF.pure false := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun o ho => ?_).trans
    (PMF.bind_const _ _)
  obtain ⟨t'C, hdet⟩ :=
    exists_effectiveInput_of_mem_support_idealWithAbort_deterministic ho
  dsimp only [andAttackDistinguisher]
  by_cases hy : o.honestOut 1 (by decide) = some true
  · have := hdet 1 (by decide) true hy
    simp [andAttackInput] at this
  · simp [hy]

/-- **Active OT-Input-Flipping Separation (`advantage = 1`)**: against uncompiled
`twoPartyAndProtocol`, `otFlipAdversary` achieves exact distinguishing advantage `1` against every
ideal `AbortSimulator`. -/
theorem uncompiled_twoPartyAnd_advantage_eq_one
    (S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit) :
    Game.advantage
      ((uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipAdversary andAttackInput).bind andAttackDistinguisher)
      ((idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput).bind
        andAttackDistinguisher) = 1 := by
  rw [uncompiled_otFlip_eval, ideal_twoPartyAnd_andAttackDistinguisher_eq_pure_false S]
  exact Game.advantage_pure_of_ne (by decide)

/-! ### Mandatory `F_CT` Counterexample: Omitting Coin-Tossing Breaks `twoPartyMulProtocol` -/

/-- Concrete input `((false, false), (false, false))` for the `F_CT`-omission counterexample. -/
@[expose] def mulNoCTInput : Fin 2 → Bool × Bool := fun _ => (false, false)

/-- Active adversary against `twoPartyMulProtocol` omitting `F_CT` (`biasedCoinAdversary`): fixes
party `0`'s coin tape to `false` while passing every `F_ZK^Ω` proof with probability `1`. -/
noncomputable def biasedCoinAdversary :
    ActiveAdversaryNoCT twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State := (i : ({0} : Finset (Fin 2))) →
    (Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val ×
      ((Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val)
  phase12Commit xC :=
    let rC : (i : ({0} : Finset (Fin 2))) → Fin.cases Bool (fun _ => Unit) i.val :=
      fun i => twoPartyMulCoins false i.val
    PMF.pure (fun i => some (xC i), rC, fun i => (xC i, rC i, (xC i, rC i)))
  onAbort _ := PMF.pure ()
  phase3 := honestRoundStrategy twoPartyMulProtocol.steps ({0} : Finset (Fin 2))

/-- Distinguisher checking whether honest party `1` outputs `some false`. -/
@[expose] noncomputable def mulNoCTDistinguisher :
    ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit → Game :=
  fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some false))

private theorem sharedMulFunctionality2_y1_le (x : Fin 2 → Bool × Bool) (b : Bool) :
    (ProbComp.eval (sharedMulFunctionality 2 x)).toOuterMeasure {y | y 1 = b} ≤
      (2 : ℝ≥0∞)⁻¹ := by
  classical
  let t : Bool := (∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2)
  have hunif : ProbComp.eval (sharedMulFunctionality 2 x) =
      (PMF.uniformOfFintype Bool).map fun c₀ => completeShares 2 t (fun _ => c₀) := by
    rw [sharedMulFunctionality, sampleAdditiveShares, ProbComp.eval_map, ProbComp.eval_uniform]
    relabel_uniform (Equiv.funUnique (Fin 1) Bool).symm
  rw [hunif, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun c₁ h₁ c₂ h₂ => ?_).trans
    (by simp)
  have htop (c₀ : Bool) : completeShares 2 t (fun _ => c₀) 1 = t + c₀ := by
    change completeShares 2 t (fun _ => c₀) (⊤ : Fin 2) = t + c₀
    rw [completeShares_top]
    simp [BooleanRing.sub_eq_add]
  cases t <;> cases b <;> cases c₁ <;> cases c₂ <;> simp_all

private theorem ideal_twoPartyMul_honest1_le (x : Fin 2 → Bool × Bool) (b : Bool)
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S x).bind
      fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some b))) true ≤ (2 : ℝ≥0∞)⁻¹ := by
  dsimp only [idealWithAbort, twoPartyMulOptFunctionality, OptFunctionality.ofTotalFunctionality]
  rw [PMF.bind_bind]
  refine PMF.bind_apply_le_on_support _ fun ⟨t'C, _⟩ _ => ?_
  dsimp only
  rw [PMF.bind_bind]
  refine le_trans (tsum_le_tsum fun y => ?_) (sharedMulFunctionality2_y1_le (fun i =>
    (patchOptInput {0} x t'C i).getD (false, false)) b)
  by_cases hy : y 1 = b
  · exact (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans_eq (by simp [hy])
  · simp [hy, PMF.bind_map, PMF.bind_apply]

/-- Any real execution whose honest-party-1 bit-`b` output distinguisher evaluates to
`PMF.pure true` achieves distinguishing advantage at least `1 / 2` against every `AbortSimulator`
for `twoPartyMulOptFunctionality` on `x`. -/
theorem twoPartyMul_half_le_advantage_of_eval_true (x : Fin 2 → Bool × Bool) (b : Bool)
    {realExp : PMF (ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit)}
    (hreal : (realExp.bind fun o =>
      PMF.pure (decide (o.honestOut 1 (by decide) = some b))) = PMF.pure true)
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (realExp.bind fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some b)))
        ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S x).bind
          fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some b))) := by
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  have hsucc : Game.succProbability ((idealWithAbort twoPartyMulOptFunctionality
      ({0} : Finset (Fin 2)) S x).bind fun o =>
      PMF.pure (decide (o.honestOut 1 (by decide) = some b))) ≤ (1 / 2 : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
    simpa [ENNReal.coe_inv] using ideal_twoPartyMul_honest1_le x b S
  have hsub := tsub_le_tsub_left hsucc (1 : ℝ≥0)
  have h12 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    ext
    norm_num
  rwa [h12] at hsub

/-- **Mandatory `F_CT` Counterexample**: omitting `F_CT` from the compiler breaks malicious
security of `twoPartyMulProtocol`, giving distinguishing advantage at least `1 / 2` against every
ideal `AbortSimulator`. -/
theorem noCT_breaks_twoPartyMul
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        ((realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
          biasedCoinAdversary mulNoCTInput).bind mulNoCTDistinguisher)
        ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S mulNoCTInput).bind
          mulNoCTDistinguisher) := by
  have hreal : (realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
      biasedCoinAdversary mulNoCTInput).bind mulNoCTDistinguisher = PMF.pure true := by
    rw [realHybridExecNoCT_eq]
    simp only [biasedCoinAdversary, PMF.pure_bind, Option.isSome_some, Option.get_some,
      implies_true, ↓reduceDIte, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun rHon _ => ?_).trans (PMF.bind_const _ _)
    have hr : patchInput ({0} : Finset (Fin 2)) rHon (fun j => twoPartyMulCoins false j.val) =
        twoPartyMulCoins false := funext fun i => by
      fin_cases i
      · exact patchInput_mem _ _ _ (by decide)
      · rfl
    rw [patchInput_restrict, hr]
    dsimp only [Finset.restrict]
    rw [realSteps_honestRoundStrategy]
    simp only [pmf_norm, twoPartyMulProtocol, twoPartyMulQuery, twoPartyMulOutput, ot14World,
      twoPartyMulResidual, twoPartyMulCoins, boolPairToFin4, fin4ToBoolPair, Steps.evalWith_oracle,
      Steps.evalWith_done, Steps.outputAt, mulNoCTDistinguisher, mulNoCTInput]
    rfl
  exact twoPartyMul_half_le_advantage_of_eval_true mulNoCTInput false hreal S

end Cslib.Crypto.Protocols.MPC.MaliciousGMW

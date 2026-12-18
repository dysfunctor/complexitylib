/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.ICSignature.CutAndChoose
import CslibFrontier.Crypto.Protocols.MPC.WeakSecretSharing.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for Information-Checking Signature Games

Non-redundant finite witnesses exercising `Cslib.Crypto.Protocols.MPC.ICSignature`:

1. **`ZMod 7` single-vector witnesses:**
   - Honest `Verify` completeness (`decide`) and exact single-line unit-key forgery dichotomy
     (`eval_icForgeUnitsGame_eq`: `1 / 6` over `(ZMod 7)ˣ` with unique matching key `b = 5`, vs.
     `0` when `mask' = mask`).
2. **`ZMod 17` dishonest-dealer detection:**
   - Dishonest-dealer check where `(3, 5)` vs `(4, 1)` passes at the unique root `d = 15` and is
     caught with real probability `16 / 17`, while honest inputs pass with probability `1`.
3. **`ZMod 7` cut-and-choose verification (`k = 1`):**
   - Dealer data with exactly one consistent check vector out of two fools the intermediary with
     probability `1 / 2` (`eval_cutChooseFooledGame_eq`), consistent data never does, every
     cheating intermediary forges with probability at most `1 / 6` (`eval_cutChooseForgeGame_le`),
     and an explicit forger attains `1 / 6`.
4. **Weak secret-sharing concrete bounds & non-vacuity (`MPCWeakSecretSharingConcrete`):**
   - Threshold checks and `Negligible` decay (`phase2FailBound`, `honestDealerForgeBound`), a
     concrete `HonestDealerForgeView` satisfiability witness at `|Hᶜ| = t` in a `< 1` regime over
     `ZMod 7`, and instantiated tightness/break witnesses (`k = 0`, `1 / C(2k, k)`, `|H| ≤ t`
     equivocation, `|Hᶜ| ≥ t + 1` corrupt framing on `honestDealerDisqualifyGame`, and constant
     challenges).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICSignature

open Cslib Cslib.Probability
open Cslib.Crypto.Protocols.MPC.ICSignature
open scoped ENNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. `ZMod 7`: completeness and unit-key unforgeability dichotomy -/

/-- Over `ZMod 7`, honest `(3, 5)` verifies against `(2, 6)`, whereas the forged signature
`(1, 4)` collides with `(3, 5)` at the unique unit key `b = 5` and yields exact unit-key forgery
probability `1 / 6`, while keeping `mask' = 5` yields probability `0`. -/
theorem ic_single_zmod7_witness :
    let sig : Signature (ZMod 7) := ⟨3, 5⟩
    let chk : CheckVec (ZMod 7) := ⟨2, 3 + 5 * 2⟩
    let forgedDiffMask : Signature (ZMod 7) := ⟨1, 4⟩
    let forgedSameMask : Signature (ZMod 7) := ⟨1, 5⟩
    chk.Verify sig ∧
      (⟨5, 3 + 5 * 5⟩ : CheckVec (ZMod 7)).Verify forgedDiffMask ∧
      ¬ chk.Verify forgedDiffMask ∧
      (ProbComp.eval (icForgeUnitsGame (ZMod 7) sig forgedDiffMask)) true = (6 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (icForgeUnitsGame (ZMod 7) sig forgedSameMask)) true = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [eval_icForgeUnitsGame_eq (F := ZMod 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 4⟩) (by decide),
      ZMod.card]
    simp only [show ((4 : ZMod 7) = 5 ↔ False) by decide, ↓reduceIte]
    norm_num
  · simpa only [↓reduceIte] using
      eval_icForgeUnitsGame_eq (F := ZMod 7) (sig := ⟨3, 5⟩) (sig' := ⟨1, 5⟩) (by decide)

/-! ### 2. `ZMod 17`: dishonest-dealer detection -/

/-- Over `ZMod 17`, a dishonest dealer giving `sig = (3, 5)` vs `check = (4, 1)` and auxiliary
`((2, 3), 4)` passes `dealerCheckAccept` only at challenge `d = 15`, so `R` catches the dealer with
exact probability `16 / 17`, while honest primary+auxiliary inputs pass with probability `1`. -/
theorem dealer_consistency_zmod17_witness :
    let sig : Signature (ZMod 17) := ⟨3, 5⟩
    let chkCheat : CheckVec (ZMod 17) := ⟨4, 1⟩
    let chkHonest : CheckVec (ZMod 17) := ⟨4, 6⟩
    let aux : Signature (ZMod 17) := ⟨2, 3⟩
    dealerCheckAccept sig aux chkCheat 4 15 = true ∧
      dealerCheckAccept sig aux chkCheat 4 1 = false ∧
      ((ProbComp.eval (dealerCheckGame (ZMod 17) sig aux chkCheat 4)) false).toReal = 16 / 17 ∧
      (ProbComp.eval (dealerCheckGame (ZMod 17) sig aux chkHonest 14)) true = 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [probability_dealerCheckGame_caught (F := ZMod 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 1⟩ 4 (by decide),
      ZMod.card]
    norm_num
  · exact eval_dealerCheckGame_honest (F := ZMod 17) ⟨3, 5⟩ ⟨2, 3⟩ ⟨4, 6⟩ 14 (by decide)
      (by decide)

/-! ### 3. `ZMod 7`: cut-and-choose verification with `k = 1` -/

/-- Over `ZMod 7` with `k = 1` (two check vectors, one revealed): dealer data `(3, (5, 2))` with
exactly one consistent check vector fools the intermediary with probability `1 / 2`, consistent
check vectors never do, every cheating intermediary makes the receiver accept a wrong value with
probability at most `1 / 6`, and the explicit forger that reveals `{0}` and adds `1` to both value
and masks attains the exact bound `1 / 6`. -/
theorem cutChoose_zmod7_witness :
    let sig : BatchSignature (ZMod 7) (2 * 1) := ⟨3, fun i => if i.val = 0 then 5 else 2⟩
    let half : Fin (2 * 1) → CheckVec (ZMod 7) := fun i => if i.val = 0 then ⟨2, 6⟩ else ⟨1, 0⟩
    let honest : Fin (2 * 1) → CheckVec (ZMod 7) :=
      fun i => if i.val = 0 then ⟨2, 6⟩ else ⟨1, 5⟩
    let advTight : CutChoose.Forger (ZMod 7) 1 :=
      ⟨fun _ => ⟨{0}, by decide⟩, fun sig _ => ⟨sig.val + 1, fun i => sig.masks i + 1⟩⟩
    (ProbComp.eval (cutChooseFooledGame sig half)) true = (2 : ℝ≥0∞)⁻¹ ∧
      (ProbComp.eval (cutChooseFooledGame sig honest)) true = 0 ∧
      (∀ adv : CutChoose.Forger (ZMod 7) 1,
        (ProbComp.eval (cutChooseForgeGame (3 : ZMod 7) adv)) true ≤ (6 : ℝ≥0∞)⁻¹) ∧
      (ProbComp.eval (cutChooseForgeGame (3 : ZMod 7) advTight)) true = (6 : ℝ≥0∞)⁻¹ := by
  intro sig half honest advTight
  refine ⟨?_, ?_, fun adv => ?_, ?_⟩
  · rw [eval_cutChooseFooledGame_eq, ite_eq_left (by decide)]
    norm_num [Nat.choose]
  · rw [eval_cutChooseFooledGame_eq, ite_eq_right (by decide)]
  · simpa [ZMod.card] using eval_cutChooseForgeGame_le (3 : ZMod 7) adv
  · have hcond : ∀ (masks : Fin (2 * 1) → ZMod 7) (b : Fin (2 * 1) → (ZMod 7)ˣ),
        decide (((3 : ZMod 7) + 1 ≠ 3) ∧ CutChoose.RecvAccepts ⟨3 + 1, fun i => masks i + 1⟩
          (fun j => ⟨(b j : ZMod 7), 3 + masks j * (b j : ZMod 7)⟩) {0}) =
          decide ((-1 : (ZMod 7)ˣ) = b 1) := by
      intro masks b
      refine decide_eq_decide.mpr ?_
      simp only [CutChoose.RecvAccepts, CheckVec.Verify, Finset.mem_singleton]
      constructor
      · rintro ⟨-, i, hi, heq⟩
        have hi1 : i = 1 := by
          fin_cases i
          · exact absurd rfl hi
          · rfl
        subst hi1
        ext
        push_cast
        linear_combination -heq
      · intro hb
        refine ⟨by decide, 1, by decide, ?_⟩
        rw [← congrArg Units.val hb]
        push_cast
        ring
    simp only [cutChooseForgeGame, icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, advTight]
    simp only [hcond, PMF.bind_const]
    have hmap : (PMF.uniformOfFintype (Fin (2 * 1) → (ZMod 7)ˣ)).bind
        (fun b => PMF.pure (decide ((-1 : (ZMod 7)ˣ) = b 1))) =
        ((PMF.uniformOfFintype (Fin (2 * 1) → (ZMod 7)ˣ)).map fun b => b 1).bind
          (fun u => PMF.pure (decide ((-1 : (ZMod 7)ˣ) = u))) := by
      rw [PMF.bind_map]
      rfl
    rw [hmap, PMF.uniformOfFintype_pi_map_eval, PMF.uniformOfFintype_bind_decide_eq_apply_true,
      Fintype.card_units, ZMod.card]
    norm_num

section MPCWeakSecretSharingConcrete

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC.WeakSecretSharing
open Cslib.Probability
open scoped NNReal

example : phase2FailBound 3 4 < 1 :=
  phase2FailBound_lt_one (by decide)

example : Negligible (fun sec => phase2FailBound (sec + 1) (3 * sec)) :=
  negligible_phase2FailBound (b := fun sec => sec)
    (Filter.eventually_atTop.mpr ⟨1, fun _ _ => ⟨Nat.lt_two_pow_self, by omega⟩⟩)

example : honestDealerForgeBound 1 2 1 (Fintype.card (ZMod 7)) < 1 := by
  refine honestDealerForgeBound_lt_one ?_
  rw [ZMod.card]
  decide

-- Concrete `HonestDealerForgeView` bound check in `|Hᶜ| = t` honest-majority `< 1` regime
-- (`n = 3, t = 1, H = {0, 1}, k = 1` over `ZMod 7`, bound `2/6 < 1`).
example :
    let evalPt : Fin 3 → ZMod 7 := fun i => (i.val : ZMod 7) + 1
    let H : Finset (Fin 3) := {0, 1}
    let v : HonestDealerForgeView (ZMod 7) 3 1 1 :=
      { poly := Polynomial.C 3
        deg_le := by simp
        corruptChallenge := fun _ _ _ _ => ⟨{0}, by simp⟩
        requested := fun _ _ _ _ _ => false
        corruptMsg := fun _ _ _ _ _ _ => ⟨4, fun _ => -1, none⟩
        corruptVote := fun _ _ _ _ _ => true }
    Game.succProbability (honestDealerDisqualifyGame evalPt H v) ≤
      honestDealerForgeBound Hᶜ.card H.card 1 (Fintype.card (ZMod 7)) :=
  succProbability_honestDealerDisqualifyGame_le _ _ (by decide) _

example :
    ¬ Game.SuccWithin
        (fun (d : ∀ _ : ℕ, DealerStrategy (ZMod 7) 3 0) sec =>
          privateVerifFailGame {0, 1} (d sec))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  privateVerifFail_kZero_break (F := fun _ => ZMod 7) (fun _ => 3) (fun _ => {0, 1}) 0 0 1
    (by decide) (by decide) (by decide) () (by norm_num) (fun _ _ _ => True)
    (fun _ =>
      { piece := fun _ => 0, masks := fun _ _ _ => 0, checks := fun _ _ _ => ⟨1, 0⟩,
        reply := fun _ _ _ => .approve })
    (fun _ => rfl) trivial

example :
    ¬ Game.SuccWithin
        (fun (d : ∀ _ : ℕ, DealerStrategy (ZMod 7) 3 2) sec =>
          privateVerifFailGame {0, 1} (d sec))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  privateVerifFail_halfCheck_sharp (F := fun _ => ZMod 7) (fun _ => 3) (fun _ => 2)
    (fun _ => 0) (fun _ => 1) (fun _ => {0, 1})
    0 (by decide) (by decide) (by decide) () (by norm_num [Nat.choose]) (fun _ _ _ => True) trivial

example :
    ¬ Game.SuccWithin
        (fun (adv : ∀ _ : ℕ, CorruptDealerStrategy (ZMod 7) 3 2 {0, 1}) sec =>
          corruptDealerCheatGame (fun i => (i.val : ZMod 7) + 1) 1 {0, 1} (adv sec))
        (fun _ (_ : Unit) _ => True)
        (fun _ _ => (7 : ℝ≥0)⁻¹) :=
  corruptDealerCheat_halfCheck_sharp (F := fun _ => ZMod 7) (fun _ => 3) (fun _ => 2)
    (fun _ => 0) (fun _ => 1) (fun _ i => (i.val : ZMod 7) + 1) 0 (by decide) (by decide)
    () (by norm_num [Nat.choose]) (fun _ _ _ => True) trivial

example :
    let d0 : DealerStrategy (ZMod 7) 4 1 :=
      { piece := fun _ => 0, masks := fun _ _ _ => 0
        checks := fun i _ _ =>
          ⟨1, if i ∈ ({0, 1} : Finset (Fin 4)) then 0
            else (Lagrange.nodal ({0, 1} : Finset (Fin 4))
              (fun i : Fin 4 => (i.val : ZMod 7) + 1)).eval ((i.val : ZMod 7) + 1)⟩
        reply := fun _ _ _ => .approve }
    let out0 : Phase2Outcome (ZMod 7) 4 := ⟨fun _ => false, fun _ => none⟩
    let evalPt : Fin 4 → ZMod 7 := fun i => (i.val : ZMod 7) + 1
    let H : Finset (Fin 4) := {0, 1}
    (Lagrange.nodal H evalPt).eval 0 ≠ 0 ∧
      Game.succProbability (open Classical in (PMF.uniformOfFintype (Challenges 4 1)).map fun D =>
        decide (PrivateVerificationConsistent d0 D H ∧ HonestPhase2 d0 D H out0 ∧
          (∃ p : Polynomial (ZMod 7), p.natDegree ≤ 2 ∧ p.eval 0 = 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ p : Polynomial (ZMod 7), p.natDegree ≤ 2 ∧
            p.eval 0 = (Lagrange.nodal H evalPt).eval 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ rev₀ rev₁ : RevealInput (ZMod 7) 4 1,
            HonestPhase3 d0 D H out0 rev₀ ∧ HonestPhase3 d0 D H out0 rev₁ ∧
            ¬ Disqualified evalPt 2 d0 D H out0 rev₀ ∧
            ¬ Disqualified evalPt 2 d0 D H out0 rev₁ ∧
            rev₀.poly.eval 0 ≠ rev₁.poly.eval 0))) = 1 :=
  threshold_equivocation_break (F := ZMod 7) (n := 4) (t := 2) (k := 1) (by omega)
    (fun i => (i.val : ZMod 7) + 1) {0, 1} (by decide) (by decide)

example :
    ¬ Game.SuccWithin
        (fun (v : ∀ _ : ℕ, HonestDealerForgeView (ZMod 7) 4 1 1) sec =>
          honestDealerDisqualifyGame (fun i => (i.val : ZMod 7) + 1) {0, 1} (v sec))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  honestDealer_corruptFraming_break (F := fun _ => ZMod 7) (fun _ => 4) (fun _ => 1)
    (fun _ => 1) (fun _ i => (i.val : ZMod 7) + 1) (fun _ => {0, 1}) 0 (by decide)
    () (by norm_num) (fun _ _ _ => True)
    (fun _ =>
      { poly := 0, deg_le := by simp
        corruptChallenge := fun _ _ _ _ => ⟨{0}, by simp⟩
        requested := fun _ _ _ _ _ => false
        corruptMsg := fun _ _ _ _ _ _ => ⟨0, fun _ => 0, none⟩
        corruptVote := fun _ _ _ _ _ => true })
    (fun _ _ _ _ _ _ => rfl) trivial

example :
    ¬ Game.SuccWithin
        (fun (d : ∀ _ : ℕ, DealerStrategy (ZMod 7) 3 1) sec =>
          (PMF.pure (fun _ : Fin 3 × Fin 3 => (⟨{0}, by simp⟩ : CutChoose.Challenge 1))).map
            fun D => by
              classical exact decide (¬ PrivateVerificationConsistent (d sec) D {0, 1}))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹) :=
  constantChallenge_break (F := fun _ => ZMod 7) (fun _ => 3) (fun _ => 1)
    (fun _ _ => ⟨{0}, by simp⟩) (fun _ => 0) (fun _ => 1) (fun _ => {0, 1})
    0 (by decide) (by decide) (by decide) () (ε := fun _ _ => (2 : ℝ≥0)⁻¹) (by norm_num)
    (fun _ _ _ => True) trivial

end MPCWeakSecretSharingConcrete

end CslibFrontierTests.Crypto.MPCICSignature

/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ABY
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Security Bounds, Sequential OT Composition, and Separations for ABY

This module provides original library infrastructure built atop the registered semi-honest ABY
share-conversion protocols and ideal-oracle `Y2A` additive-masking step of
`CslibFrontier.Crypto.Protocols.MPC.ABY` (`y2bProtocol`, `b2yProtocol`, `b2aProtocol`,
`y2aViaB2AProtocol`, and `y2aIdealAdderProtocol`, rather than a new endpoint for
[DemmlerSchneiderZohner2015] or [Goldreich2004] Theorem 7.5.7): concrete
`Game.IndistinguishableWithin` bounds, statistical world-perturbation (`CloseTo`) transfers,
sequential single-OT composition via `seqBatchOT`, and sharp channel-separation and
protocol-failure witnesses:

1. **Hybrid-model concrete security and world perturbations:**
   * Interface `0`-error lifts `y2b_indistinguishableWithin`, `b2y_indistinguishableWithin`,
     `b2a_indistinguishableWithin`, `y2aViaB2A_indistinguishableWithin`, and
     `y2aIdealAdder_indistinguishableWithin` restate `.semiHonestAdvantage_eq_zero` as
     `Game.IndistinguishableWithin` over arbitrary `{Resource, Within}`.
   * World-perturbation bounds: applies `semiHonestAdvantage_le_add_mul_of_oracleCloseTo`
     (`MPC.WorldPerturbation`) and `.semiHonestAdvantage_eq_zero` to obtain
     `b2y_worldPerturbed_indistinguishableWithin`, `b2a_worldPerturbed_indistinguishableWithin`,
     `y2aViaB2A_worldPerturbed_indistinguishableWithin`, and
     `y2aIdealAdder_worldPerturbed_indistinguishableWithin`. Here `y2aIdealAdderProtocol` is the
     ideal-oracle additive-masking step in `idealOpenedAdderWorld` (not [DemmlerSchneiderZohner2015]
     Section IV-F garbled-circuit `Y2A`, which is tracked in `#13261`).
2. **Sequential single-OT instantiation (`seqBatchOT`):**
   * `b2yComposeSeqBatchOT_indistinguishableWithin`,
     `b2aComposeSeqBatchOT_indistinguishableWithin`,
     `y2aViaB2AComposeSeqBatchOT_indistinguishableWithin`: exact `0`-error composition against the
     ideal single-OT world `otWorld`.
   * `b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical`,
     `b2aComposeSeqBatchOT_indistinguishableWithin_of_statistical`,
     `y2aViaB2AComposeSeqBatchOT_indistinguishableWithin_of_statistical`: instantiate
     `composeSeqBatchOT_indistinguishableWithin_of_statistical`
     (`CslibFrontier/Crypto/Protocols/MPC/BatchOT/Concrete.lean`) to obtain concrete
     `(k n : ℝ≥0) * εOT n` bounds against any single-OT subprotocol `Sub n` achieving statistical
     (unbounded-distinguisher) single-OT privacy `εOT n` at fixed coalition `I` (general pointwise
     `Negligible` recovery lives in `negligible_composeSeqBatchOT_of_statistical` in
     `CslibFrontier/Crypto/Protocols/MPC/BatchOT/Concrete.lean`).
3. **Sharpness and structural separations:**
   * `leakyOTSub`: single-OT subprotocol leaking the sender's `(false, true)` offer pair to party
     `1`. At `I = ∅` it remains `0`-error indistinguishable in `b2yProtocol` for **every**
     single-OT simulator family `S₂` (`b2y_leakyOT_empty_indistinguishableWithin`), whereas at
     `I = {1}` on the zero input `(0, 0)` every simulator incurs exact advantage
     `1 - ((2 : ℝ≥0) ^ ℓ)⁻¹` against `b2yLeakyDist k ℓ` by recovering wire `0`'s inactive
     `true`-branch label `g.key 0 true` (giving `0` advantage at `ℓ = 0`;
     `advantage_b2y_leakyOT_eq`).
   * `unmaskedB2AProtocol`: `B2A` variant omitting additive share masks (`r = 0`) that preserves
     exact additive-sum reconstruction (`0` correctness error, `evalWith_unmaskedB2AProtocol`)
     while breaking output-share uniformity / joint simulation of the randomized `b2aFunctionality`,
     incurring exact advantage `1 - ((2 : ℝ≥0) ^ k)⁻¹` against `unmaskedB2ADist k I` for every
     simulator even at `I = ∅` (`advantage_unmaskedB2A_eq`).
   * `noisyZeroBatchOTWorld`: `(batchOTSpec k M)` world leaving party `0`'s `Unit` answer intact
     and returning `0 : Fin k → M` to party `1` with probability `(min (b + 1) a) / (b + 1)`
     (`a / (b + 1)` when `a ≤ b + 1`), lying within statistical distance `a / (b + 1)` of
     `batchOTWorld` (`closeTo_batchOTWorld_noisyZero`) and for `a ≤ b + 1` causing `b2aProtocol`
     advantage `((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)` against `b2aNoisyDist k I` on
     `fun _ _ => false` (`advantage_b2a_noisyZero_eq`).
   * Boundary witness `flipYShareBit0` / `y2b_flipYShareBit0_error`: flipping party `1`'s active
     colour bit at wire `0` violates `YShare.Valid` and forces `y2bProtocol`'s output sum
     `res.2 0 + res.2 1` to fail `= secret` with probability `1`.

## Scope and gaps

* All positive bounds operate at the hybrid / statistical `Protocol` level over arbitrary
  `{Resource, Within}` (without computational PPT or description-size restrictions, so they are
  unaffected by `#5285`). All simulators (`y2bSim`, `b2ySim`, `b2aSim`, `y2aViaB2ASim`,
  `y2aIdealAdderSim`, `seqBatchOTSim`, and caller-supplied `S₂`) are unrestricted `ProbComp`
  programs without PPT efficiency certificates (`#5293`). Plain-model computational OT
  instantiation with uniform strict-PPT certificates (`ddhOTProbFamily`) is not bridged here
  (tracked in `#11047` / `#5293`), and `y2aIdealAdderProtocol` models an ideal-oracle masking step
  rather than garbled-circuit `Y2A` (`#13261`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.leakyOTSub`, `Cslib.Crypto.Protocols.MPC.ABY.b2yLeakyProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yLeakyDist`
* `Cslib.Crypto.Protocols.MPC.ABY.unmaskedB2AProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.unmaskedB2ADist`
* `Cslib.Crypto.Protocols.MPC.ABY.noisyZeroBatchOTWorld`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aNoisyDist`
* `Cslib.Crypto.Protocols.MPC.ABY.flipYShareBit0`

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.b2y_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2a_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_worldPerturbed_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aIdealAdder_worldPerturbed_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.ABY.b2yComposeSeqBatchOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aComposeSeqBatchOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AComposeSeqBatchOT_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.ABY.b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aComposeSeqBatchOT_indistinguishableWithin_of_statistical`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AComposeSeqBatchOT_indistinguishableWithin_of_statistical`
* `Cslib.Crypto.Protocols.MPC.ABY.b2y_leakyOT_empty_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.ABY.advantage_b2y_leakyOT_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.evalWith_unmaskedB2AProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.advantage_unmaskedB2A_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.closeTo_batchOTWorld_noisyZero`,
  `Cslib.Crypto.Protocols.MPC.ABY.advantage_b2a_noisyZero_eq`

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections III–IV (pp. 5–8).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.1 (Theorem 7.5.7, pp. 701–704).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### 1. Hybrid-model concrete security and world perturbations -/

/-- Exact `0`-error concrete semi-honest privacy of `y2bProtocol` in `noOracleWorld`. -/
theorem y2b_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n)) (fun _ => Unit)
          ([] : Schedule 2 noOracleSpec) i) ×
        ((i : Fin 2) → BitString (k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2bFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2bSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2bProtocol (k n) (L n)) (fun _ => noOracleWorld)
        (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2b (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Exact `0`-error concrete semi-honest privacy of `b2yProtocol` in `batchOTWorld`. -/
theorem b2y_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (YGarblerShare (k n) (L n))) (b2ySchedule (k n) (L n)) i) ×
        ((i : Fin 2) → YaoPartyType (k n) (L n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n => b2ySim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => batchOTWorld (k n) (L n × Bool)) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_b2y (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `b2yProtocol` under any `ε n`-perturbed OT oracle world `W n`. -/
theorem b2y_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (L n × Bool)))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (L n × Bool) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (YGarblerShare (k n) (L n))) (b2ySchedule (k n) (L n)) i) ×
        ((i : Fin 2) → YaoPartyType (k n) (L n) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n => b2ySim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => b2yProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (b2yProtocol (k n) (L n))
    (batchOTWorld (k n) (L n × Bool)) (W n) (b2yFunctionality (k n) (L n)) I
    (b2ySim (k n) (L n) I) (x n) (D n) (fun _ q => hW n q)
  have h0 := (perfectSemiHonestPrivate_b2y (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  exact hle.trans_eq (by simp [b2ySchedule, Schedule.oracleRounds, h0])

/-- Exact `0`-error concrete semi-honest privacy of `b2aProtocol` in `batchOTWorld`. -/
theorem b2a_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2aFunctionality (k n)) (fun _ => I)
        (fun n => b2aSim (k n) I) x)
      (composeOuterRealGame (fun n => b2aProtocol (k n))
        (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_b2a (k n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `b2aProtocol` under any `ε n`-perturbed OT oracle world `W n`. -/
theorem b2a_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (ZMod (2 ^ k n))))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (ZMod (2 ^ k n)) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (fun _ => BitString (k n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => b2aFunctionality (k n)) (fun _ => I)
        (fun n => b2aSim (k n) I) x)
      (composeOuterRealGame (fun n => b2aProtocol (k n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (b2aProtocol (k n))
    (batchOTWorld (k n) (ZMod (2 ^ k n))) (W n) (b2aFunctionality (k n)) I
    (b2aSim (k n) I) (x n) (D n) (fun _ q => hW n q)
  have h0 := (perfectSemiHonestPrivate_b2a (k n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  exact hle.trans_eq (by simp [b2aSchedule, Schedule.oracleRounds, h0])

/-- Exact `0`-error concrete semi-honest privacy of `y2aViaB2AProtocol` in `batchOTWorld`. -/
theorem y2aViaB2A_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aViaB2ASim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => batchOTWorld (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2aViaB2A (k n) (L n)).semiHonestAdvantage_eq_zero I (x n) (D n)).le

/-- Concrete `ε n`-security of `y2aViaB2AProtocol` under any `ε n`-perturbed OT oracle world. -/
theorem y2aViaB2A_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type)
    (W : (n : ℕ) → MultiOracleWorld (batchOTSpec (k n) (ZMod (2 ^ k n))))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (batchOTWorld (k n) (ZMod (2 ^ k n)) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (Fin (k n) → ZMod (2 ^ k n))) (b2aSchedule (k n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aViaB2ASim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aViaB2AProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (y2aViaB2AProtocol (k n) (L n))
    (batchOTWorld (k n) (ZMod (2 ^ k n))) (W n) (y2aViaB2AFunctionality (k n) (L n)) I
    (y2aViaB2ASim (k n) (L n) I) (x n) (D n) (fun _ q => hW n q)
  have h0 := (perfectSemiHonestPrivate_y2aViaB2A (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)
  have hr : (b2aSchedule (k n)).oracleRounds = 1 := rfl
  exact hle.trans_eq (by rw [h0, hr, Nat.cast_one, one_mul, zero_add])

/-- Exact `0`-error concrete semi-honest privacy of `y2aIdealAdderProtocol` (the ideal-oracle
additive-masking step, not [DemmlerSchneiderZohner2015] Section IV-F garbled-circuit `Y2A`; tracked
in `#13261`) in `idealOpenedAdderWorld`. -/
theorem y2aIdealAdder_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (ZMod (2 ^ k n))) (y2aIdealAdderSchedule (k n) (L n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aIdealAdderFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aIdealAdderSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aIdealAdderProtocol (k n) (L n))
        (fun n => idealOpenedAdderWorld (k n) (L n)) (fun _ => I) x)
      Within (fun _ _ => 0) := fun n _ D _ =>
  ((perfectSemiHonestPrivate_y2aIdealAdder (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)).le

/-- Concrete `ε n`-security of the ideal-oracle `Y2A` additive-masking step
`y2aIdealAdderProtocol` (not [DemmlerSchneiderZohner2015] Section IV-F garbled-circuit `Y2A`;
tracked in `#13261`) under any `ε n`-perturbed `idealOpenedAdderWorld` oracle world `W n`. -/
theorem y2aIdealAdder_worldPerturbed_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type) (W : (n : ℕ) → MultiOracleWorld (idealOpenedAdderSpec (k n) (L n)))
    (ε : ℕ → ℝ≥0)
    (hW : ∀ n q, CloseTo (ProbComp.eval (idealOpenedAdderWorld (k n) (L n) () q))
      (ProbComp.eval (W n () q)) (ε n))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource →
      ((n : ℕ) → ((i : I) → PartyView (YaoPartyType (k n) (L n))
          (TwoPartyCoins (ZMod (2 ^ k n))) (y2aIdealAdderSchedule (k n) (L n)) i) ×
        ((i : Fin 2) → ZMod (2 ^ k n)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => y2aIdealAdderFunctionality (k n) (L n)) (fun _ => I)
        (fun n => y2aIdealAdderSim (k n) (L n) I) x)
      (composeOuterRealGame (fun n => y2aIdealAdderProtocol (k n) (L n)) W (fun _ => I) x)
      Within (fun n _ => ε n) := by
  intro n _ D _
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (y2aIdealAdderProtocol (k n) (L n))
    (idealOpenedAdderWorld (k n) (L n)) (W n) (y2aIdealAdderFunctionality (k n) (L n)) I
    (y2aIdealAdderSim (k n) (L n) I) (x n) (D n) (fun _ q => hW n q)
  have h0 := (perfectSemiHonestPrivate_y2aIdealAdder (k n) (L n)).semiHonestAdvantage_eq_zero
    I (x n) (D n)
  exact hle.trans_eq (by simp [y2aIdealAdderSchedule, Schedule.oracleRounds, h0])

/-! ### 2. Sequential single-OT instantiation (`seqBatchOT`) -/

/-- Ideal `0`-error composition of `b2yProtocol` with `seqBatchOT` in `otWorld`. -/
theorem b2yComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ) (L : ℕ → Type)
    [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)] (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => b2ySim (k n) (L n) J)
        (fun n _ J => seqBatchOTSim (k n) (L n × Bool) J) x)
      (composeRealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => otWorld (L n × Bool))
        (fun n _ => seqBatchOT (k n) (L n × Bool)) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => b2yProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (L n × Bool))
    (fun n => otWorld (L n × Bool)) (fun n => b2yFunctionality (k n) (L n))
    (fun _ => I) (fun n J => b2ySim (k n) (L n) J)
    (fun n _ => seqBatchOT (k n) (L n × Bool))
    (fun n _ J => seqBatchOTSim (k n) (L n × Bool) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (L n × Bool))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (b2y_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Ideal `0`-error composition of `b2aProtocol` with `seqBatchOT` in `otWorld`. -/
theorem b2aComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2aProtocol (k n)) (fun n => b2aFunctionality (k n))
        (fun _ => I) (fun n J => b2aSim (k n) J)
        (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) x)
      (composeRealGame (fun n => b2aProtocol (k n)) (fun n => otWorld (ZMod (2 ^ k n)))
        (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => b2aProtocol (k n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n)))
    (fun n => otWorld (ZMod (2 ^ k n))) (fun n => b2aFunctionality (k n))
    (fun _ => I) (fun n J => b2aSim (k n) J)
    (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n)))
    (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (ZMod (2 ^ k n)))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (b2a_indistinguishableWithin k I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Ideal `0`-error composition of `y2aViaB2AProtocol` with `seqBatchOT` in `otWorld`. -/
theorem y2aViaB2AComposeSeqBatchOT_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (L : ℕ → Type) (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => y2aViaB2ASim (k n) (L n) J)
        (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) x)
      (composeRealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => otWorld (ZMod (2 ^ k n)))
        (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n))) (fun _ => I) x)
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_perfectSub
    (fun n => y2aViaB2AProtocol (k n) (L n)) (fun n => batchOTWorld (k n) (ZMod (2 ^ k n)))
    (fun n => otWorld (ZMod (2 ^ k n))) (fun n => y2aViaB2AFunctionality (k n) (L n))
    (fun _ => I) (fun n J => y2aViaB2ASim (k n) (L n) J)
    (fun n _ => seqBatchOT (k n) (ZMod (2 ^ k n)))
    (fun n _ J => seqBatchOTSim (k n) (ZMod (2 ^ k n)) J)
    (fun n _ => perfectSemiHonestPrivate_seqBatchOT (k n) (ZMod (2 ^ k n)))
    x (fun _ (_ : Unit) _ => True) Within (fun _ _ => 0)
    (y2aViaB2A_indistinguishableWithin k L I x (fun _ _ _ => True))
    (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `b2yProtocol` composed over sequential
copies of any single-OT subprotocol `Sub n` achieving *statistical* (unbounded-distinguisher)
privacy `εOT n` at the fixed coalition `I` (with uncertified `ProbComp` simulator `S₂`). -/
theorem b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n)
      (OTOut (L n × Bool)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (L n × Bool)) (Coins₂ n) (OTOut (L n × Bool)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (L n × Bool)) I (S₂ n I) q d ≤ εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2yProtocol (k n) (L n))
        (fun n => b2yFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => b2ySim (k n) (L n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (L n × Bool))
          (seqBatchOTSim (k n) (L n × Bool) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => b2yProtocol (k n) (L n)) W₂
        (fun n _ => (seqBatchOT (k n) (L n × Bool)).compose fun _ => Sub n) (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) :=
  composeSeqBatchOT_indistinguishableWithin_of_statistical k (fun n => L n × Bool)
    (fun n => b2yProtocol (k n) (L n)) W₂ (fun n => b2yFunctionality (k n) (L n))
    (fun n => b2ySim (k n) (L n)) (fun n => perfectSemiHonestPrivate_b2y (k n) (L n))
    Sub S₂ I x εOT hSub Within

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `b2aProtocol` composed over sequential
copies of any single-OT subprotocol `Sub n` achieving *statistical* (unbounded-distinguisher)
privacy `εOT n` at the fixed coalition `I` (with uncertified `ProbComp` simulator `S₂`). -/
theorem b2aComposeSeqBatchOT_indistinguishableWithin_of_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → BitString (k n)) (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) I (S₂ n I) q d ≤
        εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => b2aProtocol (k n)) (fun n => b2aFunctionality (k n))
        (fun _ => I) (fun n J => b2aSim (k n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
          (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => b2aProtocol (k n)) W₂
        (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) :=
  composeSeqBatchOT_indistinguishableWithin_of_statistical k (fun n => ZMod (2 ^ k n))
    (fun n => b2aProtocol (k n)) W₂ (fun n => b2aFunctionality (k n))
    (fun n => b2aSim (k n)) (fun n => perfectSemiHonestPrivate_b2a (k n))
    Sub S₂ I x εOT hSub Within

/-- Concrete `(k n : ℝ≥0) * εOT n` semi-honest bound for `y2aViaB2AProtocol` composed over
sequential copies of any single-OT subprotocol `Sub n` achieving *statistical*
(unbounded-distinguisher) privacy `εOT n` at the fixed coalition `I` (with uncertified `ProbComp`
simulator `S₂`). -/
theorem y2aViaB2AComposeSeqBatchOT_indistinguishableWithin_of_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type}
    (k : ℕ → ℕ) (L : ℕ → Type) (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
      (OTOut (ZMod (2 ^ k n))))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (ZMod (2 ^ k n))) (Coins₂ n)
        (OTOut (ZMod (2 ^ k n))) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → YaoPartyType (k n) (L n) i)
    (εOT : ℕ → ℝ≥0)
    (hSub : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (ZMod (2 ^ k n))) I (S₂ n I) q d ≤
        εOT n)
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => y2aViaB2AProtocol (k n) (L n))
        (fun n => y2aViaB2AFunctionality (k n) (L n)) (fun _ => I)
        (fun n J => y2aViaB2ASim (k n) (L n) J)
        (fun n _ J => composeSim (seqBatchOT (k n) (ZMod (2 ^ k n)))
          (seqBatchOTSim (k n) (ZMod (2 ^ k n)) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun n => y2aViaB2AProtocol (k n) (L n)) W₂
        (fun n _ => (seqBatchOT (k n) (ZMod (2 ^ k n))).compose fun _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => (k n : ℝ≥0) * εOT n) :=
  composeSeqBatchOT_indistinguishableWithin_of_statistical k (fun n => ZMod (2 ^ k n))
    (fun n => y2aViaB2AProtocol (k n) (L n)) W₂ (fun n => y2aViaB2AFunctionality (k n) (L n))
    (fun n => y2aViaB2ASim (k n) (L n)) (fun n => perfectSemiHonestPrivate_y2aViaB2A (k n) (L n))
    Sub S₂ I x εOT hSub Within

/-! ### 3. Sharpness and structural separations -/

/-! #### 3a. Leaky single-OT inactive-label break on `b2yProtocol` (`{1}` vs `∅`) -/

/-- A functionally correct single-OT subprotocol in which party `0` leaks its entire message pair
`q 0 : M × M` to party `1` in a plain message round. -/
@[expose] def leakyOTSub (M : Type) :
    Protocol 2 noOracleSpec [Round.message 0 1 (M × M)] (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := Steps.message (spec := noOracleSpec) (sender := 0) (receiver := 1)
    (fun ((m0, m1), _) => (m0, m1))
    (Steps.done fun s => match s with
      | 0 => fun _ => ()
      | 1 => fun ((choice, _), recv) => let (m0, m1) := recv rfl; cond choice m1 m0)

private def leakyOTView {M : Type} (x : (i : Fin 2) → OTIn M i) (i : Fin 2) :
    PartyView (OTIn M) (fun _ => Unit) [Round.message (spec := noOracleSpec) 0 1 (M × M)] i :=
  ⟨x i, (),
    (match i with
    | 0 => fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
    | 1 => fun _ => x 0, ())⟩

private theorem realJoint_leakyOTSub (M : Type) (J : Finset (Fin 2))
    (x : (i : Fin 2) → OTIn M i) :
    (leakyOTSub M).realJoint noOracleWorld J x =
      PMF.pure (J.restrict (leakyOTView x), otOutputs x) := by
  rw [Protocol.realJoint]
  have hev : (leakyOTSub M).evalWith noOracleWorld x = PMF.pure (leakyOTView x, otOutputs x) := by
    rw [Protocol.evalWith_eq, leakyOTSub, ProbComp.eval_pi_pure, PMF.pure_bind,
      Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, PMF.pure_map]
    apply congrArg PMF.pure
    apply Prod.ext <;> funext i <;> fin_cases i
    · refine congrArg (fun a : (Round.message (spec := noOracleSpec) 0 1 (M × M)).Received 0 =>
        (⟨x 0, (), (a, ())⟩ : PartyView (OTIn M) (fun _ => Unit)
          [Round.message (spec := noOracleSpec) 0 1 (M × M)] 0))
        (funext fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h))
    · rfl
    · rfl
    · change cond (x 1 : Bool) (x 0).2 (x 0).1 = otOutputs x 1
      dsimp only [otOutputs]
      cases (x 1 : Bool) <;> rfl
  rw [hev, PMF.pure_map]
  rfl

private theorem kernelRun_seqOTSteps_leaky {M : Type} {Out : Fin 2 → Type}
    {State : Fin 2 → Type} (k : ℕ) (query : Fin k → (s : Fin 2) → State s → OTIn M s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M s) → Out s)
    (J : Finset (Fin 2)) (st : (i : Fin 2) → State i) :
    ∃ v : (i : J) →
        Schedule.SubCoins (fun _ _ => Unit) (seqBatchOTSchedule k M) i.val ×
          Schedule.Received
            (Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1 (M × M)])
              (seqBatchOTSchedule k M)) i.val,
      kernelRun (fun _ J' q => (leakyOTSub M).realJoint noOracleWorld J' q) J
          (seqOTSteps k query output) st =
        PMF.pure (v, fun i => output i (st i) fun j =>
          otOutputs (fun s => query j s (st s)) i) := by
  induction k generalizing State with
  | zero =>
    refine ⟨fun _ => ((), ()), ?_⟩
    rw [seqOTSteps, kernelRun]
    exact congrArg PMF.pure (Prod.ext rfl (funext fun i =>
      congrArg (output i (st i)) (funext fun j => j.elim0)))
  | succ k ih =>
    rw [seqOTSteps, kernelRun, realJoint_leakyOTSub, PMF.pure_bind]
    obtain ⟨v_tail, hkr⟩ :=
      ih (State := fun i => State i ×
        (Round.oracle (spec := otSpec M) () (Function.Embedding.refl (Fin 2))).Received i)
      (fun j s p => query j.succ s p.1)
      (fun s p ans => output s p.1 (Fin.cons (p.2 s (by rfl)) ans))
      (fun i => (st i, Round.deliverOracle (spec := otSpec M) (op := ())
        (Function.Embedding.refl (Fin 2)) (otOutputs fun s => query 0 s (st s)) i))
    exact ⟨_, Eq.trans (congrArg (PMF.map _) hkr) (Eq.trans (PMF.pure_map _ _)
      (congrArg PMF.pure (Prod.ext rfl (funext fun i => congrArg (output i (st i))
        (funext fun j => Fin.cases rfl (fun _ => rfl) j)))))⟩

/-- Composed `b2yProtocol (k + 1) (BitString ℓ)` using `seqBatchOT` instantiated with
`leakyOTSub`; taking `k + 1` ensures at least one wire (`0`) exists to leak. -/
@[expose] noncomputable def b2yLeakyProtocol (k ℓ : ℕ) :
    Protocol 2 noOracleSpec
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString ℓ × Bool) × BitString ℓ × Bool)])
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (fun _ => BitString (k + 1))
      (Schedule.ComposedCoins
        (fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
          (fun _ _ => Unit) (fun _ => Unit) (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (YaoPartyType (k + 1) (BitString ℓ)) :=
  (b2yProtocol (k + 1) (BitString ℓ)).compose fun _ =>
    (seqBatchOT (k + 1) (BitString ℓ × Bool)).compose fun _ =>
      leakyOTSub (BitString ℓ × Bool)

private theorem realJoint_seqBatchOT_leakyOTSub (k : ℕ) (M : Type) (J : Finset (Fin 2))
    (q : (s : Fin 2) → (batchOTSpec (k + 1) M).Query () s) :
    ∃ v : (i : J) →
        PartyView ((batchOTSpec (k + 1) M).Query ())
          (Schedule.ComposedCoins (spec₁ := otSpec M) (fun _ _ => Unit) (fun _ => Unit)
            (seqBatchOTSchedule (k + 1) M))
          (Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1 (M × M)])
            (seqBatchOTSchedule (k + 1) M)) i.val,
      ((seqBatchOT (k + 1) M).compose fun _ => leakyOTSub M).realJoint noOracleWorld J q =
        PMF.pure (v, batchOTAnswer q) ∧
      (∀ h1 : (1 : Fin 2) ∈ J, ((v ⟨1, h1⟩).received.1 (by rfl)) = batchOTQueryAt 0 0 (q 0)) := by
  rw [Protocol.realJoint_compose_eq_kernelRun, seqBatchOT, ProbComp.eval_pi_pure, PMF.pure_bind,
    seqOTSteps, kernelRun, realJoint_leakyOTSub, PMF.pure_bind]
  obtain ⟨v_tail, hkr⟩ := kernelRun_seqOTSteps_leaky k
    (State := fun i => ((batchOTSpec (k + 1) M).Query () i × Unit) ×
      (Round.oracle (spec := otSpec M) () (Function.Embedding.refl (Fin 2))).Received i)
    (fun j s p => batchOTQueryAt j.succ s p.1.1)
    (fun s p ans => batchOTAnswerOfRounds s (Fin.cons (p.2 s (by rfl)) ans)) J
    (fun i => ((q i, ()), Round.deliverOracle (spec := otSpec M) (op := ())
      (Function.Embedding.refl (Fin 2)) (otOutputs fun s => batchOTQueryAt 0 s (q s)) i))
  refine ⟨_, Eq.trans (congrArg (PMF.map _) (congrArg (PMF.map _) hkr))
    (Eq.trans (congrArg (PMF.map _) (PMF.pure_map _ _)) (Eq.trans (PMF.pure_map _ _)
      (congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))))), fun _ => rfl⟩
  change batchOTAnswerOfRounds i (Fin.cons (otOutputs (fun s => batchOTQueryAt 0 s (q s)) i)
    fun j : Fin k => otOutputs (fun s => batchOTQueryAt j.succ s (q s)) i) = batchOTAnswer q i
  rw [show (Fin.cons (otOutputs (fun s => batchOTQueryAt 0 s (q s)) i)
        fun j : Fin k => otOutputs (fun s => batchOTQueryAt j.succ s (q s)) i) =
      fun j : Fin (k + 1) => otOutputs (fun s => batchOTQueryAt j s (q s)) i from
    funext fun j => Fin.cases rfl (fun _ => rfl) j]
  simp only [otOutputs_batchOTQueryAt, batchOTAnswerOfRounds_batchOTRoundAnswers]

/-- Corrupted-receiver distinguisher extracting the leaked `true`-branch wire label key from round
`0` of `leakyOTSub` and comparing it to the real garbler's `true`-branch key
`(out 0).key 0 true`. -/
@[expose] def b2yLeakyDist (k ℓ : ℕ) :
    ((i : ({1} : Finset (Fin 2))) → PartyView (fun _ => BitString (k + 1))
      (Schedule.ComposedCoins (spec₁ := batchOTSpec (k + 1) (BitString ℓ × Bool))
        (Coins₂ := fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
          (fun _ _ => Unit) (fun _ => Unit)
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString ℓ × Bool) × BitString ℓ × Bool)])
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (b2ySchedule (k + 1) (BitString ℓ))) i.val) ×
      ((i : Fin 2) → YaoPartyType (k + 1) (BitString ℓ) i) → ProbComp Bool :=
  fun (views, out) =>
    let v1 := views ⟨1, by simp⟩
    let (_, leakedPair) := v1.received.1 rfl
    let (leaked, _) := leakedPair
    pure (decide (leaked = (out 0).key 0 true))

private theorem eval_b2yLeakyProtocol_realJoint (k ℓ : ℕ) (J : Finset (Fin 2))
    (x : (i : Fin 2) → BitString (k + 1)) :
    (b2yLeakyProtocol k ℓ).realJoint noOracleWorld J x =
      (ProbComp.eval (ProbComp.uniform (YGarblerShare (k + 1) (BitString ℓ)))).map fun g =>
        let q : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s :=
          fun s => Fin.cases
            (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
            (fun j c => b2yBitOffer g j (x 0 j) c) (fun _ => x 1) s
        let v := Classical.choose (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
          (subCoalition (Function.Embedding.refl (Fin 2)) J) q)
        (fun i : J =>
          ⟨x i.val, (twoPartyCoinsOf g i.val,
            (pushTupleRestrict (Function.Embedding.refl (Fin 2)) J (fun s => (v s).coins) i, ())),
            Schedule.Received.append
              (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J _
                (fun s => (v s).received) i) ()⟩,
          Fin.cases (motive := fun i => YaoPartyType (k + 1) (BitString ℓ) i)
            g (fun _ j => g.label j ((x 0 + x 1) j))) := by
  rw [b2yLeakyProtocol, Protocol.realJoint_compose_eq_kernelRun, b2yProtocol,
    eval_pi_sampleTwoPartyCoins, PMF.bind_map, ProbComp.eval_uniform, ← PMF.bind_pure_comp]
  refine congrArg (PMF.uniformOfFintype (YGarblerShare (k + 1) (BitString ℓ))).bind
    (funext fun g => ?_)
  dsimp only [kernelRun, Function.comp_apply]
  set q : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s := fun s =>
    Fin.cases (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
      (fun j c => b2yBitOffer g j (x 0 j) c) (fun _ => x 1) s
  rw [(congrArg (fun q' => ((seqBatchOT (k + 1) (BitString ℓ × Bool)).compose fun _ =>
      leakyOTSub (BitString ℓ × Bool)).realJoint noOracleWorld
      (subCoalition (Function.Embedding.refl (Fin 2)) J) q')
      (funext fun s => by fin_cases s <;> rfl)).trans
    (Classical.choose_spec (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
      (subCoalition (Function.Embedding.refl (Fin 2)) J) q)).1,
    PMF.pure_bind, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))
  fin_cases i
  · rfl
  · exact funext fun j => b2y_correct ⟨x 0, x 1⟩ g j

/-- Against coalition `∅`, `b2yLeakyProtocol` remains exact `0`-error indistinguishable from
`b2yFunctionality` for **every** single-OT simulator family `S₂` and over arbitrary
`{Resource, Within}`, establishing a sharp `{1}` vs `∅` channel separation. -/
theorem b2y_leakyOT_empty_indistinguishableWithin {Resource : Type*} (k ℓ : ℕ)
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator
        [Round.message (spec := noOracleSpec) 0 1 ((BitString ℓ × Bool) × BitString ℓ × Bool)]
        (OTIn (BitString ℓ × Bool)) (fun _ => Unit) (OTOut (BitString ℓ × Bool)) J)
    (x : ℕ → (i : Fin 2) → BitString (k + 1))
    (Within : ℕ → Resource → _ → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => b2yProtocol (k + 1) (BitString ℓ))
        (fun _ => b2yFunctionality (k + 1) (BitString ℓ)) (fun _ => ∅)
        (fun _ J => b2ySim (k + 1) (BitString ℓ) J)
        (fun n _ J => composeSim (seqBatchOT (k + 1) (BitString ℓ × Bool))
          (seqBatchOTSim (k + 1) (BitString ℓ × Bool) J) (fun _ => S₂ n)) x)
      (composeRealGame (fun _ => b2yProtocol (k + 1) (BitString ℓ)) (fun _ => noOracleWorld)
        (fun _ _ => (seqBatchOT (k + 1) (BitString ℓ × Bool)).compose fun _ =>
          leakyOTSub (BitString ℓ × Bool))
        (fun _ => ∅) x)
      Within (fun _ _ => 0) := by
  have h := b2yComposeSeqBatchOT_indistinguishableWithin_of_statistical
    (Coins₂ := fun _ _ => Unit)
    (fun _ => k + 1) (fun _ => BitString ℓ) (fun _ => noOracleWorld)
    (fun _ => leakyOTSub (BitString ℓ × Bool)) S₂
    ∅ x (fun _ => 0) (fun n q d => by
      rw [semiHonestAdvantage, ProbComp.eval_bind,
        ProtocolFamily.realJoint_empty_eq_map_outputs (leakyOTSub (BitString ℓ × Bool)),
        ProtocolFamily.idealJoint_empty_eq_map_outputs (otFunctionality (BitString ℓ × Bool)),
        realJoint_leakyOTSub, PMF.pure_map, otFunctionality, Functionality.ofDeterministic,
        ProbComp.eval_pure, Game.advantage_self])
    Within
  exact fun n r D hW => (h n r D hW).trans_eq (mul_zero _)

private def yGarblerSplitEquiv (k ℓ : ℕ) :
    YGarblerShare (k + 1) (BitString ℓ) ≃
      BitString ℓ ×
        (BitString ℓ × (BitString (k + 1) × (Fin k → BitString ℓ × BitString ℓ))) where
  toFun g := (g.key 0 true, (g.key 0 false, (g.perm,
    fun j => (g.key j.succ false, g.key j.succ true))))
  invFun
    | (k01, k00, perm, rest) =>
      { key j b := match j with
          | ⟨0, _⟩ => if b then k01 else k00
          | ⟨j' + 1, h⟩ =>
            let p := rest ⟨j', Nat.lt_of_succ_lt_succ h⟩
            if b then p.2 else p.1
        perm := perm }
  left_inv g := by
    ext j b
    · cases j using Fin.cases with
      | zero => cases b <;> rfl
      | succ j' => cases b <;> rfl
    · rfl
  right_inv
    | (_, _, _, _) => rfl

/-- **Exact `1 - (2 ^ ℓ)⁻¹` inactive-label break (`I = {1}`):** on the zero input `0` (`(0, 0)`),
`leakyOTSub` lets corrupted receiver `1` recover wire `0`'s inactive `true`-branch key
`g.key 0 true`, so every simulator `S` for `b2yFunctionality (k + 1) (BitString ℓ)` on `{1}`
incurs exact advantage `1 - ((2 : ℝ≥0) ^ ℓ)⁻¹` against `b2yLeakyDist k ℓ` (`0` at `ℓ = 0`). -/
theorem advantage_b2y_leakyOT_eq (k ℓ : ℕ)
    (S : CoalitionSimulator
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString ℓ × Bool) × BitString ℓ × Bool)])
          (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (fun _ => BitString (k + 1))
      (Schedule.ComposedCoins
        (Coins₂ := fun _ => Schedule.ComposedCoins (spec₁ := otSpec (BitString ℓ × Bool))
          (fun _ _ => Unit) (fun _ => Unit) (seqBatchOTSchedule (k + 1) (BitString ℓ × Bool)))
        (TwoPartyCoins (YGarblerShare (k + 1) (BitString ℓ)))
        (b2ySchedule (k + 1) (BitString ℓ)))
      (YaoPartyType (k + 1) (BitString ℓ)) {1}) :
    semiHonestAdvantage (b2yLeakyProtocol k ℓ) noOracleWorld
        (b2yFunctionality (k + 1) (BitString ℓ)) {1} S 0 (b2yLeakyDist k ℓ) =
      1 - ((2 : ℝ≥0) ^ ℓ)⁻¹ := by
  have hreal : ((b2yLeakyProtocol k ℓ).realJoint noOracleWorld {1} 0).bind
      (fun r => ProbComp.eval (b2yLeakyDist k ℓ r)) = PMF.pure true := by
    rw [eval_b2yLeakyProtocol_realJoint, PMF.bind_map]
    refine (congrArg (ProbComp.eval (ProbComp.uniform _)).bind (funext fun g => ?_)).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_apply, b2yLeakyDist]
    rw [ProbComp.eval_pure]
    let qg : (s : Fin 2) → (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s := fun s =>
      Fin.cases (motive := fun s => (batchOTSpec (k + 1) (BitString ℓ × Bool)).Query () s)
        (fun j c => b2yBitOffer g j ((0 : Fin 2 → BitString (k + 1)) 0 j) c)
        (fun _ => (0 : Fin 2 → BitString (k + 1)) 1) s
    have hhead := (Classical.choose_spec (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool)
      (subCoalition (Function.Embedding.refl (Fin 2)) {1}) qg)).2 (by simp)
    have hleaked : ((Schedule.Received.append (sc₂ := ([] : Schedule 2 noOracleSpec))
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _ (fun s =>
          (Classical.choose (realJoint_seqBatchOT_leakyOTSub k (BitString ℓ × Bool) (subCoalition
            (Function.Embedding.refl (Fin 2)) {1}) qg) s).received) ⟨1, by simp⟩) ()).1
        (by rfl)).2.1 = g.key 0 true :=
      (congrArg (fun p : (BitString ℓ × Bool) × (BitString ℓ × Bool) => p.2.1) hhead).trans rfl
    refine congrArg PMF.pure (decide_eq_true ?_)
    convert hleaked
    rfl
  let e := yGarblerSplitEquiv k ℓ
  let x0 : (i : Fin 2) → BitString (k + 1) := 0
  let fOut (g : YGarblerShare (k + 1) (BitString ℓ)) (i : Fin 2) :
      YaoPartyType (k + 1) (BitString ℓ) i := Fin.cases g (fun _ j => g.label j ((x0 0 + x0 1) j)) i
  have hideal : Game.succProbability (ProbComp.eval
      (idealJoint (b2yFunctionality (k + 1) (BitString ℓ)) {1} S x0 >>= b2yLeakyDist k ℓ)) =
      ((2 : ℝ≥0) ^ ℓ)⁻¹ := by
    rw [ProbComp.eval_bind, idealJoint, b2yFunctionality]
    simp only [pmf_norm, ProbComp.eval_uniform, b2yLeakyDist]
    have hS_indep : ∀ (k01 : BitString ℓ) (r : _), ({1} : Finset (Fin 2)).restrict
        (fOut (e.symm (k01, r))) = ({1} : Finset (Fin 2)).restrict (fOut (e.symm (0, r))) :=
      fun _ _ => funext fun ⟨i, hi⟩ => by
        obtain rfl : i = 1 := Finset.mem_singleton.mp hi
        exact funext fun j => Fin.cases rfl (fun _ => rfl) j
    change Game.succProbability ((PMF.uniformOfFintype (YGarblerShare (k + 1) (BitString ℓ))).bind
      fun g => (ProbComp.eval (S (({1} : Finset (Fin 2)).restrict x0)
        (({1} : Finset (Fin 2)).restrict (fOut g)))).bind fun v =>
        PMF.pure (decide (((v ⟨1, by simp⟩).received.1 rfl).2.1 = g.key 0 true))) = _
    rw [← Probability.PMF.uniformOfFintype_bind_bind_equiv e.symm, PMF.bind_comm]
    refine Game.succProbability_bind_eq_of_support _ fun r _ => ?_
    refine (congrArg Game.succProbability (by
      calc _ = (PMF.uniformOfFintype (BitString ℓ)).bind fun k01 =>
            (ProbComp.eval (S (({1} : Finset (Fin 2)).restrict x0)
              (({1} : Finset (Fin 2)).restrict (fOut (e.symm (0, r)))))).bind fun v =>
              PMF.pure (decide (((v ⟨1, by simp⟩).received.1 rfl).2.1 = k01)) :=
            congrArg _ (funext fun k01 => by
              rw [hS_indep k01 r]
              rfl)
        _ = (ProbComp.eval (S (({1} : Finset (Fin 2)).restrict x0) (({1} : Finset
              (Fin 2)).restrict (fOut (e.symm (0, r)))))).bind fun v =>
              (PMF.uniformOfFintype (BitString ℓ)).bind fun k01 => (PMF.pure (((v ⟨1,
                by simp⟩).received.1 rfl).2.1)).map fun k' => decide (k' = k01) := by
            simp only [PMF.pure_map]
            pmf_swap)).trans ?_
    rw [Game.succProbability_bind_uniformOfFintype_decide_eq]
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [semiHonestAdvantage, hreal, Game.advantage_pure_true, Game.failProbability_eq, hideal]

/-! #### 3b. Unmasked `r = 0` `B2A` break (0 correctness error, `1 - (2 ^ k)⁻¹` privacy break) -/

/-- Unmasked `B2A` protocol setting all random share masks to `0 : ZMod (2 ^ k)`. -/
def unmaskedB2AProtocol (k : ℕ) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (b2aSchedule k) (fun _ => BitString k)
      (fun _ => Unit) (fun _ => ZMod (2 ^ k)) where
  sampleCoins _ := pure ()
  steps := Steps.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ())
    (parties := Function.Embedding.refl (Fin 2))
    (fun s => Fin.cases
      (motive := fun s => BitString k × Unit → (batchOTSpec k (ZMod (2 ^ k))).Query () s)
      (fun st j c => b2aBitOffer k j (st.1 j) 0 c) (fun _ st => st.1) s)
    (Steps.done fun s => Fin.cases
      (motive := fun s =>
        (BitString k × Unit) ×
          (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
            (Function.Embedding.refl (Fin 2))).Received s →
          ZMod (2 ^ k))
      (fun _ => 0) (fun j p => ∑ m : Fin k, p.2 j.succ rfl m) s)

/-- `unmaskedB2AProtocol k` preserves exact additive-sum reconstruction (`0` correctness error):
party `0` deterministically outputs `0` and party `1` outputs
`BitString.equivZModPow2 k (x 0 + x 1)`. -/
theorem evalWith_unmaskedB2AProtocol (k : ℕ) (x : (i : Fin 2) → BitString k) :
    (unmaskedB2AProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x =
      PMF.pure
        (fun i => ⟨x i, (),
          (Round.deliverOracle (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ())
            (Function.Embedding.refl (Fin 2))
            (batchOTAnswer fun s => Fin.cases
              (motive := fun s => (batchOTSpec k (ZMod (2 ^ k))).Query () s)
              (fun j c => b2aBitOffer k j (x 0 j) 0 c) (fun _ => x 1) s) i, ())⟩,
        fun i => Fin.cases (motive := fun _ => ZMod (2 ^ k))
          0 (fun _ => BitString.equivZModPow2 k (x 0 + x 1)) i) := by
  rw [Protocol.evalWith_eq, unmaskedB2AProtocol, ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [pmf_norm, Steps.evalWith_oracle, Steps.evalWith_done, batchOTWorld, ProbComp.eval_pure]
  apply congrArg PMF.pure
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · rfl
    · have hc := b2a_correct k ⟨x 0, x 1⟩ (fun _ => 0)
      change ∑ j : Fin k, (0 : ZMod (2 ^ k)) + ∑ m : Fin k, b2aBitOffer k m (x 0 m) 0 (x 1 m) =
        BitString.equivZModPow2 k (x 0 + x 1) at hc
      change ∑ m : Fin k, b2aBitOffer k m (x 0 m) 0 (x 1 m) = BitString.equivZModPow2 k (x 0 + x 1)
      simpa only [Finset.sum_const_zero, zero_add] using hc

/-- Output-inspecting distinguisher checking whether party `0`'s `B2A` output equals `0`. -/
@[expose] def unmaskedB2ADist (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView (fun _ => BitString k) (fun _ => Unit) (b2aSchedule k) i) ×
      ((i : Fin 2) → ZMod (2 ^ k)) → ProbComp Bool :=
  fun res => pure (decide (res.2 0 = 0))

/-- **Exact `1 - (2 ^ k)⁻¹` privacy break for unmasked `B2A`:** despite preserving additive-sum
reconstruction (`0` correctness error), omitting the additive share mask breaks output-share
uniformity / joint simulation of the randomized `b2aFunctionality` (where `res.2 0` is uniform on
`ZMod (2 ^ k)` rather than constant `0`), causing every simulator `S` (even for `I = ∅`) to suffer
exact advantage `1 - ((2 : ℝ≥0) ^ k)⁻¹` against `unmaskedB2ADist k I`. -/
theorem advantage_unmaskedB2A_eq (k : ℕ) (I : Finset (Fin 2)) (x : (i : Fin 2) → BitString k)
    (S : CoalitionSimulator (b2aSchedule k) (fun _ => BitString k) (fun _ => Unit)
      (fun _ => ZMod (2 ^ k)) I) :
    semiHonestAdvantage (unmaskedB2AProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (b2aFunctionality k) I S x (unmaskedB2ADist k I) = 1 - ((2 : ℝ≥0) ^ k)⁻¹ := by
  have hreal :
      ((unmaskedB2AProtocol k).realJoint (batchOTWorld k (ZMod (2 ^ k))) I x).bind
          (fun r => ProbComp.eval (unmaskedB2ADist k I r)) = PMF.pure true := by
    rw [Protocol.realJoint, evalWith_unmaskedB2AProtocol, PMF.pure_map, PMF.pure_bind]
    simp [unmaskedB2ADist]
  have hideal :
      Game.succProbability (ProbComp.eval
        (idealJoint (b2aFunctionality k) I S x >>= unmaskedB2ADist k I)) =
        ((2 : ℝ≥0) ^ k)⁻¹ := by
    rw [ProbComp.eval_bind, idealJoint, b2aFunctionality, ProbComp.eval_bind,
      ProbComp.eval_sampleAdditiveShares_two]
    have hdist : ∀ (u₀ : ZMod (2 ^ k))
        (v : (i : I) → PartyView (fun _ => BitString k) (fun _ => Unit) (b2aSchedule k) i),
        ProbComp.eval (unmaskedB2ADist k I (v, fun i : Fin 2 =>
          Fin.cases (motive := fun _ => ZMod (2 ^ k)) u₀
            (fun _ => BitString.equivZModPow2 k (x 0 + x 1) - u₀) i)) =
          PMF.pure (decide (u₀ = 0)) := fun u₀ v => by
      dsimp only [unmaskedB2ADist]
      rw [ProbComp.eval_pure]
      refine congrArg PMF.pure ?_
      by_cases hu : u₀ = 0 <;> simp [hu]
    simp only [pmf_norm, hdist, PMF.bind_const]
    rw [Game.succProbability_eq_iff_apply_true_eq,
      Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]
    simp
  rw [semiHonestAdvantage, hreal, Game.advantage_pure_true, Game.failProbability_eq, hideal]

/-! #### 3c. Noisy zeroed OT world matching the `CloseTo` perturbation bound -/

/-- Perturbed `batchOTSpec k M` world leaving party `0`'s `Unit` answer intact and returning
`0 : Fin k → M` to party `1` with probability `(min (b + 1) a) / (b + 1)` (`a / (b + 1)` when
`a ≤ b + 1`), and `batchOTAnswer q` otherwise. -/
@[expose] noncomputable def noisyZeroBatchOTWorld (k : ℕ) (M : Type) [Zero M]
    (a b : ℕ) : MultiOracleWorld (batchOTSpec k M) :=
  fun _ q => do
    let fail ← (fun u : Fin (b + 1) => decide (u.val < a)) <$> ProbComp.unifFin b
    pure (if fail then
      fun s => Fin.cases (motive := fun s => (batchOTSpec k M).Answer () s)
        () (fun _ _ => (0 : M)) s
    else batchOTAnswer q)

/-- `noisyZeroBatchOTWorld k M a b` lies within statistical distance `(a : ℝ≥0∞) / (b + 1)` of
`batchOTWorld k M` for all `a b : ℕ` (its exact failure probability `(min (b + 1) a) / (b + 1)`
equals `a / (b + 1)` when `a ≤ b + 1`). -/
theorem closeTo_batchOTWorld_noisyZero (k : ℕ) (M : Type) [Zero M] (a b : ℕ)
    (q : (s : Fin 2) → (batchOTSpec k M).Query () s) :
    CloseTo (ProbComp.eval (batchOTWorld k M () q))
      (ProbComp.eval (noisyZeroBatchOTWorld k M a b () q)) ((a : ℝ≥0∞) / (b + 1)) := by
  let coin : PMF Bool :=
    (PMF.uniformOfFintype (Fin (b + 1))).map fun u : Fin (b + 1) => decide (u.val < a)
  let zeroAns : (s : Fin 2) → (batchOTSpec k M).Answer () s :=
    fun s => Fin.cases (motive := fun s => (batchOTSpec k M).Answer () s)
      () (fun _ _ => (0 : M)) s
  have hc : CloseTo coin (PMF.pure false) ((a : ℝ≥0∞) / (b + 1)) := by
    rw [closeTo_pure_iff]
    have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
    rw [hcompl, PMF.toOuterMeasure_apply_singleton, uniformFin_decide_lt]
    push_cast
    gcongr
    exact Nat.min_le_right _ _
  have hnoise : ProbComp.eval (noisyZeroBatchOTWorld k M a b () q) =
      coin.map fun fail => if fail then zeroAns else batchOTAnswer q := by
    rw [noisyZeroBatchOTWorld, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_unifFin,
      show (fun fail : Bool =>
          ProbComp.eval (pure (if fail then zeroAns else batchOTAnswer q))) =
        PMF.pure ∘ (fun fail : Bool => if fail then zeroAns else batchOTAnswer q)
        from funext fun fail => ProbComp.eval_pure _,
      PMF.bind_pure_comp]
  rw [batchOTWorld, ProbComp.eval_pure, hnoise]
  simpa only [PMF.pure_map, Bool.false_eq_true, ↓reduceIte] using
    (hc.map fun fail => if fail then zeroAns else batchOTAnswer q).symm

/-- Distinguisher checking whether `b2aProtocol`'s additive shares fail to reconstruct `0`. -/
@[expose] def b2aNoisyDist (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (b2aSchedule k) i) × ((i : Fin 2) → ZMod (2 ^ k)) → ProbComp Bool :=
  fun res => pure (decide (res.2 0 + res.2 1 ≠ 0))

private theorem map_sum_uniformOfFintype_zmod (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map (fun r => ∑ j : Fin k, r j) =
      PMF.uniformOfFintype (ZMod (2 ^ k)) := by
  cases k with
  | zero =>
    have huniq : Subsingleton (ZMod (2 ^ 0)) := show Subsingleton (ZMod 1) from inferInstance
    exact Probability.PMF.eq_of_subsingleton _ _
  | succ k' => exact PMF.uniformOfFintype_map_sum Finset.univ Finset.univ_nonempty

private theorem prob_sum_uniform_zmod_ne_zero (k : ℕ) :
    ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
      PMF.pure (decide ((∑ j : Fin k, r j) ≠ 0))) true = 1 - ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have hmap :
      ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind fun r =>
        PMF.pure (decide ((∑ j : Fin k, r j) ≠ 0))) =
        (PMF.uniformOfFintype (ZMod (2 ^ k))).map fun z => !decide (z = 0) := by
    rw [show (fun r : Fin k → ZMod (2 ^ k) => PMF.pure (decide ((∑ j : Fin k, r j) ≠ 0))) =
        PMF.pure ∘ (fun z => !decide (z = 0)) ∘ (fun r : Fin k → ZMod (2 ^ k) => ∑ j, r j)
        from by funext r; simp [decide_not],
      PMF.bind_pure_comp, ← PMF.map_comp, map_sum_uniformOfFintype_zmod k]
  rw [hmap, Probability.PMF.map_not_true, Probability.PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, ZMod.card]
  simp

/-- **Exact `(a / (b + 1)) * (1 - (2 ^ k)⁻¹)` advantage in `noisyZeroBatchOTWorld`:** for
`a ≤ b + 1`, on zero inputs `fun _ _ => false`, `b2aProtocol k` with `noisyZeroBatchOTWorld k _ a b`
achieves nonzero-sum failure against every simulator `S` with exact advantage
`((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹)` (matching `closeTo_batchOTWorld_noisyZero` up to
the `(1 - (2 ^ k)⁻¹)` factor; `0` at `k = 0`). -/
theorem advantage_b2a_noisyZero_eq (k a b : ℕ) (hab : a ≤ b + 1) (I : Finset (Fin 2))
    (S : CoalitionSimulator (b2aSchedule k) (fun _ => BitString k)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I) :
    semiHonestAdvantage (b2aProtocol k) (noisyZeroBatchOTWorld k (ZMod (2 ^ k)) a b)
      (b2aFunctionality k) I S (fun _ _ => false) (b2aNoisyDist k I) =
      ((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹) := by
  have hideal : ProbComp.eval (idealJoint (b2aFunctionality k) I S (fun _ _ => false) >>=
      b2aNoisyDist k I) = PMF.pure false := by
    rw [ProbComp.eval_bind, idealJoint, b2aFunctionality, ProbComp.eval_bind, show (fun (_ : Fin 2)
        (_ : Fin k) => false) 0 + (fun _ _ => false) 1 = 0 from rfl, show BitString.equivZModPow2
        k 0 = 0 by simp [BitString.equivZModPow2_eq_sum], ProbComp.eval_sampleAdditiveShares_two]
    simp only [pmf_norm, b2aNoisyDist, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_zero,
      Fin.cases_succ, zero_sub, add_neg_cancel, ne_eq, not_true_eq_false, decide_false,
      PMF.bind_const]
  let p : ProbComp Bool := (fun u : Fin (b + 1) => decide (u.val < a)) <$> ProbComp.unifFin b
  have hcoin : ProbComp.eval p true = (a : ℝ≥0∞) / (b + 1) := by
    rw [ProbComp.eval_map, ProbComp.eval_unifFin, uniformFin_decide_lt, Nat.min_eq_right hab]
    push_cast
    rfl
  have hreal : Game.succProbability (((b2aProtocol k).realJoint (noisyZeroBatchOTWorld k
      (ZMod (2 ^ k)) a b) I (fun _ _ => false)).bind fun r => ProbComp.eval (b2aNoisyDist k I r))
      = ((a : ℝ≥0) / (b + 1)) * (1 - ((2 : ℝ≥0) ^ k)⁻¹) := by
    have hout : ∀ (r : Fin k → ZMod (2 ^ k)) (ans : (s : Fin 2) → (batchOTSpec k
        (ZMod (2 ^ k))).Answer () s),
        Fin.cases (motive := fun i => (BitString k × TwoPartyCoins (Fin k → ZMod (2 ^ k)) i) ×
          (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
            (Function.Embedding.refl (Fin 2))).Received i → ZMod (2 ^ k))
          (fun ((_, r'), _) => ∑ j : Fin k, r' j) (fun j (_, recv) => ∑ m : Fin k,
            recv j.succ rfl m) 0 ((fun _ => false, twoPartyCoinsOf r 0), Round.deliverOracle
            (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ()) (Function.Embedding.refl (Fin 2))
            ans 0) +
        Fin.cases (motive := fun i => (BitString k × TwoPartyCoins (Fin k → ZMod (2 ^ k)) i) ×
          (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
            (Function.Embedding.refl (Fin 2))).Received i → ZMod (2 ^ k))
          (fun ((_, r'), _) => ∑ j : Fin k, r' j) (fun j (_, recv) => ∑ m : Fin k,
            recv j.succ rfl m) 1 ((fun _ => false, twoPartyCoinsOf r 1), Round.deliverOracle
            (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ()) (Function.Embedding.refl (Fin 2))
            ans 1) = (∑ j : Fin k, r j) + ∑ m : Fin k, ans 1 m := fun r ans => by
      rw [Round.deliverOracle_refl_eq, Round.deliverOracle_refl_eq]
      rfl
    rw [Protocol.realJoint, Protocol.evalWith_eq, b2aProtocol, eval_pi_sampleTwoPartyCoins,
      PMF.map_bind, PMF.bind_map, PMF.bind_bind]
    simp only [Steps.evalWith_oracle, Steps.evalWith_done, noisyZeroBatchOTWorld]
    rw [show ((fun u : Fin (b + 1) => decide (u.val < a)) <$> ProbComp.unifFin b) = p from rfl]
    simp only [pmf_norm, ProbComp.eval_pure, Protocol.outputOfView, Steps.outputAt, b2aNoisyDist]
    dsimp only [Prod.map, id_eq]
    rw [PMF.bind_comm, Game.succProbability, PMF.bind_apply, tsum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true, hcoin]
    simp_rw [hout, show (fun m : Fin k => (fun s : Fin 2 => Fin.cases (motive := fun s =>
      (batchOTSpec k (ZMod (2 ^ k))).Answer () s) () (fun _ _ => (0 : ZMod (2 ^ k))) s) 1 m) =
      fun _ => (0 : ZMod (2 ^ k)) from rfl]
    refine (congrArg ENNReal.toNNReal (congrArg₂ (· + ·) (mul_eq_zero_of_right _ ?_)
      (congrArg _ (by simpa [Finset.sum_const_zero] using prob_sum_uniform_zmod_ne_zero k)))).trans
      ?_
    · refine (congrArg (fun f => ((PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).bind f) true)
        (funext fun a => congrArg PMF.pure (decide_eq_false (not_not.mpr ((b2a_correct k ⟨0, 0⟩
          a).trans (by simp [BShare.secret, BitString.equivZModPow2_eq_sum])))))).trans ?_
      simp
    · rw [zero_add, show 1 - ((2 : ℝ≥0∞) ^ k)⁻¹ = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞)) by
        rw [ENNReal.coe_sub, ENNReal.coe_inv (by positivity)]
        push_cast
        rfl]
      ennreal_to_nnreal
  rw [semiHonestAdvantage, hideal, Game.advantage_pure_false_left, hreal]

/-! #### 3d. Corrupted `YShare` colour-bit (`flipYShareBit0`) sharpness -/

/-- Flipping party `1`'s active colour bit at wire `0` of a `YShare (k + 1) L`. -/
@[expose] def flipYShareBit0 {k : ℕ} {L : Type} (sh : YShare (k + 1) L) : YShare (k + 1) L where
  garbler := sh.garbler
  active j := if j = 0 then ((sh.active 0).1, !(sh.active 0).2) else sh.active j

/-- Flipping party `1`'s active colour bit at wire `0` violates `YShare.Valid` and forces
`y2bProtocol`'s output shares `res.2 0 + res.2 1` to fail `= secret` (at wire `0`) with
probability `1`. -/
theorem y2b_flipYShareBit0_error {k : ℕ} {L : Type} (secret : BitString (k + 1))
    (sh : YShare (k + 1) L) (hval : sh.Valid secret) :
    ¬ (flipYShareBit0 sh).Valid secret ∧
      ((y2bProtocol (k + 1) L).evalWith noOracleWorld
          (Fin.cases (motive := fun i => YaoPartyType (k + 1) L i) (flipYShareBit0 sh).garbler
            (fun _ => (flipYShareBit0 sh).active))).map
          (fun res => decide (res.2 0 + res.2 1 = secret)) =
        PMF.pure false := by
  constructor
  · intro hv
    have h0 := hv 0
    have h1 := hval 0
    simp only [flipYShareBit0, ↓reduceIte] at h0
    rw [h1] at h0
    exact (Bool.not_eq_self _).mp (congrArg Prod.snd h0)
  · rw [Protocol.evalWith_eq, y2bProtocol, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [Steps.evalWith_done, PMF.pure_map, y2bLocalMap]
    refine congrArg PMF.pure (decide_eq_false fun heq => ?_)
    have h0 := congrFun heq 0
    have hv0 := hval 0
    have hcol : (flipYShareBit0 sh).active 0 = ((sh.active 0).1, !(sh.active 0).2) := by
      simp [flipYShareBit0]
    change sh.garbler.perm 0 + ((flipYShareBit0 sh).active 0).2 = secret 0 at h0
    rw [hcol, hv0, YGarblerShare.label] at h0
    dsimp only at h0
    revert h0
    cases sh.garbler.perm 0 <;> cases secret 0 <;> decide

end Cslib.Crypto.Protocols.MPC.ABY

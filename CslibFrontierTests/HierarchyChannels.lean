/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.EnvironmentCode
import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyAccess
import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironment
import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.HierarchyChannels
meta import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.HierarchyChannels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the hierarchy with bounded computable affine channels on radix identifiers

Evaluation checks exercise least-prime search at the zero-identifier boundary, a composite lower
bound, and a prime lower bound. The formal examples use minimality and binary-length bounds and
verify the retained channel interface with the new computable side.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.HierarchyChannels

open Finset Matrix Cslib.LogSpaceDerandomization Cslib.Probability

-- Both parameters execute using natural arithmetic: these checks do not evaluate a real ceiling.
/-- info: [2, 11, 17, 2, 2] -/
#guard_msgs in
#eval [stageModulus (fun _ => 0) 0, stageModulus (fun _ => 0) 3,
  stageModulus (fun _ => 17) 3, stageSide (fun _ => 0) 0, stageSide (fun _ => 5) 2]

-- A prime identifier bound above the power-of-two bound is selected exactly.
example : stageModulus (fun _ => 17) 3 = 17 := by
  apply le_antisymm (stageModulus_le_of_prime _ _ (by decide) (by norm_num))
  simpa using le_stageModulus (fun _ => 17) 3

private theorem modulus_five : stageModulus (fun _ => 5) 2 = 5 := by
  apply le_antisymm (stageModulus_le_of_prime _ _ (by decide) (by norm_num))
  simpa using le_stageModulus (fun _ => 5) 2

-- The arithmetic side agrees with the nonintegral mathematical ratio ceil(5/4).
example : stageSide (fun _ => 5) 2 = 2 ∧
    ⌈(stageModulus (fun _ => 5) 2 : ℝ) * (2⁻¹ : ℝ) ^ 2⌉₊ = 2 := by
  have h : stageSide (fun _ => 5) 2 = 2 := by
    norm_num [stageSide, modulus_five, Nat.ceilDiv_eq_add_pred_div]
  exact ⟨h, (stageSide_eq_ceil (fun _ => 5) 2).symm.trans h⟩

-- An identifier bound exponential in the stage index needs only a linear binary-length bound.
example (r l : ℕ) :
    (stageModulus (fun i => 2 ^ (r * i)) l).size ≤ max (l + 1) (r * l + 1) + 1 := by
  simpa only [Nat.size_pow] using size_stageModulus_le (fun i => 2 ^ (r * i)) l

-- At stage two, identifiers below five use modulus five and side two: the actual retention
-- density is 2/5, while the requested stage rate is 1/4. The original uniform constants apply.
example :
    let X := stageChannel 1 (fun _ => 5) (V := fun _ => Fin 5) (fun _ v => v.val) 2
    RetentionChannels X X (1 / 4) (2 / 5) 1 2 2 4 := by
  intro X
  have h := retentionChannels_stageChannel (H := 1) (M := fun _ => 5)
    (V := fun _ => Fin 5) (ident := fun _ v => v.val)
    (fun _ => Fin.val_injective) (fun _ v => v.isLt) 2
  convert h using 1 <;> norm_num [stageSide, modulus_five, Nat.ceilDiv_eq_add_pred_div]

/-- A walk on three time layers: from `0` to `1` and from `1` to `2`, each with probability
`1 / 2`. -/
private noncomputable def C : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 0; 0, 0, 1 / 2; 0, 0, 0]

private theorem hC : C.IsStrictUpperTriangular := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [C]

private theorem hC0 : ∀ x y, 0 ≤ C x y := by
  intro x y; fin_cases x <;> fin_cases y <;> norm_num [C]

private theorem hC1 : C *ᵥ 1 ≤ 1 := by
  intro x; fin_cases x <;> norm_num [C, mulVec, dotProduct, Fin.sum_univ_three]

/-- The probability of reaching layer `2`: `1 / 4`, `1 / 2`, `1`. -/
private noncomputable def p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1]

/-- The final-success reward: one at layer `2`. -/
private noncomputable def e₀ : Fin 3 → ℝ := ![0, 0, 1]

private theorem hp : (1 - C) *ᵥ p = e₀ := by
  ext i; fin_cases i <;> norm_num [C, p, e₀, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.sub_apply, one_apply]

private theorem hp0 : 0 ≤ p := by intro i; fin_cases i <;> norm_num [p]

private theorem hp1 : p ≤ 1 := by intro i; fin_cases i <;> norm_num [p]

-- Parameters exist for `q = 2 ^ 2` and the affine channel constants.
example : Nonempty (HierarchyParams (2 ^ (1 + 1)) 1 (2 ^ (1 + 1)) (2 ^ (1 + 1)) 4) :=
  HierarchyParams.nonempty (by norm_num) one_pos

/-- The transported reward of stage `l` at the all-primary copy of layer `0`, for the walk with
radix identifiers and the affine stage channels. -/
private noncomputable def W (P : HierarchyParams (2 ^ (1 + 1)) 1 (2 ^ (1 + 1)) (2 ^ (1 + 1)) 4)
    (l : ℕ) : ℝ :=
  let X := stageChannel (1 + 1) (fun l => 3 * (P.m + 1) ^ l)
    (V := fun l => Fin (3 * (P.m + 1) ^ l)) fun _ v => v.val
  (rewardTransport (hierarchyProj P (radixCopyEquiv 3 P.m) X X C)
    (hierarchyCorrection P (radixCopyEquiv 3 P.m) X X C) l *ᵥ e₀)
    (primaryCopy P (V := fun l => Fin (3 * (P.m + 1) ^ l)) (radixCopyEquiv 3 P.m) 0 l)

-- The hierarchy approximates the acceptance probability `1 / 4` from below, within `3 · 2^(-l)`.
private theorem W_bound (P : HierarchyParams (2 ^ (1 + 1)) 1 (2 ^ (1 + 1)) (2 ^ (1 + 1)) 4)
    (l : ℕ) : 0 ≤ 1 / 4 - W P l ∧ 1 / 4 - W P l ≤ 3 * ((2 : ℝ) ^ 1)⁻¹ ^ l := by
  have h := sub_hierarchyReward_le_radix (c := 1) (n := 3) P (S := C) hC hC0 hC1 hp hp0 hp1 0 l
  simpa [W, p] using h

-- From stage `5` on the reward is positive, so acceptance is detected.
example (P : HierarchyParams (2 ^ (1 + 1)) 1 (2 ^ (1 + 1)) (2 ^ (1 + 1)) 4) : 0 < W P 5 := by
  have := (W_bound P 5).2
  norm_num at this ⊢
  linarith

end CslibFrontierTests.HierarchyChannels

/-! Actual global requests distinguish negative endpoints, reset sources and fixed suffixes. -/


namespace CslibFrontierTests.HierarchyAccess

open Matrix Cslib.LogSpaceDerandomization Cslib.LogSpaceDerandomization.HierarchyParams
  Cslib.LogSpaceDerandomization.HierarchyParams.HierarchyTask

private def source : CorrectionRowTask.Channel ℕ (List ℕ) := ⟨0, 1, [7]⟩
private noncomputable def midpoint : CorrectionRowTask.Channel ℕ (List ℕ) := ⟨1, 1 / 2, [8]⟩
private noncomputable def endpoint : CorrectionRowTask.Channel ℕ (List ℕ) := ⟨2, 1 / 4, [9]⟩

-- Negative correction retains the endpoint role/suffix, while the left factor uses midpoint.
example : rawRequests (k := 1) 2 3 .residual source midpoint endpoint (1 / 8) =
    ⟨⟨.baseNormalized 2 3, source, ⟨2, 1 / 8, [9]⟩, ⟨2, 1 / 8, [9]⟩⟩,
     ⟨.row 2 (.normalized 0), source, midpoint, midpoint⟩,
     ⟨.baseNormalized 2 3, midpoint, ⟨2, 1 / 8, [9]⟩, ⟨2, 1 / 8, [9]⟩⟩,
     some ⟨.row 2 (.normalized 0), source, ⟨2, 1 / 2, [9]⟩, endpoint⟩⟩ := by
  norm_num [rawRequests, correctionAtomTask, Fin.cases, source, midpoint, endpoint]
  rfl

-- The first input reads literal zero; its successor reads an earlier normalized task.
example : (rawRequests (k := 2) 2 3 (.input 0) source midpoint endpoint 1).left.task =
    .row 2 (.correction 0) ∧
    (rawRequests (k := 2) 2 3 (.input 1) source midpoint endpoint 1).left.task =
      .row 2 (.normalized 0) := by
  constructor <;> rfl

-- Fixed symbols are prepended to inherited suffixes, on both source and endpoint.
example : routedCopyRequests (k := 0) 2 3 source endpoint (1 / 2) (1 / 8) 4 5 =
    [⟨.row 2 .weights, ⟨0, 1 / 2, [4, 7]⟩, ⟨2, 1 / 4, [5, 9]⟩,
        ⟨2, 1 / 4, [5, 9]⟩⟩,
     ⟨.residualNormalized 2 3, ⟨0, 1, [4, 7]⟩, ⟨2, 1 / 8, [5, 9]⟩,
        ⟨2, 1 / 8, [5, 9]⟩⟩] := by
  norm_num [routedCopyRequests, CorrectionRowTask.Channel.throughCopy,
    source, endpoint]

-- A zero-iteration residual is still an actual decreasing call family.
example (r : Request 0 ℕ ℕ)
    (hr : r ∈ (rawRequests 2 3 .residual source midpoint endpoint (1 / 8)).calls) :
    r.task.rank < (HierarchyTask.residual (k := 0) 2).rank :=
  rawRequests_rank_lt _ _ _ _ _ _ _ _ hr

private abbrev full (_ : ℕ) (_ : ℝ) (_ : List ℕ) (_ : Unit) (_ : Fin 2) : Prop := True

-- Arbitrary completed children are evaluated before multiplication and subtraction.
-- Distinct role requests return different entries on this same draw.
private noncomputable def child (r : Request 1 ℕ ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun x y => if r.source.role = 1 then (if x = y then 2 else 0)
    else if r.terminal.role = 1 then (if x = 0 ∧ y = 1 then 3 else 0)
    else if r.terminal.rate = 1 / 2 then 5 else 7

example : rawSample full 2 3 .residual source midpoint endpoint (1 / 8) child 0 1 =
    -5 / 4 := by
  norm_num [rawSample, rawPositiveSample, rawNegativeSample, rawRequests, usageRatio,
    CorrectionRowTask.Channel.retains,
    full, child, source, midpoint, endpoint, Fin.sum_univ_two]

end CslibFrontierTests.HierarchyAccess

/-! Arbitrary-prime clients exercise full spectator coordinates and nonconstant dense rows. -/


namespace CslibFrontierTests.HierarchyRankEnvironment

open Finset Matrix Cslib.LogSpaceDerandomization Cslib.LogSpaceDerandomization.HierarchyParams Cslib
  Cslib.Probability RotationMap
open H4RankEnvironment
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

-- Every supplied prime admits a horizon, and a supplied larger horizon has the actual grid.
example (K : ℕ) (hK : 2 ^ K ≤ P) : ∃ H : Horizon P, H.maxExponent = K := by
  exact ⟨⟨K, P - 1, hK, Nat.sub_lt (Fact.out : P.Prime).pos (by decide)⟩, rfl⟩

-- The spectator is retained as a full slice, at its public identifier, rather than frozen.
example (Ls Lt : ℕ) (a b : ZMod P) :
    pairSide (P := P) (0 : Fin 3) 2 Ls Lt 1 = P ∧
      pairId (0 : Fin 3) 2 a b 1 = 0 := by
  simp [pairSide, pairId]

-- Inverse transport really preserves the spectator frame on every retained draw.
example (Ls Lt : ℕ) (a b : Fin 2 → ZMod P) (x y : Fin 2)
    (σ : RetainedPairSlice (X (0 : Fin 3) Ls a) (Y 2 Lt b) x y) :
    (((pairEquiv 0 2 (by decide) Ls Lt a b x y).symm
      (pairEquiv 0 2 (by decide) Ls Lt a b x y σ)).val 1) = σ.val 1 := by
  rw [Equiv.symm_apply_apply]

-- An actual nonconstant identity row gives mean one on the diagonal and zero off it.
-- This uses primitive frame laws for every prime, not a supplied mean certificate.
example (D : ZMod P) (hD : D ≠ 0) (suffix : List (ZMod P)) (H : Horizon P)
    (x y : ZMod P) (hxy : x ≠ y) :
    let A := explicitDense (J := 3) D hD 2 suffix H 0 (Nat.zero_le _)
      P P (Fact.out : P.Prime).pos le_rfl le_rfl
    (𝔼 σ ∈ ({σ : Environment P 3 | frameRetains P 4 P (σ 2)
      (CopyPadding.identifier D suffix x)} : Finset _), A.direct 1 σ x x) = 1 ∧
    (𝔼 σ ∈ ({σ : Environment P 3 | frameRetains P 4 P (σ 2)
      (CopyPadding.identifier D suffix y)} : Finset _), A.direct 1 σ x y) = 0 := by
  constructor
  · exact explicitDense_nonzero D hD 2 suffix H x
  · have h := explicitDense_mean (J := 3) D hD 2 suffix H 0 (Nat.zero_le _)
      P P (Fact.out : P.Prime).pos le_rfl le_rfl (1 : Matrix (ZMod P) (ZMod P) ℝ)
      (fun a b => by
        change 0 ≤ if a = b then (1 : ℝ) else 0
        split_ifs <;> norm_num)
      (fun a => by
        change (∑ b : ZMod P, if a = b then (1 : ℝ) else 0) ≤ 1
        simp) x y
    simpa only [Matrix.one_apply_ne hxy, zero_div, H4RankEnvironment.cutoff,
      polynomialSwitch4_of_le (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_zero] using h

-- Actual residual requests preserve the rank/usage grid with a narrowed negative usage.
example :
    let r := (HierarchyTask.rawRequests (k := 1) 2 3 .residual
      (gridChannel (P := P) (0 : Fin 3) 0 [1])
      (gridChannel 1 1 [2]) (gridChannel 2 2 [3]) (rate 3)).negative
    r = some ⟨.row 2 (.normalized 0), gridChannel 0 0 [1],
      gridChannel 2 1 [3], gridChannel 2 2 [3]⟩ := by
  dsimp only [HierarchyTask.rawRequests, gridChannel, HierarchyTask.correctionAtomTask]
  norm_num [rate]
  rfl

-- The three unit frame vectors at modulus two give a valid code. Clearing the middle
-- frame vector invalidates it even though the other two frames are still present.
example :
    ValidCoords (H4RankEnvironment.digit 2 (2 ^ 4 + 2 ^ 12 + 2 ^ 20)) ∧
      ¬ ValidCoords (H4RankEnvironment.digit 2 (2 ^ 4 + 2 ^ 20)) := by
  decide

end CslibFrontierTests.HierarchyRankEnvironment

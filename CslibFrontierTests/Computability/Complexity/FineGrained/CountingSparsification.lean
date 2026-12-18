/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.CountingEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsification
import CslibFrontier.Computability.Complexity.FineGrained.CountingTreeBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Init

/-!
# Counting Sparsification Concrete Execution, Tree Bound, and Workspace Tests

Consolidated dense relabeling, step-by-step search trace, `encState` guard, tree bound, and
workspace tests.
-/

set_option linter.privateModule false
namespace Cslib.Complexity.Tests

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM

/-! ### 1. Concrete dense-relabeling vs compaction checks -/

/-- A concrete formula whose variable occurrences `[10, 10, 20, 5]` have a duplicate before `20` and
non-monotone variable numbers. -/
def gappedFormula : CNF ℕ :=
  [[(10, true), (10, true)], [(20, false), (5, true)]]

/-- `CNF.compact` uses first occurrence positions in `vars`, leaving a gap at `1` (`[0, 2, 3]`). -/
example : gappedFormula.compact = [[(0, true), (0, true)], [(2, false), (3, true)]] := by
  decide

/-- `CNF.denseRelabel` uses indices in `distinctVars`, producing dense indices `[0, 1, 2]`. -/
example : gappedFormula.denseRelabel = [[(0, true), (0, true)], [(1, false), (2, true)]] := by
  decide

example : gappedFormula.denseRelabel.distinctVars = List.range gappedFormula.numVars :=
  CNF.distinctVars_denseRelabel gappedFormula

example : gappedFormula.denseRelabel.modelCountOn (Finset.range gappedFormula.numVars) =
    gappedFormula.modelCount :=
  CNF.modelCountOn_denseRelabel gappedFormula

/-- Edge cases: empty formula and empty-clause formula at `k = 0` and `k = 1`. -/
example : CNF.denseRelabel ([] : CNF ℕ) = [] := rfl
example : CNF.denseRelabel ([[]] : CNF ℕ) = [[]] := rfl
example : CNF.denseRelabel ([] : CNF ℕ) ∈ KSAT 0 ↔ ([] : CNF ℕ) ∈ KSAT 0 :=
  CNF.denseRelabel_mem_KSAT_iff
example : CNF.denseRelabel ([[]] : CNF ℕ) ∈ KSAT 1 ↔ ([[]] : CNF ℕ) ∈ KSAT 1 :=
  CNF.denseRelabel_mem_KSAT_iff

/-! ### 2. Concrete list-level counting sparsification checks -/

/-- A 2-CNF formula with a tautological clause `[(0, true), (0, false)]` and a size-2 flower of
2-clauses sharing the heart `[(0, true)]`. -/
def flowerWithTautology : CNF ℕ :=
  [[(0, true), (0, false)], [(0, true), (1, true)], [(0, true), (2, false)]]

/-- `removeTautologies` drops the tautological clause and keeps the two nontautological clauses. -/
example : removeTautologies flowerWithTautology =
    [[(0, true), (1, true)], [(0, true), (2, false)]] := by
  decide

/-- `countingNormalize` produces a `CountingNormalized 2` formula with the same 3-variable model
count. -/
example : CountingNormalized 2 (countingNormalize flowerWithTautology) :=
  countingNormalized_countingNormalize (by decide)

example : (countingNormalize flowerWithTautology).modelCountOn (Finset.range 3) =
    flowerWithTautology.modelCountOn (Finset.range 3) :=
  modelCountOn_countingNormalize flowerWithTautology (Finset.range 3)

/-- At threshold `M = 2` (`θ 1 = 2`), `choice (countingThreshold 2) 2` selects the heavy heart
`[(0, true)]` at clause size `2`. -/
example : choice (countingThreshold 2) 2 (countingNormalize flowerWithTautology) =
    (2, [(0, true)]) := by
  decide

/-- The `false` (A) branch reduces to the unit heart `[[(0, true)]]`, while the `true` (B) branch
introduces the petals `[[(1, true)], [(2, false)]]` and the negated-heart unit `[[(0, false)]]`. -/
example : countingNext (countingThreshold 2) 2 (countingNormalize flowerWithTautology) false =
    [[(0, true)]] := by
  decide

example : countingNext (countingThreshold 2) 2 (countingNormalize flowerWithTautology) true =
    [[(1, true)], [(2, false)], [(0, false)]] := by
  decide

/-- Both counting children preserve `CountingNormalized 2` and partition the 5 satisfying
assignments on `{0, 1, 2}` into `4 + 1 = 5`. -/
example : CountingNormalized 2
    (countingNext (countingThreshold 2) 2 (countingNormalize flowerWithTautology) true) :=
  countingNormalized_countingNext (countingThreshold 2) (by decide)
    (countingNormalized_countingNormalize (by decide)) true

example : (countingNormalize flowerWithTautology).modelCountOn (Finset.range 3) =
    CNF.modelCountOn
      (countingNext (countingThreshold 2) 2 (countingNormalize flowerWithTautology) false)
      (Finset.range 3) +
    CNF.modelCountOn
      (countingNext (countingThreshold 2) 2 (countingNormalize flowerWithTautology) true)
      (Finset.range 3) :=
  modelCountOn_countingNext
    (countingNormalized_countingNormalize (k := 2) (by decide)).toNormalized (Finset.range 3)

end Cslib.Complexity.Tests

namespace Cslib.Complexity.Tests

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM

/-- `CountingSparsify.encState` preserves the former right-nested tuple encoding identically. -/
example (n : ℕ) (stk : List (CNF ℕ)) (acc : ℕ) :
    CountingSparsify.encState ⟨n, stk, acc⟩ =
      encProd encUnary (encProd (encList encCNF) encNat) (n, (stk, acc)) := rfl

/-! ### 1. Step-by-step trace of `CountingSparsify.step` on `flowerWithTautology` -/

/-- Step-by-step trace on `flowerWithTautology`: initial state (`n = 3` declared variables, stack
containing the nontautological normal form of the 2-clause flower, accumulator `0`), step 1
(popping the non-sparse flower into its `false` and `true` children), step 2 (popping the sparse
`false` child weighted by `2 ^ (3 - 1) * 1 = 4`), and step 3 (popping the sparse `true` child
weighted by `2 ^ (3 - 3) * 1 = 1` for a total of `5`). -/
example :
    CountingSparsify.init 2 flowerWithTautology =
      ⟨3, [[[(0, true), (1, true)], [(0, true), (2, false)]]], 0⟩ ∧
    CountingSparsify.step 2 2 CNF.modelCount (CountingSparsify.init 2 flowerWithTautology) =
      ⟨3, [[[(0, true)]], [[(1, true)], [(2, false)], [(0, false)]]], 0⟩ ∧
    (CountingSparsify.step 2 2 CNF.modelCount)^[2]
        (CountingSparsify.init 2 flowerWithTautology) =
      ⟨3, [[[(1, true)], [(2, false)], [(0, false)]]], 4⟩ ∧
    (CountingSparsify.step 2 2 CNF.modelCount)^[3]
        (CountingSparsify.init 2 flowerWithTautology) =
      ⟨3, [], 5⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### 2. Full `CountingSparsify.search` evaluation and edge cases -/

/-- `CountingSparsify.search` recovers all `5` satisfying assignments of `flowerWithTautology` on
its `3` occurring variables, handles `[]` at `k = 0` and `k = 2` and `[[]]`, and rejects a 3-CNF
clause under the `k = 2` width guard. -/
example :
    CountingSparsify.search 2 2 2 2 CNF.modelCount flowerWithTautology = 5 ∧
    CountingSparsify.search 2 2 2 2 CNF.modelCount flowerWithTautology =
      flowerWithTautology.modelCount ∧
    CountingSparsify.search 2 2 0 1 CNF.modelCount ([] : CNF ℕ) = 1 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount ([] : CNF ℕ) = 1 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount ([[]] : CNF ℕ) = 0 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount [[(0, true), (1, true), (2, true)]] = 0 := by
  decide

/-! ### 3. Non-vacuity witness for `CountingTreeBound` at width `K = 1` -/

/-- At width `K = 1`, every `CountingNormalized 1` formula is already sparse because no clause of
width `≤ 1` can strictly contain a nonempty heart (`1 ≤ H.card < c ≤ 1`). Consequently the only leaf
word is `[]`, witnessing `CountingTreeBound M 1 B L_coeff` unconditionally. -/
theorem countingTreeBound_one {M : ℕ} (hM : 1 ≤ M) (B L_coeff : ℕ) :
    CountingSparsify.CountingTreeBound M 1 B L_coeff hM le_rfl := by
  intro ψ declared _
  have hsparse : ClauseSet.Sparsification.Sparse (countingThreshold M) ψ.val.toClauseSet := by
    intro c H hH
    obtain ⟨D, hD⟩ := hH.flower_nonempty (one_le_countingThreshold hM)
    have hDcard : D.card ≤ 1 :=
        ψ.property.card_le D (ClauseSet.Sparsification.flower_subset _ _ _ hD)
    have hDc : D.card = c := (ClauseSet.Sparsification.mem_flower.mp hD).2.1
    have := hH.1
    have := hH.2.1
    omega
  refine ⟨fun w hw => ?_, fun W hW => ?_⟩
  · cases w with
    | nil => simp
    | cons b u => exact absurd hsparse hw.1
  · have hsub : W ⊆ {[]} := fun w hw => by
      rw [Finset.mem_singleton]
      cases w with
      | nil => rfl
      | cons b u => exact absurd hsparse (hW _ hw).1
    calc W.card ≤ ({[]} : Finset (List Bool)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton []
      _ ≤ 2 ^ (declared.card / B + 1) := Nat.one_le_two_pow

example (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 1) :
    CountingSparsify.search 2 1 1 1 CNF.modelCount φ = φ.modelCount :=
  CountingSparsify.search_eq_modelCount (by omega) (by omega) (by omega) le_rfl
    (countingTreeBound_one (by omega) 1 1) (fun _ _ _ => rfl) hφ

/-- The shared width follows the encoding of the leaf. The empty leaf gives an incorrect
answer exactly on the two-bit prefix `[false, false]`. -/
example :
    let width (ψ : CNF ℕ) := (encCNF ψ).length + 2
    let V (p : CNF ℕ × List Bool) :=
      if p.1 = [] then (p.2.any id).toNat else p.1.modelCount
    let n := CountingSparsify.nodeBound 1 1 [] + 2
    (acceptCount (fun p => decide (0 < CountingSparsify.search 2 1 1 1
      (fun ψ => V (ψ, p.2.take (width ψ))) p.1) != decide (0 < p.1.modelCount)) [] n : ℝ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
  intro width V n
  have h := CountingSparsify.acceptCount_search_pos_error_le (M := 2) (K := 1)
    (φ := []) (B := 1) (L_coeff := 1) (by decide) le_rfl le_rfl le_rfl
    (countingTreeBound_one (by decide) 1 1) (by simp) V width n
    (ε := 1 / 4) (by norm_num) (fun ψ _ _ _ _ _ henc => ⟨Nat.add_le_add_right henc 2, by
      by_cases hψ : ψ = []
      · subst ψ
        have hc : acceptCount (fun p => decide (0 < V p) != decide (0 < p.1.modelCount))
            [] (width []) = 1 := by decide
        have hw : width [] = 2 := by decide
        rw [hc, hw]
        norm_num
      · have hz : acceptCount (fun p => decide (0 < V p) != decide (0 < p.1.modelCount))
            ψ (width ψ) = 0 := acceptCount_eq_zero_iff.mpr fun _ => by simp [V, hψ]
        rw [hz, Nat.cast_zero]
        positivity⟩)
  convert h using 1
  change (1 / 2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (1 : ℕ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ n)
  ring

-- On the all-false two-bit prefix, the leaf counter overestimates by one.
example :
    let φ : CNF ℕ := [[(0, true)]]
    let V (p : CNF ℕ × List Bool) :=
      if p.2.any id then p.1.modelCount else p.1.modelCount + 1
    (acceptCount (fun p => CountingSparsify.search 2 1 1 2
      (fun ψ => V (ψ, p.2.take 2)) p.1 != p.1.modelCount) φ 3 : ℝ) ≤ 4 := by
  intro φ V
  let bad (p : CNF ℕ × List Bool) := !(p.2.any id)
  have hbad : acceptCount bad [] 2 = 1 := by decide
  have hleaf (ψ : CNF ℕ) : acceptCount (fun p => V p != p.1.modelCount) ψ 2 = 1 := by
    rw [acceptCount_congr (W := bad) (fun w => ?_) 2]
    · exact hbad
    · change ((if w.any id then ψ.modelCount else ψ.modelCount + 1) != ψ.modelCount) =
        !(w.any id)
      cases w.any id <;> simp
  have h := CountingSparsify.acceptCount_search_error_le (M := 2) (K := 1)
    (φ := φ) (B := 2) (L_coeff := 1) (by decide) le_rfl le_rfl le_rfl
    (countingTreeBound_one (by decide) 2 1) (by simp [φ]) V (fun _ => 2) 3
    (ε := 1 / 4) (by norm_num) (fun ψ _ _ _ _ _ _ => ⟨by decide, by
      rw [hleaf]
      norm_num⟩)
  have hvars : φ.numVars = 1 := by decide
  norm_num [hvars] at h
  exact_mod_cast h

end Cslib.Complexity.Tests

namespace Cslib.Complexity.CountingTreeBoundTests

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Cslib.Logic.PL.ClauseSet.Sparsification
open Cslib.Logic.PL.CNF (normalizeDeclaredLeaf)
open Cslib.Complexity.CountingSparsify Turing.MultiTapeTM

/-- Concrete `countingDepthCoeff` and `countingBChoiceCoeff` values and unconditional
`CountingTreeBound` witnesses across `K = 1, 2, 3`. -/
example :
    countingDepthCoeff 1 2 = 0 ∧
    countingBChoiceCoeff 1 = 0 ∧
    countingDepthCoeff 2 2 = 4 ∧
    countingBChoiceCoeff 2 = 4 ∧
    countingDepthCoeff 3 2 = 28 ∧
    countingBChoiceCoeff 3 = 16 ∧
    Nonempty (CountingTreeBound 2 1 1 (countingDepthCoeff 1 2) (by decide) (by decide)) ∧
    -- The 2-CNF budget is 4 * Nat.clog 2 (4 * 4 * 64) = 40 ≤ 64.
    Nonempty (CountingTreeBound 64 2 1 (countingDepthCoeff 2 64) (by decide) (by decide)) ∧
    -- The 3-CNF budget is 16 * Nat.clog 2 (4 * 6148 * 512) = 384 ≤ 512.
    Nonempty (CountingTreeBound 512 3 1 (countingDepthCoeff 3 512) (by decide) (by decide)) ∧
    Nonempty (CountingTreeBound (countingThresholdBase 3 1) 3 1
      (countingDepthCoeff 3 (countingThresholdBase 3 1))
      ((by decide : 1 ≤ 2).trans (two_le_countingThresholdBase 3 1)) (by decide)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨countingTreeBound_of_budget (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨countingTreeBound_of_budget (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨countingTreeBound_of_budget (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨countingTreeBound_countingThresholdBase (by decide) (by decide)⟩⟩

/-- Model-count correctness of `CountingSparsify.search` on 3-CNF at `(M, K, k, B) = (512, 3, 3, 1)`
without an external `CountingTreeBound` hypothesis. -/
example {g : CNF ℕ → ℕ}
    (hg : ∀ ψ : CNF ℕ, (∀ c ∈ ψ, c.length ≤ 3) →
      isSparse (countingThreshold 512) 3 ψ = true → g ψ = ψ.modelCount)
    {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    search 512 3 3 1 g φ = φ.modelCount :=
  search_eq_modelCount_of_budget (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hg hφ

/-! ### Acceptance controls for `searchDeclaredWith` and `normalizeDeclaredLeaf` -/

/-- Exact occurring-variable leaf counter for concrete test evaluation. -/
def occurringLeafCounter : ℕ × CNF ℕ → ℕ :=
  fun x => x.2.modelCount

/-- Exact declared-range (`Finset.range N`) leaf counter for concrete test evaluation. -/
def declaredLeafCounter : ℕ × CNF ℕ → ℕ :=
  fun x => x.2.modelCountOn (Finset.range x.1)

/-- Acceptance controls for `searchDeclaredWith` and `normalizeDeclaredLeaf` across `N = 0, 1, 3`,
unit clauses, unnormalized vs normalized declared counts, empty/tautological clauses, and
out-of-range / excessive-width rejections. -/
example :
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 0 [] = 1 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 3 [] = 8 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 1 [[(0, true)]] = 1 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 3 [[(0, true)]] = 4 ∧
    -- Without normalization the declared count 4 hits the internal cap 2^1 = 2,
    -- then scaling by 2^(3 - 1) = 4 gives 8. Normalization gives internal count 1
    -- and the exact declared count 4, including the two unused variables.
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      declaredLeafCounter 3 [[(0, true)]] = 8 ∧
    CNF.modelCountOn [[(0, true)]] (Finset.range 3) = 4 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 3 [[]] = 0 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      (normalizeDeclaredLeaf id declaredLeafCounter) 3 [[(0, true), (0, false)]] = 8 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      occurringLeafCounter 3 [[(3, true)]] = 0 ∧
    searchDeclaredWith id (fun _ => 2) (fun _ => 1) 2 2
      occurringLeafCounter 3 [[(0, true), (1, true), (2, true)]] = 0 := by
  decide

end Cslib.Complexity.CountingTreeBoundTests

namespace Cslib.Complexity.Tests.CountingWorkspace

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Turing.MultiTapeTM
open CountingSparsify

/-- Diagnostic leaf output: reject an empty clause, otherwise return one. -/
def leafProbe (ψ : CNF ℕ) : ℕ := if ψ.any List.isEmpty then 0 else 1

private theorem probe_certificate (q : CNF ℕ → ℕ) :
    ∃ d, ComputableInOWithOutput leafProbe encCNF encNat
      (fun ψ => 2 ^ q ψ * ((encCNF ψ).length + 1) ^ d)
      (fun ψ => ((encCNF ψ).length + 1) ^ d) := by
  have hp : ComputableInPolyTime leafProbe encCNF encNat := by
    unfold leafProbe encCNF
    fun_prop
  obtain ⟨d, e, h⟩ := hp.exists_degree
  exact ⟨d, (h.inO.mono_le
    (fun ψ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (q ψ))) (fun _ => le_rfl))⟩

/-- No tree or machine premise is assumed: the width-one tree bound and the concrete leaf
certificate provide a single native search certificate with polynomial workspace. The supplied
leaf time allowance is `2 ^ ψ.length * (|encCNF ψ| + 1) ^ d`. -/
example : ∃ T S : CNF ℕ → ℕ,
    ComputableInOWithOutput (search 2 1 1 1 leafProbe) encCNF encNat T S ∧
      PolyBounded (fun ψ : CNF ℕ => (encCNF ψ).length) S := by
  obtain ⟨d, h⟩ := probe_certificate List.length
  have ht (ψ : CNF ℕ) :
      ((2 ^ ψ.length * ((encCNF ψ).length + 1) ^ d : ℕ) : ℝ) ≤
        1 * (2 ^ ((1 : ℝ) * ψ.length) * (((encCNF ψ).length : ℝ) + 1) ^ d) + 1 := by
    simp only [one_mul, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨T, S, _, _, hTS, hS, _⟩ := exists_computableInO_search_polySpace
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 2 ≤ 2) (k := 1) le_rfl
    (countingTreeBound_one (by decide) 1 1) h
    (fun ψ _ _ => by unfold leafProbe; split_ifs <;> simp [Nat.one_le_two_pow])
    (by norm_num : (0 : ℝ) ≤ 1) (c := 1) (e := d)
    (fun ψ _ _ => by simpa only [Nat.cast_one] using ht ψ)
    (a := 1) (b := d) (fun _ _ _ => by simp)
  exact ⟨T, S, hTS, hS⟩

/-- The same native diagnostic passes through the existing dense compiler and width guard with
an exponential allowance in the number of variables and a separate polynomial workspace. -/
example : ∃ T S : CNF ℕ → ℕ,
    ComputableInOWithOutput (guardOccurrenceCounter 2 leafProbe) encCNF encNat T S ∧
      PolyBounded (fun ψ : CNF ℕ => (encCNF ψ).length) S := by
  obtain ⟨d, h⟩ := probe_certificate CNF.numVars
  have ht (ψ : CNF ℕ) :
      ((2 ^ ψ.numVars * ((encCNF ψ).length + 1) ^ d : ℕ) : ℝ) ≤
        1 * (2 ^ ((1 : ℝ) * ψ.numVars) * (((encCNF ψ).length : ℝ) + 1) ^ d) + 1 := by
    simp only [one_mul, Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨T, S, _, _, hTS, hS, _⟩ :=
    exists_computableInO_guardOccurrenceCounter_polySpace_of_promise (by decide : 2 ≤ 2)
      h (by norm_num : (0 : ℝ) ≤ 1) (c := 1) (e := d)
      (fun ψ _ _ _ => by simpa only [Nat.cast_one] using ht ψ)
      (a := 1) (b := d) (fun _ _ _ _ => by simp)
  exact ⟨T, S, hTS, hS⟩

/-- Width guards, declared-variable normalization, terminal stack stability, encoded label-size
distinction, and diagnostic vs. exact model-count comparison. -/
example :
    search 2 1 1 1 leafProbe [[(7, true)], [(99, true), (99, false)]] = 0 ∧
    search 2 2 2 1 leafProbe [[(7, true)], [(99, true), (99, false)]] = 2 ∧
    (step 2 2 leafProbe)^[3] (init 2 flowerWithTautology) = ⟨3, [], 5⟩ ∧
    (step 2 2 leafProbe)^[4] (init 2 flowerWithTautology) = ⟨3, [], 5⟩ ∧
    search 2 2 2 2 leafProbe flowerWithTautology = 5 ∧
    search 2 1 0 1 leafProbe ([] : CNF ℕ) = 1 ∧
    search 2 1 0 1 leafProbe ([[]] : CNF ℕ) = 0 ∧
    search 2 1 0 1 leafProbe [[(1000, true)]] = 0 ∧
    (CNF.numVars [[(0, true)]] = CNF.numVars [[(1000, true)]] ∧
      (encCNF [[(0, true)]]).length < (encCNF [[(1000, true)]]).length) ∧
    (leafProbe [[(0, true), (1, true)]] = 1 ∧
      CNF.modelCount [[(0, true), (1, true)]] = 3) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

end Cslib.Complexity.Tests.CountingWorkspace

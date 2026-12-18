/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Paging.LRU
import CslibFrontier.DataStructure.Paging.Marking
import CslibFrontier.DataStructure.Paging.Partition
import CslibFrontier.Init
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for Randomized Marking and McGeoch–Sleator Partition Paging

Covers kernel-checked rational expected costs for randomized marking and Partition across warmup,
empty intermediate blocks, cyclic nemesis comparisons against LRU, strict `k = 2, n = 4`
separation between Partition and Marking, offline schedules that evict several pages on a miss or
prefetch, deterministic embedding (`ofDetStrategy`), and tight `H_k` / `2 H_k` competitiveness
instantiations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PagingMarking

open Cslib.DataStructure.Online Cslib.DataStructure.Paging
open scoped ENNReal

private theorem ofReal_div_nat (a b : ℕ) (hb : 0 < b) :
    ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [ENNReal.ofReal_div_of_pos hb', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem multiEvictionValidSchedule :
    (problem ℕ 2).ValidSchedule ({0, 1} : Finset ℕ) [2, 0] [{2}, {2, 0}] := by
  refine ⟨?_, ?_, trivial⟩
  · simp [ValidStep]
  · refine ⟨by simp, by simp, by simp, ?_⟩
    intro x hx
    simp at hx ⊢
    tauto

/-! ### Randomized Marking traces and competitiveness -/

section Marking

example :
    (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0] = 3 / 2 ∧
    (markingStrategy 3 (by omega)).expectedCost ({0, 1, 2} : Finset ℕ) [3, 0, 1] = 11 / 6 ∧
    cleanCount 3 (initTracker ({0, 1, 2} : Finset ℕ)) [3, 0, 1] = 1 ∧
    (markingStrategy 3 (by omega)).expectedCost ({0, 1, 2} : Finset ℕ) [3, 4, 0] = 8 / 3 := by
  have hv2 : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  have hv3 : ValidCache 3 ({0, 1, 2} : Finset ℕ) := by simp [ValidCache]
  refine ⟨?_, ?_, by simp only [cleanCount, isCleanReq, stepTracker, initTracker]; decide, ?_⟩
  · have htr : trackerExpectedCost 2 (initTracker ({0, 1} : Finset ℕ)) [2, 0] = 3 / 2 := by
      simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
    rw [expectedCost_markingStrategy_eq (by omega) hv2, htr]
    simpa using ofReal_div_nat 3 2 (by omega)
  · have htr : trackerExpectedCost 3 (initTracker ({0, 1, 2} : Finset ℕ)) [3, 0, 1] = 11 / 6 := by
      simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
    rw [expectedCost_markingStrategy_eq (by omega) hv3, htr]
    simpa using ofReal_div_nat 11 6 (by omega)
  · have htr : trackerExpectedCost 3 (initTracker ({0, 1, 2} : Finset ℕ)) [3, 4, 0] = 8 / 3 := by
      simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
    rw [expectedCost_markingStrategy_eq (by omega) hv3, htr]
    simpa using ofReal_div_nat 8 3 (by omega)

-- Non-full initial caches (`∅` and `{0}`) and phase-reset boundaries.
example :
    (markingStrategy 2 (by omega)).expectedCost (∅ : Finset ℕ) [0, 1, 0, 2, 1] = 7 / 2 ∧
    (markingStrategy 2 (by omega)).expectedCost ({0} : Finset ℕ) [0, 1, 2, 0] = 5 / 2 := by
  have hv1 : ValidCache 2 ({0} : Finset ℕ) := by simp [ValidCache]
  constructor
  · have htr : trackerExpectedCost 2 (initTracker (∅ : Finset ℕ)) [0, 1, 0, 2, 1] = 7 / 2 := by
      simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
    rw [expectedCost_markingStrategy_eq (by omega) (validCache_empty 2), htr]
    simpa using ofReal_div_nat 7 2 (by omega)
  · have htr : trackerExpectedCost 2 (initTracker ({0} : Finset ℕ)) [0, 1, 2, 0] = 5 / 2 := by
      simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
    rw [expectedCost_markingStrategy_eq (by omega) hv1, htr]
    simpa using ofReal_div_nat 5 2 (by omega)

-- Cyclic nemesis `[2, 0, 1, 2, 0, 1]`: Marking (`9 / 2`) strictly beats LRU (`5` and `6`).
example :
    lruFaults 2 [0, 1] [2, 0, 1, 2, 0, 1] = 5 ∧
      lruFaults 2 [1, 0] [2, 0, 1, 2, 0, 1] = 6 ∧
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] = 9 / 2 ∧
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] <
        (lruFaults 2 [0, 1] [2, 0, 1, 2, 0, 1] : ℝ≥0∞) := by
  have hlru01 : lruFaults 2 [0, 1] [2, 0, 1, 2, 0, 1] = 5 := by decide
  have hlru10 : lruFaults 2 [1, 0] [2, 0, 1, 2, 0, 1] = 6 := by decide
  have hv : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  have htr :
      trackerExpectedCost 2 (initTracker ({0, 1} : Finset ℕ)) [2, 0, 1, 2, 0, 1] = 9 / 2 := by
    simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
  have hreal :
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] =
        ENNReal.ofReal ((9 : ℝ) / 2) := by
    rw [expectedCost_markingStrategy_eq (by omega) hv, htr]; norm_num
  refine ⟨hlru01, hlru10, ?_, ?_⟩
  · rw [hreal]; simpa using ofReal_div_nat 9 2 (by omega)
  · rw [hlru01, hreal, ← ENNReal.ofReal_natCast 5]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

-- Offline schedules evicting several pages on a miss, and the `ofDetStrategy` embedding.
example (k : ℕ) (hk : 0 < k) :
    (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0] ≤
        2 * ENNReal.ofReal (harmonic 2) * (problem ℕ 2).scheduleCost ({0, 1} : Finset ℕ)
          [2, 0] [{2}, {2, 0}] ∧
    (BehavioralStrategy.ofDetStrategy (lruStrategy (α := ℕ) 2 (by omega))).expectedCost
      ({0, 1} : Finset ℕ) [2, 0, 1] =
      (lruStrategy (α := ℕ) 2 (by omega)).cost ({0, 1} : Finset ℕ) [2, 0, 1] ∧
    (BehavioralStrategy.ofDetStrategy (lruStrategy (α := ℕ) k hk)).IsCompetitive k (0 : ℕ) := by
  have hv : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  exact ⟨markingStrategy_expectedCost_le (by omega) hv multiEvictionValidSchedule,
    BehavioralStrategy.expectedCost_ofDetStrategy (lruStrategy (α := ℕ) 2 (by omega)) hv [2, 0, 1],
    (BehavioralStrategy.isCompetitive_ofDetStrategy_iff _ k 0).mpr (lruStrategy_isCompetitive k hk)⟩

-- Loading page `1` while serving page `0` is a prefetching step but not a demand-paging step.
example :
    (prefetchProblem ℕ 2).ValidSchedule ∅ [0, 1] [{0, 1}, {0, 1}] ∧
      (prefetchProblem ℕ 2).scheduleCost ∅ [0, 1] [{0, 1}, {0, 1}] = 2 ∧
      ¬ (problem ℕ 2).ValidSchedule ∅ [0, 1] [{0, 1}, {0, 1}] := by
  simp only [Problem.ValidSchedule, ValidStep]
  decide

-- Marking's ratio holds against offline schedules that prefetch.
example {k : ℕ} (hk : 0 < k) {s₀ : Finset ℕ} (hs₀ : ValidCache k s₀) {reqs : List ℕ}
    {offStates : List (Finset ℕ)}
    (hv : (prefetchProblem ℕ k).ValidSchedule s₀ reqs offStates) :
    (markingStrategy k hk).expectedCost s₀ reqs ≤
      2 * ENNReal.ofReal (harmonic k) * (prefetchProblem ℕ k).scheduleCost s₀ reqs offStates := by
  obtain ⟨states, hstates, hcost⟩ := exists_validSchedule_scheduleCost_le hs₀ hv
  exact (markingStrategy_expectedCost_le hk hs₀ hstates).trans (by gcongr)

example :
    (markingStrategy (α := ℕ) 2 (by omega)).IsCompetitive 3 0 ∧
    (markingStrategy (α := ℕ) 3 (by omega)).IsCompetitive (11 / 3) 0 := by
  constructor
  · have h := markingStrategy_isCompetitive (α := ℕ) (k := 2) (by omega)
    have hH2 : (2 : ℝ≥0∞) * ENNReal.ofReal (harmonic 2) = 3 := by
      have hq : (2 : ℝ) * (harmonic 2 : ℝ) = ((3 : ℕ) : ℝ) := by
        simp only [harmonic_succ, harmonic_zero]; norm_num
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), hq, ENNReal.ofReal_natCast]
      norm_cast
    rwa [hH2] at h
  · have h := markingStrategy_isCompetitive (α := ℕ) (k := 3) (by omega)
    have hH3 : (2 : ℝ≥0∞) * ENNReal.ofReal (harmonic 3) = 11 / 3 := by
      have hq : (2 : ℝ) * (harmonic 3 : ℝ) = ((11 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
        simp only [harmonic_succ, harmonic_zero]; norm_num
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), hq,
        ofReal_div_nat 11 3 (by omega)]
      norm_cast
    rwa [hH3] at h

end Marking

/-! ### McGeoch–Sleator Partition traces, separation from Marking, and `H_k` tightness -/

section Partition

example :
    partExpectedCost 1 (initPartTracker (∅ : Finset ℕ)) [0, 1, 0, 2] = 4 ∧
    outsideCount 1 (initPartTracker (∅ : Finset ℕ)) [0, 1, 0, 2] = 4 ∧
    (partitionStrategy 1 (by omega)).expectedCost ({0} : Finset ℕ) [0, 0, 1, 1] = 1 ∧
    partExpectedCost 2 (initPartTracker (∅ : Finset ℕ)) [0, 1, 2, 0, 1, 2] = 5 ∧
    outsideCount 2 (initPartTracker (∅ : Finset ℕ)) [0, 1, 2, 0, 1, 2] = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [partExpectedCost, stepPartCost, blocksMissProb, stepPartTracker, initPartTracker,
      dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
    norm_num
  · simp [outsideCount, isOutsideReq, stepPartTracker, initPartTracker, dropZeroQuota,
      blocksPages, lastQuota, lastQuotaFrom]
  · have hv : ValidCache 1 ({0} : Finset ℕ) := by simp [ValidCache]
    have htr : partExpectedCost 1 (initPartTracker ({0} : Finset ℕ)) [0, 0, 1, 1] = 1 := by
      simp [partExpectedCost, stepPartCost, blocksMissProb, stepPartTracker, initPartTracker,
        dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
    rw [expectedCost_partitionStrategy_eq (by omega) hv, htr]; norm_num
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num
  · simp [outsideCount, isOutsideReq, stepPartTracker, initPartTracker, dropZeroQuota,
      blocksPages, lastQuota, lastQuotaFrom, promoteBlocks, decQuotas]

-- Concrete `k = 2, n = 4` separation: Partition (`27 / 4`) strictly beats Marking (`8`).
example :
    let reqs : List (Fin 4) := [2, 3, 0, 1, 3, 2, 1, 0]
    (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs = 27 / 4 ∧
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs = 8 ∧
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs <
        (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs := by
  dsimp only
  have hv : ValidCache 2 ({0, 1} : Finset (Fin 4)) := by unfold ValidCache; decide
  have hpart_q :
      partExpectedCost 2 (initPartTracker ({0, 1} : Finset (Fin 4)))
        [2, 3, 0, 1, 3, 2, 1, 0] = 27 / 4 := by
    simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num
  have hmark_q :
      trackerExpectedCost 2 (initTracker ({0, 1} : Finset (Fin 4)))
        [2, 3, 0, 1, 3, 2, 1, 0] = 8 := by
    simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]; norm_num
  have hpart_real :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = ENNReal.ofReal ((27 : ℝ) / 4) := by
    rw [expectedCost_partitionStrategy_eq (by omega) hv, hpart_q]; norm_num
  have hpart :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = 27 / 4 := by
    rw [hpart_real]; simpa using ofReal_div_nat 27 4 (by omega)
  have hmark :
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = 8 := by
    rw [expectedCost_markingStrategy_eq (by omega) hv, hmark_q]; norm_num
  refine ⟨hpart, hmark, ?_⟩
  rw [hpart_real, hmark, ← ENNReal.ofReal_ofNat 8]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

-- `k = 3` (`23 / 9` vs `8 / 3`) and `k = 4` empty intermediate block (`S_i = ∅`, `k_i < k_{i-1}`).
example :
    partExpectedCost 3 (initPartTracker ({0, 1, 2} : Finset ℕ)) [3, 4, 0] = 23 / 9 ∧
    runPartTracker 4 (initPartTracker ({0, 1, 2, 3} : Finset ℕ)) [4, 5, 4] =
        ⟨[⟨{0, 1, 2, 3}, 3⟩, ⟨∅, 2⟩], {4, 5}⟩ ∧
    partExpectedCost 4 (initPartTracker ({0, 1, 2, 3} : Finset ℕ)) [4, 5, 4, 0] = 11 / 4 ∧
    (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0] ≤
      ENNReal.ofReal (harmonic 2) * (problem ℕ 2).scheduleCost ({0, 1} : Finset ℕ)
        [2, 0] [{2}, {2, 0}] := by
  have hv2 : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  refine ⟨?_, ?_, ?_, partitionStrategy_expectedCost_le (by omega) hv2 multiEvictionValidSchedule⟩
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
    norm_num
  · simp [runPartTracker, stepPartTracker, initPartTracker, dropZeroQuota, blocksPages,
      lastQuota, lastQuotaFrom, promoteBlocks, decQuotas]
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num

-- Tightness and separation on `Fin 4` at `k = 2`, plus `(11 / 6, 0)`-competitiveness at `k = 3`.
example {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (partitionStrategy (α := ℕ) 3 (by omega)).IsCompetitive (11 / 6) 0 ∧
    (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (3 / 2) 0 ∧
      ¬ (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitiveFrom ∅ (7 / 5) b ∧
      ¬ (markingStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (3 / 2) b := by
  have hH3 : ENNReal.ofReal (harmonic 3) = 11 / 6 := by
    have hq : (harmonic 3 : ℝ) = ((11 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by
      simp only [harmonic_succ, harmonic_zero]; norm_num
    rw [hq, ofReal_div_nat 11 6 (by omega)]
    norm_cast
  have hH2 : ENNReal.ofReal (harmonic 2) = (3 : ℝ≥0∞) / 2 := by
    have hq : (harmonic 2 : ℝ) = 3 / 2 := by
      simp only [harmonic_succ, harmonic_zero]; norm_num
    rw [hq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hcomp3 := partitionStrategy_isCompetitive (α := ℕ) (k := 3) (by omega)
  rw [hH3] at hcomp3
  obtain ⟨hcomp, hlb⟩ := partitionStrategy_tight_on_fin (k := 2) (n := 4) (by omega) (by omega)
  obtain ⟨_, hmark⟩ := partitionStrategy_vs_markingStrategy_fin_four
  rw [hH2] at hcomp
  refine ⟨hcomp3, hcomp, hlb (partitionStrategy 2 (by omega)) ?_ hb, ?_⟩
  · rw [hH2]
    have h75 : ((7 : ℝ≥0∞) / 5) = ENNReal.ofReal (7 / 5) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have h32 : ((3 : ℝ≥0∞) / 2) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h75, h32]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · simpa only [hH2] using hmark hb

end Partition

end CslibFrontierTests.PagingMarking

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MissingString
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime

/-!
# Collected results: `Missing-String` local algorithms and `i.o.` advice time hierarchy
-/

register_result "vyas-williams-missing-string-local-algorithms" where
  title := "Vyas–Williams: 2M-probe greedy and O(K log K)-probe local decision-tree algorithms \
    for Missing-String"
  topic := "query complexity"
  sources := [
    { paper := VyasWilliams2023,
      theorem := "Theorem 17, Theorem 18, and Remark 19",
      locator := "LIPIcs ITCS 2023 Vol. 251, §2.2 p. 99:10, §3 pp. 99:11–99:12" }
  ]
  theorems := [
    Cslib.Complexity.MissingString.greedyMissingTree_avoids,
    Cslib.Complexity.MissingString.greedyMissingTree_depth_le,
    Cslib.Complexity.MissingString.greedyMissingTree_depth_le_pred,
    Cslib.Complexity.MissingString.localMissingString_avoids,
    Cslib.Complexity.MissingString.localMissingBitTree_depth_le,
    Cslib.Complexity.MissingString.localMissingBitTree_depth_le_log
  ]
  corollaries := [
    Cslib.Complexity.MissingString.exists_hard_function_of_localMissing
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against LIPIcs ITCS 2023 Vol. 251 DROPS PDF (SHA-256 a7ff88d86b5b729d, §2.2 Thm. 17 \
    p. 99:10, §3 Thm. 18 & Remark 19 pp. 99:11–99:12), extending the Lean statement audit by \
    up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Unconditional deterministic query-complexity formalization over canonical \
    Cslib.DecisionTree querying table bits (Fin M × Fin N) of T : Fin M → BitString N for all \
    M < 2 ^ N (and 1 ≤ K, M ≤ K * N, blockLen K ≤ N for the block-partitioned local algorithm). \
    Proves exact avoidance (AvoidsTable) with greedy depth ≤ 2 * M (≤ 2 * M - 1 for M ≥ 1, \
    matching Theorem 17 and Remark 19's bit-probe count) and per-bit local depth ≤ 4 * K * \
    blockLen K (localMissingBitTree_depth_le) and ≤ 8 * K * (Nat.log 2 (K + 1) + 4) = \
    O(K log K) (localMissingBitTree_depth_le_log, matching Theorem 18's probe bound), plus \
    non-uniform lower-bound transfer (exists_hard_function_of_localMissing). Random-access RAM \
    time and space bounds from Theorems 17–18 are not claimed in MissingString.lean."

register_result "vyas-williams-io-advice-time-hierarchy" where
  title := "Vyas–Williams: unrelativized infinitely-often deterministic time hierarchy with \
    n + α(n) advice"
  topic := "time complexity"
  sources := [
    { paper := VyasWilliams2023,
      theorem := "Theorem 1 (unrelativized A = ∅ case)",
      locator := "LIPIcs ITCS 2023 Vol. 251, §1.1 p. 99:3 and §3.1 p. 99:13" }
  ]
  theorems := [
    Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice
  ]
  corollaries := [
    Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME,
    Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source verification by up-rev-12185-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7497266377) \
    against LIPIcs ITCS 2023 Vol. 251 DROPS PDF (SHA-256 a7ff88d86b5b729d, §1.1 & §3.1 Thm. 1 \
    pp. 99:3, 99:13), extending the Lean statement audit by up-rev-12185-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260); \
    not human review."
  scope := "Unrelativized (A = ∅) case of Vyas–Williams Theorem 1 on native Turing.MultiTapeTM \
    (DTIME and DTIMEWithAdvice using input-first encWithAdvice = encProd encBits encBits) \
    against slice-inhabited InfinitelyOften encBits. Quantifies over {t T J α β : ℕ → ℕ} (with \
    no n ≤ t n hypothesis), assuming TimeConstructible J with ∀ c₁ c₂, ∀ᶠ n, c₁ * t n + c₂ ≤ \
    J n, ComputableInOWithOutput unary computability of α and β within O(n + α n + β n), \
      Tendsto β atTop \
    atTop, ∀ᶠ n, dyadicBlockExp (α n) (β n) ≤ n, and T n eventually dominating (α n + β n + 2) \
    * 2 ^ (α n + β n) * (n + (α n + β n + 2) ^ k + (β n + 1) ^ k * ((J n + 1) * (Nat.log 2 \
    (J n + 1) + 1))). Oracle-relativized TIME^A separations of Theorem 1 are not formalized \
    here."

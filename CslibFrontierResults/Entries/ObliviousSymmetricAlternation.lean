/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.O2P
import CslibFrontier.Computability.Complexity.Classes.O2P.ChakaravarthyRoy
import CslibFrontier.Computability.Complexity.Classes.S2P.Time

/-!
# Collected results: oblivious symmetric alternation (`O₂P`, `S₂TIME`, `O₂TIME`)
-/

register_result "chakaravarthy-roy-o2p-collapse" where
  title := "Chakaravarthy–Roy: if SAT is in P/poly then PH collapses to O₂P, and NP ⊆ P/poly \
    iff PH = O₂P"
  topic := "structural complexity"
  sources := [
    { paper := ChakaravarthyRoy2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.SigmaP_two_subset_O2P_of_SAT,
    Cslib.Complexity.PH_eq_O2P_of_SAT,
    Cslib.Complexity.NP_subset_PPolyOn_iff_PH_eq_O2P,
    Cslib.Complexity.SAT_mem_PPolyOn_iff_SAT_mem_O2P
  ]
  corollaries := [
    Cslib.Complexity.O2P_subset_S2P,
    Cslib.Complexity.O2P_subset_PPolyOn
  ]
  scope := "Conditional on SAT ∈ PPolyOn encCNF (equivalent to NP ⊆ P/poly) for \
    SigmaP_two_subset_O2P_of_SAT and PH_eq_O2P_of_SAT; unconditional for the biconditionals \
    NP_subset_PPolyOn_iff_PH_eq_O2P and SAT_mem_PPolyOn_iff_SAT_mem_O2P, parameterized over \
    arbitrary binary encodings enc : α ↪ List Bool. O₂P is defined via polynomial-time multi-tape \
    Turing machine verifiers (ComputableInPolyTime) with oblivious witness pairs (y_n, z_n) \
    depending only on n = |enc a|; PPolyOn uses nonuniform De Morgan Boolean circuits."
  review := .recorded
  reviewNote := "Primary PDF of ChakaravarthyRoy2006 (paywalled STACS 2006 LNCS 3884) was not \
    inspected locally; exact internal theorem numbers remain to be verified before raising review \
    status (see https://github.com/cslib-community/cslib-frontier/pull/13370)."

register_result "gajulapalli-li-volkovich-o2e-eq-s2e" where
  title := "Gajulapalli–Li–Volkovich: linear-exponential oblivious symmetric alternation equals \
    symmetric exponential time (O₂E = S₂E)"
  topic := "structural complexity"
  sources := [
    { paper := GajulapalliLiVolkovich2024,
      theorem := "Section 2.1 Definitions 8 and 10 and Section 4.1 Corollary 37",
      locator := "LIPIcs 323 (FSTTCS 2024), pp. 23:9 and 23:15" }
  ]
  theorems := [Cslib.Complexity.O2E_eq_S2E]
  corollaries := [
    Cslib.Complexity.mem_S2P_iff_exists_mem_S2TIME,
    Cslib.Complexity.mem_O2P_iff_exists_mem_O2TIME
  ]
  scope := "Unconditional on bit strings (encBits). S2TIME and O2TIME are defined via linear-time \
    and linear-space multi-tape TM verifiers (ComputableInOWithOutput on encCertTriple) for every \
    certificate length L ≥ c * t n + c, and S2E / O2E are the unions over c : ℕ of time bounds \
    2 ^ (c * n), matching Definitions 8 and 10 (p. 23:9). Proves O2E encBits = S2E encBits by \
    packing all 2 ^ n witnesses at input length n into a single oblivious witness."
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked O2E_eq_S2E, \
    mem_S2P_iff_exists_mem_S2TIME, mem_O2P_iff_exists_mem_O2TIME, and S2TIME/O2TIME/S2E/O2E \
    definitions for faithfulness and non-vacuity. Verified GajulapalliLiVolkovich2024 against \
    LIPIcs PDF (https://drops.dagstuhl.de/storage/00lipics/lipics-vol323-fsttcs2024/\
    LIPIcs.FSTTCS.2024.23/LIPIcs.FSTTCS.2024.23.pdf, SHA-256 89419b1dc96a2498) at §2.1 Defs. 8 \
    & 10 (p. 23:9) and §4.1 Cor. 37 (p. 23:15)."

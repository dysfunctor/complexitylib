/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.XORLogRank
import CslibFrontier.Computability.Communication.QuantumFingerprinting

/-!
# XOR log-rank, quantum fingerprinting, and private-coin SMP lower bounds
-/

register_result "xor-log-rank-pdt-upper-bound" where
  title := "Tsang–Wong–Xie–Zhang XOR log-rank and parity decision tree upper bounds"
  topic := "communication complexity"
  sources := [
    { paper := TsangWongXieZhang2013,
      theorem := "Proposition 1, Fact 12, and Theorem 10",
      locator :=
        "arXiv:1304.1245v2, Section 1, p. 2; Section 1.1, p. 5; Section 2, p. 7; \
        Section 5, p. 17" }
  ]
  theorems := [
    Cslib.Communication.rank_communicationMatrix_xor_eq,
    Cslib.Communication.parityDecisionTree_complexity_le,
    Cslib.Communication.ecomplexityFun_xor_le_sqrt_rank_log,
    Cslib.Communication.ecomplexityFun_xor_le_sqrt_rank_clog
  ]
  corollaries := [
    Cslib.Communication.rank_signMatrix_xor_eq,
    Cslib.Communication.ParityDecisionTree.ecomplexityFun_xor_le_two_mul_pdt,
    Cslib.Communication.exists_const_affineSubspace_of_fourierSparsity,
    Cslib.Communication.parityDecisionTree_complexity_real_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    arXiv:1304.1245v2 (SHA-256 7166921b); not human review."
  scope := "Finite Boolean cubes ι → Bool. Proves exact real XOR communication-matrix rank equal \
    to 0/1-Fourier sparsity (rank_communicationMatrix_xor_eq), deterministic parity decision tree \
    complexity PDT(f) ≤ 20 * ⌊√s⌋ * ⌈log₂(s + 1)⌉ in ±1-Fourier sparsity s, and deterministic \
    communication complexity D^{cc}(f ∘ XOR) ≤ 60 * ⌊√r⌋ * (⌈log₂(r + 1)⌉ + 1) unconditionally \
    (and ≤ 180 * ⌊√r⌋ * ⌈log₂ r⌉ for r ≥ 2) in real rank r = rank(M_{f ∘ XOR})."

register_result "quantum-fingerprinting-equality" where
  title := "Reed–Solomon quantum fingerprints: SWAP-test bounds for equality on O(log n) qubits"
  topic := "communication complexity"
  sources := [
    { paper := BuhrmanCleveWatrousDeWolf2001,
      theorem := "Section 2 (Figure 1)",
      locator := "arXiv:quant-ph/0102001v1, Section 2, pp. 3–4" },
    { paper := deWolf2019,
      theorem := "Section 16.6 (Example 4, Figures 16.2–16.3)",
      locator := "arXiv:1907.09415v6, Chapter 16, Section 16.6, pp. 139–141" }
  ]
  theorems := [
    Cslib.Communication.swapTest_acceptProb_eq,
    Cslib.Communication.exists_prime_quantumFingerprint_equality
  ]
  corollaries := [
    Cslib.Communication.swapTest_rejectProb_eq,
    Cslib.Communication.rsFingerprint_swapTest_completeness,
    Cslib.Communication.rsFingerprint_swapTest_soundness,
    Cslib.Communication.norm_inner_rsFingerprint_le_of_ne
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    arXiv:quant-ph/0102001v1 (SHA-256 bbafa38f) and arXiv:1907.09415v6 (SHA-256 b797f416); \
    not human review."
  scope := "Canonical quantum circuits Cslib.Quantum.Circuit. Proves the exact 3-gate SWAP-test \
    acceptance probability (1 + ‖⟨φ, ψ⟩‖²) / 2 on unit states φ, ψ : Qubits d, and constructs for \
    every n ≥ 1 a prime p ∈ [2n, 4n] with Reed–Solomon basis-index quantum fingerprint states on \
    2 * ⌈log₂ p⌉ qubits per copy (using Reed–Solomon states over primes p ∈ [2n, 4n] rather than \
    the binary error-correcting-code states in Buhrman–Cleve–Watrous–de Wolf and de Wolf): \
    single-copy SWAP-test completeness 1 on equal n-bit strings and single-copy acceptance \
    probability q < 5 / 8 on distinct strings, so q³ < 125 / 512 < 1 / 4, with \
    6 * ⌈log₂ p⌉ ≤ 6 * ⌈log₂ n⌉ + 12. Not formalized: no 3-copy circuit or quantum SMP protocol \
    object is defined (the cube is arithmetic on the single-copy probability), so neither the \
    O(log n)-qubit SMP upper bound nor the quantum-vs.-classical SMP separation is claimed \
    (#12166)."

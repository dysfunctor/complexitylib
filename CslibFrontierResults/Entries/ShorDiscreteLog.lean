/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLog
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLogDecision

/-!
# Collected results: Shor's discrete-logarithm algorithm
-/

register_result "shor-discrete-log" where
  title := "Shor's theorem: discrete logarithms with bounded error by a uniform quantum circuit \
    family"
  topic := "quantum complexity"
  sources := [
    { paper := Shor1997,
      theorem := "§6 Discrete logarithms (no numbered theorem): polynomial-time quantum \
        computation of discrete logarithms modulo a prime with bounded error, by two-register \
        Fourier sampling (pp. 19–23) and recovery of the logarithm (pp. 22–24); claim stated in \
        the abstract",
      locator := "arXiv:quant-ph/9508027v2 (1996-01-25), §6 pp. 19–24; abstract p. 1; \
        uniformity of gate arrays §2 p. 8" }
  ]
  theorems := [
    Cslib.Quantum.exists_uniformCircuitFamily_discreteLog
  ]
  review := .agentReviewed
  reviewNote := "6-point primary-source check on 2026-12-24 by a Claude agent (agent review, \
    not human review), in a separate context from the author, of \
    exists_uniformCircuitFamily_discreteLog at commit a1170dce1e of PR 21924 (issue 20506) \
    against Shor1997 \
    arXiv:quant-ph/9508027v2 (https://arxiv.org/pdf/quant-ph/9508027v2, 1996-01-25, 28 pp., \
    SHA-256 96ba03bb…58838): abstract p. 1, §2 pp. 5–8 (BQP, uniformity of gate arrays), §6 \
    Discrete logarithms pp. 19–24 (no numbered theorem). Opened UniformCircuitFamily, GateCode, \
    GateCode.WellFormed, GateCode.toPlacedGate?, Circuit.ofCodes, Circuit.run, measureProb, \
    inputState, readBit, lowBits, lsbValue and the ComputableInPolyTime structure. Checked the \
    gate set and uniformity, Born-rule success probability ≥ 2/3 against Shor's per-run 1/480 \
    and constant repetitions, that the measured circuit is the family's own, the LSB-first w-bit \
    encoding of N ‖ g ‖ h, that the hypotheses are satisfiable for w ≥ 2 (decide on N = 3, \
    g = 2, h = 1) and empty for w ≤ 1, that Shor's prime-and-generator case is included, and \
    the edge cases g ≡ 1, h ≡ 1, g ≥ N, h ≥ N. #print axioms gives only propext, \
    Classical.choice and Quot.sound. A first check at 18c589261f found the docstring \
    misdescribing Shor's QFT; the docstring-only fix a1170dce1e was re-checked as a delta. Later \
    commits of PR 21924 (the registry entry folded in from PR 21927) change only proofs, \
    imports and the docstring words \"(some logarithm, not necessarily the least)\"; the \
    statement is unchanged. Not inspected: the proofs of the Kitaev phase-estimation \
    and dlogCandidate lemmas (only their use), ComputableInTimeAndSpaceOfLength beyond its \
    structure, the SIAM J. Comput. 26(5) pagination, and KitaevShenVyalyi2002 §13.5."
  scope := "UniformCircuitFamily over {H, NOT, CNOT, Toffoli}, generated in polynomial time \
    from the unary input length. For all w, N, g, h with 1 < N, all three below 2^w, g coprime \
    to N and h ≡ g^ℓ (mod N) for some ℓ, measuring the circuit's output on the input \
    lowBits w N ++ lowBits w g ++ lowBits w h (3w bits, least significant bit first) gives, with \
    probability at least 2/3, first 3w bits whose LSB-first value ℓ' satisfies g^ℓ' ≡ h \
    (mod N). Deviations from Shor1997: any modulus N and any unit g in place of a prime p and a \
    generator (Shor's case is included); ℓ' is some logarithm, determined modulo the order of g, \
    not necessarily the least one in [0, p − 1); the three numbers share one width w; Kitaev's \
    phase estimation (KitaevShenVyalyi2002 §13.5) with the phase gate S compiled exactly by \
    Aharonov's real encoding, in place of Shor's QFT A_q (q a power of 2, p < q < 2p) and his \
    prime-power recovery of the logarithm; no gate-approximation cost; the polynomial size bound \
    is existential; the classical post-processing and the check g^ℓ' ≡ h run inside the circuit \
    over 4w parallel blocks. The least-logarithm search and BQP decision versions are the entry \
    shor-discrete-log-bqp."

register_result "shor-discrete-log-bqp" where
  title := "Discrete logarithms as a decision problem are in BQP"
  topic := "quantum complexity"
  sources := [
    { paper := Shor1997,
      theorem := "§6 Discrete logarithms (no numbered theorem): polynomial-time quantum \
        computation of discrete logarithms modulo a prime with small probability of error \
        (pp. 19–24); claim in the abstract p. 1 and §1 p. 4; BQP named in §2 p. 5 as the class \
        of functions computable in quantum polynomial time with a small probability of error. \
        The bounded-exponent decision version (∃ ℓ ≤ k, g^ℓ ≡ h (mod N)) is the standard \
        corollary, not stated in the source",
      locator := "arXiv:quant-ph/9508027v2 (1996-01-25), abstract p. 1; §1 p. 4; §2 pp. 5, 8 \
        (BQP, uniformity of gate arrays); §6 pp. 19–24" }
  ]
  theorems := [
    Cslib.Complexity.DISCRETE_LOG_mem_BQP
  ]
  corollaries := [
    Cslib.Quantum.exists_uniformCircuitFamily_leastDiscreteLog
  ]
  review := .recorded
  scope := "DISCRETE_LOG is the set of DiscreteLogBoundInstance values (N, g, h, k) such that \
    1 < N, Nat.Coprime g N, and ∃ ℓ ≤ k, (g : ZMod N) ^ ℓ = h. It is in BQP over \
    encDiscreteLogBoundInstance (N, g, h, k in binary, least significant bit first and \
    right-nested framed; words outside the image of the encoding are unconstrained): one \
    UniformCircuitFamily over {H, NOT, CNOT, Toffoli}, generated in polynomial time from the \
    unary input length, accepts members with probability at least 2/3 and others with \
    probability at most 1/3. The supporting search theorem \
    exists_uniformCircuitFamily_leastDiscreteLog outputs, on 3w-bit LSB-first input \
    lowBits w N ++ lowBits w g ++ lowBits w h with 1 < N, N, g, h < 2^w, Nat.Coprime g N, and \
    h ≡ g^ℓ (mod N), the unique least discrete logarithm ℓ' < orderOf (g : ZMod N) with \
    g^ℓ' ≡ h (mod N) with probability at least 2/3. Deviations from Shor1997: any modulus \
    N > 1 and any unit g in place of a prime p and a generator; the bounded-exponent decision \
    version is the standard corollary; Kitaev's phase estimation (KitaevShenVyalyi2002 §13.5) \
    with S compiled exactly by Aharonov's real encoding replaces Shor's QFT A_q and \
    prime-power recovery; no gate-approximation cost; the polynomial size bound is existential; \
    the circuit runs a single query to exists_uniformCircuitFamily_leastDiscreteLog via \
    mem_BQP_of_adaptiveSearch with classical post-processing inside the circuit."

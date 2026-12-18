/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalPolynomialBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationSeparation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification

/-!
# Classical-oracle polynomial barrier and forward-only permutation-oracle `QMA` vs `QCMA`
-/

register_result "classical-oracle-qma-polynomial-barrier" where
  title := "Degree-2T polynomial barrier for classical-oracle QMA verifiers"
  topic := "quantum complexity"
  sources := [
    { paper := BealsBuhrmanCleveMoscaDeWolf2001,
      theorem := "Section 4.1 Lemma 4.2, Section 4.2 Theorem 4.8, and Section 4.3 Theorem 4.13 \
        (degree-2T polynomial method, approximate-degree and block-sensitivity bounds)",
      locator := "arXiv:quant-ph/9802049v3 (1998-09-30), §4.1 p. 5, §4.2 p. 5, §4.3 p. 7" }
  ]
  theorems := [
    Cslib.Quantum.classicalOracleQmaAcceptMatrix_entry_mem_lowDegree,
    Cslib.Quantum.classicalOracle_qma_yes_certificate_poly,
    Cslib.Quantum.bitTableUnitaryOracle_measureProb_mem_lowDegree,
    Cslib.Quantum.bitTableUnitaryOracle_qma_witness_poly_degree_le,
    Cslib.Quantum.bitTableUnitaryOracle_qma_yes_certificate_poly,
    Cslib.Quantum.bitTableUnitaryOracle_approxDegree_le_two_mul,
    Cslib.Quantum.bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    all 7 registered theorems in Oracle/QMA/ClassicalPolynomialBarrier.lean against open-access \
    BealsBuhrmanCleveMoscaDeWolf2001 arXiv:quant-ph/9802049v3 \
    (https://arxiv.org/pdf/quant-ph/9802049v3.pdf, SHA-256 afec116657493976, §4.1 Lem. 4.2 p. 5, \
    §4.2 Thm. 4.8 p. 5, §4.3 Thm. 4.13 p. 7; JACM 48(4) not inspected). AaronsonKuperberg2007 \
    (motivating context for classical-oracle QMA vs QCMA) is omitted from sources; agent review \
    is not human review."
  scope := "Acceptance POVM entries and witness-fixed acceptance probabilities of T-query \
    classical-oracle QMA verifiers have multilinear degree ≤ 2T in both the canonical query model \
    and the uniform unitary-oracle verifier model via bitTableUnitaryOracle, yielding \
    approximate-degree ≤ 2T and block-sensitivity ≤ 16T² bounds (motivated by classical-oracle \
    QMA vs QCMA in AaronsonKuperberg2007)."

register_result "fefferman-kimmel-subset-preimage-verification" where
  title := "Distributional subset-preimage verification with four forward QMA queries and an \
    exponential QCMA query–witness tradeoff"
  topic := "quantum complexity"
  sources := [
    { paper := FeffermanKimmel2018,
      theorem := "Section 4 Theorem 4 (preimage-checking QMA upper bound) and Section 7 \
        Theorem 12 (quantitative forward in-place permutation QCMA lower bound analogue)",
      locator := "LIPIcs MFCS 2018 Vol. 117 (DOI 10.4230/LIPIcs.MFCS.2018.22), §4 pp. 22:6–22:7, \
        §7 p. 22:10" }
  ]
  theorems := [
    Cslib.Quantum.subsetPreimageVerifier_completeness,
    Cslib.Quantum.subsetPreimageVerifier_soundness,
    Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle,
    Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma,
    Cslib.Quantum.inPlacePerm_qcma_query_witness_lb
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (IsYesPreimagePerm, IsNoPreimagePerm, DistPermOracle, IsForwardOnly, \
    expectedAcceptProb, ForwardQMAWithDistPermOracle) and all 5 registered theorems in \
    SubsetVerification.lean against open-access LIPIcs MFCS 2018 Vol. 117 PDF (\
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.22/LIPIcs.MFCS.2018.22.pdf, \
    SHA-256 8b0598b1056479e0, §3.1 & §3.3 pp. 22:5–22:6, §4 pp. 22:6–22:7, §7 pp. 22:10–22:11; \
    also arXiv:1510.06750v2 2018-06-28 SHA-256 e403ce5f7339b456); accepted per-run \
    distributional oracle & half-zero/prefix-target adaptations documented in scope; agent review \
    is not human review."
  scope := "For n ≥ 6 the forward-only verifier makes four queries. A YES ensemble shares a \
    preimage set of size 2^⌈n/2⌉ whose strings all start with zero. In a NO ensemble at most a \
    quarter of each preimage set starts with zero. Completeness is 1 and soundness is at most \
    81/256. A forward QCMA verifier achieving completeness ≥ 2/3 and soundness ≤ 1/3 on all \
    these ensembles needs either 4m > 2^⌈n/2⌉ for m classical witness bits or \
    648q ≥ √(2^(⌊n/2⌋ - 1)) for q queries at arity n. The witness is independent of the sampled \
    permutation, which is fixed throughout the run. Fefferman–Kimmel use a randomized channel \
    per query (§3.3, eq. 1) and a parity promise (§4, eq. 2). Lean uses a prefix promise and \
    a quadratic potential argument. It does not establish the paper's one-query soundness \
    claim or its oracle separation in the per-query model."

register_result "fefferman-kimmel-forward-permutation-oracle-qma-qcma" where
  title := "Unconditional forward-only distributional in-place permutation oracle separation of \
    QMA and QCMA"
  topic := "quantum complexity"
  sources := [
    { paper := FeffermanKimmel2018,
      theorem := "Section 4 Theorem 4 and Section 7 Theorem 12 (randomized in-place permutation \
        oracle separation of QMA and QCMA)",
      locator := "LIPIcs MFCS 2018 Vol. 117 (DOI 10.4230/LIPIcs.MFCS.2018.22), §4 pp. 22:6–22:7, \
        §7 p. 22:10" }
  ]
  theorems := [
    Cslib.Complexity.exists_isPreimageDistOracle_notMem_ForwardQCMAWithDistPermOracle,
    Cslib.Complexity.exists_distPermOracle_forwardQCMA_ssubset_forwardQMA
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (DistPermOracle, ForwardQMAWithDistPermOracle, \
    ForwardQCMAWithDistPermOracle, IsForwardOnly) and both registered theorems in \
    PermutationSeparation.lean against open-access LIPIcs MFCS 2018 Vol. 117 PDF (\
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.22/LIPIcs.MFCS.2018.22.pdf, \
    SHA-256 8b0598b1056479e0, pp. 22:6–22:7 & 22:10); accepted per-run distributional oracle \
    adaptation (explicitly distinct from open deterministic Conjecture 1, p. 22:10); agent \
    review is not human review."
  scope := "Constructs a per-run distributional in-place permutation oracle D such that \
    ForwardQCMAWithDistPermOracle D encBits ⊂ ForwardQMAWithDistPermOracle D encBits. Uses \
    forward-only (P_σ without P_σ⁻¹) per-run distributional oracles rather than Fefferman–Kimmel's \
    per-query CPTP randomized-preimage-correct map; both deterministic in-place permutation \
    oracles (Fefferman–Kimmel Conjecture 1, p. 22:10) and classical-oracle QMA vs QCMA remain \
    open."

/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.AdaptiveHybrids.Distinguisher

/-!
# Collected results: adaptive-hybrids acceptance Lipschitz bound and Lemma 3.6
-/

register_result "lwe-adaptive-hybrids-distinguisher" where
  title := "Adaptive-hybrids unknown-noise-rate distinguisher, acceptance Lipschitz bound, and \
    Lemma 3.6"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P04,
      theorem := "First inequality of equation (3.2) and Lemma 3.6",
      locator := "Section 1.1, Definition 1.1(c)–(d), p. 2; Section 2.1, p. 8; Section 3, p. 11; \
        Section 3.1, Definition 3.1(b)–(c) and Lemma 3.2(a)–(b), p. 12; Section 3.2, Definition \
        3.5, first inequality of equation (3.2), and Lemma 3.6, p. 14" }
  ]
  theorems := [
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.abs_acceptProb_sub_le,
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_uniformSample_le,
    Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.le_acceptProb_topHybrid
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    coordinator-codex-edemaine at 8dd79072cf0323b0a6139172b38c0d1d5bf65bcd \
    (https://github.com/cslib-community/cslib-frontier/pull/16788#pullrequestreview-6366114019). \
    Compared Definition 1.1(c)–(d) (p. 2), the distance convention (p. 8), the fixed basis \
    and parameters (p. 11), Definition 3.1 and Lemma 3.2 (p. 12), and Definition 3.5, \
    the first inequality of (3.2), and Lemma 3.6 (p. 14) in the pinned Paper 4 PDF \
    (SHA-256 a3722f255c79b4c4e604e0e5ec00971e133239b9bf83c14ed4bf6beb1bb38968). \
    Opened StatelessOracle.advantage, DistinguisherParams, queryLaw, callProb, Accepts, \
    distinguishProb, acceptProb, queries, rerand, widthGaussian, roundSample, roundedLWE, \
    uniformSample, and topHybrid. Earlier authoring-fleet check by w5-verifier at \
    2d81816570f719a01aade2435d17ed00ea318944 \
    (https://github.com/cslib-community/cslib-frontier/pull/16788#issuecomment-7749255822)."
  scope := "Distributional and information-theoretic formalization of Paper 4 Section 3.2 over a \
    fixed basis identification Hom(Lambda, ZMod q) with (Fin n -> ZMod q), AddCircle (q : ℝ), \
    and fixed rounding round / roundModQ. StatelessOracle P.Query models stateless oracles with \
    acceptance probability 0 ≤ pr x ≤ 1 without PPT or circuit complexity bounds, and \
    acceptProb marginalizes per-call Bernoulli probabilities (PMF.coin / PMF.pi) over exact \
    widthGaussian noise. The executable cost and the sample-count bound m_* ≤ C (m p)^4 \
    remain open. Mathlib tvDist has full L1 range [0, 2], so tvDist / 2 matches Paper 4 \
    half-L1 statistical distance. abs_acceptProb_sub_le proves the first inequality of (3.2). \
    The supporting theorem acceptProb_map_actSample proves right-action invariance under \
    E ∈ BlockUnitri P.k P.n P.q. The second assertion of (3.2) concerns Wishart hybrid \
    invariance acc(R_j(Lambda, S_z Omega S_z^T)) = acc(R_j(Lambda, Omega)). That identity \
    and the general hybrid distribution R_j(Lambda, Omega) remain open under #16720. \
    Parameters relax Section 3 preamble (1 ≤ n, α > 0 without α < 1 or α q >= 2^(n/2); \
    0 ≤ Omega ≤ (α q)^2 in le_acceptProb_topHybrid including Omega = 0; no advantage \
    assumption in acceptProb_uniformSample_le). Accompanying helpers tvDist_roundedLWE_le, \
    widthGaussian_conv, addGaussianNoise_map_actSample, addGaussianNoise_uniformSample, \
    addGaussianNoise_topHybrid, acceptProb_eq_pmf, tvDist_prod_le, and tvDist_pi_le live in \
    Distinguisher.lean and TotalVariation/Prod.lean outside this theorem list."

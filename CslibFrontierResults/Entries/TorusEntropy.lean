/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Lattice.TorusEntropy

/-!
# Collected results: entropy regularization on the lattice torus (Paper 3 Proposition 13.3)
-/

register_result "torus-entropy-regularization" where
  title := "Entropy-regularized advantage maximization on the lattice torus"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P03,
      theorem := "Proposition 13.3",
      locator := "Section 13.3, pp. 51–52 (previewed in Section 5.2, p. 28; see also \
        Section 13.1, p. 49)" }
  ]
  theorems := [
    Cslib.Crypto.TorusEntropy.entropy_regularization_max
  ]
  corollaries := [
    Cslib.Crypto.TorusEntropy.entropy_regularization_strict,
    Cslib.Crypto.TorusEntropy.entropy_regularization_unique_max_quotient,
    Cslib.Crypto.TorusEntropy.exists_smoothed_half_advantage,
    Cslib.Crypto.TorusEntropy.exists_entropy_max_not_gaussian
  ]
  review := .agentReviewed
  reviewNote := "Verified against AnthropicLattices2026P03 (commit \
    6bb031d7ecd6f25331359cd20e5d4333f389da9b, 03-converse-of-the-dual-attack.pdf, SHA-256 \
    e298dbf0ffcf6e514ae50ce96c83328e39e51865a25ec0fcac770d8b5367f29d, §1.1 p. 12, §1.3 \
    pp. 14–15, §5.2 p. 28, §6 Def. 6.1 pp. 30–31, §13.1 p. 49, §13.3 Prop. 13.3 pp. 51–52) by \
    independent 6-point check w5-verifier at c30e74c24541c4bf33597bf8ce39c79fa3dd0777 \
    (explicitly covering c478d9b4..c30e74c245 delta; prior R1 check by pr-rev-s1 at c478d9b4 \
    at #issuecomment-7679655520): \
    https://github.com/cslib-community/cslib-frontier/pull/16798#issuecomment-7748498614 \
    (2026-12-15 UTC; 0 human reviews)."
  scope := "Over any full-rank discrete lattice L in a finite-dimensional real inner product space \
    E, width τ > 0, and measurable acceptance function a : E ⧸ L → [0, 1], maximizes \
    torusGain L a θ μ = ∫ a ∂μ + θ * torusEnt L μ (nat units via Mathlib InformationTheory.klDiv) \
    over the Prokhorov-compact Gaussian-smoothed set smoothedTorus L τ = {torusGaussian L τ ∗ P}. \
    entropy_regularization_max matches Proposition 13.3(a)–(b) verbatim (omitting 0 < δ, a \
    harmless generalization to δ : ℝ). Corollaries formalize the §13.3 p. 52 strict translate \
    separation at θ = δ / (2 * log ρ_{1/τ}(L*)) (entropy_regularization_strict), the \
    stabilizer-quotient strict unique maximum at 0 generalized to any θ > 0 maximizer \
    (entropy_regularization_unique_max_quotient, vacuous c ≠ 0 when dim E = 0), the §5.2 p. 28 \
    two-sided |·| half-advantage corollary (exists_smoothed_half_advantage), and the §13.3 p. 52 \
    non-Gaussian maximizer under [Nontrivial E] generalized to ∀ θ > 0 and ruling out \
    projections of all ambient IsGaussian measures (exists_entropy_max_not_gaussian). \
    Non-constructive existence/regularization only; constructive algorithms of Theorem A / \
    Theorem 5.1 / Proposition 8.8 remain open under #16720."

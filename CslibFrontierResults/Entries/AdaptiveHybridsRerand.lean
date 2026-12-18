/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.AdaptiveHybrids.Rerand

/-!
# Collected results: adaptive-hybrids discrete re-randomization (Lemma 3.2(a–b))
-/

register_result "lwe-adaptive-hybrids-rerand" where
  title := "Adaptive-hybrids block-unitriangular invariance and discrete re-randomization of top \
    hybrid and uniform samples"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P04,
      theorem := "Lemma 3.2(a)–(b)",
      locator := "Section 1.1, Definition 1.1(c), p. 2; Section 3.1, Definition 3.1(b)–(c) and \
        Lemma 3.2, p. 12" }
  ]
  theorems := [
    Cslib.Crypto.LWE.AdaptiveHybrids.rerand_map_actSample,
    Cslib.Crypto.LWE.AdaptiveHybrids.map_roundSample_rerand_topHybrid,
    Cslib.Crypto.LWE.AdaptiveHybrids.map_roundSample_rerand_uniformSample
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    coordinator-codex-edemaine at 3f7689b1b1847dfb0cf50f6af70d0d591dc218cb \
    (https://github.com/cslib-community/cslib-frontier/pull/16787#pullrequestreview-6364491210), \
    scoped to the three registered Lemma 3.2(a)–(b) statements (rerand_map_actSample, \
    map_roundSample_rerand_topHybrid, map_roundSample_rerand_uniformSample) against pinned PDF \
    lattices/papers/04-pke-from-gapsvp-classical.pdf (SHA-256 \
    a3722f255c79b4c4e604e0e5ec00971e133239b9bf83c14ed4bf6beb1bb38968; Def. 1.1(c) p. 2, p. 8, \
    p. 11, Def. 3.1(b)–(c) and Lemma 3.2(a)–(b) p. 12), opening HybridSample, blockIndex, \
    BlockUnitri, actSample, rerand, roundModQ, roundSample, uniformSample, topHybrid, \
    widthGaussian, and roundedLWE (all unchanged in subsequent revision). Prior authoring-fleet \
    check by w5-verifier at 5177a647b9abe56f466b09f2456d3d74d62bb72c \
    (https://github.com/cslib-community/cslib-frontier/pull/16787#issuecomment-7748705137)."
  scope := "Finite-tuple discrete re-randomization map rerand on HybridSample k n q over ZMod q \
    (modulus q : ℕ with [NeZero q], block count k, rank n, sample count m : ℕ) under a fixed \
    lattice basis identification Hom(Lambda, ZMod q) with (Fin n -> ZMod q). \
    rerand_map_actSample generalizes Lemma 3.2(a) to arbitrary index types rho and arbitrary \
    (not necessarily probability) measures μ under right action by any E ∈ BlockUnitri k n q. \
    map_roundSample_rerand_topHybrid and map_roundSample_rerand_uniformSample prove Lemma \
    3.2(b) without requiring 0 < Omega (treating widthGaussian (Real.sqrt Omega) at Omega ≤ 0 \
    as Measure.dirac 0) or α = sqrt(Omega) / q ∈ (0, 1). Accompanying structural facts \
    exists_subgroup_blockUnitri (Def. 3.1(c)), roundSample_actSample (§1.2 -E⁻¹ secret \
    formula), rerand_one (§3.1 k = 1 remark), and bind_sampleGiven_map_actSample \
    (algebraic/distributional core of Lemma 3.3) live in Rerand.lean outside this Lemma 3.2 \
    theorem list; the continuous-lattice Wishart hybrid R_j(Lambda, Omega) (Def. 3.1(a)) and \
    Lemma 3.4 remain downstream under #16720."

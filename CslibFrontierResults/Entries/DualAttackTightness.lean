/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.Lattice.DualAttackTightness

/-!
# Collected results: tightness of the dual-attack norm bound (Proposition 13.1)
-/

register_result "dual-attack-tightness" where
  title := "Tightness of the √n dual-attack norm bound for Gaussian noise modulo a lattice"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P03,
      theorem := "Proposition 13.1",
      locator := "§13.1, printed/PDF pp. 49–50 (with §1.3 pp. 14–15 and §6 Definition 6.1 \
        pp. 30–31)" }
  ]
  theorems := [Cslib.Crypto.exists_dualAttack_tightness]
  corollaries := [
    Cslib.Crypto.norm_le_of_dualTestMod_advantage,
    Cslib.Crypto.dualTestMod_advantage_le_of_norm_ge,
    Cslib.Crypto.exists_near_lattice_advantage
  ]
  review := .agentReviewed
  reviewNote := "Independent 6-point primary-source check by w5-verifier (separate-context agent \
    of the authoring fleet, not human review) on 2026-12-15 at commit 7360f87d15 against \
    AnthropicLattices2026P03 (03-converse-of-the-dual-attack.pdf, commit 6bb031d7, SHA-256 \
    e298dbf0ffcf6e514ae50ce96c83328e39e51865a25ec0fcac770d8b5367f29d, §13.1 Proposition 13.1 \
    pp. 49–50) at https://github.com/cslib-community/cslib-frontier/pull/16796#issuecomment-7748634188."
  scope := "For every dimension n ≥ 6, there exist a unimodular full-rank lattice L ⊂ ℝⁿ \
    (covolume L volume = 1), width τ > 0, and measurable [0, 1]-valued acceptance function a on \
    ℝⁿ ⧸ L achieving signed advantage ≥ 0.72 (= 3/4 - 0.03) against normalized quotient Haar \
    measure over every fundamental domain F, while every nonzero dual vector d ∈ L* satisfies \
    ‖d‖ ≥ 0.07 √n / τ. The acceptance function is the non-constructive measurable indicator of \
    points within distance ϱ of L modulo L, making no claim of efficient computability (matching \
    the paper, p. 50). Accompanied in corollaries by the §13.1 single-vector cosine dual-test \
    converse (norm_le_of_dualTestMod_advantage) and norm-to-advantage cap \
    (dualTestMod_advantage_le_of_norm_ge), both generalized to include d = 0, and the intermediate \
    near-lattice advantage lemma (exists_near_lattice_advantage). §13.2 (Proposition 13.2) is \
    omitted."

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound

/-! # Rossman's constant-depth circuit lower bound for clique -/

register_result "rossman-clique-constant-depth-size-lower-bound" where
  title := "Rossman: constant-depth Boolean circuit size lower bound for k-clique"
  topic := "circuit complexity"
  sources := [
    { paper := Rossman2008, theorem := "Theorem 1.2",
      locator := "STOC 2008, Section 1.1, p. 722; Section 2, p. 723; proof in Section 5, p. 729" }
  ]
  theorems := [Cslib.Circuits.Boolean.RossmanClique.clique_size_lower_bound]
  review := .agentReviewed
  reviewNote := "Codex source-fidelity worker checked the STOC 2008 paper, Sections 1.1, 2, \
    and 5, against the circuit model, graph encoding, and the Lean lower bound; size was \
    subsequently strengthened from all-gate C.size to free-NOT C.program.cost Unbounded.andOrCost \
    (at most C.size)."
  scope := "For fixed k ≥ 3, each depth bound d, and every η > 0, a circuit deciding k-clique on \
    the n(n−1)/2 edge bits of a simple graph requires more than n^((k+1)/4−η) AND/OR gates \
    (C.program.cost Unbounded.andOrCost, with NOT gates free) at all sufficiently large n. \
    Taking η < 1/4 gives the source's ω(n^(k/4)) bound in this range. \
    AND and OR have unbounded fan-in, NOT has fan-in one, and both size (andOrCost) and depth \
    (depthWith andOrCost) count only AND and OR gates, so each is at most the source's all-gate \
    measure (making the lower bound strictly stronger than all-gate size). \
    The lower bound covers nonuniform families. A single OR gate decides the k = 2 case."

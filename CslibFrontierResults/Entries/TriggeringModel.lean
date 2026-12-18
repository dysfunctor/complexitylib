/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Network.TriggeringModel

/-! # Submodularity of influence in the triggering, IC and LT models -/

register_result "triggering-model-submodularity" where
  title := "Submodularity of influence in the triggering model"
  topic := "algorithmic game theory"
  sources := [
    { paper := KempeKleinbergTardos2015, theorem := "Lemma 4.4",
      locator := "Theory of Computing 11(4), 2015, §4.1, pp. 120–121" }
  ]
  theorems := [
    Cslib.GameTheory.Network.TriggeringModel.isSubmodular_influence
  ]
  review := .agentReviewed
  reviewNote := "Codex agent kkt_source independently checked the claim and definitions against \
    the 2015 journal article, §§2.1–2.2 and 4.1–4.3, including Lemma 4.4."
  scope := "On a finite digraph, expected final active-set cardinality is submodular in the \
    seed set. Each vertex independently draws a subset of its incoming neighbors \
    from an arbitrary law. Seeds reach themselves."

register_result "independent-cascade-submodularity" where
  title := "Submodularity of influence in the independent cascade model"
  topic := "algorithmic game theory"
  sources := [
    { paper := KempeKleinbergTardos2015, theorem := "Theorem 4.5",
      locator := "Theory of Computing 11(4), 2015, §4.2, p. 121" }
  ]
  theorems := [
    Cslib.GameTheory.Network.IndependentCascadeModel.isSubmodular_influence
  ]
  review := .agentReviewed
  reviewNote := "Codex agent kkt_source independently checked the claim and definitions against \
    the 2015 journal article, §§2.1–2.2 and 4.1–4.3, including Theorem 4.5."
  scope := "On a finite digraph, expected final active-set cardinality is submodular in the \
    seed set. Each edge has an independent success coin. Sequential attempts give \
    the same final distribution as the live-edge process."

register_result "linear-threshold-submodularity" where
  title := "Submodularity of influence in the linear threshold model"
  topic := "algorithmic game theory"
  sources := [
    { paper := KempeKleinbergTardos2015, theorem := "Theorem 4.6",
      locator := "Theory of Computing 11(4), 2015, §4.3, pp. 122–123" }
  ]
  theorems := [
    Cslib.GameTheory.Network.LinearThresholdModel.isSubmodular_influence
  ]
  review := .agentReviewed
  reviewNote := "Codex agent kkt_source independently checked the claim and definitions against \
    the 2015 journal article, §§2.1–2.2 and 4.1–4.3, including Theorem 4.6."
  scope := "On a finite digraph, expected final active-set cardinality is submodular in the \
    seed set. Nonnegative incoming weights sum to at most one per vertex. Activation \
    is progressive with independent uniform thresholds on [0,1]."

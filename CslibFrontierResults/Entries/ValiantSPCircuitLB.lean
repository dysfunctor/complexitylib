/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.ValiantSeriesParallel
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB

/-! # Conditional `E^NP` lower bound for Valiant series-parallel circuits under `¬NSETH` -/

register_result "nseth-valiant-series-parallel-circuit-lb" where
  title := "Conditional E^NP lower bound for linear-size Valiant series-parallel circuits \
    under ¬NSETH"
  topic := "fine-grained complexity"
  sources := [
    { paper := CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016,
      theorem := "Theorem 1(2)",
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH
  ]
  corollaries := [
    Cslib.Circuits.exists_circuit_valiantSP_separator
  ]
  review := .recorded
  reviewNote := "Recorded from issue #15901 pending independent primary-source verification of \
    CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016 (ITCS 2016, Theorem 1(2)). Historical \
    credit for VSP graph depth reduction (paywalled, uninspected): Valiant (1977, MFCS / LNCS 53)."
  scope := "Formalizes ¬NSETH → ∃ L ∈ ENP encBits, L ∉ ValiantSPLinearSize (fullInterpretation \
    (k := 2)) on native multi-tape Turing machine verifiers (NondeterministicSETH) and full-binary \
    B₂ circuits of linear size ≤ c * (n + 1) admitting a not-necessarily-injective non-crossing \
    level labeling on all input and gate wires (IsValiantSPCircuit). On main, NSETH is refuted \
    unconditionally via CountingNativeEndpoint.not_SETH and SETH_of_NSETH; this conditional \
    implication itself does not depend on that root."

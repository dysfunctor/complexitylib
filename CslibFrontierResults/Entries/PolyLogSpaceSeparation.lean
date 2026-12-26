/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation

/-!
# Collected results: polylogarithmic-space separations (`Book1976`, `Ladner1975`, `AroraBarak09`)
-/

register_result "book-polylog-space-separations" where
  title := "Book: unconditional polylogarithmic-space separations (P ≠ PolyL, NP ≠ PolyL, \
    NL ⊂ PolyL), P-completeness of CVP, and the CVP criterion for P = L-uniform NC"
  topic := "space complexity"
  sources := [
    { paper := Book1976,
      theorem := "Translational separations of PolyL from logspace-complete classes (P, NP, \
        coNP, Σ_k^P, Π_k^P) and NL ⊂ PolyL",
      locator := "Theoretical Computer Science 1(3), pp. 215-226 (1976), \
        DOI 10.1016/0304-3975(76)90057-8" },
    { paper := Ladner1975,
      theorem := unverified,
      locator := unverified },
    { paper := AroraBarak09,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.P_ne_PolyL,
    Cslib.Complexity.NP_ne_PolyL,
    Cslib.Complexity.coNP_ne_PolyL,
    Cslib.Complexity.NL_ssubset_PolyL,
    Cslib.Complexity.ne_PolyL_of_logSpaceComplete,
    Cslib.Complexity.circuitValueBits_logSpaceComplete,
    Cslib.Complexity.P_eq_LUniformNCAll_iff_circuitValueBits_mem
  ]
  corollaries := [
    Cslib.Complexity.SigmaP_ne_PolyL,
    Cslib.Complexity.PiP_ne_PolyL,
    Cslib.Complexity.PH_ne_PolyL_of_collapse,
    Cslib.Complexity.LUniformNCAll_ssubset_P_or_ssubset_PolyL,
    Cslib.Complexity.EXP_eq_PSPACE_of_P_subset_PolyL
  ]
  review := .recorded
  reviewNote := "Not yet checked against the primary source by a non-author."
  scope := "Unconditional on bit strings (encBits) for multi-tape deterministic and \
    nondeterministic Turing machines, logspace many-one reductions (LogSpaceReducible), and \
    logspace-uniform fan-in-two De Morgan circuits (LogspaceUniformNCAll). Proves that every \
    complexity class having a logspace-complete language differs from PolyL \
    (ne_PolyL_of_logSpaceComplete), yielding P ≠ PolyL, NP ≠ PolyL, coNP ≠ PolyL, \
    Σ_k^P ≠ PolyL, Π_k^P ≠ PolyL, NL ⊂ PolyL, L-uniform NC ⊂ P or L-uniform NC ⊂ PolyL, \
    P ⊆ PolyL → EXP = PSPACE, logspace P-completeness of circuitValueBits (Ladner1975), \
    and the CVP criterion P = L-uniform NC ↔ CVP ∈ L-uniform NC (AroraBarak09, Ladner1975)."

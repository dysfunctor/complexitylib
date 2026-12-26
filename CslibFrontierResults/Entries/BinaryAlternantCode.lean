/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BinaryAlternantCode

/-!
# Binary narrow-sense alternant codes
-/

register_result "binary-narrow-sense-alternant-dimension" where
  title := "Odd checks give the binary narrow-sense alternant dimension bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Example 5.5", locator := "Ch. 5, §5.5, p. 160" }
  ]
  theorems := [Cslib.Code.sub_le_finrank_alternantCode_binary_narrow]
  corollaries := [Cslib.Code.mem_alternantCode_binary_narrow_iff]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Codex, roth5_binary_source, \
    separate context) against Roth 2006 (DOI 10.1017/CBO9780511808968.006), p. 148 \
    (5.1), p. 150 (narrow-sense multipliers), pp. 157–158 (subfield subcode and basis \
    expansion), and p. 160 (5.11 and Example 5.5). The check compared both statements \
    and accepted the extensions detailed in scope."
  scope := "For the binary alternant code with narrow-sense parity-check multipliers equal \
    to the locators, the checks at positive odd exponents below D characterize membership. \
    For a finite extension of degree m they give dimension at least n − floor(D/2)m, \
    equivalent to Roth's redundancy bound when D is odd. Both statements also apply to \
    even D and allow repeated and zero locators. D = 0 and D = 1 give the whole space. \
    With distinct nonzero locators, the existing alternant distance theorem gives d ≥ D. \
    The observation following Example 5.5 about the D = 5 code of §3.8 is outside this entry."

register_result "binary-narrow-sense-alternant-distance-two-three" where
  title := "Adding a square check to a narrow-sense GRS code preserves its binary subfield subcode"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 5.24", locator := "Ch. 5, §5.5, p. 174" }
  ]
  theorems := [Cslib.Code.alternantCode_binary_distance_two_eq_three]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Codex, roth5_binary_source, \
    separate context) against Roth 2006 (DOI 10.1017/CBO9780511808968.006), pp. 148, 150 \
    (GRS parameters and narrow-sense multipliers), pp. 157–158 (subfield subcode), and \
    p. 174 (Problem 5.24). The check verified the binary equality, strict extension-field \
    inclusion, and the source parameters."
  scope := "For any N ≥ 3 distinct nonzero locators in an extension of GF(2), the \
    two-row narrow-sense GRS parity-check code is strictly contained in the one-row code. \
    Their binary subfield subcodes are equal, implying Roth's containment under the \
    coordinatewise field embedding. The exact GRS parameters follow from the existing MDS \
    theorem. N ≥ 3 makes the requested distance-three GRS code nonzero. The extension need \
    not be finite."

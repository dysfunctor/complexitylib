/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace

/-!
# Collected results: Word-RAM polynomial-time algorithms and `levinKt` bounds for restricted MCSP
-/

register_result "perm-obdd-affine-subspace-linear-junta-mcsp" where
  title := "Polynomial-time Word-RAM deciders, P memberships, and constructive levinKt bounds for \
    unknown-order OBDD, affine-subspace, and linear-junta MCSP"
  topic := "meta-complexity"
  original := true
  sources := []
  theorems := [
    Cslib.MCSP.permOBDDWidthCode_decidesInTime,
    Cslib.MCSP.permOBDDReducedNodeCode_decidesInTime,
    Cslib.MCSP.affineSubspaceCosetCode_decidesInTime,
    Cslib.MCSP.affineSubspaceMCSP_uniformLinearTime,
    Cslib.MCSP.linearJuntaFWHTCode_decidesInTime,
    Cslib.MCSP.permOBDDWidthMCSP_mem_P,
    Cslib.MCSP.permOBDDReducedNodeMCSP_mem_P,
    Cslib.MCSP.affineSubspaceMCSP_mem_P,
    Cslib.MCSP.linearJuntaDimMCSP_mem_P,
    Cslib.MCSP.exists_const_levinKt_le_of_mem_permOBDDWidthMCSP,
    Cslib.MCSP.exists_const_levinKt_le_of_mem_affineSubspaceMCSP
  ]
  corollaries := [
    Cslib.MCSP.exists_readOnceProgram_iff_forall_card_subfunctions_le,
    Cslib.MCSP.mem_permOBDDWidthMCSP_iff_widthDP_le,
    Cslib.MCSP.mem_permOBDDReducedNodeMCSP_iff_nodeDP_le
  ]
  review := .recorded
  reviewNote := "The four Program.DecidesInTime statements include InputFits at the chosen \
    width. Awaiting independent review of the signatures and classification."
  scope := "Library-original Word-RAM decision procedures, Complexity.P memberships, and \
    constructive Cslib.Kolmogorov.levinKt upper bounds for four restricted total-truth-table MCSP \
    problems on n variables, with all input words fitting the chosen width and truth-table \
    length N = 2 ^ n: (1) PermOBDDWidthMCSP (unknown-order \
    1-pass layered OBDD width) and (2) PermOBDDReducedNodeMCSP (Bryant reduced OBDD non-redundant \
    decision nodes) decided on the standard Word-RAM in O((n + 1) * 3 ^ n) instructions via \
    bottom-up canonical subfunction hashing and subset DP (after Friedman–Supowit 1990 and \
    Sieling–Wegener 1993); (3) AffineSubspaceMCSP decided in O(2 ^ n) Word-RAM instructions \
    (UniformLinearTime) via incremental coset doubling over 𝔽₂ⁿ; (4) LinearJuntaDimMCSP decided \
    in O((n + 1) * 2 ^ n) instructions via offset-unsigned in-place FWHT and 𝔽₂ pivot elimination \
    on the Walsh support. All four belong to Complexity.P MCSP.encInstance, and OBDD width and \
    affine-subspace YES instances satisfy constructive Cslib.Kolmogorov.levinKt upper bounds. \
    Background model and notion references: CookReckhow1973 (RAM model), KabanetsCai2000 (MCSP), \
    Levin1973 (time-bounded Kolmogorov complexity), ODonnell2014 (Walsh–Hadamard / Fourier \
    duality), and Wegener1987 (branching programs)."

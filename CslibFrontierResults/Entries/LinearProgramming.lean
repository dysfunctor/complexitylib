/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Ellipsoid.Khachiyan
import CslibFrontier.Algorithms.Ellipsoid.Rounded
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Perturbation

/-! # The ellipsoid method for linear programming -/

register_result "korte-vygen-ellipsoid-method-with-rounding" where
  title := "The ellipsoid method with rounding: positive definite shapes with bounded \
    eigenvalues, containment of the kept half, and volume decrease (Korte and Vygen, Lemmas \
    4.13-4.15)"
  topic := "linear programming"
  sources := [
    { paper := KorteVygen2008, theorem := "Lemmas 4.13 and 4.14, Lemma 4.15 with ≤ in place of <; \
        the induction and counting step in the proof of Theorem 4.18",
      locator := "Section 4.4, pp. 82-86, the method with rounding on p. 82; Section 4.5, \
        p. 88" }
  ]
  theorems := [
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.posDef,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.le_dotProduct_mulVec,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.dotProduct_mulVec_le,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.inter_halfspace_subset,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.volume_succ_le
  ]
  corollaries := [
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.subset_ellipsoid,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.volume_le,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.abs_shape_le,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.abs_center_sub_le,
    Cslib.Algorithms.Ellipsoid.IsRoundedRun.exists_lt_of_ball_subset
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 2a872e87f481d16ae6896e0356f91e6f9d15dbec, \
    recorded on #22559 \
    (https://github.com/cslib-community/cslib-frontier/pull/22559#issuecomment-8074947025). \
    It compared the statements and definitions with the book, read from page images, read \
    the proofs, and built the module, its tests and this entry."
  scope := "Dimension n ≥ 2 and exact real arithmetic for the analysis; inputs are real, where \
    the source has rational ones. A step may round the new shape and center in any way that \
    keeps every entry within δ of the source's unrounded values, with the new shape \
    symmetric; δ = 2^-p covers the source, which rounds to p places with entrywise error \
    2^-p. The hypothesis is 108 n³ δ ≤ R² / 4^N, and 108 n³ δ ≤ 1 for containment, instead \
    of the source's p = ⌈6N + log₂(9n³)⌉; the source's choice implies it whenever N ≥ 1 and \
    R ≥ 1. \
    Lemma 4.14 is proved in a stronger form: the new ellipsoid contains the whole kept half, \
    not only its intersection with the first ball. Lemma 4.13 bounds the shapes as in the \
    source, but the centers by |x_k i - x_0 i| ≤ k (δ + R 2^k) instead of ‖x_k‖ ≤ ‖x_0‖ + \
    R 2^k. Lemma 4.15 is proved with ≤ instead of <. The cut keeps aᵀz ≤ aᵀc instead of \
    aᵀz ≥ aᵀc. The corollaries subset_ellipsoid, volume_le and exists_lt_of_ball_subset are \
    the induction and counting step in the proof of Theorem 4.18; the theorem itself, about \
    linear programs, is not covered."

register_result "korte-vygen-loosened-linear-system" where
  title := "An integer system of linear inequalities is solvable if and only if its loosening by \
    a small ε is, and then the loosening contains a box (Khachiyan; Gács and Lovász; Korte and \
    Vygen, Proposition 4.17)"
  topic := "linear programming"
  sources := [
    { paper := KorteVygen2008, theorem := "Proposition 4.17",
      locator := "Section 4.5, p. 87" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff,
    Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 506bb5d04d, recorded on #22601 \
    (https://github.com/cslib-community/cslib-frontier/pull/22601#issuecomment-8077009600). \
    It compared the statements with the book, read from page images, read the proofs, and \
    built the modules."
  scope := "Integer matrices and vectors with entries of absolute value at most B, over any \
    linearly ordered field, where the source has rational ones. The bounds are in terms of m, \
    n and B instead of the encoding length: ε needs m C ε < 1 for the certificate bound \
    C = m! ((n + 1)(B + 1)² + 1)^m, and the box has half-width ε / (n (B + 1)) around a \
    solution with entries at most S = (2n + m)! (m (B + 1)² + 1)^(2n + m). The source's box \
    constraints -R ≤ x ≤ R are left out of the equivalence; the bound S on the center of the \
    box takes their place. The source's lower bound on the volume is replaced by the box \
    itself, which its proof shows. Together the two theorems give the source's first claim with \
    R := S; for m ≥ 1, ε < 1, so the box lies within R := S + 1."

register_result "korte-vygen-khachiyan-feasibility" where
  title := "Khachiyan's algorithm, the ellipsoid method with rounding in rational arithmetic, \
    decides whether an integer system of linear inequalities has a rational solution (Korte \
    and Vygen, proof of Theorem 4.18)"
  topic := "linear programming"
  sources := [
    { paper := KorteVygen2008, theorem := "Theorem 4.18, correctness of the algorithm in its \
        proof, for feasibility", locator := "Section 4.5, pp. 87-88" }
  ]
  theorems := [
    Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasible_iff
  ]
  corollaries := [
    Cslib.Algorithms.Ellipsoid.Khachiyan.search_eq_true,
    Cslib.Algorithms.Ellipsoid.Khachiyan.isRoundedCut_step
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 24d7ed5984, recorded on #22658 \
    (https://github.com/cslib-community/cslib-frontier/pull/22658#issuecomment-8079222283). \
    It compared the definitions and statements with the book, read from page images, read the \
    proofs, and built the modules."
  scope := "Correctness only: the running time is not analysed, so this is not the statement \
    that the algorithm runs in polynomial time. Feasibility of an integer system with m rows, n \
    columns and entries at most B, where the source optimizes a rational linear program through \
    Proposition 4.16. The parameters ε, R, N and p are computed from m, n and B instead of the \
    encoding length, and so are N and p, where the source has N = ⌈10n²(2 log n + 5 size)⌉ and \
    p = ⌈6N + log(9n³)⌉. Two zero columns are added so that the dimension is at least 2. Only the \
    loosened system is checked, without the source's box constraints. The source computes up \
    to p decimal places and analyses an error of 2^-p; here the new shape is rounded down \
    entrywise to the grid 2^-p, and the new center through Nat.sqrt, which rounds the square \
    root exactly. The cut normal is the violated row a, where the source uses -a."

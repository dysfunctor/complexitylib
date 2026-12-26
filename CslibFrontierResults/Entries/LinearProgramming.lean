/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Ellipsoid.Khachiyan
import CslibFrontier.Algorithms.Ellipsoid.Khachiyan.FixedPoint
import CslibFrontier.Computability.PolyTime.LinearAlgebra.Khachiyan
import CslibFrontier.Computability.Complexity.Problems.LinearProgramming.Khachiyan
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
    Cslib.Algorithms.Ellipsoid.Khachiyan.isRoundedCut_step,
    Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasibleFixed_iff,
    Cslib.Algorithms.Ellipsoid.Khachiyan.abs_intIterate_le,
    Cslib.Algorithms.Ellipsoid.Khachiyan.runL_eq,
    Cslib.Algorithms.Ellipsoid.Khachiyan.runL_poly
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 24d7ed5984, recorded on #22658 \
    (https://github.com/cslib-community/cslib-frontier/pull/22658#issuecomment-8079222283). \
    The fixed-point corollaries were checked by Claude (Opus 5.5), 2026-12-25, at commit \
    72bad4d31d, recorded on #22690 \
    (https://github.com/cslib-community/cslib-frontier/pull/22690#issuecomment-8081417516). \
    After that check, review on #22690 removed the hypothesis 0 < R, which follows from the \
    others, and made intSearch carry its states as data, which changes no statement about the \
    source. The running-time corollaries were checked by Claude (Opus 5.5), 2026-12-25, at \
    commit 8633797af1, recorded on #22729 \
    (https://github.com/cslib-community/cslib-frontier/pull/22729#issuecomment-8083609993). \
    Each check compared the definitions and statements with the book, read from page \
    images, read the proofs, and built the modules."
  scope := "Correctness of the algorithm, and the running time of its fixed-point run in its \
    parameters (runL_poly); the running time on an encoded system is the entry \
    korte-vygen-lp-feasibility-in-p. Feasibility of an integer system with m rows, n \
    columns and entries at most B, where the source optimizes a rational linear program through \
    Proposition 4.16. The parameters ε, R, N and p are computed from m, n and B instead of the \
    encoding length, where the source has N = ⌈10n²(2 log n + 5 size)⌉ and \
    p = ⌈6N + log(9n³)⌉. Two zero columns are added so that the dimension is at least 2. Only the \
    loosened system is checked, without the source's box constraints. The source computes up \
    to p decimal places and analyses an error of 2^-p; here the new shape is rounded down \
    entrywise to the grid 2^-p, and the new center through Nat.sqrt, which rounds the square \
    root exactly. The cut normal is the violated row a, where the source uses -a. The \
    corollaries isFeasibleFixed_iff and abs_intIterate_le run the same method on the integers \
    2^p times the shape and center, and bound those integers while the cuts are nonzero; the \
    center bound is per coordinate and weaker than Lemma 4.13's by a factor l. The corollaries \
    runL_eq and runL_poly run it on lists, stopped at a solving center or a zero cut, on a system \
    E (a · x) ≤ β with scale E, whose rows are truncated or zero-padded to the dimension d; p, N \
    and d are in unary and R and E in binary. A multitape Turing machine computes it in \
    polynomial time. It answers as the integer run when d is at least 2, E and R are positive \
    and 108 d³ 4^N ≤ R² 2^p, and takes no step otherwise."

register_result "korte-vygen-lp-feasibility-in-p" where
  title := "Linear-programming feasibility is in P: Khachiyan's algorithm decides in polynomial \
    time whether a system of linear inequalities with rational data has a rational solution \
    (Korte and Vygen, proof of Theorem 4.18)"
  topic := "linear programming"
  sources := [
    { paper := KorteVygen2008, theorem := "Theorem 4.18, for feasibility",
      locator := "Section 4.5, pp. 87-88" }
  ]
  theorems := [
    Cslib.Complexity.rationalLPFeasibility_mem_P
  ]
  corollaries := [
    Cslib.Complexity.LPFeasibility.mem_P,
    Cslib.Complexity.realLPFeasibility_mem_P,
    Cslib.Complexity.LPFeasibility.khachiyan_iff,
    Cslib.Complexity.LPFeasibility.khachiyan_poly
  ]
  review := .agentReviewed
  reviewNote := "Source checks by agents that did not write the change, not human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 5210dff60f, recorded on #22783 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#issuecomment-8087236599), \
    and an independent Codex agent at commit 88b00f4f1a, recorded on #22783 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#pullrequestreview-6513111635). \
    Both compared the statements with the book. Following the second, the rational-data result \
    rationalLPFeasibility_mem_P is the headline, from the existing denominator-clearing \
    reduction; the same agent passed it at commit ea3d948fa2 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#pullrequestreview-6513143894)."
  scope := "Feasibility, not optimization through Proposition 4.16: whether a system of linear \
    inequalities with rational data, under encRationalSystem, has a rational solution \
    (rationalLPFeasibility_mem_P) or a real one (realLPFeasibility_mem_P). Denominators are \
    cleared by polyTimeReducible_rationalLP_lpFeasibility, and the integer system, under the \
    signed-binary encoding of LPFeasibility, is decided by isFeasibleFixed, the ellipsoid method \
    on integer multiples of 2^-p, with the differences listed in the entry \
    korte-vygen-khachiyan-feasibility. A multitape Turing machine computes its parameters from \
    the number of rows m, the longest coefficient list n and the largest entry B, with p and N \
    in unary, and runs it. The running time is shown to be polynomial; its exponent, the \
    subject of Exercise 9 of Chapter 4, is not computed."

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Kernel.Basic
import CslibFrontier.MachineLearning.Kernel.Generalization
import CslibFrontier.MachineLearning.Kernel.Representer

/-! # Reproducing kernel Hilbert spaces, Representer Theorem, and kernel generalization bounds -/

register_result "moore-aronszajn-scalar-rkhs" where
  title := "Moore–Aronszajn scalar RKHS construction and positive semidefiniteness of \
    classical kernels"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.8, Examples 6.4–6.5, and §6.2.3 exp(K) remark",
      locator := "§6.2, pp. 108, 110–111, 116 (2nd ed. author PDF pp. 125, 127–128, 133)" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Examples 16.1–16.2",
      locator := "§16.2, pp. 220–221 (HUJI author PDF)" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.posSemidef_toOpKernel_iff,
    Cslib.MachineLearning.Kernel.scalarKernel_scalarRKHS,
    Cslib.MachineLearning.Kernel.posSemidef_polyKernel,
    Cslib.MachineLearning.Kernel.posSemidef_expKernel,
    Cslib.MachineLearning.Kernel.posSemidef_gaussianKernel
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Mohri 2018 2nd ed. author PDF (SHA-256 1a986e00, Ex. 6.4 p. 108, \
    Ex. 6.5 p. 110, Thm. 6.8 pp. 110–111, §6.2.3 p. 116) and Shalev-Shwartz–Ben-David 2014 HUJI \
    PDF (SHA-256 5ad0c69c, Ex. 16.1–16.2 pp. 220–221) plus Lean declarations; paywalled \
    Aronszajn1950 was not inspected directly and is credited in scope."
  scope := "Builds the real scalar kernel bridge on top of Mathlib's operator-valued RKHS \
    interface: a real kernel K : Matrix X X ℝ is positive semidefinite iff its operator lift \
    toOpKernel K is positive semidefinite (posSemidef_toOpKernel_iff), yielding the canonical \
    real RKHS ScalarRKHS K with scalarKernel (ScalarRKHS K) = K (scalarKernel_scalarRKHS, the \
    existence half of Moore–Aronszajn, originally Aronszajn 1950, paywalled; uniqueness up to \
    evaluation-preserving isometry is Mathlib's RKHS.equiv / RKHS.coe_equiv). Also proves \
    positive semidefiniteness of the polynomial (c ≥ 0, degree d), exponential (γ ≥ 0), and \
    Gaussian RBF (σ ≠ 0) kernels on arbitrary real inner product spaces. Complex-valued kernels \
    and Mercer's integral-operator expansion are not included."

register_result "generalized-representer-theorem" where
  title := "Generalized Representer Theorem and RKHS Tikhonov RLM Gram-matrix reduction"
  topic := "statistical learning"
  sources := [
    { paper := ScholkopfHerbrichSmola2001,
      theorem := "Theorem 1 (Nonparametric Representer Theorem)",
      locator := "§2, pp. 419–421 (LNCS 2111, author PDF pp. 4–6)" },
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.11",
      locator := "§6.3.2, p. 117 (2nd ed. author PDF p. 134)" },
    { paper := ShalevShwartzBenDavid2014,
      theorem := "Theorem 16.1 and §16.2 Gram-matrix reduction",
      locator := "§16.2, pp. 218–220 (HUJI author PDF)" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.norm_sum_smul_feature_sq,
    Cslib.MachineLearning.Kernel.exists_minimizer_eq_sum_smul_feature,
    Cslib.MachineLearning.Kernel.exists_eq_sum_smul_feature_of_strictMonoOn,
    Cslib.MachineLearning.IsRLM.exists_eq_sum_smul_feature,
    Cslib.MachineLearning.Kernel.isMinOn_tikhonov_sum_smul_feature_iff,
    Cslib.MachineLearning.Kernel.exists_isRLM_tikhonov_rkhs
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against SchHerSmo01.pdf (SHA-256 495c11eb, §2 Thm. 1 pp. 419–421 / PDF \
    pp. 4–6), Mohri 2018 author PDF (SHA-256 1a986e00, §6.3.2 Thm. 6.11 p. 117 / PDF p. 134), \
    Shalev-Shwartz–Ben-David 2014 HUJI PDF (SHA-256 5ad0c69c, §16.2 Thm. 16.1 pp. 218–220), and \
    all 6 Lean declarations."
  scope := "For any real reproducing kernel Hilbert space H over X (possibly \
    infinite-dimensional) and finite sample x : Fin m → X, orthogonal projection onto the \
    finite-dimensional sample span yields both the existence form of the Generalized Representer \
    Theorem for nondecreasing regularizers Ω on [0, ∞) (exists_minimizer_eq_sum_smul_feature) \
    and the strict form for strictly increasing Ω on [0, ∞) \
    (exists_eq_sum_smul_feature_of_strictMonoOn). Losses L : (Fin m → ℝ) → ℝ are real-valued \
    (matching Shalev-Shwartz–Ben-David Theorem 16.1; extended-real ℝ ∪ {+∞} hard-constraint \
    losses as in Schölkopf–Herbrich–Smola Theorem 1 and Mohri Theorem 6.11 are not modeled). \
    Also proves the Gram-matrix norm identity, equivalence between infinite-dimensional RKHS \
    Tikhonov RLM and finite-dimensional Gram-matrix minimization, and global existence of a \
    Tikhonov RLM rule over Set.univ for continuous bounded-below pointwise losses without \
    [ProperSpace H]."

register_result "rkhs-rademacher-margin-generalization-bounds" where
  title := "Rademacher complexity and margin generalization bounds for RKHS norm balls"
  topic := "statistical learning"
  sources := [
    { paper := MohriRostamizadehTalwalkar2018,
      theorem := "Theorem 6.12, Corollary 6.13, Theorem 5.8 (eq. 5.40), and Theorem 5.9 (eq. \
        5.41)",
      locator := "§5.4 pp. 94–96 (PDF pp. 111–113) and §6.3.3 pp. 118–119 (2nd ed. author PDF \
        pp. 135–136)" },
    { paper := BartlettMendelson2002,
      theorem := "Lemma 22 (Rademacher bound, adapted to factor-1 convention)",
      locator := "§4.3, p. 477 (JMLR 3, PDF p. 15)" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.rkhsBall_eq_linearPredictors,
    Cslib.MachineLearning.Kernel.linearPredictors_eq_rkhsBall_of_inner_eq,
    Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le_sqrt,
    Cslib.MachineLearning.Kernel.empiricalRademacherComplexity_rkhsBall_le,
    Cslib.MachineLearning.Kernel.rademacherComplexity_rkhsBall_le,
    Cslib.MachineLearning.Kernel.rkhsBall_margin_bound,
    Cslib.MachineLearning.Kernel.rkhsBall_empirical_margin_bound,
    Cslib.MachineLearning.Kernel.rkhsBall_uniform_margin_bound,
    Cslib.MachineLearning.Kernel.exists_isRLM_kernelSoftSVM,
    Cslib.MachineLearning.Kernel.exists_isRLM_kernelRidge
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against Mohri 2018 author PDF (SHA-256 1a986e00, Thm. 5.8 p. 94, Thm. 5.9 \
    p. 96, Thm. 6.12 p. 118, Cor. 6.13 p. 119), Bartlett–Mendelson 2002 JMLR PDF (SHA-256 \
    157a952b, §4.3 Lemma 22 p. 477 / PDF p. 15), and all 10 Lean declarations."
  scope := "Establishes representation independence of the radius-B RKHS hypothesis ball across \
    all real Hilbert-space feature maps realizing the same kernel \
    (linearPredictors_eq_rkhsBall_of_inner_eq). For B ≥ 0 and sample size m > 0, the empirical \
    Rademacher complexity is at most B √(∑ K(S i, S i)) / m. If K(S i, S i) ≤ r² for each i \
    and r ≥ 0, this is at most B r / √m. The same diagonal bound on all of a finite domain X \
    yields the latter bound in expectation. Lean uses the factor-1 convention of Mohri Theorem \
    6.12. Bartlett–Mendelson Lemma 22 uses a factor of 2. The fixed-margin, empirical trace and \
    uniform margin bounds use PMFs on finite domains. For 0 < ρ ≤ r₀, \
    rkhsBall_uniform_margin_bound specializes Mohri Theorem 5.9, eq. (5.41), by bounding the \
    expected complexity term by 4 B r / (ρ √m). For every positive regularization weight and \
    every sample size, Kernel Soft-SVM and Kernel Ridge Regression have global minimizers in \
    any real RKHS (Shalev-Shwartz–Ben-David 2014 §16.2)."

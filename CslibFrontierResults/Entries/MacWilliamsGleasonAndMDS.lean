/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS

/-!
# Collected results: all-alphabet MacWilliams, Pless, Delsarte, MDS, Gleason, and Mallows–Sloane
-/

register_result "macwilliams-all-alphabet-duality" where
  title := "All-alphabet homogeneous MacWilliams identity and Krawtchouk duality"
  topic := "coding theory"
  sources := [
    { paper := Gleason1971,
      theorem := "Section 1, Equation (1)",
      locator := "Actes ICM 1970, Vol. 3, p. 211" }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.macwilliams_homWeightEnum,
    Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_krawtchouk
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked macwilliams_homWeightEnum, \
    macwilliams_weightCount_krawtchouk, and opened the dot-product dual, \
    weightCount, homWeightEnum, \
    and krawtchoukInt against Gleason1971 Actes ICM 1970 Vol. 3 (\
    https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.3/ICM1970.3.ocr.pdf, \
    SHA-256 b83cbdf5): Section 1 Equation (1), p. 211."
  scope := "For any finite field F of size q and any linear code C ≤ Fin n → F with orthogonal \
    dual C⊥, proves the two-variable homogeneous MacWilliams identity \
    |C| · W_{C⊥}(X, Y) = W_C(X + (q - 1)Y, X - Y) over ℤ (macwilliams_homWeightEnum) and its \
    coefficientwise Krawtchouk transform form (macwilliams_weightCount_krawtchouk). Builds on \
    MacWilliams (1963) and MacWilliams–Sloane (1977) (generalizing the binary real-evaluation \
    form in MacWilliams.lean to all finite fields and two-variable integer polynomials)."

register_result "pless-binomial-and-power-moments" where
  title := "Pless binomial and power moment identities for linear codes"
  topic := "coding theory"
  sources := [
    { paper := Pless1963, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.pless_binomial_moment,
    Cslib.Code.MacWilliamsGleason.pless_power_moment
  ]
  review := .recorded
  scope := "Proves the r-th Pless binomial moment identity (unconditionally for all r : ℕ) and \
    Stirling-number power moment identity relating the weight distribution of a linear code \
    C ≤ Fin n → F over any finite field F to the weight distribution of its orthogonal dual C⊥."

register_result "delsarte-krawtchouk-lp-bound" where
  title := "All-alphabet Krawtchouk positivity and Delsarte linear-programming code bound"
  topic := "coding theory"
  sources := [
    { paper := Delsarte1973, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.sum_krawtchoukInt_vecHammingDist_nonneg,
    Cslib.Code.MacWilliamsGleason.card_code_le_delsarte_rat
  ]
  review := .recorded
  scope := "For any nonempty finite alphabet α of size q and any (not necessarily linear) \
    code C : Finset (Fin n → α), proves nonnegativity of the distance-distribution Krawtchouk \
    transform and the rational Delsarte LP upper bound |C| ≤ β(0) / β₀."

register_result "mds-duality-and-weight-distribution" where
  title := "MDS code duality, exact MDS weight distribution, and Reed–Solomon MDS optimality"
  topic := "coding theory"
  sources := [
    { paper := Singleton1964, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.isMDSCode_orthogonal_iff,
    Cslib.Code.MacWilliamsGleason.weightCount_of_isMDSCode,
    Cslib.Code.MacWilliamsGleason.finrank_and_isMDSCode_reedSolomonSubmodule
  ]
  review := .recorded
  scope := "Proves that a linear code over a finite field F is MDS iff its orthogonal dual is \
    MDS (isMDSCode_orthogonal_iff), derives the exact MDS weight distribution formula \
    (weightCount_of_isMDSCode), and proves that evaluation Reed–Solomon codes are MDS \
    (finrank_and_isMDSCode_reedSolomonSubmodule)."

register_result "gleason-self-dual-weight-enumerators" where
  title := "Gleason's weight-enumerator ring-of-invariants theorems for Type I, II, and III codes"
  topic := "coding theory"
  sources := [
    { paper := Gleason1971,
      theorem := "Section 1 (Type I, Type II, and Type III generator theorems)",
      locator := "Actes ICM 1970, Vol. 3, p. 212" }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.gleason_typeI,
    Cslib.Code.MacWilliamsGleason.gleason_typeII,
    Cslib.Code.MacWilliamsGleason.gleason_typeIII
  ]
  corollaries := [
    Cslib.Code.MacWilliamsGleason.isTypeII_and_weightEnum_extHamming8,
    Cslib.Code.MacWilliamsGleason.isSelfDual_and_weightEnum_tetracode4
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit by reviewer-t1-1c-shard5 on 2026-12-11 at \
    commit 6234d7e3c2 (not human review). Checked gleason_typeI, gleason_typeII, \
    gleason_typeIII, concrete witnesses isTypeII_and_weightEnum_extHamming8 and \
    isSelfDual_and_weightEnum_tetracode4, and opened IsSelfDualCode, IsTypeIICode, and \
    generator definitions against Gleason1971 Actes ICM 1970 Vol. 3 (\
    https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1970.3/ICM1970.3.ocr.pdf, \
    SHA-256 b83cbdf5): Section 1, p. 212."
  scope := "Proves Gleason's theorems expressing the homogeneous weight enumerator of every \
    binary self-dual (Type I), binary doubly-even self-dual (Type II), and ternary self-dual \
    (Type III) linear code as a unique polynomial in the canonical generator pairs over both ℤ \
    and ℚ, with concrete witnesses for the extended [8, 4, 4] Hamming code and [4, 2, 3] \
    tetracode."

register_result "mallows-sloane-self-dual-min-weight-bounds" where
  title := "Mallows–Sloane minimum-weight upper bounds for Type I, II, and III self-dual codes"
  topic := "coding theory"
  sources := [
    { paper := MallowsSloane1973, theorem := unverified, locator := unverified },
    { paper := MacWilliamsSloane1977, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Code.MacWilliamsGleason.mallows_sloane_typeII_minWeight_le,
    Cslib.Code.MacWilliamsGleason.mallows_sloane_typeI_minWeight_le,
    Cslib.Code.MacWilliamsGleason.mallows_sloane_typeIII_minWeight_le
  ]
  review := .recorded
  scope := "Derives the Mallows–Sloane upper bounds on minimum nonzero weight for binary Type II \
    (d ≤ 4 ⌊n / 24⌋ + 4), binary Type I (d ≤ 2 ⌊n / 8⌋ + 2), and ternary Type III \
    (d ≤ 3 ⌊n / 12⌋ + 3) self-dual linear codes from Gleason's theorems."

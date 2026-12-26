/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.Gleason
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.GleasonEngine
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MallowsSloane
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.PlessAndDelsarte
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual

/-!
# MacWilliams Duality, Delsarte and MDS Theory, Gleason's Theorem, and Mallows–Sloane Bounds

Umbrella module re-exporting the zero-`Real` algebraic coding-theory development across seven
focused submodules:

## Submodule structure

* `MacWilliams`: computable Hamming weight and distance, dot-product orthogonal dual codes
  (`Cslib.BitString.orthogonal`), weight counts (`weightCount`), and homogeneous bivariate
  weight enumerators
  (`homWeightEnum`), integer `q`-ary Krawtchouk values (`krawtchoukInt`), dimension
  complementarity and biduality for the dot-product orthogonal, the all-finite-
  field homogeneous MacWilliams identity (`macwilliams_homWeightEnum`), and Krawtchouk duality
  (`macwilliams_weightCount_krawtchouk`).
* `PlessAndDelsarte`: Stirling numbers of the second kind (`stirlingSnd`), Pless binomial and
  power moment identities (`pless_binomial_moment`, `pless_power_moment`), all-alphabet Krawtchouk
  `ℤ`-positivity (`sum_krawtchoukInt_vecHammingDist_nonneg`), and the rational `q`-ary Delsarte
  linear-programming bound (`card_code_le_delsarte_rat`).
* `MDS`: Maximum Distance Separable codes (`IsMDSCode`), MDS duality
  (`isMDSCode_orthogonal_iff`), closed-form MDS weight distribution
  (`weightCount_of_isMDSCode`), and evaluation Reed–Solomon optimality
  (`reedSolomonSubmodule`, `finrank_and_isMDSCode_reedSolomonSubmodule`).
* `SelfDual`: self-dual (`IsSelfDualCode`) and binary Type II (`IsTypeIICode`) codes, polynomial
  homogenization and univariate MacWilliams operators (`homog`, `macwSubst`, `macwPoly`,
  `weightPoly`), codeword weight divisibility (`2 ∣ wt`, `3 ∣ wt`), and self-dual length
  divisibility (`8 ∣ n` for Type II, `4 ∣ n` for Type III).
* `GleasonEngine`: unified strong-induction existence (`gleason_exists_unified`) and rational
  algebraic independence (`gleason_aeval_rat_injective`, `gleason_existsUnique_from_exists`) for
  homogeneous MacWilliams eigenpolynomials.
* `Gleason`: Gleason invariant generators (`gleasonPsi2`, `gleasonPhi8`, `gleasonPsi8`,
  `gleasonPhi24`, `gleasonPsi4`, `gleasonPhi12`), Gleason's theorem for Type I, Type II, and
  Type III self-dual codes (`gleason_typeI`, `gleason_typeII`, `gleason_typeIII`), and explicit
  witnesses (`extHamming8`, `tetracode4`, `isTypeII_and_weightEnum_extHamming8`,
  `isSelfDual_and_weightEnum_tetracode4`).
* `MallowsSloane`: truncated polynomial Bürmann–Lagrange extremal coefficient positivity and
  Mallows–Sloane minimum-weight upper bounds for Type I, II, and III self-dual codes
  (`mallows_sloane_typeII_minWeight_le`, `mallows_sloane_typeI_minWeight_le`,
  `mallows_sloane_typeIII_minWeight_le`).

## Main results

* `Cslib.BitString.finrank_orthogonal_add_finrank` and `Cslib.BitString.orthogonal_orthogonal`
* `Cslib.Code.MacWilliamsGleason.macwilliams_homWeightEnum`
* `Cslib.Code.MacWilliamsGleason.macwilliams_weightCount_krawtchouk`
* `Cslib.Code.MacWilliamsGleason.pless_binomial_moment`
* `Cslib.Code.MacWilliamsGleason.pless_power_moment`
* `Cslib.Code.MacWilliamsGleason.sum_krawtchoukInt_vecHammingDist_nonneg`
* `Cslib.Code.MacWilliamsGleason.card_code_le_delsarte_rat`
* `Cslib.Code.MacWilliamsGleason.isMDSCode_orthogonal_iff`
* `Cslib.Code.MacWilliamsGleason.weightCount_of_isMDSCode`
* `Cslib.Code.MacWilliamsGleason.finrank_and_isMDSCode_reedSolomonSubmodule`
* `Cslib.Code.MacWilliamsGleason.gleason_typeI`
* `Cslib.Code.MacWilliamsGleason.gleason_typeII`
* `Cslib.Code.MacWilliamsGleason.gleason_typeIII`
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeII_minWeight_le`
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeI_minWeight_le`
* `Cslib.Code.MacWilliamsGleason.mallows_sloane_typeIII_minWeight_le`

## Extremal realizations

* `Cslib.Code.MacWilliamsGleason.isTypeII_and_weightEnum_extHamming8`
* `Cslib.Code.MacWilliamsGleason.isSelfDual_and_weightEnum_tetracode4`

## Implementation notes

The submodule DAG is acyclic (`MacWilliams` → `PlessAndDelsarte` → `MDS`, and
`MacWilliams` → `SelfDual` → `GleasonEngine` → `Gleason` → `MallowsSloane`), and every module
enforces `assert_not_exists Real` so that all constructions stay purely algebraic over finite
fields, cyclotomic quotient rings `AdjoinRoot`, `ℤ`, and `ℚ`.

## References

* [F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*]
  [MacWilliams1963].
* V. Pless, *Power moment identities on weight distributions in error correcting codes*, Inform.
  and Control 6 (1963).
* [R. C. Singleton, *Maximum distance q-nary codes*][Singleton1964].
* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [P. Delsarte, *An algebraic approach to the association schemes of coding theory*][Delsarte1973].
* C. L. Mallows and N. J. A. Sloane, *An upper bound for self-dual codes*, Inform. and Control 22
  (1973).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

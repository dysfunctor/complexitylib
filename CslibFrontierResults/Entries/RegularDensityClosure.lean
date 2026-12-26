/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DensityClosure

/-! # Collected results: densities of regular languages under operations -/

register_result "regular-density-operations" where
  title := "Prefixes, infixes, suffixes, unions, intersections, concatenations, morphic images \
    and fractional parts of regular languages of polynomial density"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 3.8",
      locator := "Vol. 1, Ch. 2, §3.5, p. 81" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.density_prefixes_of_isRegular,
    Cslib.ForMathlib.Language.density_infixes_of_isRegular,
    Cslib.ForMathlib.Language.density_suffixes_of_isRegular,
    Cslib.ForMathlib.Language.density_add,
    Cslib.ForMathlib.Language.density_inf_le,
    Cslib.ForMathlib.Language.density_mul_le_pow,
    Cslib.ForMathlib.Language.IsRegular.exists_density_image_le,
    Cslib.ForMathlib.Language.density_fractionalPart_le
  ]
  corollaries := [
    Cslib.ForMathlib.Language.exists_isRegular_density_eq_one_add_one_le_density_mul,
    Cslib.ForMathlib.Language.density_mono,
    Cslib.ForMathlib.Language.density_mul_le
  ]
  review := .recorded
  scope := "Theorem 3.8: for regular L₁, L₂ over a finite alphabet with densities Θ(n^k) and \
    Θ(n^l), the prefixes, infixes and suffixes of L₁ have density Θ(n^k), L₁ ∪ L₂ has \
    Θ(n^max(k,l)), L₁ ∩ L₂ has O(n^min(k,l)), L₁L₂ has O(n^(k+l)) as printed, h(L₁) has O(n^k) \
    for a morphism h, and (1/m)(L₁) has Θ(n^k). Each Θ is split into its halves. (a)–(c): if \
    ρ_{L₁}(n) ≤ C·(n+1)^k for all n, the prefixes (infixes, suffixes) have density at most \
    C'·(n+1)^k, and at least ρ_{L₁}(n) at every n. (d): ρ_{L₁∪L₂}(n) ≤ ρ_{L₁}(n) + ρ_{L₂}(n) and \
    max(ρ_{L₁}(n), ρ_{L₂}(n)) ≤ ρ_{L₁∪L₂}(n). (e): ρ_{L₁∩L₂}(n) ≤ min(ρ_{L₁}(n), ρ_{L₂}(n)). (f) \
    is corrected: bounds C·(n+1)^k and D·(n+1)^l give C·D·(n+1)^(k+l+1), and the printed \
    O(n^(k+l)) is false since the regular languages a* and b* have density 1 while a*b* has n+1 \
    words of length n (exists_isRegular_density_eq_one_add_one_le_density_mul). (d)–(f) hold for \
    arbitrary languages over a finite alphabet. (g): the morphism is a Language.Hom α β and the \
    image is Language.image. (h): only the upper bound is formalized: if ρ_L(n) ≤ C·(n+1)^k then \
    the fractional part (1/m)(L) = {x₁ | x₁⋯x_m ∈ L, |x₁| = ⋯ = |x_m|} (fractionalPart 1 m L) \
    has density at most C·m^k·(n+1)^k for m ≥ 1, for any L over a finite alphabet. Proofs: (a) \
    follows the chapter's sketch via Theorem 3.6 (the prefixes of x y₁* z₁ ⋯ y_m* z_m lie in \
    finitely many such languages with at most m stars); (c) is the symmetric argument, (b) \
    composes them, and (g) maps each such language to one with the same number of stars."

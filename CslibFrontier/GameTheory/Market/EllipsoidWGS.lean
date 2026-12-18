/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.GameTheory.Market.Tatonnement
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Walrasian tâtonnement and the ellipsoid method for WGS exchange economies

Building on `CslibFrontier.GameTheory.Market.GrossSubstitutes`,
`CslibFrontier.GameTheory.Market.Tatonnement`, and `CslibFrontier.Algorithms.Ellipsoid.Basic`, this
module formalizes two remaining algorithmic and dynamical results from [CodenottiVaradarajan2007]:

1. **Continuous Walrasian tâtonnement ODE and WGS Lyapunov stability (`Section 6.1.2`,
   Equation `(6.1)`, pp. 137–138; `Section 6.3.1`, pp. 143–144):**
   a price trajectory `p : ℝ → G → ℝ` satisfies continuous tâtonnement on `s : Set ℝ`
   (`IsContinuousTatonnementOn`) with adjustment speeds `Gfn : G → ℝ → ℝ` when
   `HasDerivAt (fun τ => p τ g) (Gfn g (Z (p t) g)) t` for every `t ∈ s` and `g`. For positive
   linear speeds `Gfn g z = α g * z` (`α g > 0`), the weighted squared Euclidean distance
   `tatonnementLyapunov α pHat p = (1/2) ∑ g, (p g - pHat g)^2 / α g` to any positive Walrasian
   equilibrium `pHat` has exact derivative `- expenditure pHat (Z (p t))`
   (`hasDerivAt_tatonnementLyapunov`), which under degree-`0` homogeneity, Walras's law, and weak
   gross substitutability (Lemma 6.4) is nonpositive everywhere and strictly negative at every
   non-equilibrium price (`tatonnementLyapunov_antitoneOn`,
   `tatonnementLyapunov_strictAntiOn_of_not_isWalrasianEquilibrium`).
2. **Ellipsoid method for WGS exchange markets (`Section 6.7`, p. 156; Codenotti, McCune, and
   Varadarajan 2005):**
   pairing the quantitative separating hyperplane of **Lemma 6.7**
   (`expenditure_phantomExcessDemand_ge_delta`) and the `ℓ_2` norm bound of **Lemma 6.8**
   (`sum_sq_phantomExcessDemand_le`) with the central-cut ellipsoid method
   (`Cslib.Algorithms.Ellipsoid.run`) reduces the iteration dependence on accuracy from
   `poly(|G|, 1 / ε)` (projected discrete tâtonnement, Theorems 6.9–6.10) to
   **`O(|G|^2 log(|G| / ε))`** exact-arithmetic ellipsoid iterations:
   around any regularized equilibrium `pStar ∈ Δ`, the Euclidean ball of radius
   `r = min(δ / (2 L), ε η / (20 |G|))` (`wgsEllipsoidRadius`) is strictly separated from every
   non-approximate-equilibrium query `p ∈ Δ⁺` by `- Z p` and from every `p ∉ Δ⁺` by a violated
   box-constraint normal (`wgsEllipsoidOracle`, which queries only the regularized excess demand
   `Z` and returns `none` solely when `Z p = 0`), so
   `Cslib.Algorithms.Ellipsoid.exists_center_mem_of_inner_ball_subset` certifies that some iterate
   `k ≤ N` hits a weak `(1 + ε)`-approximate equilibrium for any
   `N > 2 |G| (|G| + 1) log (√|G| / r)`
   (`exists_ellipsoid_isWeakApproxEquilibrium_phantom`,
   `exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle`, and the direct Cobb–Douglas
   instantiation `CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium`).
   Both general theorems assume nonnegative ray-concave utilities (`IsRayConcave`), as Lemma 6.7
   does.
   As in `CslibFrontier.Algorithms.Ellipsoid.Basic`, ellipsoid arithmetic is exact over `ℝ`;
   finite-precision rounding and bit complexity are outside this module.

## Main definitions

* `Cslib.GameTheory.Market.IsContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.tatonnementLyapunov`: continuous Walrasian tâtonnement ODE `(6.1)`
  and weighted Euclidean Lyapunov potential ([CodenottiVaradarajan2007], Section 6.1.2,
  pp. 137–138).
* `Cslib.GameTheory.Market.wgsEllipsoidRadius`,
  `Cslib.GameTheory.Market.wgsEllipsoidOracle`: inner-ball radius and pure excess-demand
  separation oracle combining box cuts on `Δ⁺` with excess-demand cuts `- Z p`
  ([CodenottiVaradarajan2007], Section 6.7, p. 156).

## Main results

* `Cslib.GameTheory.Market.hasDerivAt_tatonnementLyapunov`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_antitoneOn`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_strictAntiOn_of_not_isWalrasianEquilibrium`: exact
  Lyapunov derivative and monotone/strict decay along continuous WGS tâtonnement trajectories.
* `Cslib.GameTheory.Market.exists_ellipsoid_isWeakApproxEquilibrium_phantom`,
  `Cslib.GameTheory.Market.exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle`,
  `Cslib.GameTheory.Market.CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium`:
  `O(|G|^2 log(|G| / ε))`-iteration exact-arithmetic ellipsoid computation of weak
  `(1 + ε)`-approximate equilibria for WGS exchange economies with nonnegative ray-concave
  utilities ([CodenottiVaradarajan2007], Section 6.7, p. 156).

## References

* [CodenottiVaradarajan2007], Section 6.1.2, Equation `(6.1)`, pp. 137–138; Section 6.3.1,
  pp. 143–148; Section 6.7, p. 156
-/

public section

namespace Cslib.GameTheory.Market

open Cslib.Algorithms Finset Matrix Set
open scoped BigOperators

/-! ### Continuous Walrasian tâtonnement ODE (`§6.1.2`, Eq. `(6.1)`) and WGS Lyapunov decay -/

section ContinuousTatonnement

variable {G : Type*}

/-- **Continuous Walrasian tâtonnement ODE (Equation `(6.1)`) on `s : Set ℝ`**
([CodenottiVaradarajan2007], Section 6.1.2, pp. 137–138): price trajectory `p : ℝ → G → ℝ`
satisfies `d(p_g)/dt = Gfn g (Z (p t) g)` for every `t ∈ s` and good `g`. -/
@[expose] def IsContinuousTatonnementOn (Z : (G → ℝ) → G → ℝ) (Gfn : G → ℝ → ℝ)
    (s : Set ℝ) (p : ℝ → G → ℝ) : Prop :=
  ∀ t ∈ s, ∀ g : G, HasDerivAt (fun τ => p τ g) (Gfn g (Z (p t) g)) t

/-- Weighted squared Euclidean Lyapunov potential `(1/2) ∑ g, (p g - pHat g)^2 / α g` relative to
equilibrium `pHat` and speed weights `α`. -/
noncomputable def tatonnementLyapunov [Fintype G] (α pHat p : G → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ g : G, (p g - pHat g) ^ 2 / α g

theorem tatonnementLyapunov_eq [Fintype G] (α pHat p : G → ℝ) :
    tatonnementLyapunov α pHat p = (1 / 2 : ℝ) * ∑ g : G, (p g - pHat g) ^ 2 / α g := by
  unfold tatonnementLyapunov
  rfl

/-- **Exact Lyapunov time-derivative along continuous linear tâtonnement**
([CodenottiVaradarajan2007], Section 6.1.2, Eq. `(6.1)`, p. 137; Section 6.3.1, p. 143):
for positive speeds `α g > 0` and Walras's law `hW`,
`d/dt V(p(t)) = - expenditure pHat (Z (p t))`. -/
theorem hasDerivAt_tatonnementLyapunov [Fintype G] {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    {s : Set ℝ} {p : ℝ → G → ℝ} (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) s p)
    (hα : ∀ g, 0 < α g) (hW : SatisfiesWalrasLaw Z) {t : ℝ} (ht : t ∈ s)
    (hp : ∀ g, 0 < p t g) :
    HasDerivAt (fun τ => tatonnementLyapunov α pHat (p τ))
      (-expenditure pHat (Z (p t))) t := by
  have hterm : ∀ g : G, HasDerivAt (fun τ => (p τ g - pHat g) ^ 2 / α g)
      (2 * ((p t g - pHat g) * Z (p t) g)) t := fun g => by
    have hsub : HasDerivAt (fun τ => p τ g - pHat g) (α g * Z (p t) g) t :=
      (hode t ht g).sub_const (pHat g)
    have hsq : HasDerivAt (fun τ => (p τ g - pHat g) ^ 2)
        (2 * (p t g - pHat g) ^ (2 - 1) * (α g * Z (p t) g)) t := hsub.pow 2
    have hdiv := hsq.div_const (α g)
    convert hdiv using 1
    simp only [Nat.reduceSub, pow_one]
    field_simp [(hα g).ne']
  have hsum : HasDerivAt (fun τ => ∑ g : G, (p τ g - pHat g) ^ 2 / α g)
      (∑ g : G, 2 * ((p t g - pHat g) * Z (p t) g)) t :=
    HasDerivAt.fun_sum fun g _ => hterm g
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ∑ g : G, 2 * ((p t g - pHat g) * Z (p t) g) =
      -expenditure pHat (Z (p t)) := by
    rw [← zero_sub (expenditure pHat _), ← hW hp]
    sum_ring [expenditure_eq_sum]
  simpa only [tatonnementLyapunov, hval] using hhalf

/-- **Lyapunov monotonicity under WGS continuous tâtonnement** ([CodenottiVaradarajan2007],
Section 6.3.1, pp. 143–144): along any positive trajectory of `dπ_g/dt = α_g Z_g(π)` on `[a, b]`
in a WGS economy, `tatonnementLyapunov α pHat (p t)` is antitone in `t ∈ [a, b]`. -/
theorem tatonnementLyapunov_antitoneOn [Fintype G] {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    {p : ℝ → G → ℝ} (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    {a b : ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Icc a b) p)
    (hα : ∀ g, 0 < α g)
    (hp : ∀ t ∈ Icc a b, ∀ g, 0 < p t g) :
    AntitoneOn (fun τ => tatonnementLyapunov α pHat (p τ)) (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun t ht =>
      (hasDerivAt_tatonnementLyapunov hode hα hW ht (hp t ht)).continuousAt.continuousWithinAt
  · exact fun t ht => (hasDerivAt_tatonnementLyapunov hode hα hW (interior_subset ht)
      (hp t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_tatonnementLyapunov hode hα hW (interior_subset ht)
      (hp t (interior_subset ht))).deriv]
    linarith [hWGS.expenditure_nonneg_of_isWalrasianEquilibrium hH hW heq
      (hp t (interior_subset ht))]

/-- **Strict Lyapunov decay away from equilibrium under WGS continuous tâtonnement**
([CodenottiVaradarajan2007], Section 6.3.1, pp. 143–144): if the positive trajectory `p` does
not visit an equilibrium on `(a, b)`, then `tatonnementLyapunov α pHat (p t)` is strictly antitone
in `t ∈ [a, b]`. -/
theorem tatonnementLyapunov_strictAntiOn_of_not_isWalrasianEquilibrium [Fintype G]
    {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ} {p : ℝ → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    {a b : ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Icc a b) p)
    (hα : ∀ g, 0 < α g)
    (hp : ∀ t ∈ Icc a b, ∀ g, 0 < p t g)
    (hnot : ∀ t ∈ Ioo a b, ¬ IsWalrasianEquilibrium Z (p t)) :
    StrictAntiOn (fun τ => tatonnementLyapunov α pHat (p τ)) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) ?_ ?_
  · exact fun t ht =>
      (hasDerivAt_tatonnementLyapunov hode hα hW ht (hp t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_tatonnementLyapunov hode hα hW (Ioo_subset_Icc_self ht)
      (hp t (Ioo_subset_Icc_self ht))).deriv]
    linarith [hWGS.expenditure_pos_of_not_isWalrasianEquilibrium hH hW heq
      (hp t (Ioo_subset_Icc_self ht)) (hnot t ht)]

end ContinuousTatonnement

/-! ### Ellipsoid method for WGS exchange economies (`§6.7`, p. 156) -/

section EllipsoidWGS

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

/-- Inner-ball radius `r = min (δ / (2 L), ε η / (20 |G|))` around a regularized equilibrium
`pStar ∈ Δ` used in the ellipsoid method for WGS economies ([CodenottiVaradarajan2007],
Section 6.7, p. 156). -/
noncomputable def wgsEllipsoidRadius (n : ℕ) (ε η : ℝ) : ℝ :=
  min (tatonnementDelta n ε η / (2 * tatonnementBoundL n η)) (ε * η / (20 * (n : ℝ)))

theorem wgsEllipsoidRadius_pos {n : ℕ} (hn : 0 < n) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    0 < wgsEllipsoidRadius n ε η := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [wgsEllipsoidRadius, tatonnementDelta_eq, tatonnementBoundL_eq]
  exact lt_min (by positivity) (by positivity)

/-- Explicit polynomial lower bound `ε^2 η^3 / (3456 n^6) ≤ wgsEllipsoidRadius n ε η` for
`1 ≤ n`, `0 < ε ≤ 1`, and `0 < η ≤ 1`, certifying `log (R / r) = O(log (n / (ε η)))`. -/
theorem wgsEllipsoidRadius_ge {n : ℕ} (hn : 0 < n) {ε η : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ε ^ 2 * η ^ 3 / (3456 * (n : ℝ) ^ 6) ≤ wgsEllipsoidRadius n ε η := by
  have hnr : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hnr_pos : (0 : ℝ) < n := by linarith
  rw [wgsEllipsoidRadius, tatonnementDelta_eq, tatonnementBoundL_eq]
  refine le_min ?_ ?_
  · have heq : ε ^ 2 * η ^ 2 / (144 * (n : ℝ) ^ 4) / (2 * (12 * (n : ℝ) ^ 2 / η)) =
        ε ^ 2 * η ^ 3 / (3456 * (n : ℝ) ^ 6) := by
      field_simp [hnr_pos.ne', hη0.ne']
      ring
    exact heq.ge
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hη3 : η ^ 3 ≤ η := by nlinarith [sq_nonneg η]
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hnr
    have hmul : ε ^ 2 * η ^ 3 ≤ ε * η := mul_le_mul hε2 hη3 (by positivity) hε0.le
    have h20 : 20 * (ε ^ 2 * η ^ 3) * (n : ℝ) ≤ 3456 * (ε * η) * (n : ℝ) ^ 6 := by
      have h1 : 20 * (ε ^ 2 * η ^ 3) ≤ 3456 * (ε * η) := by nlinarith [mul_pos hε0 hη0]
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hn5 hnr_pos.le
          _ = (n : ℝ) ^ 6 := by ring
      exact mul_le_mul h1 h2 hnr_pos.le (by positivity)
    linarith

/-- **Pure excess-demand separation oracle for the WGS ellipsoid method**
([CodenottiVaradarajan2007], Section 6.7, p. 156): returns a violated box-constraint normal
outside `Δ⁺ = tatonnementOuterBox G η`; inside `Δ⁺`, queries only the regularized excess-demand
map `phantomExcessDemand Z' η p`, returning `none` when it vanishes and returning the
excess-demand cut `- phantomExcessDemand Z' η p` otherwise. -/
noncomputable def wgsEllipsoidOracle (Z' : (G → ℝ) → G → ℝ) (η : ℝ) (p : G → ℝ) :
    Option (G → ℝ) :=
  open Classical in
  if hlow : ∃ g : G, p g < η / (4 * (Fintype.card G : ℝ)) then
    some (-Pi.single (Classical.choose hlow) (1 : ℝ))
  else if hhigh : ∃ g : G, 1 + η / (4 * (Fintype.card G : ℝ)) < p g then
    some (Pi.single (Classical.choose hhigh) (1 : ℝ))
  else if phantomExcessDemand Z' η p = 0 then
    none
  else
    some (-phantomExcessDemand Z' η p)

omit [DecidableEq G] in
/-- Cauchy–Schwarz inequality on `G → ℝ` in dot-product form:
`(u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)`. -/
private theorem sq_dotProduct_le (u v : G → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ u v

omit [DecidableEq G] in
private theorem coord_dist_le_of_dotProduct_le {pStar x : G → ℝ} {r : ℝ}
    (hx : (x - pStar) ⬝ᵥ (x - pStar) ≤ r ^ 2) (hr : 0 ≤ r) (g : G) :
    |x g - pStar g| ≤ r := by
  have hsq : (x g - pStar g) ^ 2 ≤ (x - pStar) ⬝ᵥ (x - pStar) := by
    rw [dotProduct]
    simpa only [Pi.sub_apply, sq] using
      single_le_sum (f := fun k => (x k - pStar k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ g)
  nlinarith [hsq.trans hx, sq_abs (x g - pStar g), abs_nonneg (x g - pStar g)]

private theorem wgsEllipsoidRadius_lt_quarter {n : ℕ} (hn : 0 < n) {ε η : ℝ}
    (hη0 : 0 < η) (hε1 : ε ≤ 1) :
    wgsEllipsoidRadius n ε η < η / (4 * (n : ℝ)) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : ε * η / (20 * (n : ℝ)) ≤ η / (20 * (n : ℝ)) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : η / (20 * (n : ℝ)) < η / (4 * (n : ℝ)) :=
    div_lt_div_of_pos_left hη0 (by positivity) (by linarith)
  exact (min_le_right _ _ : wgsEllipsoidRadius n ε η ≤ _).trans_lt (h1.trans_lt h2)

omit [DecidableEq G] in
/-- Separating-hyperplane check for an excess-demand vector `v` using only Walras's law,
norm bound `v ⬝ᵥ v ≤ L^2`, and expenditure separation `δ ≤ expenditure pStar v`. -/
private theorem excess_cut_lt {δ r L : ℝ} {pStar z x v : G → ℝ}
    (hv_sep : δ ≤ expenditure pStar v) (hv_norm : v ⬝ᵥ v ≤ L ^ 2) (hv_wal : expenditure z v = 0)
    (hr : 0 < r) (hL : 0 < L) (hrL : r * L ≤ δ / 2) (hδ : 0 < δ)
    (hx : (x - pStar) ⬝ᵥ (x - pStar) ≤ r ^ 2) :
    (-v) ⬝ᵥ x < (-v) ⬝ᵥ z := by
  have hprod : ((x - pStar) ⬝ᵥ v) ^ 2 ≤ (r * L) ^ 2 := by
    calc ((x - pStar) ⬝ᵥ v) ^ 2 ≤ ((x - pStar) ⬝ᵥ (x - pStar)) * (v ⬝ᵥ v) :=
          sq_dotProduct_le (x - pStar) v
      _ ≤ r ^ 2 * L ^ 2 :=
          mul_le_mul hx hv_norm (sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg r)
      _ = (r * L) ^ 2 := by ring
  have habs : |(x - pStar) ⬝ᵥ v| ≤ r * L := by
    nlinarith [sq_abs ((x - pStar) ⬝ᵥ v), abs_nonneg ((x - pStar) ⬝ᵥ v), mul_pos hr hL]
  have hxz : (-v) ⬝ᵥ z = 0 := by
    rw [← neg_zero, ← hv_wal]
    sum_ring [dotProduct, expenditure_eq_sum, Pi.neg_apply]
  have hxx : (-v) ⬝ᵥ x = -expenditure pStar v - (x - pStar) ⬝ᵥ v := by
    sum_ring [dotProduct, expenditure_eq_sum, Pi.neg_apply, Pi.sub_apply]
  linarith [(abs_le.1 habs).1]

/-- **Ellipsoid method on the regularized WGS market `M̂`** ([CodenottiVaradarajan2007],
Section 6.7, p. 156): for a unit-supply WGS exchange economy `E` with nonnegative ray-concave
utilities (`IsRayConcave`), whose excess demand `Z'`, induced by Marshallian demands, is
continuous, homogeneous of degree `0` and satisfies Walras's law, `0 < η ≤ 1`, `0 < ε ≤ 1`, initial
center `c₀ = fun _ => 1 / 2`, initial radius `R = √|G|`, and inner radius
`r = wgsEllipsoidRadius |G| ε η`, for any `N > 2 |G| (|G| + 1) log (R / r)` some exact-arithmetic
ellipsoid iterate `k ≤ N` under the pure excess-demand oracle `wgsEllipsoidOracle Z' η` lies in `Δ⁺`
and is a weak `(1 + ε)`-approximate equilibrium of `E.withPhantomTrader η hη0.le`. -/
theorem exists_ellipsoid_isWeakApproxEquilibrium_phantom [Nonempty G]
    {E : ExchangeMarket I G} (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z' : (G → ℝ) → G → ℝ}
    (hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g,
      Z' q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hsup : ∀ g, E.totalSupply g = 1)
    (hH' : IsHomogeneousDegZero Z') (hW' : SatisfiesWalrasLaw Z')
    (hWGS' : IsWeakGrossSubstitutes Z')
    (hcont' : ContinuousOn Z' {q : G → ℝ | ∀ g, 0 < q g})
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) / wgsEllipsoidRadius (Fintype.card G) ε η) < N) :
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    let c₀ : G → ℝ := fun _ => 1 / 2
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) c₀ k).center
      pk ∈ tatonnementOuterBox G η ∧
        (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) pk := by
  intro R c₀
  set n : ℕ := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  set r : ℝ := wgsEllipsoidRadius n ε η
  have hr_pos : 0 < r := wgsEllipsoidRadius_pos hn_pos hε0 hη0
  have hR_pos : 0 < R := Real.sqrt_pos.2 hnr_pos
  have hX_nn : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, -1 ≤ Z' q g :=
    neg_one_le_of_totalSupply_eq_one hd hZ'_eq hsup
  obtain ⟨pStar, hpStar_box, hpStar_eq⟩ :=
    exists_mem_tatonnementBox_isWalrasianEquilibrium hη0 hη1 hH' hW' hX_nn hcont'
  let Ball : Set (G → ℝ) := {x : G → ℝ | (x - pStar) ⬝ᵥ (x - pStar) ≤ r ^ 2}
  let Target : Set (G → ℝ) :=
    {p : G → ℝ | p ∈ tatonnementOuterBox G η ∧
      (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) p}
  have hBall_outer : ∀ {x : G → ℝ}, x ∈ Ball → x ∈ tatonnementOuterBox G η := fun hx =>
    mem_tatonnementOuterBox.2 fun g => by
      have hd_abs := abs_le.1 (coord_dist_le_of_dotProduct_le hx hr_pos.le g)
      have hps := mem_tatonnementBox.1 hpStar_box g
      have hr_lt := wgsEllipsoidRadius_lt_quarter hn_pos hη0 hε1
      have hhalf : η / (2 * (n : ℝ)) - η / (4 * (n : ℝ)) = η / (4 * (n : ℝ)) := by ring
      exact ⟨by linarith, by linarith⟩
  have hBall_in_R : Ball ⊆ {x : G → ℝ | (x - c₀) ⬝ᵥ (x - c₀) ≤ R ^ 2} := by
    intro x hx
    have hbox := mem_tatonnementOuterBox.1 (hBall_outer hx)
    rw [Set.mem_ofPred_eq, dotProduct, Real.sq_sqrt hnr_pos.le]
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => ?_).trans_eq (by simp [n])
    have ⟨hlo, hhi⟩ := hbox g
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
    have hq : η / (4 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [Pi.sub_apply, c₀]
    nlinarith [div_nonneg hη0.le (by positivity : (0 : ℝ) ≤ 4 * n)]
  refine Ellipsoid.exists_center_mem_of_inner_ball_subset (Target := Target) (Inner := Ball)
    (sep := wgsEllipsoidOracle Z' η) (fun {z} hz => ?_) (fun {z a} hz_not hz x hx => ?_)
    hr_pos hR_pos Subset.rfl hBall_in_R hN
  · dsimp only [wgsEllipsoidOracle] at hz
    split_ifs at hz with hlow hhigh hZ0
    have hz_box : z ∈ tatonnementOuterBox G η := mem_tatonnementOuterBox.2 fun g =>
      ⟨not_lt.1 fun h => hlow ⟨g, h⟩, not_lt.1 fun h => hhigh ⟨g, h⟩⟩
    refine ⟨hz_box, ?_⟩
    by_contra hnot
    have hsep := expenditure_phantomExcessDemand_ge_delta hray hu_nn hd hZ'_eq hH' hW' hWGS'
      hη0 hε0 hε1 hpStar_box hpStar_eq hz_box hnot
    rw [hZ0, expenditure_zero_right] at hsep
    linarith [show 0 < tatonnementDelta n ε η by rw [tatonnementDelta_eq]; positivity]
  · dsimp only [wgsEllipsoidOracle] at hz
    split_ifs at hz with hlow hhigh hZ0
    · cases hz
      have hzg₀ := Classical.choose_spec hlow
      have hxg₀ := (mem_tatonnementOuterBox.1 (hBall_outer hx) (Classical.choose hlow)).1
      simp only [neg_dotProduct, single_one_dotProduct]
      linarith
    · cases hz
      have hzg₀ := Classical.choose_spec hhigh
      have hxg₀ := (mem_tatonnementOuterBox.1 (hBall_outer hx) (Classical.choose hhigh)).2
      simp only [single_one_dotProduct]
      linarith
    · cases hz
      have hz_box : z ∈ tatonnementOuterBox G η := mem_tatonnementOuterBox.2 fun g =>
        ⟨not_lt.1 fun h => hlow ⟨g, h⟩, not_lt.1 fun h => hhigh ⟨g, h⟩⟩
      set δ : ℝ := tatonnementDelta n ε η
      set L : ℝ := tatonnementBoundL n η
      have hδ_pos : 0 < δ := by
        rw [show δ = tatonnementDelta n ε η from rfl, tatonnementDelta_eq]
        positivity
      have hL_pos : 0 < L := by
        rw [show L = tatonnementBoundL n η from rfl, tatonnementBoundL_eq]
        positivity
      have hrL : r * L ≤ δ / 2 := by
        calc r * L ≤ (δ / (2 * L)) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL_pos.le
          _ = δ / 2 := by field_simp [hL_pos.ne']
      have hsep := expenditure_phantomExcessDemand_ge_delta hray hu_nn hd hZ'_eq hH' hW' hWGS'
        hη0 hε0 hε1 hpStar_box hpStar_eq hz_box fun h => hz_not ⟨hz_box, h⟩
      have hZdot : phantomExcessDemand Z' η z ⬝ᵥ phantomExcessDemand Z' η z ≤ L ^ 2 := by
        simpa only [dotProduct, sq] using sum_sq_phantomExcessDemand_le hη0 hη1 hW' hX_nn hz_box
      exact excess_cut_lt hsep hZdot
        (satisfiesWalrasLaw_phantomExcessDemand hW' η (pos_of_mem_tatonnementOuterBox hη0 hz_box))
        hr_pos hL_pos hrL hδ_pos hx

/-- **End-to-end `O(|G|^2 log(|G| / ε))` ellipsoid computation of weak `(1 + ε)`-approximate
equilibria for WGS exchange markets** ([CodenottiVaradarajan2007], Section 6.7, p. 156):
for any positively supplied WGS exchange economy `E` with nonnegative ray-concave utilities
(`IsRayConcave`), whose excess demand `Z`, induced by Marshallian demands, is continuous,
homogeneous of degree `0` and satisfies Walras's law, and `0 < ε ≤ 1`, rescaling by total supplies
(`Lemma 6.5`) and regularizing with `η = ε / 3` (`Lemma 6.6`), for any
`N > 2 |G| (|G| + 1) log (√|G| / r)` (`r = wgsEllipsoidRadius |G| (ε / 3) (ε / 3)`), some iterate
`k ≤ N` of `Ellipsoid.run` with the pure excess-demand oracle `wgsEllipsoidOracle Z' η` un-rescales
to a weak `(1 + ε)`-approximate equilibrium of `E`. -/
theorem exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle [Nonempty G]
    {E : ExchangeMarket I G} (hW : ∀ g, 0 < E.totalSupply g)
    (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z : (G → ℝ) → G → ℝ}
    (hZ_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hH : IsHomogeneousDegZero Z) (hWalras : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z)
    (hcont : ContinuousOn Z {q : G → ℝ | ∀ g, 0 < q g})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) /
        wgsEllipsoidRadius (Fintype.card G) (ε / 3) (ε / 3)) < N) :
    let Z' : (G → ℝ) → G → ℝ := fun p g => Z (fun l => p l / E.totalSupply l) g / E.totalSupply g
    let η : ℝ := ε / 3
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) (fun _ => 1 / 2) k).center
      E.IsWeakApproxEquilibrium (1 + ε) (fun g => pk g / E.totalSupply g) := by
  intro Z' η R
  have hη0 : 0 < η := by
    dsimp only [η]
    positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    linarith
  obtain ⟨hray', hu_nn', hd', hZ'_eq, hsup', hH', hW', hWGS', hcont'⟩ :=
    E.unitRescale_wgs_transfer hW hray hu_nn hd hZ_eq hH hWalras hWGS hcont
  obtain ⟨k, hk_le, -, hk_approx⟩ := exists_ellipsoid_isWeakApproxEquilibrium_phantom
    hray' hu_nn' hd' hZ'_eq hsup' hH' hW' hWGS' hcont' hη0 hη1 hη0 hη1 hN
  exact ⟨k, hk_le,
    E.isWeakApproxEquilibrium_of_unitRescale_withPhantomTrader hW hu_nn hε0.le (by linarith)
      hk_approx⟩

/-- Direct instantiation of the `O(|G|^2 log(|G| / ε))` ellipsoid solver for any positively
supplied `CobbDouglasExchangeMarket` ([CodenottiVaradarajan2007], Section 6.7, p. 156). -/
theorem CobbDouglasExchangeMarket.exists_ellipsoid_weakApproxEquilibrium [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hW : ∀ g, 0 < E.toExchangeMarket.totalSupply g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {N : ℕ}
    (hN : 2 * (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) + 1) *
      Real.log (Real.sqrt (Fintype.card G : ℝ) /
        wgsEllipsoidRadius (Fintype.card G) (ε / 3) (ε / 3)) < N) :
    let W := E.toExchangeMarket.totalSupply
    let Z' : (G → ℝ) → G → ℝ := fun p g => E.excessDemandFn (fun l => p l / W l) g / W g
    let η : ℝ := ε / 3
    let R : ℝ := Real.sqrt (Fintype.card G : ℝ)
    ∃ k ≤ N,
      let pk : G → ℝ :=
        (Ellipsoid.run (wgsEllipsoidOracle Z' η)
          ((R ^ 2) • (1 : Matrix G G ℝ)) (fun _ => 1 / 2) k).center
      E.toExchangeMarket.IsWeakApproxEquilibrium (1 + ε) (fun g => pk g / W g) :=
  exists_ellipsoid_weakApproxEquilibrium_of_wgs_oracle hW
    E.isRayConcave_toExchangeMarket_utility
    (fun i _ hb => E.toExchangeMarket_utility_nonneg i hb)
    (fun _ hq i => E.cobbDouglasDemand_mem_toExchangeMarket_demandSet hq i)
    (fun _ _ g => by simp only [E.excessDemandFn_eq, cobbDouglasDemand_apply])
    E.isHomogeneousDegZero_excessDemandFn E.satisfiesWalrasLaw_excessDemandFn
    E.isWeakGrossSubstitutes_excessDemandFn E.continuousOn_excessDemandFn hε0 hε1 hN

end EllipsoidWGS

end Cslib.GameTheory.Market

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazAsymptotics
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exponentially Sharp Triangle-DAG Lower Bounds on Harnik–Raz Families

Defines the fan-in-2 Harnik–Raz YES/NO set pair `(hrYesSet ℓ, hrNoSet ℓ)` and combines the
fan-in-2 pointwise advantage lower bound (`harnikRaz_pointwise_advantage_kary`), the Hrubeš–Pudlák
Triangle-DAG-to-circuit conversion and finiteness witness (`triangleDAG_to_circuit`,
`minTriangleDAGSize_ne_top_of_not_subset`), and the asymptotic exponent bound
(`harnikRaz_asymptotic_kary_lb`) to prove that every Triangle-DAG covering `hrYesSet ℓ × hrNoSet ℓ`
(`ℓ = hrEll 2 N`) has size at least `(1 - q_2(ℓ)^{-2ℓ}) · 4^ℓ`, hence `minTriangleDAGSize` is
finite (`≠ ⊤`) and satisfies `log_2((minTriangleDAGSize ...).toNat) ≥ (1 / (4 √3) - ε) √N / log_2 N`
eventually [HarnikRaz2000], [HrubesPudlak2018], [CavalarKumarRossman2022].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrYesSet`,
  `Cslib.Circuits.Monotone.RealWPluck.hrNoSet`: fan-in-2 Harnik–Raz YES and NO finite set families
  on `Fin (hrN 2 ℓ)`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.hrYesSet_nonempty`,
  `Cslib.Circuits.Monotone.RealWPluck.hrNoSet_nonempty`,
  `Cslib.Circuits.Monotone.RealWPluck.hrYesSet_not_subset_hrNoSet`: non-emptiness and monotone
  separation of `(hrYesSet ℓ, hrNoSet ℓ)`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_size_lb`: non-asymptotic Triangle-DAG
  size lower bound on `(hrYesSet ℓ, hrNoSet ℓ)`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_triangleDAG_asymptotic_lb`: asymptotic
  superpolynomial lower bound on `minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))`.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
* [P. Hrubeš and P. Pudlák, *A note on monotone real circuits*][HrubesPudlak2018]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset

/-! ### Harnik–Raz YES and NO Set Families -/

/-- Fan-in-2 Harnik–Raz YES family at parameter `ℓ`: all padded polynomial graphs
`padToN (hrN 2 ℓ) (hrGraph 2 ℓ P)` [HarnikRaz2000]. -/
@[expose] noncomputable def hrYesSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  Finset.univ.image (fun P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) => padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))

/-- Fan-in-2 Harnik–Raz NO family at parameter `ℓ`: all subsets of `Fin (hrN 2 ℓ)` containing no
padded polynomial graph `padToN (hrN 2 ℓ) (hrGraph 2 ℓ P)` [HarnikRaz2000]. -/
@[expose] noncomputable def hrNoSet (ℓ : ℕ) : Finset (Finset (Fin (hrN 2 ℓ))) :=
  open Classical in
  Finset.univ.filter (fun y : Finset (Fin (hrN 2 ℓ)) =>
    ∀ P : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ), ¬ padToN (hrN 2 ℓ) (hrGraph 2 ℓ P) ⊆ y)

/-- `hrYesSet ℓ` is nonempty for every `ℓ`. -/
theorem hrYesSet_nonempty (ℓ : ℕ) : (hrYesSet ℓ).Nonempty := by
  let P₀ : Fin (hrD 2 ℓ) → Fin (hrQ 2 ℓ) := fun _ => ⟨0, hrQ_pos 2 ℓ⟩
  exact ⟨padToN (hrN 2 ℓ) (hrGraph 2 ℓ P₀), Finset.mem_image.mpr ⟨P₀, Finset.mem_univ P₀, rfl⟩⟩

/-- `hrNoSet ℓ` is nonempty for every `ℓ ≥ 1` (witnessed by `∅`). -/
theorem hrNoSet_nonempty {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (hrNoSet ℓ).Nonempty := by
  classical
  refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun P hsub => ?_⟩⟩
  obtain ⟨e, he⟩ := padToN_hrGraph_nonempty (k := 2) (by norm_num) hℓ le_rfl P
  exact Finset.notMem_empty e (hsub he)

/-- No YES input in `hrYesSet ℓ` is a subset of any NO input in `hrNoSet ℓ`. -/
theorem hrYesSet_not_subset_hrNoSet (ℓ : ℕ) {x y : Finset (Fin (hrN 2 ℓ))}
    (hx : x ∈ hrYesSet ℓ) (hy : y ∈ hrNoSet ℓ) : ¬ x ⊆ y := by
  classical
  rcases Finset.mem_image.mp hx with ⟨P, _, rfl⟩
  exact (Finset.mem_filter.mp hy).right P

/-- **Non-Asymptotic Triangle-DAG Lower Bound on the Harnik–Raz Family**
[HarnikRaz2000], [HrubesPudlak2018], [CavalarKumarRossman2022].
For every `N ≥ hrN 2 10` (`ℓ = hrEll 2 N`), every Triangle-DAG covering
`hrYesSet ℓ × hrNoSet ℓ` has size `S ≥ (1 - q_2(ℓ)^{-2ℓ}) · 4^ℓ`. -/
theorem harnikRaz_triangleDAG_size_lb {N S : ℕ} (hN : hrN 2 10 ≤ N)
    (T : TriangleDAG (hrN 2 (hrEll 2 N)) S (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))) :
    let ℓ := hrEll 2 N
    (1 - ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹) * (4 : ℝ) ^ ℓ ≤ (S : ℝ) := by
  classical
  intro ℓ
  have hℓ_ge : max 10 2 ≤ ℓ := (hrEll_spec le_rfl (by rwa [show max 10 2 = 10 by decide])).left
  have hYes : (hrYesSet ℓ).Nonempty := hrYesSet_nonempty ℓ
  obtain ⟨C, hC_sep⟩ := triangleDAG_to_circuit T
  let τ : ℝ := (hrYesSet ℓ).inf' hYes C.eval
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hYes C.eval
  have hN_ℓ : hrN 2 (max 10 2) ≤ hrN 2 ℓ := hrN_mono_from le_rfl le_rfl hℓ_ge
  have hEll_eq : hrEll 2 (hrN 2 ℓ) = ℓ := hrEll_hrN le_rfl hℓ_ge
  have hP1 :
      hrPolyProb 2 ℓ (fun P => τ ≤ C.eval (padToN (hrN 2 ℓ) (hrGraph 2 ℓ P))) = 1 :=
    (hrPolyProb_congr 2 ℓ fun P => ⟨fun _ => trivial, fun _ =>
      Finset.inf'_le C.eval (Finset.mem_image.mpr ⟨P, Finset.mem_univ P, rfl⟩)⟩).trans
      (hrPolyProb_true 2 ℓ)
  have hY_le :
      bernProb Finset.univ ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol 2 ℓ) × Fin (hrQ 2 ℓ)) =>
          τ ≤ C.eval (padToN (hrN 2 ℓ) Y)) ≤
      ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹ := by
    refine (bernProb_mono (by norm_num) (by norm_num) fun Y _ hτ => ?_).trans
      (hrP2_no_sound le_rfl (by omega : 10 ≤ ℓ)).1
    have hnotNo : padToN (hrN 2 ℓ) Y ∉ hrNoSet ℓ := fun hmem => by
      linarith only [hτ, hx₀_eq, hC_sep x₀ hx₀ (padToN (hrN 2 ℓ) Y) hmem]
    simp only [hrNoSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_not] at hnotNo
    rcases hnotNo with ⟨P, hsub⟩
    exact ⟨P, (padToN_subset_iff (hrQ_pos 2 ℓ) le_rfl _ _).mp hsub⟩
  have hadv := harnikRaz_pointwise_advantage_kary (k := 2) (N := hrN 2 ℓ) le_rfl hN_ℓ C τ
  rw [hEll_eq] at hadv
  exact (le_mul_inv_iff₀ (by positivity)).mp (by linarith only [hadv, hP1, hY_le])

/-- **Asymptotic Exponentially Sharp Triangle-DAG Lower Bound on the Harnik–Raz Family**
[HarnikRaz2000], [HrubesPudlak2018], [CavalarKumarRossman2022].
For every `ε > 0`, eventually as `N → ∞`:
`minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N)) ≠ ⊤` and
`log_2((minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))).toNat) ≥
  (1 / (4√3) - ε) √N / log_2 N`. -/
theorem harnikRaz_triangleDAG_asymptotic_lb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N)) ≠ ⊤ ∧
        (1 / (4 * Real.sqrt 3) - ε) * (Real.sqrt (N : ℝ) / Real.logb 2 (N : ℝ)) ≤
          Real.logb 2
            ((minTriangleDAGSize (hrYesSet (hrEll 2 N)) (hrNoSet (hrEll 2 N))).toNat : ℝ) := by
  let δ : ℝ := 1 - (2 : ℝ) ^ (-(20 : ℤ))
  have hδ_pos : 0 < δ := by norm_num [δ]
  filter_upwards [harnikRaz_asymptotic_kary_lb.2 δ ε hδ_pos hε,
    Filter.eventually_ge_atTop (hrN 2 10)] with N hNa hN
  set ℓ := hrEll 2 N
  have hℓ_ge : max 10 2 ≤ ℓ := (hrEll_spec le_rfl (by rwa [show max 10 2 = 10 by decide])).left
  have hfin : minTriangleDAGSize (hrYesSet ℓ) (hrNoSet ℓ) ≠ ⊤ :=
    minTriangleDAGSize_ne_top_of_not_subset (hrYesSet_nonempty ℓ) (hrNoSet_nonempty (by omega))
      (fun _ hx _ hy => hrYesSet_not_subset_hrNoSet ℓ hx hy)
  obtain ⟨T_min⟩ := nonempty_triangleDAG_minSize hfin
  have h20 := (hrP2_no_sound le_rfl (by omega : 10 ≤ ℓ)).2
  have hlb2 :
      δ * (4 : ℝ) ^ ℓ ≤ ((minTriangleDAGSize (hrYesSet ℓ) (hrNoSet ℓ)).toNat : ℝ) :=
    (mul_le_mul_of_nonneg_right (by dsimp only [δ]; linarith only [h20]) (by positivity)).trans
      (harnikRaz_triangleDAG_size_lb hN T_min)
  exact ⟨hfin, hNa.1.trans (Real.logb_le_logb_of_le one_lt_two (by positivity) hlb2)⟩

end Cslib.Circuits.Monotone.RealWPluck

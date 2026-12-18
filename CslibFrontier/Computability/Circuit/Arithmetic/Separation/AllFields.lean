/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.MainTheorem
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Transfer
import Mathlib.Algebra.Field.ZMod

/-!
# VP ≠ VNP and VNP ⊈ VPBar over every field: Theorems M.3, N.5 and L.1

The grid-complete generalization of Theorem L.1 (`GridComplete.size_gt`) and its approximate
analogue (`GridComplete.approx_size_gt`) have constant `1 / 1600²` and a threshold depending on
the field `K : Type` and the family. Theorems M.3 and
N.5 make `m₀` depend only on the characteristic `p`, and allow fields in every universe: by Lemmas
M.1 and N.2 (`Separation.lem_transfer`, `Separation.lem_transfer_approx`), an exact or approximating
circuit over a field of characteristic `p` for a polynomial with integer coefficients gives one of
the same size over the algebraic closure `K` of the prime field, where both estimates apply to the
Hamiltonian cycle polynomials (`gridComplete_hcFamily`, the grid-sum completeness of Proposition
M.2) and, when `p ≠ 2`, to the permanents (`gridComplete_permFamily`). As `HC_m` is in `VNP` over
every field (`hcFamily_mem_VNP`), it is neither in `VP` nor in `VPBar`, so `VP F ⊂ VNP F`
(Corollary M.4) and `¬ VNP F ⊆ VPBar F` (Theorem N.5) for every field `F`. Specializing Theorem M.3
to `ℝ` yields Theorem L.1 for the permanent (`permFamily_real_size_gt`).

## Main results

* `Cslib.Circuits.Arithmetic.size_gt_of_charP`: Theorem M.3.
* `Cslib.Circuits.Arithmetic.VP_ssubset_VNP`: Corollary M.4.
* `Cslib.Circuits.Arithmetic.approx_size_gt_of_charP`: Theorem N.5 (lower bound for approximating
  circuits over all fields).
* `Cslib.Circuits.Arithmetic.not_VNP_subset_VPBar`: Theorem N.5 (`¬ VNP F ⊆ VPBar F` over every
  field).
* `Cslib.Circuits.Arithmetic.permFamily_real_size_gt`: the permanent over `ℝ` (Theorem L.1).

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Theorem L.1 (p. 59), Lemma M.1 (p. 60), Theorem M.3 (p. 61), Corollary M.4 (p. 62) and
  Theorem N.5 (p. 64). The last three are numbered 1.1, 1.2 and 1.4 in the introduction.
  See also the modules `Paper.Fields`, `Paper.Approximate` and `Solution`.
-/

public section

namespace Cslib.Circuits.Arithmetic

universe u

/-- An algebraically closed field of characteristic `p`, zero or prime: the algebraic closure of
the prime field. -/
private theorem exists_isAlgClosed_charP (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with rfl | hp
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩
  · have := Fact.mk hp
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩

/-- Shared transfer harness for Theorems M.3 and N.5: lifts a size lower bound for grid-complete
families over an algebraically closed field of characteristic `p` to every field of characteristic
`p` in any universe. -/
private theorem size_gt_of_charP_aux (p : ℕ) (hp : p = 0 ∨ p.Prime)
    {P : ∀ (F : Type u) [Field F] {σ : Type}, MvPolynomial σ F → ℕ → Prop}
    {Q : ∀ (K : Type) [Field K] {σ : Type}, MvPolynomial σ K → ℕ → Prop}
    (hGrid : ∀ (K : Type) [Field K] {G : PolynomialFamily K} {κ : ℕ}, GridComplete G κ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s, Q K (G.poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s)
    (htransfer : ∀ (F : Type u) [Field F] [CharP F p] (K : Type) [Field K] [CharP K p]
      [IsAlgClosed K] {σ : Type} (f : MvPolynomial σ ℤ) {s : ℕ},
      P F (MvPolynomial.map (Int.castRingHom F) f) s →
        Q K (MvPolynomial.map (Int.castRingHom K) f) s) :
    ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (P F ((hcFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) ∧
      (p ≠ 2 → P F ((permFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) := by
  obtain ⟨K, _, _, _⟩ := exists_isAlgClosed_charP p hp
  obtain ⟨m₁, h1⟩ := hGrid K (gridComplete_hcFamily (K := K))
  obtain ⟨m₂, h2⟩ : ∃ m₂ : ℕ, p ≠ 2 → ∀ m ≥ m₂, ∀ s, Q K ((permFamily K).poly m) s →
      (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s := by
    by_cases hp2 : p = 2
    · exact ⟨0, fun h => absurd hp2 h⟩
    · obtain ⟨m₂, h⟩ := hGrid K
        (gridComplete_permFamily (K := K) (Ring.two_ne_zero (by rwa [ringChar.eq K p])))
      exact ⟨m₂, fun _ => h⟩
  refine ⟨m₁ + m₂, fun F _ _ m hm s => ⟨fun hs => h1 m (by omega) s ?_,
    fun hp2 hs => h2 hp2 m (by omega) s ?_⟩⟩
  · have h := htransfer F K (genericMatrix ℤ m).hamiltonianCycleSum
      (by rwa [map_hamiltonianCycleSum_genericMatrix])
    rwa [map_hamiltonianCycleSum_genericMatrix] at h
  · have h := htransfer F K (genericMatrix ℤ m).permanent
      (by rwa [map_permanent_genericMatrix])
    rwa [map_permanent_genericMatrix] at h

/-- **Lower bound over all fields** (Theorem M.3 of [AnthropicVPVNP2026], p. 61), with
`c = 1 / 1600²`. For every `p`, zero or prime, there is `m₀` such that over every field of
characteristic `p` and for every `m ≥ m₀`, every circuit for the Hamiltonian cycle polynomial
`HC_m`, and every circuit for the permanent `PERM_m` if `p ≠ 2`, has more than
`m ^ ((log m)^{1/3} / 1600²)` nodes. -/
theorem size_gt_of_charP (p : ℕ) (hp : p = 0 ∨ p.Prime) : ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (ComputedWithin ((hcFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) ∧
      (p ≠ 2 → ComputedWithin ((permFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) :=
  size_gt_of_charP_aux p hp (P := fun _ _ _ => ComputedWithin) (Q := fun _ _ _ => ComputedWithin)
    (fun _ _ _ _ hG => GridComplete.size_gt hG)
    fun F _ _ K _ _ _ _ f _ hs => Separation.lem_transfer (F := F) (KK := K) p f hs

/-- **VP ≠ VNP over every field** (Corollary M.4 of [AnthropicVPVNP2026], p. 62). Over every field,
`VP` is a proper subset of `VNP`: the Hamiltonian cycle polynomials are in `VNP`
(`hcFamily_mem_VNP`) and, by Theorem M.3, not in `VP`. -/
theorem VP_ssubset_VNP (F : Type u) [Field F] : VP F ⊂ VNP F := by
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨m₀, h⟩ := size_gt_of_charP.{u} p (CharP.char_is_prime_or_zero F p).symm
  exact ⟨VP_subset_VNP, fun hVP => PolynomialFamily.not_mem_VP_of_rpow_lt
    (fun m hm s => (h F m hm s).1) (hVP hcFamily_mem_VNP)⟩

/-- **Lower bound for approximating circuits over all fields** (Theorem N.5 of
[AnthropicVPVNP2026]), with `c = 1 / 1600²`. For every `p`, zero or prime, there is `m₀` such that
over every field of characteristic `p` and for every `m ≥ m₀`, every circuit approximating the
Hamiltonian cycle polynomial `HC_m`, and every circuit approximating the permanent `PERM_m` if
`p ≠ 2`, has more than `m ^ ((log m)^{1/3} / 1600²)` nodes. -/
theorem approx_size_gt_of_charP (p : ℕ) (hp : p = 0 ∨ p.Prime) : ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (ApproximatedWithin ((hcFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) ∧
      (p ≠ 2 → ApproximatedWithin ((permFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) :=
  size_gt_of_charP_aux p hp (P := fun _ _ _ => ApproximatedWithin)
    (Q := fun _ _ _ => ApproximatedWithin)
    (fun _ _ _ _ hG => GridComplete.approx_size_gt hG) fun F _ _ K _ _ _ _ f _ hs => by
      obtain ⟨P, hP, hc⟩ := Separation.lem_transfer_approx (F := F) (KK := K) p f hs
      refine ApproximatedWithin.of_laurentPolynomial hP fun d i hi => ?_
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact (hc d).2.trans (ite_eq_left rfl).symm
      · exact ((hc d).1 i hlt).trans (ite_eq_right hlt.ne).symm

/-- **`VNP ⊈ VPBar` over every field** (Theorem N.5 of [AnthropicVPVNP2026]). Over every field,
`VNP` is not contained in the border closure `VPBar` of `VP`: the Hamiltonian cycle polynomials are
in `VNP` (`hcFamily_mem_VNP`) and, by Theorem N.5 (`approx_size_gt_of_charP`), not in `VPBar`. -/
theorem not_VNP_subset_VPBar (F : Type u) [Field F] : ¬ VNP F ⊆ VPBar F := by
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨m₀, h⟩ := approx_size_gt_of_charP.{u} p (CharP.char_is_prime_or_zero F p).symm
  exact fun hsub => PolynomialFamily.not_mem_VPBar_of_rpow_lt
    (fun m hm s => (h F m hm s).1) (hsub hcFamily_mem_VNP)

/-- **The permanent over `ℝ`** (Theorem L.1 of [AnthropicVPVNP2026];
`Solution.permanent_over_real`). There are `c > 0` and `m₀` such that for `m ≥ m₀`, every
arithmetic circuit over `ℝ` for the permanent of the generic `m × m` matrix has more than
`m ^ (c · (log₂ m) ^ (1 / 3))` nodes. -/
theorem permFamily_real_size_gt : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s : ℕ,
    ComputedWithin ((permFamily ℝ).poly m) s →
      (m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) < s := by
  obtain ⟨m₀, h⟩ := size_gt_of_charP.{0} 0 (.inl rfl)
  refine ⟨1 / 1600 ^ 2, by positivity, m₀, fun m hm s hs => ?_⟩
  simpa only [one_div, inv_mul_eq_div] using (h ℝ m hm s).2 (by decide) hs

end Cslib.Circuits.Arithmetic

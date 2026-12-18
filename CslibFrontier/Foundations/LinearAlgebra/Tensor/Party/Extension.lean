/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.Covering.Gauge
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Duality

/-!
# Extending spectral points to more parties

We strengthen Proposition A.7 (prop:extend) of [AnthropicVPVNP2026], module
`Paper.Extension`, from preserving the value at one prescribed tensor to preserving the
entire spectral point. As there, taking the infimum of the cost of covers for the weighted
geometric mean gives an upper functional exact on the old parties. We localize at the
whole positive image at once before passing to a spectral point. This localization
argument is our own. For related interpolation with additive prices see
[OpenAI2026MatrixExponentNineFourths, build/prices.tex, lines 209–235]. Here we assume
only multiplicativity and the cover inequality, over any commutative semiring.

## Main results

* `Cslib.PartyTensor.SpectralPoint.exists_extend`.
-/

public section

namespace Cslib.PartyTensor

open Finset Covering

variable {K : Type*} [CommSemiring K] {I : Type} [Fintype I] [DecidableEq I]
  {I' : Type} [Fintype I'] [DecidableEq I'] {L : Type} [Fintype L]

namespace SpectralPoint

/-- The product `f t = ∏ l, F (π l t) ^ θ l` of Proposition A.7 (prop:extend). -/
private noncomputable def extendProduct (π : L → I' → I) (θ : L → ℝ) (F : SpectralPoint K I)
    (t : PartyTensor K I') : ℝ :=
  ∏ l, F.pull (π l) t ^ θ l

/-- The product `f` is nonnegative and multiplicative. -/
private theorem extendProduct_spec (π : L → I' → I) (θ : L → ℝ)
    (F : SpectralPoint K I) :
    (∀ t, 0 ≤ extendProduct π θ F t) ∧
    (∀ s t, extendProduct π θ F (s * t) = extendProduct π θ F s * extendProduct π θ F t) := by
  refine ⟨fun t => Finset.prod_nonneg fun l _ => Real.rpow_nonneg (F.nonneg _) _,
    fun s t => ?_⟩
  · rw [extendProduct, extendProduct, extendProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [map_mul, Real.mul_rpow ((F.pull (π l)).nonneg _) ((F.pull (π l)).nonneg _)]

/-- `f(ιA) = φ(A)`, as `π_l ι = id`. -/
private theorem extendProduct_push (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i)
    (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (F : SpectralPoint K I)
    (A : PartyTensor K I) :
    extendProduct π θ F (push ι A) = F A := by
  have retr (l : L) : (F.pull (π l)).pull ι = F := by
    rw [pull_comp, show π l ∘ ι = id from funext (hπ l), pull_id]
  simp only [extendProduct, ← pull_apply, retr]
  rw [← Real.rpow_sum_of_nonneg (F.nonneg A) (fun l _ => hθ l), hθ1, Real.rpow_one]

/-- `φ(A) ≤ ∑ φ(a_j) ≤ ∑ f(b_j)` for every cover `(b_j)` of `ιA`. -/
private theorem le_sum_extendProduct (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i)
    (θ : L → ℝ) (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (F : SpectralPoint K I)
    (A : PartyTensor K I) {κ : Type} [Fintype κ] (b : κ → PartyTensor K I')
    (hb : (push ι A).CoveredBy b) : F A ≤ ∑ k, extendProduct π θ F (b k) := by
  obtain ⟨a, ha, hr⟩ := push_coveredBy_iff.mp hb
  refine (F.le_sum A a ha).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← extendProduct_push ι π hπ θ hθ hθ1 F (a k)]
  exact Finset.prod_le_prod₀ (fun l _ => Real.rpow_nonneg (F.nonneg _) _) fun l _ =>
    Real.rpow_le_rpow (F.nonneg _) ((F.pull (π l)).monotone (hr k)) (hθ l)

/-- A multiplicative cost on concrete tensors admits a spectral minorant with prescribed
values on a multiplicative family, provided every cover of a family member costs at least
its prescribed value. The cost itself need not respect restriction, or even mutual
restriction. This allows both products of pullbacks and costs based on local dimensions. -/
theorem exists_le_of_cover_bound {M : Type*} [One M] [Mul M]
    (cost : PartyTensor K I' → ℝ) (c₀ : ∀ t, 0 ≤ cost t)
    (cmul : ∀ s t, cost (s * t) = cost s * cost t)
    (g : M → PartyTensor K I') (g1 : AntisymmRel (· ≤ ·) (g 1) 1)
    (gmul : ∀ a b, AntisymmRel (· ≤ ·) (g (a * b)) (g a * g b))
    (d : M → ℝ) (d1 : d 1 = 1) (dmul : ∀ a b, d (a * b) = d a * d b)
    (exactCost : ∀ a, cost (g a) = d a)
    (bound : ∀ a {κ : Type} [Fintype κ] (b : κ → PartyTensor K I'),
      (g a).CoveredBy b → d a ≤ ∑ k, cost (b k)) :
    ∃ G : SpectralPoint K I', (∀ t, G t ≤ cost t) ∧ ∀ a, G (g a) = d a := by
  classical
  have d0 (a) : 0 ≤ d a := (c₀ _).trans_eq (exactCost a)
  -- Only the target is a class. Suppliers retain their actual shapes.
  let S (m : Antisymmetrization (PartyTensor K I') (· ≤ ·)) : Set ℝ :=
    {w | ∃ (κ : Type) (_ : Fintype κ) (b : κ → PartyTensor K I'),
      (tensorCovering K I').CoveredBy m (fun k => toAntisymmetrization (· ≤ ·) (b k)) ∧
        ∑ k, cost (b k) = w}
  have hup (t) : cost t ∈ S (toAntisymmetrization (· ≤ ·) t) :=
    ⟨Unit, inferInstance, fun _ => t, (tensorCovering K I').refl _, by simp⟩
  have hne (t) : (S t).Nonempty := by
    simpa only [toAntisymmetrization_ofAntisymmetrization] using
      Set.nonempty_of_mem (hup (ofAntisymmetrization (· ≤ ·) t))
  have h0 (t w) : w ∈ S t → 0 ≤ w := by
    rintro ⟨_, _, _, -, rfl⟩
    exact Finset.sum_nonneg fun _ _ => c₀ _
  have hlow (a : M) (w) : w ∈ S (toAntisymmetrization (· ≤ ·) (g a)) → d a ≤ w := by
    rintro ⟨_, _, b, hb, rfl⟩
    exact bound a b (tensorCovering_coveredBy.1 hb)
  have hpre : IsUpperFunctional (tensorCovering K I') (fun t => sInf (S t)) := by
    refine isUpperFunctional_sInf hne h0 ?_ (fun w hw => ?_) ?_ ?_
    · have h := hup (g 1)
      rwa [exactCost, d1, (toAntisymmetrization_eq _ _ _).2 g1, toAntisymmetrization_one] at h
    · rw [← toAntisymmetrization_one, ← (toAntisymmetrization_eq _ _ _).2 g1] at hw
      simpa only [d1] using hlow 1 w hw
    · rintro s t _ ⟨κ, _, b, hb, rfl⟩ _ ⟨κ', _, b', hb', rfl⟩
      refine ⟨Σ _ : κ, κ', inferInstance, fun i => b i.1 * b' i.2, ?_, ?_⟩
      · simpa only [toAntisymmetrization_mul] using (tensorCovering K I').mul_mul hb hb'
      · simp only [Fintype.sum_sigma, cmul, Finset.sum_mul_sum]
    · intro κ _ t b hb w hw
      choose μ _ c hc hw using hw
      refine ⟨_, ⟨Σ k, μ k, inferInstance, fun i => c i.1 i.2,
        (tensorCovering K I').bind hb hc, rfl⟩, ?_⟩
      rw [Fintype.sum_sigma]
      exact (Finset.sum_congr rfl fun k _ => hw k).le
  let p := UpperFunctional.ofIsUpperFunctional hpre
  have pf (t) : p t ≤ cost t := by
    unfold p
    rw [UpperFunctional.ofIsUpperFunctional_apply]
    exact csInf_le ⟨0, h0 _⟩ (hup t)
  have pA (a) : p (g a) = d a := by
    refine le_antisymm ((pf _).trans_eq (exactCost a)) ?_
    unfold p
    rw [UpperFunctional.ofIsUpperFunctional_apply]
    exact le_csInf (hne _) (hlow a)
  -- Localize at the positive image of the prescribed family.
  let f (A : M) := toAntisymmetrization (· ≤ ·) (g A)
  have mul (A B) : f (A * B) = f A * f B := by
    rw [show f A * f B = _ from (toAntisymmetrization_mul _ _).symm]
    exact (toAntisymmetrization_eq _ _ _).2 (gmul A B)
  have val (A) : p.lift (f A) = d A := (p.lift_toAntisymmetrization _).trans (pA A)
  let P : Submonoid (Antisymmetrization (PartyTensor K I') (· ≤ ·)) :=
    { carrier := {x | ∃ A, 0 < d A ∧ f A = x}
      one_mem' := ⟨1, one_pos.trans_eq d1.symm,
        ((toAntisymmetrization_eq _ _ _).2 g1).trans
          toAntisymmetrization_one⟩
      mul_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A * B, (mul_pos hA hB).trans_eq (dmul A B).symm, mul A B⟩ }
  obtain ⟨q, hq, hle, hk, -⟩ := p.isUpperFunctional_lift.exists_localize P
    (by
      rintro _ ⟨A, hA, rfl⟩
      rwa [val])
    (by
      rintro _ ⟨A, _, rfl⟩ _ ⟨B, _, rfl⟩
      rw [← mul, val, val, val, dmul])
  obtain ⟨G, hG, keep⟩ := (UpperFunctional.ofIsUpperFunctional hq).exists_spectralPoint_le
  have le (t) : G t ≤ p t := by
    refine (hG t).trans ?_
    rw [UpperFunctional.ofIsUpperFunctional_apply]
    exact (hle _).trans_eq (p.lift_toAntisymmetrization t)
  refine ⟨G, fun t => (le t).trans (pf t), fun A => le_antisymm
    ((le _).trans_eq (pA A)) ?_⟩
  rcases (d0 A).eq_or_lt with h | h
  · exact h.ge.trans (G.nonneg _)
  have hkeep := hk (f A) ⟨A, h, rfl⟩
  rw [val] at hkeep
  have lower := keep 1 (g A) (d A)⁻¹ (by positivity) (fun t => by
    simpa only [f, UpperFunctional.ofIsUpperFunctional_apply, toAntisymmetrization_mul,
      toAntisymmetrization_one] using hkeep (toAntisymmetrization (· ≤ ·) t)) 1
  rwa [G.congr (antisymmRel_one_mul _), G.congr (antisymmRel_one_mul _), G.map_one,
    inv_mul_eq_div, le_div_iff₀ h, one_mul] at lower

/-- Simultaneous strengthening of Proposition A.7 of [AnthropicVPVNP2026]. If all moves
retract the same inclusion, a single spectral point dominated by the weighted geometric
mean agrees with the original point on **every** tensor pushed along the inclusion. -/
theorem exists_extend (ι : I → I') (π : L → I' → I) (hπ : ∀ l i, π l (ι i) = i) (θ : L → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (hθ1 : ∑ l, θ l = 1) (F : SpectralPoint K I) :
    ∃ G : SpectralPoint K I', (∀ t, G t ≤ ∏ l, F (push (π l) t) ^ θ l) ∧ G.pull ι = F := by
  obtain ⟨f0, fmul⟩ := extendProduct_spec π θ F
  obtain ⟨G, hG, he⟩ := exists_le_of_cover_bound _ f0 fmul (push ι)
    (antisymmRel_push_one ι) (antisymmRel_push_mul ι) F F.map_one F.map_mul
    (extendProduct_push ι π hπ θ hθ hθ1 F) (le_sum_extendProduct ι π hπ θ hθ hθ1 F)
  exact ⟨G, hG, ext he⟩

end SpectralPoint

end Cslib.PartyTensor

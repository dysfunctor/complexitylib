/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.MinorPrice
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedSum

/-!
# The transport price of a factorized minor table

Grouping the columns of a dictionary product at their respective suppliers gives a restriction
of the tensor unit. Transporting its binary legs and summing over products gives the upper
minor-table price in [Anonymous2026MonotoneCNF, Section 9] using the weighted price rules
[OpenAI2026HamiltonianPermanent, Lemma 11.1].

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor

variable {K X : Type} [Field K] {k n D L t : ℕ}

/-- At its suppliers a product of factors on disjoint sets of columns is a restriction of
the tensor unit, including when its scalar coefficient is zero. -/
theorem dictionaryProduct_push_le_one [Nonempty (Fin n)] (C : Matrix (Fin k) (Fin n) K)
    (A : Fin D → Finset (Fin n)) (P : Finset (Fin D)) (hd : (P : Set (Fin D)).PairwiseDisjoint A)
    (g : Fin n → Fin D) (hg : ∀ i, g i ∈ P ∧ i ∈ A (g i))
    (T : Fin D → (Fin n → Bool) → K) (hT : ∀ f, DependsOn (T f) (A f)) (c : K) :
    push g ((minorTensor C).withEntry fun x => c * ∏ f ∈ P, T f x) ≤ 1 := by
  classical
  let extend (f : Fin D) (x : {i // g i = f} → Bool) (i : Fin n) :=
    if h : g i = f then x ⟨i, h⟩ else false
  let f₀ := g (Classical.choice ‹Nonempty (Fin n)›)
  apply le_of_map (fun f x => (if f = f₀ then c else 1) *
    (if f ∈ P then T f (extend f x) else 1)) (fun _ _ => ())
  intro x
  change c * ∏ f ∈ P, T f (fun i => x (g i) ⟨i, rfl⟩) = _ * 1
  rw [mul_one, prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_mem]
  congr 1
  refine prod_congr rfl fun f hf => hT f fun i hi => ?_
  have he : g i = f := by
    by_contra hn
    exact disjoint_left.mp (hd (hg i).1 hf hn) (hg i).2 hi
  subst f
  simp only [extend, ↓reduceDIte]
  rfl

/-- A dictionary for a table with distinct Vandermonde parameters has a nonempty sum. -/
theorem IsVandermondeDictionary.products_pos {A : Fin D → Finset (Fin n)}
    {term : Fin L → Finset (Fin D)} (H : IsVandermondeDictionary K t A term)
    (v : Fin n → K) (hv : Function.Injective v) : 0 < L := by
  by_contra! hn
  obtain rfl : L = 0 := by omega
  obtain ⟨T, c, _, hsum⟩ := H.2.2 v hv
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show n / 2 ≤ (univ : Finset (Fin n)).card by simp [Nat.div_le_self])
  let x (i : Fin n) := decide (i ∈ s)
  have hx : (univ.filter fun i => x i = true) = s := by ext; simp [x]
  have hz := hsum x
  rw [minorTable_rectVandermonde v x (by rw [hx, hs])] at hz
  apply (prod_ne_zero_iff.mpr fun p _ => ?_) (by simpa using hz)
  split_ifs
  · exact sub_ne_zero.mpr (hv.ne p.property.ne')
  · exact one_ne_zero

variable [PseudoMetricSpace X] [DecidableEq X]

/-- A dictionary for Vandermonde minor tables pays the transport cost of its most expensive
product and the diagonal rate of the sites times the logarithm of its number of products. -/
theorem IsVandermondeDictionary.weightedPrice_le [Nonempty (Fin n)] (S : SpectralSpace K X)
    {A : Fin D → Finset (Fin n)} {term : Fin L → Finset (Fin D)}
    (H : IsVandermondeDictionary K t A term) (v : Fin n → K) (hv : Function.Injective v)
    (z : Fin n → X) (supplier : Fin D → X) (θ : Fin n → ℝ)
    (g : Fin L → Fin n → Fin D) (hg : ∀ ℓ i, g ℓ i ∈ term ℓ ∧ i ∈ A (g ℓ i))
    (hr : ∀ ℓ i, 0 < dist (z i) (supplier (g ℓ i))) {B : ℝ}
    (hcost : ∀ ℓ, ∑ i, Real.transportCost (dist (z i) (supplier (g ℓ i))) (θ i) ≤ B) :
    S.toPricedSpace.weightedPrice z (minorTensor (rectVandermonde v 1 (n / 2)).transpose)
      (binaryWeights θ) ≤ ((B + S.delta (univ.image z) * Real.log L : ℝ) : EReal) := by
  classical
  let C := (rectVandermonde v 1 (n / 2)).transpose
  obtain ⟨T, coef, hT, hsum⟩ := H.2.2 v hv
  let a (ℓ : Fin L) (x : Fin n → Bool) := coef ℓ * ∏ f ∈ term ℓ, T f x
  have he : (fun x => ∑ ℓ, a ℓ x) = (minorTensor C).entry := funext fun x => (hsum x).symm
  have h := S.toPricedSpace.weightedPrice_sum_le z (minorTensor C) (binaryWeights θ)
    (H.products_pos v hv) a (β := B) ?_
  · exact (congrArg (fun b : (Fin n → Bool) → K =>
      S.toPricedSpace.weightedPrice z ((minorTensor C).withEntry b) (binaryWeights θ)) he).ge.trans
        h
  intro ℓ
  let s := (minorTensor C).withEntry (a ℓ)
  have hone : push (g ℓ) s ≤ 1 :=
    dictionaryProduct_push_le_one C A (term ℓ) (H.2.1 ℓ).1 (g ℓ) (hg ℓ) T hT (coef ℓ)
  have hs : S.toPricedSpace.price (supplier ∘ g ℓ) s ≤ 0 := by
    rw [← S.toPricedSpace.price_push supplier (g ℓ) s, PricedSpace.price]
    apply mul_nonpos_of_nonneg_of_nonpos (S.toPricedSpace.scale_nonneg _) (Real.log_nonpos _ _)
    · exact (S.toPricedSpace.point supplier).nonneg _
    · exact ((S.toPricedSpace.point supplier).toUpperFunctional.monotone hone).trans_eq
        (S.toPricedSpace.point supplier).map_one
  let V := fun _ : Fin n => (univ : Finset Bool)
  have hV (i : Fin n) : (V i).Nonempty := univ_nonempty
  have hb := S.toPricedSpace.weightedPrice_le z (supplier ∘ g ℓ) s (binaryWeights θ)
    V hV (fun _ _ _ => mem_univ _) hs
  refine hb.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [zero_add]
  have hc (i : Fin n) : PricedSpace.legBound (dist (z i) (supplier (g ℓ i))) (V i) (hV i)
      (binaryWeights θ i) = Real.transportCost (dist (z i) (supplier (g ℓ i))) (θ i) := by
    rw [PricedSpace.legBound, ite_eq_left (hr ℓ i)]
    change _ * Real.log (∑ b : Bool, Real.exp (binaryWeights θ i b / _)) = _
    rw [Fintype.sum_bool]
    simp [binaryWeights, Real.transportCost, Real.softplus, add_comm]
  exact (sum_congr rfl fun i _ => hc i).le.trans (hcost ℓ)

open Cslib.CAT0 Cslib.SubspaceExpr

variable {Y V : Type} [MetricSpace Y] [MetricSpace V] [DecidableEq V] {d q : ℕ}

/-- The real minor-table price and the supplier pairings on one Euclidean cone. -/
@[expose] noncomputable def coneDictionaryPricing (S : SpectralSpace K V) (C : EuclideanCone Y)
    (e : Y → V) (u : Fin d → Y) (Z : Fin D → Y) (q : ℕ) (hu : ∀ i, dist (u i) C.tip = 1) :
    DictionaryPricing K d q D where
  price A := (S.toPricedSpace.weightedPrice ((e ∘ u) ∘ siteOf) (minorTensor A)
    (binaryWeights (slotBias d q))).toReal
  pairing f i := pairing C.tip (u i) (Z f)
  supplierNorm f := dist C.tip (Z f)
  abs_pairing_le f i := by
    simpa [dist_comm C.tip (u i), hu] using abs_pairing_le C.tip (u i) (Z f)

/-- The pointwise supplier bounds and the site rate certify a dictionary when its centered
unit sites carry the homogeneous and convex spectral prices of the exterior estimate. -/
theorem IsVandermondeDictionary.certifies_cone [Infinite K] [CompleteCAT0Space V]
    (S : SpectralSpace K V) (C : EuclideanCone Y) (E : SiteCone V) (e : Y → V)
    (he_dist : ∀ x y, dist (e x) (e y) = dist x y) (htip : e C.tip = E.tip)
    (hhom : S.HasHomogeneousPrice E) (hconv : S.HasConvexPrice E)
    (hd : 0 < d) (hq : 0 < q) (hev : Even (d * q)) (u : Fin d → Y) (Z : Fin D → Y)
    (hbar : IsBarycenter (fun _ => 1) (e ∘ u) (e C.tip)) (hu : ∀ i, dist (u i) C.tip = 1)
    {A : Fin D → Finset (Fin (d * q))} {term : Fin L → Finset (Fin D)}
    (H : IsVandermondeDictionary K t A term) {lamp radius sharing : ℝ}
    (hpair : ∀ f, ∀ i ∈ A f, lamp * √(Real.log (2 * d)) ≤ pairing C.tip (u (siteOf i)) (Z f))
    (hnorm : ∀ f, dist C.tip (Z f) ^ 2 ≤ radius * Real.log (2 * d * D))
    (hrate : S.delta (univ.image (e ∘ u)) ≤ sharing * √(Real.log (2 * d))) :
    (coneDictionaryPricing S C e u Z q hu).Certifies A term lamp radius 20000 sharing := by
  classical
  have : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
  obtain ⟨ξ, hξ, lb, hval, hlb, _⟩ := exists_vandermonde_minorPrice S E hhom hconv hd hq hev (e ∘ u)
    (htip ▸ hbar) (fun i => by simpa [← htip, he_dist] using hu i)
  refine ⟨hpair, hnorm, ⟨ξ, hξ, ?_⟩, ?_⟩
  · simpa [coneDictionaryPricing, hval] using hlb
  intro v hv τ hτ hsmall g hg B hcost
  have he (i : Fin d) (f : Fin D) : dist (u i) (C.dilate τ (Z f)) =
      supplyDistance τ (pairing C.tip (u i) (Z f)) (dist C.tip (Z f)) := by
    have h := C.dist_dilate_sq τ hτ (u i) (Z f)
    rw [dist_comm C.tip (u i), hu, one_pow] at h
    rw [supplyDistance, ← h, Real.sqrt_sq dist_nonneg]
  have hpos (i : Fin d) (f : Fin D) : 0 < dist (u i) (C.dilate τ (Z f)) := by
    have h := dist_triangle (u i) (C.dilate τ (Z f)) C.tip
    rw [hu, dist_comm _ C.tip, C.dist_tip_dilate hτ] at h
    change ∀ f, τ * dist C.tip (Z f) ≤ 1 / 4 at hsmall
    linarith [hsmall f]
  have him : univ.image ((e ∘ u) ∘ siteOf (a := q)) = univ.image (e ∘ u) := by
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ =>
      ⟨finProdFinEquiv (i, ⟨0, hq⟩), by simpa using hi⟩⟩
  let W := S.toPricedSpace.weightedPrice ((e ∘ u) ∘ siteOf)
    (minorTensor (rectVandermonde v 1 (d * q / 2)).transpose) (binaryWeights (slotBias d q))
  have hb : W ≤ ((B + S.delta (univ.image (e ∘ u)) * Real.log L : ℝ) : EReal) := by
    rw [← him]
    apply H.weightedPrice_le S v hv _ (e ∘ C.dilate τ ∘ Z) _ g hg
      (fun ℓ i => by simpa only [Function.comp_apply, he_dist] using hpos (siteOf i) (g ℓ i))
    intro ℓ
    simpa only [Function.comp_apply, he_dist, he, coneDictionaryPricing] using hcost ℓ
  change W.toReal ≤ _
  have hL := H.products_pos v hv
  have hB : 0 ≤ B :=
    (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.softplus_pos _).le).trans
      (hcost ⟨0, hL⟩)
  have hshare := (S.delta_nonneg _).trans hrate
  have hlog : Real.log (L : ℝ) ≤ Real.log (2 * L) :=
    Real.log_le_log (by exact_mod_cast hL) (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hupper : W.toReal ≤ B + S.delta (univ.image (e ∘ u)) * Real.log L := by
    by_cases hbot : W = ⊥
    · rw [hbot, EReal.toReal_bot]
      exact add_nonneg hB (mul_nonneg (S.delta_nonneg _) (Real.log_natCast_nonneg L))
    · simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hb hbot (EReal.coe_ne_top _)
  exact hupper.trans (add_le_add_right
    (mul_le_mul hrate hlog (Real.log_natCast_nonneg L) hshare) B)

end Cslib.Circuits

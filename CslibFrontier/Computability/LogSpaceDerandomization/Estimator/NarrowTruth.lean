/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Truth
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Narrow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductLine
public import CslibFrontier.Computability.LogSpaceDerandomization.CorrectionAtom
import CslibFrontier.Foundations.Probability.CoordinateFactorization

/-!
# True tables of correction tasks

The true table of a correction task is a row table times the gate of the column and a deterministic
multiplier. Its conditional mean is a cutoff of the exact matrix times the multiplier, and the mean
of its product with a dense table is the product of both matrices.

The narrow table normalizes by a conditional mean over environments.
`narrowTruth_eq_correctionAtom` reduces this mean to the source and terminal frames of the
correction atom.

## Main definitions

* `auxTruth`: the auxiliary scores.
* `narrowPrep`, `narrowTruth`: the true preparation and the true table.

## Main results

* `mean_narrowTruth`: the true account of a correction line.
* `lineScale_mul_mean_product`: the true account of a product line.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 5.3, (5.12)–(5.14) and Lemma 5.3, for the tables, and (7.2) and Lemma 7.1, for the
  accounts (preprint, not peer reviewed).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

open Classical in
/-- The mean of a function of the source frame, a midpoint frame and the terminal frame, under
conditions on the source frame and on the terminal frame. -/
private theorem expect_triple (F : RowFrame P J) (D : ZMod P) {m : Fin J} (hm : m ≠ F.source)
    (hm' : m ≠ F.terminal) (k : ℕ)
    (f : FrameChannel P 4 1 × FrameChannel P 4 1 → FrameChannel P 4 1 → ℝ) (x y : ZMod P) :
    𝔼 σ ∈ ({σ | F.X D σ x ∧ F.Y D k σ y} : Finset (Environment P J)),
      f (σ F.source, σ m) (σ F.terminal) =
      𝔼 p ∈ (({A | F.smask D A x} : Finset (FrameChannel P 4 1)) ×ˢ
        (univ : Finset (FrameChannel P 4 1))) ×ˢ
          ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f p.1 p.2 := by
  let g (A B : FrameChannel P 4 1) : ℝ :=
    𝔼 A' ∈ ({A | F.mask D k A y} : Finset (FrameChannel P 4 1)), f (A, B) A'
  have hmid := expect_pi_split_filter (Ne.symm hm) (fun A => F.smask D A x) (fun _ => True)
    fun rest => g (rest ⟨F.source, Ne.symm hm⟩)
  simp only [and_true, filter_true_of_mem, mem_univ, forall_const] at hmid
  rw [expect_product' _ _ f, expect_product' _ _ g]
  refine (expect_pi_split_filter F.ne (fun A => F.smask D A x) (fun A => F.mask D k A y)
    fun rest => f (rest ⟨F.source, F.ne⟩, rest ⟨m, hm'⟩)).trans (hmid.trans ?_)
  exact expect_pi_eval_filter F.source (fun A => F.smask D A x) fun A => 𝔼 B, g A B

/-! ### Narrow tables -/

open Classical in
/-- The auxiliary score on the terminals retained by the rank frame of `σ`
[OpenAI2026LogSpace, (5.5)]. -/
@[expose] noncomputable def auxTruth (F : RowFrame P J) (D : ZMod P) (K : ℕ) (I : ℝ → ℝ → ℝ)
    (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  auxScore I K (rate F.a) G {z | F.Y D F.a σ z} x y

open Classical in
/-- The correction preparation on the sources and rank terminals retained by `σ`
[OpenAI2026LogSpace, (5.13)]. -/
@[expose] noncomputable def narrowPrep (F : RowFrame P J) (D : ZMod P) (K Kc : ℕ)
    (I : ℝ → ℝ → ℝ) (τ h ρ : ℝ → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (σ : Environment P J)
    (x y : ZMod P) : ℝ :=
  correctionPrep I τ K Kc (rate F.a) G h ρ {z | F.X D σ z} {z | F.Y D F.a σ z} x y

open Classical in
/-- The true table of a narrow task, with the multiplier `g` [OpenAI2026LogSpace, (5.14)]. -/
@[expose] noncomputable def narrowTruth (F : RowFrame P J) (D : ZMod P) (K Kc : ℕ)
    (I : ℝ → ℝ → ℝ) (τ φ h ρ : ℝ → ℝ) (g : ZMod P → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ)
    (σ : Environment P J) (x y : ZMod P) : ℝ :=
  if F.Y D F.t σ y then φ (G x y / rate F.a) *
    (ρ (rankOf F D K G σ x) * columnGate (F.X D) τ Kc (auxTruth F D K I G) σ y) /
    clip (conditionalTableMean (F.X D) (F.Y D F.t) (narrowPrep F D K Kc I τ h ρ G) x y) * g y
  else 0

open Classical in
/-- The frame part of a narrow table is that of a correction atom. -/
theorem narrowTruth_eq_correctionAtom (F : RowFrame P J) (D : ZMod P) (K Kc : ℕ)
    (I : ℝ → ℝ → ℝ) (τ φ h ρ : ℝ → ℝ) (g : ZMod P → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ)
    (σ : Environment P J) (x y : ZMod P) :
    narrowTruth F D K Kc I τ φ h ρ g G σ x y =
      correctionAtom I τ K Kc (rate F.a) G (F.smask D) (F.mask D F.a) (F.mask D F.t) φ h ρ g
        (σ F.source, σ F.terminal) x y := by
  have hq : conditionalTableMean (F.X D) (F.Y D F.t) (narrowPrep F D K Kc I τ h ρ G) x y =
      correctionNormalizer I τ K Kc (rate F.a) G (F.smask D) (F.mask D F.a) (F.mask D F.t) h ρ
        x y :=
    expect_pair F D F.t (fun A A' => correctionPrep I τ K Kc (rate F.a) G h ρ {w | F.smask D A w}
      {w | F.mask D F.a A' w} x y) x y
  unfold narrowTruth correctionAtom
  rw [hq]
  rfl

open Classical in
/-- Bound the count of source frames retaining two distinct vertices. -/
private theorem smask_pair_count (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0)
    {Hz : Horizon P} {l : ℕ} (hl : l ≤ Hz.maxExponent) (hlu : l ≤ F.u)
    {w x : ZMod P} (hwx : w ≠ x) :
    (#({A | F.smask D A x ∧ F.smask D A w} : Finset (FrameChannel P 4 1)) : ℝ) ≤
      32 * rate l * #({A | F.smask D A x} : Finset (FrameChannel P 4 1)) := by
  let F' : RowFrame P J := { F with a := l, st := F.ss, t := l, usage_le := le_rfl }
  have h := pair_count F' hD hl F.u hwx
  refine le_trans ?_ h
  refine Nat.cast_le.2 (card_le_card fun A hA => ?_)
  obtain ⟨-, hx, hw⟩ := mem_filter.1 hA
  refine mem_filter.2 ⟨mem_univ _, hx, ?_⟩
  exact mem_retentionBox.2 fun i => (mem_retentionBox.1 hw i).trans_le (side_anti hlu)

/-- What a narrow task needs for its mean: the thresholds of the cutoffs, and the bounds of the rows
and of the columns of the matrix. -/
structure NarrowLaw (F : RowFrame P J) (K Kc : ℕ) (I : ℝ → ℝ → ℝ) (τ φ h ρ : ℝ → ℝ)
    (g : ZMod P → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (Mass : ℝ) : Prop where
  φh : ∀ v, φ v ≠ 0 → h v = 1
  ρ0 : ∀ r, 0 ≤ ρ r
  ρ1 : ∀ r, ρ r ≤ 1
  τ0 : ∀ r, 0 ≤ τ r
  τ1 : ∀ r, τ r ≤ 1
  gate : ∃ η > 0, (∀ r, r ≤ η → ρ r = 1) ∧ 4 * (1 + 32 * Mass / η) ≤ K
  column : ∃ e τ₀ R : ℝ, 0 ≤ τ₀ ∧ (∀ r, r ≤ τ₀ → τ r = 1) ∧ (∀ v r, v ≤ e → I v r = 0) ∧
    (∀ y, g y ≠ 0 → 32 * rate F.a * #({w | e < G w y / rate F.a} : Finset (ZMod P)) ≤ R) ∧
    4 * (1 + R) ≤ Kc
  nonneg : ∀ x y, 0 ≤ G x y
  mass : ∀ x, ∑ y, G x y ≤ Mass

open Classical in
private theorem mean_narrowTruth_eq (F : RowFrame P J) (D : ZMod P) (K Kc : ℕ) (I : ℝ → ℝ → ℝ)
    (τ φ h ρ : ℝ → ℝ) (g : ZMod P → ℝ) (G : Matrix (ZMod P) (ZMod P) ℝ) (x y : ZMod P) :
    conditionalTableMean (F.X D) (F.Y D F.t) (narrowTruth F D K Kc I τ φ h ρ g G) x y =
      𝔼 p ∈ ({A | F.smask D A x} : Finset (FrameChannel P 4 1)) ×ˢ
        ({A | F.mask D F.t A y} : Finset (FrameChannel P 4 1)),
        correctionAtom I τ K Kc (rate F.a) G (F.smask D) (F.mask D F.a) (F.mask D F.t) φ h ρ g p
          x y := by
  have hp := expect_pair F D F.t (fun A A' => correctionAtom I τ K Kc (rate F.a) G (F.smask D)
    (F.mask D F.a) (F.mask D F.t) φ h ρ g (A, A') x y) x y
  refine Eq.trans ?_ hp
  unfold conditionalTableMean
  exact expect_congr rfl fun σ _ => narrowTruth_eq_correctionAtom F D K Kc I τ φ h ρ g G σ x y

open Classical in
/-- **The true account of a correction line.** -/
theorem mean_narrowTruth (F : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) {Hz : Horizon P}
    (ha : F.a ≤ Hz.maxExponent) (hau : F.a ≤ F.u) {K Kc : ℕ} {I : ℝ → ℝ → ℝ} {τ φ h ρ : ℝ → ℝ}
    {g : ZMod P → ℝ} {G : Matrix (ZMod P) (ZMod P) ℝ} {Mass : ℝ}
    (H : NarrowLaw F K Kc I τ φ h ρ g G Mass) (x y : ZMod P) :
    conditionalTableMean (F.X D) (F.Y D F.t) (narrowTruth F D K Kc I τ φ h ρ g G) x y =
      φ (G x y / rate F.a) * g y := by
  obtain ⟨η, hη, hρη, hK⟩ := H.gate
  obtain ⟨e, τ₀, R, hτ₀, hττ, hI, hR, hKc⟩ := H.column
  have hatom := expect_correctionAtom (I := I) (τ := τ) (Q := φ) (h := h) (ρ := ρ) (K := K)
    (Kc := Kc) (f := rate F.a) (G := G) (g₀ := g) (X := F.smask D) (Y := F.mask D F.a)
    (Yt := F.mask D F.t) (x := x) (y := y) (F.smask_nonempty D x) (F.mask_nonempty D F.t y) H.φh
    H.ρ0 H.ρ1 hη hρη H.τ0 H.τ1 hτ₀ hττ hI (rate_pos _) (H.nonneg x) (H.mass x) (c := 32)
    (by norm_num) hK (fun w hw => pair_count F hD ha F.t hw) (p := 32 * rate F.a)
    (mul_nonneg (by norm_num) (rate_pos F.a).le)
    (fun w hw => smask_pair_count F hD ha hau hw) (hR y) hKc
  exact (mean_narrowTruth_eq F D K Kc I τ φ h ρ g G x y).trans hatom

open Classical in
/-- The sum over all midpoints is the sum over the retained ones. -/
private theorem productTable_eq (l : ℕ) (Z : Environment P J → ZMod P → Prop)
    {F B : Environment P J → ZMod P → ZMod P → ℝ} (hF : ∀ σ x z, ¬Z σ z → F σ x z = 0)
    (σ : Environment P J) (x y : ZMod P) :
    productTable l Z F B σ x y = midScale P l * ∑ z, F σ x z * B σ z y := by
  unfold productTable
  congr 1
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  rw [hF σ x z fun h => hz (mem_filter.2 ⟨mem_univ _, h⟩), zero_mul]

open Classical in
/-- **The true account of a product line.** The left table ends at the role where the right one
starts, and the sources of the right table are the retained midpoints. -/
theorem lineScale_mul_mean_product (F₁ F₂ : RowFrame P J) {D : ZMod P} (hD : D ≠ 0) {Hz : Horizon P}
    (hmid : F₁.terminal = F₂.source) (hne : F₁.source ≠ F₂.terminal) (ha : F₁.a ≤ Hz.maxExponent)
    (hau : F₁.a ≤ F₁.u) (ht : F₁.t = F₁.a) (hk : F₂.a ≤ Hz.maxExponent) {a : ℕ}
    (hat : F₂.t = max a F₂.a)
    {K Kc : ℕ} {I : ℝ → ℝ → ℝ} {τ φ h ρ : ℝ → ℝ} {g : ZMod P → ℝ}
    {G : Matrix (ZMod P) (ZMod P) ℝ} {Mass : ℝ} (H : NarrowLaw F₁ K Kc I τ φ h ρ g G Mass)
    {K' : ℕ} {φ' h' ρ' : ℝ → ℝ} {G' : Matrix (ZMod P) (ZMod P) ℝ} {Mass' : ℝ}
    (H' : DenseLaw K' φ' h' ρ' G' Mass') (x y : ZMod P) :
    lineScale P a F₂.a * conditionalTableMean (F₁.X D) (F₂.Y D a)
      (productTable F₁.a (F₁.Y D F₁.a) (narrowTruth F₁ D K Kc I τ φ h ρ g G)
        (mainTruth F₂ D K' φ' h' ρ' G')) x y =
      ∑ z, rate F₁.a * φ (G x z / rate F₁.a) * g z *
        (rate F₂.a / rate a * φ' (G' z y / rate F₂.a)) := by
  obtain ⟨η₁, hη₁, hρη₁, hK⟩ := H.gate
  obtain ⟨e, τ₀, R, hτ₀, hττ, hI, hR, hKc⟩ := H.column
  obtain ⟨η, hη, hρη, hK'⟩ := H'.gate
  let F : RowFrame P J := ⟨F₁.source, F₂.terminal, hne, F₁.u, F₂.a, F₂.t, F₂.usage_le, F₁.ss, F₂.st⟩
  have hzero (σ : Environment P J) (x z : ZMod P) (hz : ¬F₁.Y D F₁.a σ z) :
      narrowTruth F₁ D K Kc I τ φ h ρ g G σ x z = 0 := by
    rw [narrowTruth, ite_eq_right (by rw [ht]; exact hz)]
  have hmean : conditionalTableMean (F₁.X D) (F₂.Y D a)
      (productTable F₁.a (F₁.Y D F₁.a) (narrowTruth F₁ D K Kc I τ φ h ρ g G)
        (mainTruth F₂ D K' φ' h' ρ' G')) x y =
      𝔼 p ∈ (({A | F₁.smask D A x} : Finset (FrameChannel P 4 1)) ×ˢ
        (univ : Finset (FrameChannel P 4 1))) ×ˢ
          ({A | F₂.mask D a A y} : Finset (FrameChannel P 4 1)),
        midScale P F₁.a * ∑ z, correctionAtom I τ K Kc (rate F₁.a) G (F₁.smask D) (F₁.mask D F₁.a)
          (F₁.mask D F₁.t) φ h ρ g p.1 x z *
          denseAtom (F₂.mask D F₂.a) (F₂.mask D F₂.t) φ' h' ρ' K' (rate F₂.a) G' p.2 z y := by
    refine Eq.trans (expect_congr rfl fun σ _ => ?_) (expect_triple F D (m := F₂.source)
      (hmid ▸ F₁.ne.symm) F₂.ne a (fun A A'' => midScale P F₁.a * ∑ z,
        correctionAtom I τ K Kc (rate F₁.a) G (F₁.smask D) (F₁.mask D F₁.a) (F₁.mask D F₁.t) φ h ρ g
          A x z * denseAtom (F₂.mask D F₂.a) (F₂.mask D F₂.t) φ' h' ρ' K' (rate F₂.a) G' A''
            z y) x y)
    rw [productTable_eq F₁.a _ hzero]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [narrowTruth_eq_correctionAtom, mainTruth_eq_denseAtom, hmid]
  have hprod := expect_correctionAtom_mul_denseAtom (I := I) (τ := τ) (Q := φ) (hF := h) (ρF := ρ)
    (k := φ') (hB := h') (ρB := ρ') (KF := K) (Kc := Kc) (KB := K') (f := rate F₁.a)
    (b := rate F₂.a) (πf := gridMass P F₁.a) (G := G) (H := G') (g₀ := g) (X := F₁.smask D)
    (Z := F₁.mask D F₁.a) (Zt := F₁.mask D F₁.t) (Y := F₂.mask D F₂.a) (Ya := F₂.mask D a)
    (Yt := F₂.mask D F₂.t) (x := x) (y := y) (F₁.smask_nonempty D x)
    (fun z => by rw [ht]; exact dens_mask F₁ D F₁.a z) (gridMass_pos _)
    (fun A hA => mem_retentionBox.2 fun i => (mem_retentionBox.1 hA i).trans_le
      (side_anti (hat ▸ le_max_left _ _))) (F₂.mask_nonempty D F₂.t y) H.φh H.ρ0 H.ρ1 hη₁ hρη₁ H.τ0
    H.τ1 hτ₀ hττ hI (rate_pos _) (H.nonneg x) (H.mass x) (cF := 32) (by norm_num) hK
    (fun z w hw => pair_count F₁ hD ha F₁.t hw) (mul_nonneg (by norm_num) (rate_pos F₁.a).le)
    (fun w hw => smask_pair_count F₁ hD ha hau hw) hR hKc H'.φh H'.ρ0 H'.ρ1 hη hρη (rate_pos _)
    H'.nonneg H'.mass (cB := 32) (by norm_num) hK' fun w hw => pair_count F₂ hD hk F₂.t hw
  rw [hmean, ← mul_expect]
  rw [dens_mask, dens_mask, ← mul_expect] at hprod
  calc _ = (rate a)⁻¹ * (rate F₂.a * (gridMass P a / gridMass P F₂.t) *
        (rate F₁.a / gridMass P F₁.a) *
        𝔼 p ∈ (({A | F₁.smask D A x} : Finset (FrameChannel P 4 1)) ×ˢ
          (univ : Finset (FrameChannel P 4 1))) ×ˢ
            ({A | F₂.mask D a A y} : Finset (FrameChannel P 4 1)),
          ∑ z, correctionAtom I τ K Kc (rate F₁.a) G (F₁.smask D) (F₁.mask D F₁.a)
            (F₁.mask D F₁.t) φ h ρ g p.1 x z *
            denseAtom (F₂.mask D F₂.a) (F₂.mask D F₂.t) φ' h' ρ' K' (rate F₂.a) G' p.2 z y) := by
        rw [lineScale, midScale, ← hat, div_eq_mul_inv (rate F₂.a)]
        ring
    _ = _ := by
        rw [hprod, mul_sum]
        exact sum_congr rfl fun z _ => by rw [div_eq_mul_inv]; ring

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

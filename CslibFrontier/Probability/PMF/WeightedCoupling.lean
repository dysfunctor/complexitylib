/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Weighted support sums and good-event coupling bounds

Shared `PMF` machinery for coupling proofs that weight good states by an extension factor `w s`
(such as `(Fintype.card α) ^ |table|` for a lazy random oracle or partial permutation table):

* `Cslib.Probability.PMF.abs_sub_le_of_good_le`: if a coupled distribution `pCoupled` has first
  marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
  `|pReal true - pIdeal true| ≤ Pr[bad]`.
* `Cslib.Probability.PMF.toOuterMeasure_good_le_of_weighted`: derive `Pr[out = b ∧ ¬bad] ≤
  (μ.bind realRun) b` for a fixed outcome `b : α` from per-state extension lower bounds and
  weighted pointwise bounds at `b`.
* `Cslib.Probability.PMF.weightedSupportSum` and combinators (`_pure`, `_univ_eq`, `_mono`,
  `_map`, `_bind_le`, `_uniformOfFintype_map_le`): algebraic composition rules for weighted support
  sums across `PMF.pure`, `PMF.map`, `PMF.bind`, and uniform distributions.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Two-sided distinguishing bound from one-sided good-event dominance: if `pCoupled` has first
marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
`|(pReal true).toReal - (pIdeal true).toReal| ≤ (pCoupled.toOuterMeasure {x | bad x.2}).toReal`. -/
theorem abs_sub_le_of_good_le {σ : Type*}
    (pReal pIdeal : _root_.PMF Bool) (pCoupled : _root_.PMF (Bool × σ)) (bad : σ → Prop)
    (hmarg : pCoupled.map Prod.fst = pIdeal)
    (hdom : ∀ b : Bool, pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ pReal b) :
    |(pReal true).toReal - (pIdeal true).toReal| ≤
      (pCoupled.toOuterMeasure {x | bad x.2}).toReal := by
  have hbound (b : Bool) : pIdeal b ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} := by
    have heq : pIdeal b = pCoupled.toOuterMeasure {x | x.1 = b} := by
      rw [← hmarg, map_apply_eq_toOuterMeasure]
    rw [heq]
    calc
      pCoupled.toOuterMeasure {x | x.1 = b}
          ≤ pCoupled.toOuterMeasure ({x | x.1 = b ∧ ¬bad x.2} ∪ {x | bad x.2}) :=
            MeasureTheory.measure_mono fun x hx => by
              by_cases hb : bad x.2
              · exact Or.inr hb
              · exact Or.inl ⟨hx, hb⟩
      _ ≤ pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} +
            pCoupled.toOuterMeasure {x | bad x.2} :=
            MeasureTheory.measure_union_le _ _
      _ ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} :=
            add_le_add (hdom b) le_rfl
  have hbadNe : pCoupled.toOuterMeasure {x | bad x.2} ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hT := hbound true
  have hF := hbound false
  ennreal_to_real at hT hF
  have hr := toReal_true_add_toReal_false pReal
  have hi := toReal_true_add_toReal_false pIdeal
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
/-- One-sided good-event dominance from weighted pointwise consistency over a random object
`μ : PMF ι`: for a fixed outcome `b : α`, if every good supported `(b, s)` has extension weight
`(w s)⁻¹` against `μ`, and for every `f : ι` the weighted sum over good `f`-consistent states is at
most `realRun f b`, then `Pr[out = b ∧ ¬bad] ≤ (μ.bind realRun) b`. -/
theorem toOuterMeasure_good_le_of_weighted {α ι σ : Type*}
    (μ : _root_.PMF ι) (realRun : ι → _root_.PMF α) (pCoupled : _root_.PMF (α × σ))
    (bad : σ → Prop) (agrees : ι → σ → Prop) (w : σ → ℝ≥0∞) (b : α)
    (hext : ∀ s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hpoint : ∀ f,
      (∑' s : σ, if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) ≤ realRun f b) :
    pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ (μ.bind realRun) b := by
  have h1 : pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} =
      ∑' s : σ, if ¬bad s then pCoupled (b, s) else 0 := by
    rw [_root_.PMF.toOuterMeasure_apply, tsum_prod', tsum_eq_single b]
    · refine tsum_congr fun s => ?_
      by_cases hs : bad s <;> simp [hs]
    · intro b' hb'
      exact tsum_eq_zero_iff.mpr fun s => by simp [hb']
  rw [h1, _root_.PMF.bind_apply]
  calc
    ∑' s : σ, (if ¬bad s then pCoupled (b, s) else 0)
        ≤ ∑' s : σ, ∑' f : ι,
            μ f * (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
          refine tsum_le_tsum fun s => ?_
          by_cases hs : bad s
          · simp [hs]
          · simp only [hs, not_false_eq_true, true_and, ↓reduceIte]
            by_cases hsupp : (b, s) ∈ pCoupled.support
            · have hle := hext s hsupp hs
              rw [_root_.PMF.toOuterMeasure_apply] at hle
              calc
                pCoupled (b, s)
                    = pCoupled (b, s) * 1 := (mul_one _).symm
                _ ≤ pCoupled (b, s) * (w s * ∑' f : ι, Set.indicator {f | agrees f s} (⇑μ) f) :=
                    mul_le_mul_of_nonneg_left hle zero_le
                _ = ∑' f : ι, μ f * (if agrees f s then pCoupled (b, s) * w s else 0) := by
                    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
                    refine tsum_congr fun f => ?_
                    by_cases hf : agrees f s <;> simp [hf, mul_comm]
            · rw [(_root_.PMF.apply_eq_zero_iff _ _).mpr hsupp]
              simp
    _ = ∑' f : ι, μ f * ∑' s : σ,
          (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
        rw [tsum_comm]
        exact tsum_congr fun f => ENNReal.tsum_mul_left
    _ ≤ ∑' f : ι, μ f * realRun f b :=
        tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hpoint f) zero_le

open scoped Classical in
/-- Sum of `p a * w a` over outcomes `a` satisfying `Q a`. -/
@[expose] noncomputable def weightedSupportSum {α : Type*} (p : _root_.PMF α) (Q : α → Prop)
    (w : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : α, p a * (if Q a then w a else 0)

open scoped Classical in
@[simp] theorem weightedSupportSum_pure {α : Type*} (a : α) (Q : α → Prop) (w : α → ℝ≥0∞) :
    weightedSupportSum (_root_.PMF.pure a) Q w = if Q a then w a else 0 :=
  tsum_pure_mul a (fun x => if Q x then w x else 0)

theorem weightedSupportSum_univ_eq {α : Type*} (p : _root_.PMF α) (w : α → ℝ≥0∞) :
    weightedSupportSum p (fun _ => True) w = ∑' a : α, p a * w a := by
  simp [weightedSupportSum]

theorem weightedSupportSum_mono {α : Type*} {p : _root_.PMF α} {Q₁ Q₂ : α → Prop}
    {w₁ w₂ : α → ℝ≥0∞}
    (hQ : ∀ a ∈ p.support, Q₁ a → Q₂ a)
    (hw : ∀ a ∈ p.support, Q₁ a → w₁ a ≤ w₂ a) :
    weightedSupportSum p Q₁ w₁ ≤ weightedSupportSum p Q₂ w₂ := by
  classical
  refine tsum_mul_mono_support p fun a ha => ?_
  split_ifs with h1 h2
  · exact hw a ha h1
  · exact absurd (hQ a ha h1) h2
  · exact zero_le
  · exact le_rfl

/-- Push a `weightedSupportSum` back along `PMF.map f`. -/
theorem weightedSupportSum_map {α β : Type*} (p : _root_.PMF α) (f : α → β)
    (Q : β → Prop) (w : β → ℝ≥0∞) :
    weightedSupportSum (p.map f) Q w =
      weightedSupportSum p (fun a => Q (f a)) (fun a => w (f a)) := by
  classical
  exact tsum_map_mul p f (fun b => if Q b then w b else 0)

/-- Pull a `weightedSupportSum` across `p.bind k` via backwards predicate propagation
`hback : a ∈ p.support → b ∈ (k a).support → Q b → P a` and per-branch bound `hg`. -/
theorem weightedSupportSum_bind_le {α β : Type*} (p : _root_.PMF α) (k : α → _root_.PMF β)
    (P : α → Prop) (Q : β → Prop) (w : β → ℝ≥0∞) (g : α → ℝ≥0∞)
    (hback : ∀ a ∈ p.support, ∀ b ∈ (k a).support, Q b → P a)
    (hg : ∀ a ∈ p.support, P a → weightedSupportSum (k a) Q w ≤ g a) :
    weightedSupportSum (p.bind k) Q w ≤ weightedSupportSum p P g := by
  classical
  unfold weightedSupportSum at hg ⊢
  rw [tsum_bind_mul]
  refine tsum_mul_mono_support p fun a ha => ?_
  by_cases hpa : P a
  · simp only [hpa, ↓reduceIte]
    exact hg a ha hpa
  · simp only [hpa, ↓reduceIte]
    exact le_of_eq (tsum_mul_eq_const_of_support (k a) (c := 0) fun b hb => by
      by_cases hqb : Q b
      · exact absurd (hback a ha b hb hqb) hpa
      · simp [hqb])

/-- Single-branch weighted sum over `(PMF.uniformOfFinset s hs).map F` when only `v₀` can land in
`Q`, bounded by `R * (s.card : ℝ≥0∞)` -> `R`. -/
private theorem weightedSupportSum_uniformOfFinset_map_le {α β : Type*} (s : Finset α)
    (hs : s.Nonempty) (F : α → β) (Q : β → Prop) (w : β → ℝ≥0∞) (v₀ : α) (R : ℝ≥0∞)
    (honly : ∀ v ∈ s, v ≠ v₀ → ¬Q (F v))
    (hgood : v₀ ∈ s → Q (F v₀) → w (F v₀) ≤ R * (s.card : ℝ≥0∞)) :
    weightedSupportSum ((uniformOfFinset s hs).map F) Q w ≤ R := by
  classical
  rw [weightedSupportSum_map]
  unfold weightedSupportSum
  rw [tsum_eq_single v₀]
  · by_cases hvs : v₀ ∈ s
    · rw [uniformOfFinset_apply, ite_eq_left_iff.mpr fun h => absurd hvs h]
      split_ifs with hv
      · calc
          (s.card : ℝ≥0∞)⁻¹ * w (F v₀)
              ≤ (s.card : ℝ≥0∞)⁻¹ * (R * (s.card : ℝ≥0∞)) :=
                mul_le_mul_of_nonneg_left (hgood hvs hv) zero_le
          _ = R * ((s.card : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞)) := by ac_rfl
          _ = R := by
                rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne')
                  (ENNReal.natCast_ne_top _), mul_one]
      · simp
    · simp [uniformOfFinset_apply, hvs]
  · intro v hv
    by_cases hvs : v ∈ s
    · simp [honly v hvs hv]
    · simp [uniformOfFinset_apply, hvs]

/-- Single-branch weighted sum over `(PMF.uniformOfFintype α).map F` when only `v₀` can land in
`Q`, bounded by `R * (Fintype.card α : ℝ≥0∞)` -> `R`. -/
theorem weightedSupportSum_uniformOfFintype_map_le {α β : Type*} [Fintype α] [Nonempty α]
    (F : α → β) (Q : β → Prop) (w : β → ℝ≥0∞) (v₀ : α) (R : ℝ≥0∞)
    (honly : ∀ v, v ≠ v₀ → ¬Q (F v))
    (hgood : Q (F v₀) → w (F v₀) ≤ R * (Fintype.card α : ℝ≥0∞)) :
    weightedSupportSum ((uniformOfFintype α).map F) Q w ≤ R := by
  classical
  simpa only [uniformOfFintype, Finset.card_univ] using
    weightedSupportSum_uniformOfFinset_map_le Finset.univ Finset.univ_nonempty F Q w v₀ R
      (fun v _ hv => honly v hv) (fun _ hq => hgood hq)

end Cslib.Probability.PMF

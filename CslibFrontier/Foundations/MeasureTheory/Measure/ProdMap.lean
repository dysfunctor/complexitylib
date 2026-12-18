/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Measure/Prod.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Pushforward and Giry-bind identities for product measures

## Main results

* `MeasureTheory.Measure.map_map_prod_left` and `MeasureTheory.Measure.map_map_prod_right`:
  absorb a pushforward on either factor of a product measure into a post-composition.
* `MeasureTheory.Measure.map_prod_eq_bind`: rewrite `(μ.prod ν).map f` as a Giry bind over `μ`.
* `MeasureTheory.Measure.map_prod_eq_of_ae`: a pushforward of `μ.prod ν` equals `τ` whenever
  almost every fiber pushforward along `ν` equals `τ`.
-/

public section

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Absorb a pushforward on the left factor of a product measure into the outer map. -/
theorem map_map_prod_left (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → γ} (hf : Measurable f) {g : γ × β → δ} (hg : Measurable g) :
    ((μ.map f).prod ν).map g = (μ.prod ν).map fun x => g (f x.1, x.2) := by
  have h : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    rw [← Measure.map_prod_map μ ν hf measurable_id, Measure.map_id]
  rw [h, Measure.map_map hg (hf.prodMap measurable_id)]
  rfl

/-- Absorb a pushforward on the right factor of a product measure into the outer map. -/
theorem map_map_prod_right (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : β → γ} (hf : Measurable f) {g : α × γ → δ} (hg : Measurable g) :
    (μ.prod (ν.map f)).map g = (μ.prod ν).map fun x => g (x.1, f x.2) := by
  have h : μ.prod (ν.map f) = (μ.prod ν).map (Prod.map id f) := by
    rw [← Measure.map_prod_map μ ν measurable_id hf, Measure.map_id]
  rw [h, Measure.map_map hg (measurable_id.prodMap hf)]
  rfl

/-- Express a pushforward of a product measure as a Giry bind over the first factor. -/
theorem map_prod_eq_bind (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind fun a => ν.map fun b => f (a, b) := by
  rw [Measure.prod_eq_of_sfinite μ ν,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hf.aemeasurable]
  exact Measure.bind_congr_right (.of_forall fun a => Measure.map_map hf measurable_prodMk_left)

/-- If pushing `μ` forward along almost every section `f (·, y)` gives `τ`, then pushing `μ.prod ν`
forward along `f` gives `τ`. -/
theorem map_prod_eq_of_ae (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α × β → γ} (hf : Measurable f) {τ : Measure γ}
    (h : ∀ᵐ y ∂ν, μ.map (fun x => f (x, y)) = τ) : (μ.prod ν).map f = τ := by
  rw [← Measure.prod_swap, Measure.map_map hf measurable_swap,
    Measure.map_prod_eq_bind ν μ (hf.comp measurable_swap)]
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [Measure.bind_congr_right h, Measure.bind_const, measure_univ, one_smul]

end MeasureTheory.Measure

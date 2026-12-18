/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF.Uniform

/-!
# Resampling a uniform function along a map

Draw `f : ι → κ` uniformly and, independently, a table `t : ι' → κ` uniformly. For any map
`e : ι' → ι`, the function `Function.extend e t f` is again uniform
(`uniformOfFintype_bind_bind_extend`). For injective `e` it takes the value `t j` at `e j` and
agrees with `f` off the range of `e`, so overwriting the values of a uniform function on the range
of a map by fresh uniform values leaves it uniform. This is the step that replaces part of a random
function or random oracle by an independent table.

For injective `e`, the pair `(f, t) ↦ (Function.extend e t f, f ∘ e)` is an involution, and
resampling along an equivalence (`uniformOfFintype_bind_bind_fst_equiv`) applies. A general map
is reduced to the inclusion of its range, pulling the table back along a section
(`uniformOfFintype_pi_map_comp_embedding`).

For a table-dependent embedding, the same swap works when the replacement preserves the
embedding (`uniformOfFintype_bind_bind_adaptiveExtend`).

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_bind_bind_extend`: a uniform function whose values on
  the range of a map are replaced by entries of an independent uniform table is uniform.
* `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_forall_mem`: extension probability of a
  key-distinct partial table under a uniform function.
-/

public section

namespace Cslib.Probability.PMF

variable {ι ι' κ ε : Type*}

/-- Extending by an injective `e` and then restoring the old values on the range of `e` gives back
the original function. -/
private theorem extend_comp_extend {e : ι' → ι} (he : Function.Injective e) (f : ι → κ)
    (t : ι' → κ) : Function.extend e (f ∘ e) (Function.extend e t f) = f := by
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    rw [he.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]

/-- Resampling along a table-dependent embedding preserves a uniform function when overwriting
its selected values leaves the embedding fixed. The old values on that image supply the inverse
of the joint swap. -/
theorem uniformOfFintype_bind_bind_adaptiveExtend [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype κ] [Nonempty κ]
    (e : (ι → κ) → (ι' ↪ ι))
    (stable : ∀ f t, e (Function.extend (e f) t f) = e f) (g : (ι → κ) → PMF ε) :
    ((uniformOfFintype (ι → κ)).bind fun f =>
      (uniformOfFintype (ι' → κ)).bind fun t => g (Function.extend (e f) t f)) =
      (uniformOfFintype (ι → κ)).bind g := by
  let swap : (ι → κ) × (ι' → κ) → (ι → κ) × (ι' → κ) := fun (f, t) =>
    (Function.extend (e f) t f, f ∘ e f)
  have inv : Function.Involutive swap := by
    rintro ⟨f, t⟩
    simp only [swap, stable]
    exact Prod.ext (extend_comp_extend (e f).injective f t)
      (Function.extend_comp (e f).injective t f)
  exact uniformOfFintype_bind_bind_fst_equiv inv.toPerm g

/-- **Resampling along a map**: a uniform function whose values on the range of `e` are replaced
by entries of an independent uniform table is uniform. For injective `e`, the function
`Function.extend e t f` takes the value `t j` at `e j` and the value of `f` off the range of `e`. -/
theorem uniformOfFintype_bind_bind_extend [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [Fintype κ] [Nonempty κ] (e : ι' → ι) (g : (ι → κ) → PMF ε) :
    ((uniformOfFintype (ι → κ)).bind fun f =>
      (uniformOfFintype (ι' → κ)).bind fun t => g (Function.extend e t f)) =
      (uniformOfFintype (ι → κ)).bind g := by
  classical
  let σ : {i // ∃ j, e j = i} → ι' := fun i => i.property.choose
  have hσ : Function.Injective σ := fun a b h =>
    Subtype.ext (by rw [← a.property.choose_spec, ← b.property.choose_spec]; exact congrArg e h)
  have hext (t : ι' → κ) (f : ι → κ) :
      Function.extend e t f = Function.extend Subtype.val (t ∘ σ) f := by
    funext i
    by_cases h : ∃ j, e j = i
    · rw [Function.extend_def, dite_eq_left h]
      exact (Subtype.val_injective.extend_apply (t ∘ σ) f ⟨i, h⟩).symm
    · rw [Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ (by rintro ⟨⟨i', hi'⟩, rfl⟩; exact h hi')]
  have hpull (f : ι → κ) :
      ((uniformOfFintype (ι' → κ)).bind fun t => g (Function.extend Subtype.val (t ∘ σ) f)) =
        (uniformOfFintype ({i // ∃ j, e j = i} → κ)).bind fun t' =>
          g (Function.extend Subtype.val t' f) := by
    rw [← uniformOfFintype_pi_map_comp_embedding ⟨σ, hσ⟩, PMF.bind_map]
    rfl
  simp only [hext, hpull]
  exact uniformOfFintype_bind_bind_adaptiveExtend (fun _ => ⟨Subtype.val, Subtype.val_injective⟩)
    (fun _ _ => rfl) g

/-- Extension probability of a key-distinct partial function table `T : List (α × β)` under a
uniform random function `f : α → β`: `Pr_{f}[∀ p ∈ T, f p.1 = p.2] = (|β| ^ |T|)⁻¹`. -/
theorem toOuterMeasure_uniformOfFintype_forall_mem {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β] (T : List (α × β)) (hnodup : T.Pairwise (fun a b => a.1 ≠ b.1)) :
    (uniformOfFintype (α → β)).toOuterMeasure {f | ∀ p ∈ T, f p.1 = p.2} =
      ((Fintype.card β : ENNReal) ^ T.length)⁻¹ := by
  classical
  have hnd : (T.map Prod.fst).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnodup)
  let e : Fin T.length ↪ α :=
    ⟨fun i => T[i].1, fun i j hij => by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hval : (⟨i.val, by simp⟩ : Fin (T.map Prod.fst).length) = ⟨j.val, by simp⟩ :=
        hinj (by simpa using hij)
      exact Fin.ext (congrArg (fun k : Fin (T.map Prod.fst).length => k.val) hval)⟩
  let tgt : Fin T.length → β := fun i => T[i].2
  have hset : {f : α → β | ∀ p ∈ T, f p.1 = p.2} =
      (fun f : α → β => fun i => f (e i)) ⁻¹' ({tgt} : Set (Fin T.length → β)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, e, tgt]
    exact ⟨fun h i => h T[i] (List.getElem_mem ..), fun h p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact h ⟨i, hi⟩⟩
  rw [hset, ← _root_.PMF.toOuterMeasure_map_apply, uniformOfFintype_pi_map_comp_embedding e,
    _root_.PMF.toOuterMeasure_apply_singleton, uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fin]
  norm_cast

end Cslib.Probability.PMF

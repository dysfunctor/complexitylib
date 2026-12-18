/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
import CslibFrontier.Probability.KWiseIndependent.Polynomial

/-!
# Valid Subsets and Lagrange Interpolation (`d`-Wise Independence)

Defines column-injective ("valid") subsets `IsValid` of `Fin m × Fin q` and proves exact
`d`-wise independence of uniform degree-`< d_k` finite-field polynomial graphs `hrGraph k ℓ P`
via Lagrange interpolation over `GaloisField 2 (hrBits k ℓ)` [HarnikRaz2000].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.IsValid`: subset `T ⊆ Fin m × Fin q` with at most one entry
  per column.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.isValid_empty`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_singleton`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_subset`,
  `Cslib.Circuits.Monotone.RealWPluck.isValid_hrGraph`: closure properties of `IsValid`.
* `Cslib.Circuits.Monotone.RealWPluck.subset_hrGraph_iff`: pointwise characterization of
  `T ⊆ hrGraph k ℓ P`.
* `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_subset_hrGraph`: exact `d_k`-wise independence
  `Pr_P[T ⊆ Γ(P)] = q_k^{-|T|}` for valid `T` with `|T| ≤ d_k`.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

/-- A subset `T ⊆ Fin m × Fin q` is valid (column-functional) if distinct entries have distinct
first coordinates. -/
@[expose] def IsValid {m q : ℕ} (T : Finset (Fin m × Fin q)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a.fst = b.fst → a.snd = b.snd

/-- The empty set is valid. -/
@[simp]
theorem isValid_empty {m q : ℕ} : IsValid (∅ : Finset (Fin m × Fin q)) := fun a ha =>
  absurd ha (Finset.notMem_empty a)

/-- Every singleton set is valid. -/
@[simp]
theorem isValid_singleton {m q : ℕ} (e : Fin m × Fin q) :
    IsValid ({e} : Finset (Fin m × Fin q)) := by
  intro a ha b hb _
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

/-- Validity is downward-closed under subset inclusion. -/
theorem isValid_subset {m q : ℕ} {T₁ T₂ : Finset (Fin m × Fin q)}
    (hsub : T₁ ⊆ T₂) (h₂ : IsValid T₂) : IsValid T₁ :=
  fun a ha b hb hfst => h₂ a (hsub ha) b (hsub hb) hfst

/-- Every polynomial graph `hrGraph k ℓ P` is valid. -/
@[simp]
theorem isValid_hrGraph (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    IsValid (hrGraph k ℓ P) := fun _ ha _ hb hfst => by
  simp only [mem_hrGraph] at ha hb
  rw [← ha, ← hb, hfst]

/-- `T ⊆ hrGraph k ℓ P` iff `P` evaluates to `a.snd` on `hrColElem k ℓ a.fst` for all `a ∈ T`. -/
theorem subset_hrGraph_iff (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (T : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))) :
    T ⊆ hrGraph k ℓ P ↔ ∀ a ∈ T, hrPolyEval k ℓ P (hrColElem k ℓ a.fst) = a.snd := by
  simp only [Finset.subset_iff, mem_hrGraph]

/-- Exact `d_k`-wise independence of polynomial graphs: for any valid `T` with `|T| ≤ hrD k ℓ`
and `hrCol k ℓ ≤ hrQ k ℓ`, `hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = (hrQ k ℓ ^ |T|)⁻¹`. -/
theorem hrPolyProb_subset_hrGraph {k ℓ : ℕ} (hmq : hrCol k ℓ ≤ hrQ k ℓ)
    (T : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hT : IsValid T) (hcard : T.card ≤ hrD k ℓ) :
    hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = ((hrQ k ℓ : ℝ) ^ T.card)⁻¹ := by
  classical
  let e : Fin (hrQ k ℓ) ≃ _ := gf2Equiv (hrBits k ℓ) (by grind)
  let _ : Fintype (GaloisField 2 (hrBits k ℓ)) := Fintype.ofEquiv (Fin (hrQ k ℓ)) e
  have hcol_inj : Function.Injective (hrColElem k ℓ) := fun i j hij => Fin.ext <| by
    simpa only [hrColElem, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hmq),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hmq)] using congrArg Fin.val hij
  have hkw : Cslib.Probability.IsKWiseIndependentHash (hrD k ℓ)
      (fun P i => hrPolyEval k ℓ P (hrColElem k ℓ i)) :=
    (show (fun P i => e.symm (Cslib.Probability.polynomialHash
        (Equiv.piCongrRight (fun _ => e) P) ((⇑e ∘ hrColElem k ℓ) i))) =
        fun P i => hrPolyEval k ℓ P (hrColElem k ℓ i) from funext fun P => funext fun i => by
      simp only [hrPolyEval, Cslib.Probability.polynomialHash, Function.comp_apply,
        Equiv.piCongrRight, Equiv.coe_fn_mk, Pi.map, e]
      rfl) ▸ (((Cslib.Probability.isKWiseIndependentHash_polynomialHash
        (F := GaloisField 2 (hrBits k ℓ)) (hrD k ℓ)).comp_seedEquiv
        (Equiv.piCongrRight fun _ => e)).comp (e.injective.comp hcol_inj)).map_equiv e.symm
  let S := T.image Prod.fst
  have hScard : S.card = T.card :=
    Finset.card_image_of_injOn fun a ha b hb hfst => Prod.ext hfst (hT a ha b hb hfst)
  let y : S → Fin (hrQ k ℓ) := fun x => (Finset.mem_image.mp x.property).choose.snd
  have hiff (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
      T ⊆ hrGraph k ℓ P ↔ S.restrict (fun i => hrPolyEval k ℓ P (hrColElem k ℓ i)) = y := by
    rw [subset_hrGraph_iff, funext_iff]
    refine ⟨fun h ⟨i, hi⟩ => ?_, fun h a ha => ?_⟩
    · obtain ⟨hmem, hfst⟩ := (Finset.mem_image.mp hi).choose_spec
      simpa only [Finset.restrict, y, hfst] using h _ hmem
    · obtain ⟨hmem, hfst⟩ := (Finset.mem_image.mp (Finset.mem_image_of_mem Prod.fst ha)).choose_spec
      have hi := h ⟨a.fst, Finset.mem_image_of_mem Prod.fst ha⟩
      dsimp only [Finset.restrict, y] at hi
      exact hi.trans (hT _ hmem a ha hfst)
  have hdens := congrArg ((↑) : ℚ≥0 → ℝ)
    (hkw.dens_filter_restrict_eq (T := S) (hScard.le.trans hcard) y)
  simp only [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_inv, NNRat.cast_pow,
    NNRat.cast_natCast, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hScard] at hdens
  rw [hrPolyProb, ← hdens, Finset.card_filter, Nat.cast_sum]
  exact congrArg (· / _) <| Finset.sum_congr rfl fun P _ => by
    simp only [hiff P, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end Cslib.Circuits.Monotone.RealWPluck

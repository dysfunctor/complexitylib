/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

-- upstream: local-only (comparison with the OpenAI matrix exponent formalization)

import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.TaggedVolume
import CslibFrontier.Foundations.Data.BitString.Basic
import MatrixExponent.Network
import OAI.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard

/-!
# Single tagged-permutation hardness over finite fields

The companion to [OpenAI2026MatrixExponentNineFourths] presents a tagged test as a
permutation of two lists, one carrying implicit addresses. Here we match those addresses
to the little-endian output indices of `TaggedPermutation`. Every exterior bit is used
exactly once, so the correspondence is an exterior rewiring with no new vertices.

The layout argument below adapts `Assembly.permutation_weight` from the companion
(`OAI/LinearAlgebra/MatrixExponent/Assembly/Compute.lean`, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`).
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open OAI.LinearAlgebra.MatrixExponent
open Frontier

private def routingPins {h : ℕ} (d : Fin h ≃ slots (word h)) :
    RoutingBit h ≃ Assembly.PermBus h h where
  toFun
    | .output i b => .inl (i, d b)
    | .tag i b => .inr (i, .inl (d b))
    | .input i b => .inr (i, .inr (d b))
  invFun
    | .inl (i, p) => .output i (d.symm p)
    | .inr (i, .inl p) => .tag i (d.symm p)
    | .inr (i, .inr p) => .input i (d.symm p)
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _ | _⟩) <;> simp

/-- The first tree in the companion test stores the expected payload at each address.
Its row order can differ from the numbering of the tags, so we permute just these rows. -/
private theorem exists_tagged_layout (h : ℕ) :
    ∃ e : RoutingBit h ≃ slots (Tagged.inputs h (word h)),
      ∀ x : Val (Tagged.inputs h (word h)),
        TaggedPermutation (bits (Tagged.inputs h (word h)) x ∘ e) ↔
          (flatten h x.2).Perm (flatten h (Tagged.label h x.1)) := by
  obtain ⟨A, hA⟩ := Layout.exists_tree (word h) h
  obtain ⟨C, hC⟩ := Layout.exists_tree (Tagged.row h (word h)) h
  let d : Fin h ≃ slots (word h) := Fintype.equivOfCardEq (by simp)
  let number : Val (word h) ≃ Fin (2 ^ h) :=
    (bits (word h)).trans ((d.symm.arrowCongr (.refl Bool)).trans (BitString.equivFin h))
  let a := A.read (Tagged.indices h)
  have hi : Function.Injective a := List.nodup_ofFn.mp (by rw [hA]; exact Tagged.indices_nodup _)
  let π := Equiv.ofBijective (number ∘ a)
    (Finite.injective_iff_bijective.mp (number.injective.comp hi))
  let e := (routingPins d).trans
    (((π.symm.prodCongr (.refl _)).trans A.positions).sumCongr C.positions)
  refine ⟨e, ?_⟩
  rintro ⟨x, y⟩
  let z := bits (Tagged.inputs h (word h)) (x, y) ∘ e
  let dest (i : Fin (2 ^ h)) := BitString.equivFin h fun b => z (.tag i b)
  let n := π.trans number.symm
  let s := fun i => (C.read y i).1
  let t := fun i => (C.read y i).2
  have hn : ⇑n = a := by funext i; exact number.symm_apply_apply _
  have hL : flatten h (Tagged.label h x) = List.ofFn (fun i => (n i, A.read x i)) := by
    rw [Tagged.label, Control.flatten_zip, ← hA, ← hA, Control.zip_ofFn, hn]
  have hR : flatten h y = List.ofFn (fun i => (s i, t i)) := (hC y).symm
  have he (i : Fin (2 ^ h)) : dest i = number (s i) := by
    let g (p : slots (word h)) :=
      bits (tree h (Tagged.row h (word h))) y (C.positions (i, .inl p))
    exact congrArg (fun f : slots (word h) → Bool => BitString.equivFin h (f ∘ d))
      ((bits (word h)).apply_symm_apply g).symm
  have hb : Function.Bijective dest ↔ Function.Bijective s := by
    constructor
    · intro hd
      have hs := number.symm.bijective.comp hd
      simpa only [Function.comp_def, he, Equiv.symm_apply_apply] using hs
    · intro hs
      rw [show dest = number ∘ s from funext he]
      exact number.bijective.comp hs
  have hy (i : Fin (2 ^ h)) : (∀ b, z (.input i b) = z (.output (dest i) b)) ↔
      t i = A.read x (n.symm (s i)) := by
    rw [he]
    change _ ↔ (bits (word h)).symm _ = (bits (word h)).symm _
    rw [(bits (word h)).symm.injective.eq_iff, funext_iff, d.surjective.forall]
    rfl
  change (Function.Bijective dest ∧ ∀ i b, z (.input i b) = z (.output (dest i) b)) ↔
    (flatten h y).Perm (flatten h (Tagged.label h x))
  rw [hL, hR, Assembly.labeled_perm, hb]
  exact and_congr_right' (forall_congr' hy)

/-- Over any finite field, exact trivalent networks checking one tagged permutation
need a positive power of the address width beyond the payload length. -/
theorem taggedPermutationHard_of_finiteField (F : Type) [Field F] [Finite F] :
    TaggedPermutationHard F := by
  classical
  obtain ⟨σ, hσ, hh⟩ := BatchDescent.hard F
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hh] with h hard
  intro V E _ _ _ M hM compute
  obtain ⟨e, he⟩ := exists_tagged_layout h
  have net : Net F (Tagged.inputs h (word h)) .unit (Tagged.tag F h (word h)) (Fintype.card V) := by
    convert hM.net_of_slots (a := Tagged.inputs h (word h)) e using 1
    funext x u
    rw [compute]
    change Tagged.tag F h (word h) x u =
      if TaggedPermutation (bits (Tagged.inputs h (word h)) x ∘ e) then 1 else 0
    simp only [Tagged.tag, Tagged.permuted, he]
  have hv : Fintype.card V ≤ M.volume := by
    rw [OpenBitNetwork.volume, Nat.card_eq_fintype_card]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (hard _ net).trans (Nat.cast_le.mpr hv)

end Cslib.Circuits.Boolean.ElementDistinctness

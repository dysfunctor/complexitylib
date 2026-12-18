/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (comparison with the OpenAI matrix exponent formalization)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Compression
import OAI.LinearAlgebra.MatrixExponent.Diagonal.Input
import OAI.LinearAlgebra.MatrixExponent.Diagram.Present
import OAI.LinearAlgebra.MatrixExponent.Diagram.Replacement
import OAI.LinearAlgebra.MatrixExponent.Shaving.Defs

/-!
# Trivalent networks with named or bundled exterior bits

In either direction, the table of a station can read only the bits at its ports. Each
internal edge supplies a bit to both its ends, including the two incidences of a loop.
The conversion preserves the vertex count and the entire exterior function.
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open OAI.LinearAlgebra.MatrixExponent

variable {I V E R : Type} [Finite I] [Fintype V] [Fintype E] {a : Wire}

omit [Fintype V] in
open Classical in
/-- A station owns the exterior bits and the two families of internal ends separately. -/
private theorem port_count (e : I ≃ slots a) (s : slots a ⊕ E → V)
    (t : slots .unit ⊕ E → V) (v : V) :
    Fintype.card {i // s i = v} + Fintype.card {i // t i = v} =
      {i | s (.inr i) = v}.ncard + {i | t (.inr i) = v}.ncard +
      {i | s (.inl (e i)) = v}.ncard := by
  let := Fintype.ofFinite I
  simp only [Set.ncard_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Fintype.sum_sum_type, slots, Fintype.sum_empty, zero_add]
  rw [← e.sum_comp (fun i => if s (.inl i) = v then 1 else (0 : ℕ))]
  ac_rfl

/-- A trivalent open bit network on named exterior bits is a structural trivalent network
with those bits in any specified order and exactly the same vertex count. -/
theorem Trivalent.net_of_slots [Field R] [DecidableEq E] {N : OpenBitNetwork R I V E}
    (hN : N.Trivalent) (e : I ≃ slots a) :
    Net R a .unit (fun x _ => N.contraction (fun i => bits a x (e i))) (Fintype.card V) := by
  classical
  let s : slots a ⊕ E → V := Sum.elim (N.site ∘ e.symm) N.src
  let t : slots .unit ⊕ E → V := Sum.elim Empty.elim N.tgt
  let k := fun (v : V) (x : slots a ⊕ E → Bool) (y : slots .unit ⊕ E → Bool) =>
    N.tensor v (fun i => if N.src i = v then x (.inr i) else y (.inr i))
      (fun i => x (.inl (e i)))
  have hk : Diagram.Local (a := a) (b := .unit) s t k := by
    intro v x y x' y' hx hy
    refine (N.exterior_congr v _ _ _ (fun i hi => hx (.inl (e i)) (by simpa [s]))).trans ?_
    apply congrFun (N.tensor_congr _ _ _ ?_)
    intro i hi
    split <;> rename_i hs
    · exact hx (.inr i) hs
    · exact hy (.inr i) (hi.resolve_left hs)
  have ht : (Diagram.ofLocal s t k).Trivalent := by
    intro v
    rw [Diagram.arity_ofLocal, port_count e]
    simpa [s, t] using hN v
  have he : (Diagram.ofLocal s t k).eval = fun x _ => N.contraction (fun i => bits a x (e i)) := by
    funext x y
    simp only [Diagram.eval, Diagram.vertex_ofLocal s t k hk, TensorNetwork.contraction,
      Finset.sum_apply, Finset.prod_apply, k, Sum.elim_inl, Sum.elim_inr, ite_self]
    congr 2
    exact Subsingleton.elim _ _
  rw [← he]
  exact (Diagram.ofLocal s t k).net ht

/-- Expose a diagram as an open network by feeding a single assignment to both edge ends. -/
private noncomputable def ofDiagram (G : Diagram R a .unit) (e : I ≃ slots a) :
    OpenBitNetwork R I G.V G.E where
  src := G.source
  tgt := G.target
  site i := (G.src.symm (.inl (e i))).1
  tensor v z x := G.weight v (Sum.elim (x ∘ e.symm) z) (Sum.elim Empty.elim z)
  tensor_congr v z z' h := by
    funext x
    apply G.local_weight
    · rintro (i | i) hi
      · rfl
      · exact h i (.inl hi)
    · rintro (i | i) hi
      · exact i.elim
      · exact h i (.inr hi)
  exterior_congr v z x y h := by
    apply G.local_weight
    · rintro (i | i) hi
      · exact h (e.symm i) (by simpa using hi)
      · rfl
    · exact fun _ _ => rfl

/-- Structural realizations of a bit function give trivalent open networks of the same
vertex count. This direction recovers the output of tensor-power compression. -/
private theorem exists_of_net [Field R] {k : Val a → Val .unit → R} {m : ℕ}
    (h : Net R a .unit k m) (e : I ≃ slots a) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R I V E), N.Trivalent ∧ Fintype.card V = m ∧
      ∀ x, N.contraction x = k ((bits a).symm (x ∘ e.symm)) () := by
  classical
  obtain ⟨G, rfl, ht, rfl⟩ := h.diagram
  refine ⟨G.V, G.E, inferInstance, inferInstance, inferInstance, ofDiagram G e, ?_, rfl, ?_⟩
  · intro v
    refine le_trans ?_ (ht v)
    rw [← G.degree, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
    exact (port_count e (fun i => (G.src.symm i).1) (fun i => (G.dst.symm i).1) v).symm.le
  · intro x
    simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply, ofDiagram,
      Diagram.eval, Diagram.vertex, Diagram.weight, Equiv.apply_symm_apply]
    rfl

/-- Transport the full one-step compression estimate of [OpenAI2026MatrixExponentNineFourths,
Theorem 2.1] to named bit networks, with the same exponents, threshold and replication count. -/
theorem hasTensorPowerCompression_of_compresses {K : Type} [Field K] (hc : Compresses K) :
    HasTensorPowerCompression K := by
  intro η hη
  obtain ⟨γ, hγ, step⟩ := hc η hη
  refine ⟨γ, hγ, fun δ hδ => ?_⟩
  filter_upwards [step δ hδ] with n hn
  intro I V E _ _ _ _ N hN lo hi
  let a := word (Nat.card I)
  let e : I ≃ slots a := Fintype.equivOfCardEq (by simp [a, Nat.card_eq_fintype_card])
  have hw : wd a + wd .unit = Nat.card I := by simp [a, wd]
  have hs : Fintype.card V + (wd a + wd .unit) = N.size := by
    rw [hw, size, Nat.card_eq_fintype_card (α := V)]
  obtain ⟨d, m, hd, bound, ⟨v, net, rfl⟩, cost⟩ :=
    hn _ _ _ _ (hN.net_of_slots e) (lo.trans_eq hw.symm) (by rwa [hs])
  let u := ((Equiv.refl (Fin d)).prodCongr e).trans (Diagonal.port a d).symm
  obtain ⟨V', E', _, _, _, M, ht, hv, he⟩ :=
    exists_of_net (net.post (Rewire.unitCopies d)) u
  refine ⟨d, hd, bound, V', E', inferInstance, inferInstance, inferInstance, M, ht, ?_, ?_⟩
  · intro x
    let row (i : Fin d) := (bits a).symm (fun j => x (i, e.symm j))
    have hx : (bits (copies a d)).symm (x ∘ u.symm) = Diagonal.bundle a d row := by
      apply (bits _).injective
      funext j
      simp [Diagonal.bits_bundle, row, u, Prod.map]
    rw [he, hx, ← eq_unitCopies d (Diagonal.bundle .unit d (fun _ => ()))]
    simp [Diagonal.power_bundle, row]
  · have hm : M.size = v + d * Nat.card I := by
      simp [size, Nat.card_eq_fintype_card, hv]
    rw [hm]
    rwa [hs, hw] at cost

end Cslib.Circuits.Frontier.OpenBitNetwork

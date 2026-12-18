/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balog–Szemerédi–Gowers Theorem and Freiman-Homomorphism Extraction

This module establishes quantitative additive-combinatorics tools for finite abelian groups under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Cauchy–Schwarz reduction from three-term additive equations** (`test_to_additive_nat`): any
  triple of maps `F, G, H : A → B` on a finite abelian group `A` satisfies
  `#{(x, y) | F x + G y + H (-(x + y)) = 0} ^ 4 ≤ |A| ^ 5 * E[graph(F)]`, using Mathlib's
  `Finset.addEnergy` on the graph `{(x, F x) | x ∈ A}`.
* **Balog–Szemerédi–Gowers theorem** (`balog_szemeredi_gowers_explicit`, `balog_szemeredi_gowers`):
  any finite subset `Γ` of an abelian group with additive energy at least `ξ |Γ|³` contains a
  subset `Γ' ⊆ Γ` of size at least `(1 / 4) ξ |Γ|` with difference-set doubling
  `|Γ' - Γ'| ≤ 16384 ξ⁻⁴ |Γ'|`.
* **Freiman-homomorphism extraction** (`gowers_freiman_hom_explicit`, `gowers_freiman_hom`): any
  map `φ : (ℤ/2ℤ)^n → (ℤ/4ℤ)^n` whose graph has additive energy at least `ξ (2^n)³` restricts to
  an order-8 Freiman homomorphism on a subset `A ⊆ (ℤ/2ℤ)^n` of size at least
  `2⁻⁹⁰⁰ ξ²⁵⁷ 2^n`.
* **Coset rigidity** (`evenVecSet`, `freiman_hom_zmod2_zmod4_coset`): every order-4 Freiman
  homomorphism from a subset `A ⊆ (ℤ/2ℤ)^n` into `(ℤ/4ℤ)^n` maps `A` into a single coset
  `s + {0, 2}^n`.

## Provenance and Source Mapping

* `balog_szemeredi_gowers_explicit` / `balog_szemeredi_gowers`: quantitative Balog–Szemerédi–Gowers
  theorem with the asymptotic shape of Reiher–Schoen (2024), §1, Theorem 1.1
  (https://link.springer.com/article/10.1007/s00493-024-00092-5, under `K = 1 / ξ` on nonempty
  finite sets; Lean additionally handles the empty set). The explicit constants `1 / 4` and `16384`
  are derived directly in this proof rather than matching sharp published constants.
* `gowers_freiman_hom_explicit` / `gowers_freiman_hom`: documented self-contained extraction step
  combining BSG, Mathlib's Plünnecke–Ruzsa inequality, and linear-algebraic subset-sum hashing to
  produce an order-8 Freiman homomorphism with explicit constant `2⁻⁹⁰⁰` and exponent `257`.

## Main definitions

* `Cslib.evenVecSet`

## Main results

* `Cslib.test_to_additive_nat`
* `Cslib.balog_szemeredi_gowers_explicit`
* `Cslib.balog_szemeredi_gowers`
* `Cslib.gowers_freiman_hom_explicit`
* `Cslib.gowers_freiman_hom`
* `Cslib.freiman_hom_zmod2_zmod4_coset`
-/

public section

namespace Cslib

open Finset
open scoped Pointwise

/-! ### Graph additive energy and `{0, 2}^n ⊆ (ℤ/4ℤ)^n` -/

/-- Ordered-quadruple characterization of the additive energy of the graph of `F`. -/
private theorem addEnergy_graph_eq_card {G H : Type*} [Add G] [Add H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (F : G → H) :
    Finset.addEnergy (Finset.univ.image fun x : G ↦ (x, F x))
      (Finset.univ.image fun x : G ↦ (x, F x)) =
      (Finset.univ.filter fun (((x, y), (u, v)) : (G × G) × (G × G)) ↦
        x + y = u + v ∧ F x + F y = F u + F v).card := by
  rw [Finset.addEnergy_eq_card_filter]
  refine (card_nbij' (fun w ↦ ((w.1.1.1, w.1.2.1), (w.2.1.1, w.2.2.1)))
    (fun q ↦ (((q.1.1, F q.1.1), (q.1.2, F q.1.2)), ((q.2.1, F q.2.1), (q.2.2, F q.2.2))))
    ?_ ?_ ?_ ?_)
  all_goals simp +contextual [Set.MapsTo, Set.LeftInvOn, Prod.ext_iff]

/-- Fiberwise cardinality of a filtered product over its first coordinate. -/
private theorem card_filter_prod_eq_sum_fst {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] :
    (Finset.univ.filter fun t : α × β ↦ p t.1 t.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ p a b).card := by
  simp only [card_filter, Fintype.sum_prod_type]

/-- The subgroup `{0, 2}^n ⊆ (ℤ/4ℤ)^n` of vectors whose coordinates are even modulo `4`. -/
def evenVecSet (n : ℕ) : Set (Fin n → ZMod 4) :=
  {v | ∀ i, v i = 0 ∨ v i = 2}

/-- Coordinatewise characterization of `evenVecSet n`. -/
theorem mem_evenVecSet_iff {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ evenVecSet n ↔ ∀ i, v i = 0 ∨ v i = 2 := by
  rfl

/-- A vector `v : Fin n → ZMod 4` lies in `{0, 2}^n` iff `2 • v = 0`. -/
theorem mem_evenVecSet_iff_two_nsmul_eq_zero {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ evenVecSet n ↔ (2 : ℕ) • v = 0 := by
  rw [mem_evenVecSet_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  change (v i = 0 ∨ v i = 2) ↔ (2 : ℕ) • v i = 0
  rw [two_nsmul]
  have hlt : (v i).val < 4 := (v i).val_lt
  have h0 : v i = 0 ↔ (v i).val = 0 := ZMod.val_eq_zero _ |>.symm
  have h2 : v i = 2 ↔ (v i).val = 2 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h
      apply ZMod.val_injective
      rw [h]; rfl
  have hadd : v i + v i = 0 ↔ ((v i).val + (v i).val) % 4 = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_add]
  rw [h0, h2, hadd]
  omega

/-- Membership in a coset `s + {0, 2}^n` is equivalent to `2 • (v - s) = 0`. -/
theorem mem_vadd_evenVecSet_iff {n : ℕ} {s v : Fin n → ZMod 4} :
    v ∈ s +ᵥ evenVecSet n ↔ (2 : ℕ) • (v - s) = 0 := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    change (2 : ℕ) • (s + L - s) = 0
    rw [add_sub_cancel_left]
    exact mem_evenVecSet_iff_two_nsmul_eq_zero.mp hL
  · intro h
    exact ⟨v - s, mem_evenVecSet_iff_two_nsmul_eq_zero.mpr h, add_sub_cancel s v⟩

/-- Computable decidability of membership in a coset `s + {0, 2}^n ⊆ (ℤ/4ℤ)^n`. -/
instance instDecidableMemVAddEvenVecSet {n : ℕ} (s v : Fin n → ZMod 4) :
    Decidable (v ∈ s +ᵥ evenVecSet n) :=
  decidable_of_iff ((2 : ℕ) • (v - s) = 0) mem_vadd_evenVecSet_iff.symm

/-! ### Three-term additive equations to additive quadruples -/

/-- Pure counting Cauchy–Schwarz reduction for any finite abelian group `A` and abelian group `B`:
`(card {(x, y) | F x + G y + H (-(x + y)) = 0})⁴ ≤ |A|⁵ · E[graph(F)]`. -/
theorem test_to_additive_nat {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [DecidableEq B] (F G H : A → B) :
    ((Finset.univ.filter fun p : A × A ↦ F p.1 + G p.2 + H (-(p.1 + p.2)) = 0).card) ^ 4 ≤
      Fintype.card A ^ 5 *
        Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x)) := by
  let N : ℕ := Fintype.card A
  let M : ℕ := (Finset.univ.filter fun p : A × A ↦ F p.1 + G p.2 + H (-(p.1 + p.2)) = 0).card
  let cnt₁ : A → ℕ := fun y ↦
    (Finset.univ.filter fun x : A ↦ F x + G y + H (-(x + y)) = 0).card
  have hM_sum : M = ∑ y : A, cnt₁ y := by
    rw [← card_filter_prod_eq_sum_fst (fun y x ↦ F x + G y + H (-(x + y)) = 0)]
    exact card_equiv (.prodComm _ _) (by simp)
  have hcs1 : M ^ 2 ≤ N * ∑ y : A, (cnt₁ y) ^ 2 := by
    rw [hM_sum]
    simpa [N, Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := cnt₁)
  have hsq1_le : ∑ y : A, (cnt₁ y) ^ 2 ≤
      ∑ y : A, (Finset.univ.filter fun p : A × A ↦
        F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y))).card := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    dsimp only [cnt₁]
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    grind
  let cnt₂ : A × A → ℕ := fun p ↦
    (Finset.univ.filter fun x : A ↦ F x - F (x + p.1 - p.2) = H p.2 - H p.1).card
  let S₁ : ℕ := ∑ p : A × A, cnt₂ p
  have hcov1 : ∑ y : A, (Finset.univ.filter fun p : A × A ↦
      F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y))).card = S₁ := by
    have hL := card_filter_prod_eq_sum_fst
      (fun (y : A) (p : A × A) ↦ F p.1 - F p.2 = H (-(p.2 + y)) - H (-(p.1 + y)))
    have hR := card_filter_prod_eq_sum_fst
      (fun (p : A × A) (x : A) ↦ F x - F (x + p.1 - p.2) = H p.2 - H p.1)
    dsimp only [S₁, cnt₂]
    rw [← hL, ← hR]
    refine card_nbij' (fun t ↦ ((-(t.2.1 + t.1), -(t.2.2 + t.1)), t.2.1))
      (fun s ↦ (-(s.2 + s.1.1), (s.2, s.2 + s.1.1 - s.1.2))) ?_ ?_ ?_ ?_ <;>
      simp [Set.MapsTo, Set.LeftInvOn]
  have hM2_le : M ^ 2 ≤ N * S₁ := hcs1.trans (Nat.mul_le_mul_left N (hsq1_le.trans_eq hcov1))
  have hcs2 : S₁ ^ 2 ≤ N ^ 2 * ∑ p : A × A, (cnt₂ p) ^ 2 := by
    have hcard : (Finset.univ : Finset (A × A)).card = N ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, sq]
    simpa [S₁, hcard] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := cnt₂)
  have hsq2_le : ∑ p : A × A, (cnt₂ p) ^ 2 ≤
      ∑ p : A × A, (Finset.univ.filter fun q : A × A ↦
        F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2)).card := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    dsimp only [cnt₂]
    rw [sq, ← Finset.card_product]
    refine Finset.card_le_card fun q hq ↦ ?_
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.1.2.trans hq.2.2.symm⟩
  have hcov2 : ∑ p : A × A, (Finset.univ.filter fun q : A × A ↦
      F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2)).card =
      N * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
        (Finset.univ.image fun x : A ↦ (x, F x)) := by
    have hL := card_filter_prod_eq_sum_fst
      (fun (p q : A × A) ↦ F q.1 - F (q.1 + p.1 - p.2) = F q.2 - F (q.2 + p.1 - p.2))
    rw [← hL, addEnergy_graph_eq_card]
    have hR : N * (Finset.univ.filter fun q : (A × A) × (A × A) ↦
        q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ F q.1.1 + F q.1.2 = F q.2.1 + F q.2.2).card =
        ((Finset.univ : Finset A) ×ˢ (Finset.univ.filter fun q : (A × A) × (A × A) ↦
          q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ F q.1.1 + F q.1.2 = F q.2.1 + F q.2.2)).card := by
      rw [Finset.card_product, Finset.card_univ]
    rw [hR]
    refine card_nbij'
      (fun t ↦ (t.1.2, ((t.2.1, t.2.2 + t.1.1 - t.1.2), (t.2.2, t.2.1 + t.1.1 - t.1.2))))
      (fun w ↦ ((w.1 + (w.2.2.2 - w.2.1.1), w.1), (w.2.1.1, w.2.2.1))) ?_ ?_ ?_ ?_
    · simp [Set.MapsTo]; grind
    · rintro ⟨u, ⟨a, b⟩, ⟨c, e⟩⟩ hw
      simp only [coe_product, coe_filter, coe_univ, Set.mem_prod, Set.mem_univ,
        Set.mem_ofPred_eq, mem_univ, true_and] at hw ⊢
      rw [show a + (u + (e - a)) - u = e by abel, show c + (u + (e - a)) - u = b by grind]
      exact sub_eq_sub_iff_add_eq_add.mpr hw.2
    all_goals simp [Set.LeftInvOn, Prod.ext_iff]; grind
  have hS1_sq : S₁ ^ 2 ≤ N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
      (Finset.univ.image fun x : A ↦ (x, F x)) := by
    calc
      S₁ ^ 2 ≤ N ^ 2 * ∑ p : A × A, (cnt₂ p) ^ 2 := hcs2
      _ ≤ N ^ 2 * (N * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
            (Finset.univ.image fun x : A ↦ (x, F x))) :=
          Nat.mul_le_mul_left _ (hsq2_le.trans_eq hcov2)
      _ = N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
            (Finset.univ.image fun x : A ↦ (x, F x)) := by ring
  calc
    M ^ 4 = (M ^ 2) ^ 2 := by ring
    _ ≤ (N * S₁) ^ 2 := Nat.pow_le_pow_left hM2_le 2
    _ = N ^ 2 * S₁ ^ 2 := by ring
    _ ≤ N ^ 2 * (N ^ 3 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x))) := Nat.mul_le_mul_left _ hS1_sq
    _ = N ^ 5 * Finset.addEnergy (Finset.univ.image fun x : A ↦ (x, F x))
          (Finset.univ.image fun x : A ↦ (x, F x)) := by ring

/-! ### Balog–Szemerédi–Gowers theorem -/

section BSG

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Number of representations `d = a - b` with `a, b ∈ Γ`. -/
private def diffRep (Γ : Finset G) (d : G) : ℕ :=
  ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = d).card

/-- The elements `a ∈ Γ` with `a - x ∈ Γ`; it has `diffRep Γ x` elements. -/
private def diffSlice (Γ : Finset G) (x : G) : Finset G :=
  Γ.filter fun a ↦ a - x ∈ Γ

private lemma diffSlice_subset (Γ : Finset G) (x : G) : diffSlice Γ x ⊆ Γ :=
  Finset.filter_subset _ _

private lemma diffSlice_card_eq_diffRep (Γ : Finset G) (x : G) :
    #(diffSlice Γ x) = diffRep Γ x :=
  card_nbij' (fun a ↦ (a, a - x)) Prod.fst (by simp [Set.MapsTo, diffSlice])
    (by rintro ⟨a, b⟩; simp only [diffSlice, coe_filter, mem_product, Set.mem_ofPred_eq]
        rintro ⟨⟨ha, hb⟩, rfl⟩; simp [ha, hb])
    (by simp [Set.LeftInvOn])
    (by rintro ⟨a, b⟩; simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
        rintro ⟨-, rfl⟩; simp)

private lemma diffRep_neg (Γ : Finset G) (d : G) : diffRep Γ (-d) = diffRep Γ d :=
  card_equiv (.prodComm _ _) fun ⟨x, y⟩ ↦ by
    simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk,
      and_comm, ← neg_sub x y, neg_eq_iff_eq_neg]

private lemma sum_diffRep_eq_card_sq (Γ : Finset G) :
    ∑ d ∈ Γ - Γ, diffRep Γ d = #Γ ^ 2 := by
  rw [sq, ← card_product, ← filter_true_of_mem (s := Γ ×ˢ Γ)
    (p := fun p : G × G ↦ p.1 - p.2 ∈ Γ - Γ) (by simp +contextual [sub_mem_sub]),
    ← sum_card_fiberwise_eq_card_filter]
  rfl

private lemma sum_diffRep_sq_eq_addEnergy (Γ : Finset G) :
    ∑ d ∈ Γ - Γ, diffRep Γ d ^ 2 = addEnergy Γ Γ := by
  let S := ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun w ↦ w.1.1 - w.1.2 = w.2.1 - w.2.2
  let σ : (G × G) × (G × G) → (G × G) × (G × G) := fun w ↦ ((w.1.1, w.2.2), (w.2.1, w.1.2))
  calc ∑ d ∈ Γ - Γ, diffRep Γ d ^ 2 = ∑ d ∈ Γ - Γ, #(S.filter fun w ↦ w.1.1 - w.1.2 = d) := by
        refine sum_congr rfl fun d _ ↦ ?_
        rw [diffRep, sq, ← card_product]
        congr 1
        ext
        simp only [S, mem_filter, mem_product]
        grind
    _ = #S := by
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
        simp +contextual [S, sub_mem_sub]
    _ = addEnergy Γ Γ := by
        rw [addEnergy_eq_card_filter]
        refine card_nbij' σ σ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
          simp +contextual [Set.MapsTo, S, σ, sub_eq_sub_iff_add_eq_add]

private lemma sum_bad_pairs_eq (Γ : Finset G) (B : Finset (G × G)) (hB : B ⊆ Γ ×ˢ Γ) :
    ∑ x ∈ Γ - Γ, #((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)) =
      ∑ p ∈ B, diffRep Γ (p.1 - p.2) := by
  have h (x : G) : #((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B)) =
      ∑ p ∈ B, if p ∈ diffSlice Γ x ×ˢ diffSlice Γ x then 1 else 0 := by
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_boole, Nat.cast_id]
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp (hB hp)
  refine card_nbij' (fun x ↦ (p.1 - x, p.2 - x)) (fun q ↦ p.1 - q.1) ?_ ?_ ?_ ?_
  · simp +contextual [Set.MapsTo, diffSlice]
  · rintro ⟨a, b⟩
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, diffSlice]
    rintro ⟨⟨ha, hb⟩, hab⟩
    have : p.2 - (p.1 - a) = b := by grind
    simp [sub_mem_sub hp₁ ha, hp₁, hp₂, ha, hb, this]
  · simp [Set.LeftInvOn]
  · rintro ⟨a, b⟩
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
    rintro ⟨-, hab⟩
    simp only [sub_sub_cancel, Prod.mk.injEq, true_and]
    grind

/-- Final arithmetic of the BSG bound: from `d · (u / 2) (ξ n / 32)² ≤ n⁴`, `u > ξ n / 2` and
`g > u / 2`, deduce `d ≤ 16384 ξ⁻⁴ g`. -/
private lemma bsg_final_algebra {n u g d ξ : ℝ} (hn : 0 < n) (hu : 0 < u) (hξ : 0 < ξ)
    (hu_low : ξ / 2 * n < u) (hg_low : u / 2 < g)
    (hprod : d * (u / 2 * (ξ / 32 * n) ^ 2) ≤ n ^ 4) :
    d ≤ 16384 * ξ⁻¹ ^ 4 * g := by
  have h₁ : d * u * ξ ^ 2 ≤ 2048 * n ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (by positivity : 0 < n ^ 2)
  have h₂ : (ξ * n) ^ 2 < 4 * u ^ 2 := by nlinarith [mul_pos hξ hn]
  have h₃ : d * ξ ^ 4 ≤ 8192 * u :=
    le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ξ)]) hu
  rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- **Balog–Szemerédi–Gowers theorem** with explicit constants: if `Γ ⊆ G` has additive energy at
least `ξ |Γ|³`, then there is `Γ' ⊆ Γ` with `|Γ'| ≥ (1 / 4) ξ |Γ|` and
`|Γ' - Γ'| ≤ 16384 ξ⁻⁴ |Γ'|`. -/
theorem balog_szemeredi_gowers_explicit (Γ : Finset G) {ξ : ℝ} (hξ : 0 < ξ)
    (hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ)) :
    ∃ Γ' ⊆ Γ, (1 / 4 : ℝ) * ξ * (Γ.card : ℝ) ≤ (Γ'.card : ℝ) ∧
      ((Γ' - Γ').card : ℝ) ≤ 16384 * ξ⁻¹ ^ 4 * (Γ'.card : ℝ) := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | hΓ
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  set n : ℝ := (#Γ : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.mpr hΓ.card_pos
  -- `B`: pairs of `Γ` whose difference has fewer than `ξ n / 32` representations.
  let B : Finset (G × G) := (Γ ×ˢ Γ).filter fun p ↦ (diffRep Γ (p.1 - p.2) : ℝ) < ξ / 32 * n
  let bad : G → ℕ := fun x ↦ #((diffSlice Γ x ×ˢ diffSlice Γ x).filter (· ∈ B))
  have hsum_bad : ∑ x ∈ Γ - Γ, (bad x : ℝ) ≤ ξ / 32 * n ^ 3 := by
    have hB : #B ≤ #Γ ^ 2 := by simpa [sq] using card_le_card (filter_subset _ (Γ ×ˢ Γ))
    calc ∑ x ∈ Γ - Γ, (bad x : ℝ) = ∑ p ∈ B, (diffRep Γ (p.1 - p.2) : ℝ) := by
          exact_mod_cast sum_bad_pairs_eq Γ B (filter_subset _ _)
      _ ≤ #B • (ξ / 32 * n) := sum_le_card_nsmul _ _ _ fun p hp ↦ (mem_filter.mp hp).2.le
      _ ≤ ((#Γ ^ 2 : ℕ) : ℝ) * (ξ / 32 * n) := by rw [nsmul_eq_mul]; gcongr
      _ = ξ / 32 * n ^ 3 := by push_cast; ring
  -- Averaging over `x ∈ Γ - Γ`: some slice `U = Γ ∩ (Γ + x)` is large and has few bad pairs.
  obtain ⟨x, -, hx⟩ : ∃ x ∈ Γ - Γ,
      8 * (bad x : ℝ) + ξ / 2 * n * diffRep Γ x < (diffRep Γ x : ℝ) ^ 2 := by
    refine exists_lt_of_sum_lt ?_
    have hsq : ∑ x ∈ Γ - Γ, (diffRep Γ x : ℝ) ^ 2 = addEnergy Γ Γ := by
      exact_mod_cast sum_diffRep_sq_eq_addEnergy Γ
    have hlin : ∑ x ∈ Γ - Γ, (diffRep Γ x : ℝ) = n ^ 2 := by
      rw [hn_def]; exact_mod_cast sum_diffRep_eq_card_sq Γ
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsq, hlin]
    nlinarith [show 0 < ξ * n ^ 3 by positivity]
  rw [← diffSlice_card_eq_diffRep] at hx
  set U := diffSlice Γ x
  have hU_lower : ξ / 2 * n < #U := by
    nlinarith [(bad x).cast_nonneg (α := ℝ), (#U).cast_nonneg (α := ℝ)]
  have hU_pos : 0 < (#U : ℝ) := (by positivity : 0 < ξ / 2 * n).trans hU_lower
  have hU_bad : (bad x : ℝ) < (#U : ℝ) ^ 2 / 8 := by
    nlinarith [show 0 < ξ / 2 * n * #U by positivity]
  -- `Γ'`: elements of `U` in fewer than `|U| / 4` bad pairs within `U`; by Markov,
  -- `|Γ'| > |U| / 2`.
  let badDeg : G → ℕ := fun a ↦ #(U.filter fun c ↦ (a, c) ∈ B)
  let Γ' := U.filter fun a ↦ (badDeg a : ℝ) < #U / 4
  have hΓ'_sub : Γ' ⊆ Γ := (filter_subset _ _).trans (diffSlice_subset Γ x)
  have hΓ'_large : (#U : ℝ) / 2 < #Γ' := by
    have hdeg : ∑ a ∈ U, badDeg a = bad x := by
      simp only [badDeg, bad, card_filter, sum_product]; rfl
    have hmarkov : #(U.filter fun a ↦ ¬ (badDeg a : ℝ) < #U / 4) • ((#U : ℝ) / 4) ≤
        ∑ a ∈ U, (badDeg a : ℝ) :=
      (card_nsmul_le_sum _ _ _ fun a ha ↦ not_lt.mp (mem_filter.mp ha).2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
    have hsplit : (#Γ' : ℝ) + #(U.filter fun a ↦ ¬ (badDeg a : ℝ) < #U / 4) = #U := by
      exact_mod_cast card_filter_add_card_filter_not (s := U) _
    rw [nsmul_eq_mul, ← Nat.cast_sum, hdeg] at hmarkov
    nlinarith
  -- Every `d = a - b ∈ Γ' - Γ'` has at least `(|U| / 2) (ξ n / 32)²` representations
  -- `d = (a - c) + (c - b)` through a common good neighbour `c ∈ U`.
  let Q : G → ℕ := fun d ↦
    #(((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦ (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = d)
  have hQ : ∀ d ∈ Γ' - Γ', #U / 2 * (ξ / 32 * n) ^ 2 ≤ Q d := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    let C := U.filter fun c ↦ (a, c) ∉ B ∧ (b, c) ∉ B
    have hC : (#U : ℝ) / 2 ≤ #C := by
      have hcov : #U ≤ #C + badDeg a + badDeg b :=
        calc #U ≤ #(C ∪ U.filter (fun c ↦ (a, c) ∈ B) ∪ U.filter fun c ↦ (b, c) ∈ B) :=
              card_le_card fun c hc ↦ by simp only [C, mem_union, mem_filter]; tauto
          _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have : (#U : ℝ) ≤ #C + badDeg a + badDeg b := by exact_mod_cast hcov
      linarith [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
    let fiber : G → Finset ((G × G) × (G × G)) := fun c ↦
      ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = a - c) ×ˢ ((Γ ×ˢ Γ).filter fun p ↦ p.1 - p.2 = c - b)
    have hdisj : (C : Set G).PairwiseDisjoint fiber := fun c₁ _ c₂ _ hne ↦
      disjoint_left.mpr fun q h₁ h₂ ↦ hne <| sub_right_injective <|
        (mem_filter.mp (mem_product.mp h₁).1).2.symm.trans (mem_filter.mp (mem_product.mp h₂).1).2
    have hsub : C.biUnion fiber ⊆ ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter fun q ↦
        (q.1.1 - q.1.2) + (q.2.1 - q.2.2) = a - b := by
      simp only [subset_iff, mem_biUnion, mem_product, mem_filter, fiber]
      rintro q ⟨c, -, ⟨hq₁, h₁⟩, hq₂, h₂⟩
      exact ⟨⟨hq₁, hq₂⟩, by rw [h₁, h₂]; abel⟩
    have hgood : ∀ c ∈ C, (ξ / 32 * n) ^ 2 ≤ (#(fiber c) : ℝ) := by
      intro c hc
      obtain ⟨hcU, hac, hbc⟩ := mem_filter.mp hc
      have hcΓ := diffSlice_subset Γ x hcU
      have h₁ : ξ / 32 * n ≤ diffRep Γ (a - c) := by simpa [B, hΓ'_sub ha, hcΓ] using hac
      have h₂ : ξ / 32 * n ≤ diffRep Γ (c - b) := by
        rw [← neg_sub b c, diffRep_neg]; simpa [B, hΓ'_sub hb, hcΓ] using hbc
      rw [card_product, Nat.cast_mul, sq]
      exact mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
    calc #U / 2 * (ξ / 32 * n) ^ 2 ≤ #C • (ξ / 32 * n) ^ 2 := by rw [nsmul_eq_mul]; gcongr
      _ ≤ ∑ c ∈ C, (#(fiber c) : ℝ) := card_nsmul_le_sum _ _ _ hgood
      _ = #(C.biUnion fiber) := by rw [card_biUnion hdisj, Nat.cast_sum]
      _ ≤ Q (a - b) := by exact_mod_cast card_le_card hsub
  have hQ_sum : ∑ d ∈ Γ' - Γ', (Q d : ℝ) ≤ n ^ 4 := by
    have : ∑ d ∈ Γ' - Γ', Q d ≤ #Γ ^ 4 :=
      (sum_card_fiberwise_eq_card_filter _ _ _).trans_le
        ((card_filter_le _ _).trans_eq (by simp only [card_product]; ring))
    rw [hn_def]; exact_mod_cast this
  refine ⟨Γ', hΓ'_sub, by linarith, bsg_final_algebra hn hU_pos hξ hU_lower hΓ'_large ?_⟩
  calc ((Γ' - Γ').card : ℝ) * (#U / 2 * (ξ / 32 * n) ^ 2)
      = #(Γ' - Γ') • (#U / 2 * (ξ / 32 * n) ^ 2) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ d ∈ Γ' - Γ', (Q d : ℝ) := card_nsmul_le_sum _ _ _ hQ
    _ ≤ n ^ 4 := hQ_sum

/-- **Balog–Szemerédi–Gowers theorem**: universal-constant formulation with `ξ⁻⁴` doubling
exponent. -/
theorem balog_szemeredi_gowers :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (Γ : Finset G) (ξ : ℝ),
        0 < ξ → ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) →
        ∃ Γ' ⊆ Γ, c₁ * ξ * (Γ.card : ℝ) ≤ (Γ'.card : ℝ) ∧
          ((Γ' - Γ').card : ℝ) ≤ c₂ * ξ⁻¹ ^ 4 * (Γ'.card : ℝ) :=
  ⟨1 / 4, by positivity, 16384, by positivity, fun Γ _ hξ hE ↦
    balog_szemeredi_gowers_explicit Γ hξ hE⟩

end BSG

/-! ### Plünnecke–Ruzsa sumset bound -/

/-- **Plünnecke–Ruzsa inequality**: if `|Γ - Γ| ≤ C |Γ|` for a nonempty finite subset `Γ` of an
abelian group, then `|m • Γ - r • Γ| ≤ C^(m + r) |Γ|`. -/
private theorem pluennecke_inequality {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Γ : Finset G) (hΓ : Γ.Nonempty) {C : ℝ} (hC : ((Γ - Γ).card : ℝ) ≤ C * (Γ.card : ℝ))
    (m r : ℕ) :
    (((m • Γ - r • Γ).card : ℝ)) ≤ C ^ (m + r) * (Γ.card : ℝ) := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hΓ Γ m r
  have hprR : (((m • Γ - r • Γ).card : ℝ)) ≤
      (((Γ - Γ).card : ℝ) / (Γ.card : ℝ)) ^ (m + r) * (Γ.card : ℝ) := by
    have hq : (((m • Γ - r • Γ).card : ℚ≥0) : ℝ) ≤
        (((((Γ - Γ).card : ℚ≥0) / (Γ.card : ℚ≥0)) ^ (m + r) * (Γ.card : ℚ≥0) : ℚ≥0) : ℝ) := by
      exact_mod_cast hpr
    simpa [NNRat.cast_pow, NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast] using hq
  have hΓ_pos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓ.card_pos
  have hratio : ((Γ - Γ).card : ℝ) / (Γ.card : ℝ) ≤ C := (div_le_iff₀ hΓ_pos).mpr hC
  refine hprR.trans ?_
  gcongr

/-! ### Extraction of an order-8 Freiman homomorphism -/

section Gowers

private lemma nsmul_sub_add_nsmul_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (k : ℕ) {a b : G}
    (ha : a ∈ k • S - k • S) (hb : b ∈ k • S - k • S) :
    a + b ∈ (2 * k) • S - (2 * k) • S := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Finset.mem_sub.mp ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Finset.mem_sub.mp hb
  have heq : (x₁ - y₁) + (x₂ - y₂) = (x₁ + x₂) - (y₁ + y₂) := by abel
  rw [heq]
  have h2k : (2 * k) • S = k • S + k • S := by rw [two_mul, add_nsmul]
  rw [h2k]
  exact Finset.sub_mem_sub (Finset.add_mem_add hx₁ hx₂) (Finset.add_mem_add hy₁ hy₂)

private lemma card_subset_sum_zero_le {n : ℕ} {y : Fin n → ZMod 4} (hy : y ≠ 0) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter fun J ↦ ∑ j ∈ J, y j = 0).card ≤
      2 ^ n := by
  have hex : ∃ k : Fin n, y k ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨k, hk⟩ := hex
  let S : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0
  let toggle : Finset (Fin n) → Finset (Fin n) :=
    fun J ↦ if k ∈ J then J.erase k else insert k J
  have hinv : Function.Involutive toggle := by
    intro J
    by_cases h : k ∈ J
    · simp [toggle, h]
    · simp [toggle, h]
  have hdisj : Disjoint S (S.image toggle) := by
    rw [Finset.disjoint_left]
    intro J hJS hJim
    obtain ⟨J', hJ'S, rfl⟩ := Finset.mem_image.mp hJim
    have hsum1 : ∑ j ∈ J', y j = 0 := (Finset.mem_filter.mp hJ'S).2
    have hsum2 : ∑ j ∈ toggle J', y j = 0 := (Finset.mem_filter.mp hJS).2
    by_cases h : k ∈ J'
    · simp only [toggle, h, ite_true] at hsum2
      have hadd := Finset.add_sum_erase J' y h
      rw [hsum1, hsum2, add_zero] at hadd
      exact hk hadd
    · simp only [toggle, h, ite_false] at hsum2
      rw [Finset.sum_insert h, hsum1, add_zero] at hsum2
      exact hk hsum2
  have hunion : (S ∪ S.image toggle).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinv.injective,
    ← two_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hunion
  exact hunion

private def subsetSumHom {n t : ℕ} (I : Fin t → Finset (Fin n)) :
    (Fin n → ZMod 4) →+ (Fin t → ZMod 4) where
  toFun y i := ∑ j ∈ I i, y j
  map_zero' := by funext i; simp
  map_add' y₁ y₂ := by funext i; simp [Finset.sum_add_distrib]

private lemma exists_separating_linear_map {n : ℕ} (Y : Finset (Fin n → ZMod 4))
    (h0 : (0 : Fin n → ZMod 4) ∈ Y) :
    ∃ I : Fin (Nat.log 2 Y.card + 1) → Finset (Fin n),
      ∀ y ∈ Y, subsetSumHom I y = 0 → y = 0 := by
  classical
  set t : ℕ := Nat.log 2 Y.card + 1
  let Y₀ : Finset (Fin n → ZMod 4) := Y.erase 0
  have hY₀_lt : Y₀.card < 2 ^ t := by
    have h1 : Y₀.card < Y.card := Finset.card_erase_lt_of_mem h0
    have h2 : Y.card < 2 ^ t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y.card
    exact h1.trans h2
  have hsingle : ∀ y ∈ Y₀,
      2 ^ t * ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
        fun I ↦ subsetSumHom I y = 0).card ≤ (2 ^ n) ^ t := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    let good : Finset (Finset (Fin n)) := Finset.univ.filter fun J ↦ ∑ j ∈ J, y j = 0
    have hfilt : (Finset.univ.filter fun I : Fin t → Finset (Fin n) ↦ subsetSumHom I y = 0) =
        Fintype.piFinset fun _ : Fin t ↦ good := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good,
        funext_iff, subsetSumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow]
    exact Nat.pow_le_pow_left (card_subset_sum_zero_le hy0) t
  have hsum_swap : ∑ I : Fin t → Finset (Fin n),
      (Y₀.filter fun y ↦ subsetSumHom I y = 0).card =
      ∑ y ∈ Y₀, ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
        fun I ↦ subsetSumHom I y = 0).card := by
    calc
      ∑ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card
        = ∑ I : Fin t → Finset (Fin n), ∑ y ∈ Y₀, if subsetSumHom I y = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ y ∈ Y₀, ∑ I : Fin t → Finset (Fin n), if subsetSumHom I y = 0 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ Y₀, ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
            fun I ↦ subsetSumHom I y = 0).card := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
  have hsum_lt : ∑ I : Fin t → Finset (Fin n),
      (Y₀.filter fun y ↦ subsetSumHom I y = 0).card < (2 ^ n) ^ t := by
    have hmul : 2 ^ t * ∑ I : Fin t → Finset (Fin n),
        (Y₀.filter fun y ↦ subsetSumHom I y = 0).card < 2 ^ t * (2 ^ n) ^ t := by
      rw [hsum_swap, Finset.mul_sum]
      calc
        ∑ y ∈ Y₀, 2 ^ t * ((Finset.univ : Finset (Fin t → Finset (Fin n))).filter
            fun I ↦ subsetSumHom I y = 0).card
          ≤ ∑ _y ∈ Y₀, (2 ^ n) ^ t := Finset.sum_le_sum hsingle
        _ = Y₀.card * (2 ^ n) ^ t := by rw [Finset.sum_const, smul_eq_mul]
        _ < 2 ^ t * (2 ^ n) ^ t := Nat.mul_lt_mul_of_pos_right hY₀_lt (by positivity)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hcard_univ : (Finset.univ : Finset (Fin t → Finset (Fin n))).card = (2 ^ n) ^ t := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin]
  have hex : ∃ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : (2 ^ n) ^ t ≤ ∑ I : Fin t → Finset (Fin n),
        (Y₀.filter fun y ↦ subsetSumHom I y = 0).card := by
      calc
        (2 ^ n) ^ t = ∑ _I : Fin t → Finset (Fin n), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_univ]
        _ ≤ ∑ I : Fin t → Finset (Fin n), (Y₀.filter fun y ↦ subsetSumHom I y = 0).card :=
          Finset.sum_le_sum fun I _ ↦ Nat.one_le_iff_ne_zero.mpr (hall I)
    omega
  obtain ⟨I, hI⟩ := hex
  refine ⟨I, fun y hy hzero ↦ ?_⟩
  by_contra hy0
  have hmem : y ∈ Y₀.filter fun y ↦ subsetSumHom I y = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, hy⟩, hzero⟩
  exact Finset.notMem_empty y (Finset.card_eq_zero.mp hI ▸ hmem)

private lemma exists_heavy_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (s : Finset α) (g : α → β) :
    ∃ b : β, s.card ≤ Fintype.card β * (s.filter fun p ↦ g p = b).card := by
  have hβ : (0 : ℚ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f := g)
    (b := (s.card : ℚ) / Fintype.card β) (fun _ _ ↦ mem_univ _) univ_nonempty
    (by rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hβ.ne'])
  rw [div_le_iff₀' hβ] at hb
  exact ⟨b, by exact_mod_cast hb⟩

private lemma gowers_size_algebra {ξ twon a : ℝ} (hξ : 0 < ξ)
    (hprod : (1 / 4 : ℝ) * ξ * twon ≤ (4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2) * a) :
    ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon ≤ a := by
  have hC_eval : 4 * ((16384 * ξ⁻¹ ^ 4) ^ 32) ^ 2 = (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have h16384 : (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
    rw [h4, h16384, mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc,
      ← pow_add]
  rw [hC_eval] at hprod
  have hpow_split : (2 : ℝ) ^ 900 = 4 * (2 : ℝ) ^ 898 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_add]
  have hξ_cancel : ξ ^ 257 * ξ⁻¹ ^ 256 = ξ := by
    rw [show (257 : ℕ) = 1 + 256 by decide, pow_add, pow_one, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hξ.ne', one_pow, mul_one]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 898 := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 898 * ξ⁻¹ ^ 256 := by positivity
  have heq : (((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon) * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) =
      (1 / 4 : ℝ) * ξ * twon := by
    rw [hpow_split]
    have hstep : (((1 : ℝ) / (4 * (2 : ℝ) ^ 898)) * ξ ^ 257 * twon) *
        ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) =
        ((1 / 4 : ℝ) * ((2 : ℝ) ^ 898)⁻¹ * (2 : ℝ) ^ 898) * (ξ ^ 257 * ξ⁻¹ ^ 256) * twon := by
      generalize (2 : ℝ) ^ 898 = P
      rw [one_div, mul_inv, ← one_div]
      ring
    rw [hstep, mul_assoc (1 / 4 : ℝ), inv_mul_cancel₀ h2pos.ne', mul_one, hξ_cancel]
  have hmul : (((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * twon) * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) ≤
      a * ((2 : ℝ) ^ 898 * ξ⁻¹ ^ 256) := by
    rw [heq]
    exact hprod.trans_eq (mul_comm _ _)
  exact le_of_mul_le_mul_right hmul hden_pos

/-- **Order-8 Freiman-homomorphism extraction** with explicit constant `2⁻⁹⁰⁰`: if the graph of
`φ : (ℤ/2ℤ)^n → (ℤ/4ℤ)^n` has additive energy at least `ξ (2^n)³` (`ξ > 0`), then there is a
subset `A ⊆ (ℤ/2ℤ)^n` of cardinality at least `2⁻⁹⁰⁰ ξ²⁵⁷ 2^n` on which `φ` is an order-8 Freiman
homomorphism. -/
theorem gowers_freiman_hom_explicit (n : ℕ) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 4))
    {ξ : ℝ} (hξ : 0 < ξ)
    (hQ : ξ * ((2 ^ n : ℕ) : ℝ) ^ 3 ≤
      (Finset.addEnergy (Finset.univ.image fun x ↦ (x, φ x))
        (Finset.univ.image fun x ↦ (x, φ x)) : ℝ)) :
    ∃ A : Finset (Fin n → ZMod 2),
      IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ ∧
      ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * ((2 ^ n : ℕ) : ℝ) ≤ (A.card : ℝ) := by
  classical
  let Γ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 4)) :=
    Finset.univ.image fun x ↦ (x, φ x)
  have hΓ_card : Γ.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ congr_arg Prod.fst h,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) := by
    rw [hΓ_card]
    exact hQ
  obtain ⟨Γ', hΓ'_sub, hΓ'_size, hΓ'_dbl⟩ := balog_szemeredi_gowers_explicit Γ hξ hE
  have hgraph : (↑Γ' : Set _) ⊆ (Set.univ : Set (Fin n → ZMod 2)).graphOn φ := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hΓ'_sub hp)
    exact Set.mem_graphOn.mpr ⟨Set.mem_univ _, rfl⟩
  have hfst_inj := Set.InjOn.mono hgraph (Set.fst_injOn_graph (f := φ))
  have hΓ'_pos : (0 : ℝ) < (Γ'.card : ℝ) := by
    have h2n : (0 : ℝ) < (Γ.card : ℝ) := by rw [hΓ_card]; positivity
    have hlow : 0 < (1 / 4 : ℝ) * ξ * (Γ.card : ℝ) := by positivity
    linarith
  have hΓ'_ne : Γ'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hΓ'_pos)
  have hplu := pluennecke_inequality Γ' hΓ'_ne hΓ'_dbl 16 16
  let C : ℝ := (16384 * ξ⁻¹ ^ 4) ^ 32
  have hC_pos : 0 < C := by positivity
  have hplu' : (((16 • Γ' - 16 • Γ').card : ℝ)) ≤ C * (Γ'.card : ℝ) := by
    simpa [C] using hplu
  let Y : Finset (Fin n → ZMod 4) :=
    Finset.univ.filter fun y ↦ ((0 : Fin n → ZMod 2), y) ∈ 8 • Γ' - 8 • Γ'
  obtain ⟨p₀, hp₀⟩ := hΓ'_ne
  have h0Y : (0 : Fin n → ZMod 4) ∈ Y := by
    have h8 : 8 • p₀ ∈ 8 • Γ' := Finset.nsmul_mem_nsmul hp₀
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (0 : (Fin n → ZMod 2) × (Fin n → ZMod 4)) ∈ _
    simpa only [sub_self] using Finset.sub_mem_sub h8 h8
  have hY_le_C : (Y.card : ℝ) ≤ C := by
    have hinj : (Γ' ×ˢ Y).card ≤ (16 • Γ' - 16 • Γ').card := by
      refine Finset.card_le_card_of_injOn (fun q ↦ (q.1 - p₀) + (0, q.2)) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_product] at hq
        have hp_mem : q.1 - p₀ ∈ 8 • Γ' - 8 • Γ' := by
          have hpad (p) (hp : p ∈ Γ') : p + 7 • p₀ ∈ 8 • Γ' := by
            rw [succ_nsmul']
            exact Finset.add_mem_add hp (Finset.nsmul_mem_nsmul hp₀)
          simpa only [add_sub_add_right_eq_sub] using Finset.sub_mem_sub (hpad _ hq.1) (hpad _ hp₀)
        have hy_mem : (0, q.2) ∈ 8 • Γ' - 8 • Γ' := (Finset.mem_filter.mp hq.2).2
        have h16 := nsmul_sub_add_nsmul_sub Γ' 8 hp_mem hy_mem
        exact Finset.mem_coe.mpr (by simpa using h16)
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
        have hp_eq : q₁.1 = q₂.1 := hfst_inj hq₁.1 hq₂.1 <|
          sub_left_injective (b := p₀.1) (by simpa using congr_arg Prod.fst heq)
        have hsnd : q₁.1.2 - p₀.2 + q₁.2 = q₂.1.2 - p₀.2 + q₂.2 := congr_arg Prod.snd heq
        rw [hp_eq] at hsnd
        exact Prod.ext hp_eq (add_left_cancel hsnd)
    have hprodR : (Γ'.card : ℝ) * (Y.card : ℝ) ≤ C * (Γ'.card : ℝ) := by
      have h1 : (Γ'.card : ℝ) * (Y.card : ℝ) ≤ ((16 • Γ' - 16 • Γ').card : ℝ) := by
        rw [← Nat.cast_mul, ← Finset.card_product]
        exact_mod_cast hinj
      exact h1.trans hplu'
    nlinarith [hΓ'_pos]
  set t : ℕ := Nat.log 2 Y.card + 1
  obtain ⟨I, hI⟩ := exists_separating_linear_map Y h0Y
  have hI' : ∀ y ∈ Y, subsetSumHom (t := t) I y = 0 → y = 0 := hI
  obtain ⟨b, hb'⟩ := exists_heavy_fiber Γ' (fun p ↦ subsetSumHom (t := t) I p.2)
  have hcard_beta : Fintype.card (Fin t → ZMod 4) = 4 ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hb : Γ'.card ≤ 4 ^ t * (Γ'.filter fun p ↦ subsetSumHom (t := t) I p.2 = b).card := by
    simpa only [hcard_beta] using hb'
  let Γ'b : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 4)) :=
    Γ'.filter fun p ↦ subsetSumHom (t := t) I p.2 = b
  let A : Finset (Fin n → ZMod 2) := Γ'b.image Prod.fst
  have hA_card : A.card = Γ'b.card := Finset.card_image_of_injOn <|
    Set.InjOn.mono (Finset.filter_subset _ Γ') hfst_inj
  have h2t_le : (2 ^ t : ℝ) ≤ 2 * C := by
    have hY_ne : Y.card ≠ 0 := (Finset.card_pos.mpr ⟨0, h0Y⟩).ne'
    have hpow : 2 ^ Nat.log 2 Y.card ≤ Y.card := Nat.pow_log_le_self 2 hY_ne
    have hpowR : (2 : ℝ) ^ Nat.log 2 Y.card ≤ (Y.card : ℝ) := by exact_mod_cast hpow
    calc
      (2 ^ t : ℝ) = 2 * (2 : ℝ) ^ Nat.log 2 Y.card := by rw [pow_succ, mul_comm]
      _ ≤ 2 * (Y.card : ℝ) := mul_le_mul_of_nonneg_left hpowR (by norm_num)
      _ ≤ 2 * C := by gcongr
  have h4t_le : ((4 ^ t : ℕ) : ℝ) ≤ 4 * C ^ 2 := by
    have h4eq : ((4 ^ t : ℕ) : ℝ) = ((2 : ℝ) ^ t) ^ 2 := by
      push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4eq]
    have hsq : ((2 : ℝ) ^ t) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) h2t_le 2
    linarith
  have hA_size : ((1 : ℝ) / (2 : ℝ) ^ 900) * ξ ^ 257 * ((2 ^ n : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    have hbR : (Γ'.card : ℝ) ≤ ((4 ^ t : ℕ) : ℝ) * (A.card : ℝ) := by
      rw [hA_card]
      exact_mod_cast hb
    have hΓ'R : (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (Γ'.card : ℝ) := by
      simpa [hΓ_card] using hΓ'_size
    have hprod : (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (4 * C ^ 2) * (A.card : ℝ) := by
      calc
        (1 / 4 : ℝ) * ξ * ((2 ^ n : ℕ) : ℝ) ≤ (Γ'.card : ℝ) := hΓ'R
        _ ≤ ((4 ^ t : ℕ) : ℝ) * (A.card : ℝ) := hbR
        _ ≤ (4 * C ^ 2) * (A.card : ℝ) := by gcongr
    exact gowers_size_algebra hξ hprod
  have hA_mem : ∀ u ∈ A, (u, φ u) ∈ Γ' ∧ subsetSumHom (t := t) I (φ u) = b := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hpΓ, hpb⟩ := Finset.mem_filter.mp hp
    have hφ := (Set.mem_graphOn.mp (hgraph hpΓ)).2
    simpa only [hφ, Prod.mk.eta] using And.intro hpΓ hpb
  have hFreiman : IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ := by
    refine ⟨Set.mapsTo_univ _ _, ?_⟩
    intro s r hsA hrA hs hr hsum
    have hgraph_sum (m : Multiset (Fin n → ZMod 2)) (hm : ∀ u ∈ m, u ∈ A) (hcard : m.card = 8) :
        (m.sum, (m.map φ).sum) ∈ 8 • Γ' := by
      have hpair := Set.multiset_sum_mem_multiset_sum m (fun _ ↦ (↑Γ' : Set _))
        (fun u ↦ (u, φ u)) fun u hu ↦ (hA_mem u (hm u hu)).1
      have hsum_pair : (m.map fun u ↦ (u, φ u)).sum = (m.sum, (m.map φ).sum) := by
        simpa only [id_eq, Multiset.map_id'] using
          m.sum_hom₂ Prod.mk (fun _ _ _ _ ↦ rfl) rfl id φ
      simpa only [Multiset.map_const', Multiset.sum_replicate, hcard,
        ← Finset.coe_nsmul, Finset.mem_coe, hsum_pair] using hpair
    have hdiff : (s.map φ).sum - (r.map φ).sum ∈ Y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [Prod.mk_sub_mk, hsum, sub_self] using
        Finset.sub_mem_sub (hgraph_sum s hsA hs) (hgraph_sum r hrA hr)
    have hmap_sum (m : Multiset (Fin n → ZMod 2)) (hm : ∀ u ∈ m, u ∈ A) (hcard : m.card = 8) :
        subsetSumHom (t := t) I (m.map φ).sum = 8 • b := by
      rw [map_multiset_sum, Multiset.map_map]
      have hconst : m.map (subsetSumHom (t := t) I ∘ φ) = m.map (fun _ ↦ b) :=
        Multiset.map_congr rfl fun u hu ↦ (hA_mem u (hm u hu)).2
      rw [hconst, Multiset.map_const', hcard, Multiset.sum_replicate]
    exact sub_eq_zero.mp (hI' _ hdiff (by
      rw [map_sub, hmap_sum s hsA hs, hmap_sum r hrA hr, sub_self]))
  exact ⟨A, hFreiman, hA_size⟩

/-- **Order-8 Freiman-homomorphism extraction**: universal-constant formulation. -/
theorem gowers_freiman_hom :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 4)) (ξ : ℝ),
        0 < ξ →
        ξ * (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 3 ≤
          (Finset.addEnergy (Finset.univ.image fun x ↦ (x, φ x))
            (Finset.univ.image fun x ↦ (x, φ x)) : ℝ) →
        ∃ A : Finset (Fin n → ZMod 2),
          IsAddFreimanHom 8 (A : Set (Fin n → ZMod 2)) Set.univ φ ∧
          c * ξ ^ 257 * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤ (A.card : ℝ) := by
  refine ⟨(1 : ℝ) / (2 : ℝ) ^ 900, by positivity, fun n φ ξ hξ hQ ↦ ?_⟩
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hcard] at hQ ⊢
  exact gowers_freiman_hom_explicit n φ hξ hQ

end Gowers

/-! ### Coset rigidity of order-4 Freiman homomorphisms -/

/-- Any order-4 Freiman homomorphism `φ : A → (ℤ/4ℤ)^n` on `A ⊆ (ℤ/2ℤ)^n` takes values inside a
single coset `s + {0, 2}^n`. -/
theorem freiman_hom_zmod2_zmod4_coset {n : ℕ} {A : Set (Fin n → ZMod 2)}
    {φ : (Fin n → ZMod 2) → (Fin n → ZMod 4)}
    (hφ : IsAddFreimanHom 4 A Set.univ φ) :
    ∃ s : Fin n → ZMod 4, ∀ x ∈ A, φ x ∈ s +ᵥ evenVecSet n := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun _ hx ↦ False.elim hx⟩
  refine ⟨φ a, fun x hx ↦ ?_⟩
  let u : Multiset (Fin n → ZMod 2) := x ::ₘ x ::ₘ a ::ₘ a ::ₘ 0
  let v : Multiset (Fin n → ZMod 2) := a ::ₘ a ::ₘ a ::ₘ a ::ₘ 0
  have huA : ∀ z ∈ u, z ∈ A := by
    intro z hz
    simp only [u, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hvA : ∀ z ∈ v, z ∈ A := by
    intro z hz
    simp only [v, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact ha
  have hu_card : u.card = 4 := by simp [u]
  have hv_card : v.card = 4 := by simp [v]
  have hsum_eq : u.sum = v.sum := by
    funext i
    simp only [u, v, Multiset.sum_cons, Multiset.sum_zero, add_zero, Pi.add_apply]
    have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by
      apply ZMod.val_injective
      have hlt := z.val_lt
      rw [ZMod.val_add, ZMod.val_zero]
      omega
    rw [← add_assoc, h2, zero_add, h2, ← add_assoc, h2, zero_add]
  have hmap := hφ.map_sum_eq_map_sum huA hvA hu_card hv_card hsum_eq
  simp only [u, v, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, add_zero] at hmap
  have h2 : (2 : ℕ) • (φ x - φ a) = 0 := by
    funext i
    have hi := congr_fun hmap i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, two_nsmul] at hi ⊢
    have hcancel : φ x i + φ x i = φ a i + φ a i := by
      have h1 : (φ x i + φ x i) + (φ a i + φ a i) = (φ a i + φ a i) + (φ a i + φ a i) := by
        simpa [add_assoc] using hi
      exact add_right_cancel h1
    calc
      (φ x i - φ a i) + (φ x i - φ a i) = (φ x i + φ x i) - (φ a i + φ a i) := by abel
      _ = 0 := by rw [hcancel, sub_self]
  have heven : φ x - φ a ∈ evenVecSet n := mem_evenVecSet_iff_two_nsmul_eq_zero.mpr h2
  exact ⟨φ x - φ a, heven, add_sub_cancel (φ a) (φ x)⟩

end Cslib

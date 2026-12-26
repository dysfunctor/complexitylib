/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.BitString.ZModSpace

/-!
# Bit-Vector XOR Bridge and `𝔽₂` Affine-Subspace Characterizations

Connects integer XOR arithmetic on indices `< 2 ^ n` with vector addition over `BitString n`
(viewed as an `𝔽₂`-vector space via `Bool`), and establishes the `𝔽₂` subspace and affine-subspace
lemmas shared by the coset-doubling Word-RAM decider (`AffineDecider`), the Walsh–Hadamard
characterization (`LinearJuntaCharacterization`), and the constructive `levinKt` upper bounds
(`ComplexityAndKt`).

## Main definitions

* `Cslib.MCSP.PermOBDDAndAffineSubspace.decodeBit`: decodes `u : ℕ` into its `n`-bit vector
  `fun i => u.testBit i.val`.

## Main results

* `Cslib.MCSP.PermOBDDAndAffineSubspace.decodeBit_xor`: bitwise XOR corresponds to `BitString`
  addition (`+`).
* `Cslib.MCSP.PermOBDDAndAffineSubspace.finrank_sup_span_singleton_of_notMem`: adjoining a vector
  outside `V` increases `finrank Bool` by `1`.
* `Cslib.MCSP.PermOBDDAndAffineSubspace.affineSubspace_carrier_iff`: characterizes membership in
  `AffineSubspaceMCSP` once the `true` set is identified with a coset `v₀ + V`.

## Implementation notes

This module is purely algebraic/combinatorial and imports no Word-RAM machinery, allowing
`LinearJuntaCharacterization` and `ComplexityAndKt` to reuse `decodeBit` and `decodeBit_xor`
without depending on `AffineDecider`.
-/

public section

namespace Cslib.MCSP.PermOBDDAndAffineSubspace

open Cslib.Circuits.Boolean Cslib.BitString

section DecodeBit

variable {n : ℕ}

/-- Decode a natural number `u` into its `n`-bit vector `(u.testBit i)`. -/
@[expose] def decodeBit (n u : ℕ) : BitString n :=
  fun i => u.testBit i.val

theorem decodeBit_equivFin (a : BitString n) :
    decodeBit n (BitString.equivFin n a : ℕ) = a := by
  funext i
  exact BitString.testBit_equivFin a i

theorem decodeBit_xor {u v : ℕ} :
    decodeBit n (u ^^^ v) = decodeBit n u + decodeBit n v := by
  funext i
  simp [decodeBit, Nat.testBit_xor, Pi.add_apply, Bool.add_eq_xor]

theorem decodeBit_injective {u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (h : decodeBit n u = decodeBit n v) : u = v := by
  rw [← BitString.val_equivFin_testBit hu, ← BitString.val_equivFin_testBit hv]
  exact congrArg (fun a => (BitString.equivFin n a : ℕ)) h

theorem function_decodeBit (x : MCSP.Instance) {u : ℕ} (hu : u < 2 ^ x.arity) :
    x.function (decodeBit x.arity u) = x.table ⟨u, hu⟩ := by
  simp only [MCSP.Instance.function, MCSP.truthTable_symm_apply]
  congr 1
  exact Fin.ext (BitString.val_equivFin_testBit hu)

end DecodeBit

/-! ### Affine-subspace and `𝔽₂`-subspace characterizations -/

theorem not_mem_affineSubspaceMCSP_of_empty (x : MCSP.Instance)
    (h : ∀ j (hj : j < 2 ^ x.arity), x.table ⟨j, hj⟩ = false) :
    x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, ⟨a, ha⟩, _, hiff⟩
  have hu := (BitString.equivFin x.arity a).isLt
  have h1 : x.function a = true := (hiff a).mpr ha
  rw [← decodeBit_equivFin a, function_decodeBit x hu, h _ hu] at h1
  exact Bool.noConfusion h1

theorem not_mem_affineSubspaceMCSP_of_three_point_fail (x : MCSP.Instance)
    {a b c : BitString x.arity}
    (ha : x.function a = true) (hb : x.function b = true) (hc : x.function c = true)
    (habc : x.function (a + b + c) = false) : x ∉ AffineSubspaceMCSP := by
  rintro ⟨A, _, _, hiff⟩
  have hmem := AffineSubspace.vadd_mem_of_mem_direction
    (AffineSubspace.vsub_mem_direction ((hiff a).mp ha) ((hiff b).mp hb)) ((hiff c).mp hc)
  rw [vsub_eq_sub, BitString.sub_eq_add, vadd_eq_add] at hmem
  exact Bool.noConfusion (((hiff _).mpr hmem).symm.trans habc)

section SubspaceRank

variable {n : ℕ} (V : Submodule Bool (BitString n))

theorem mem_sup_span_singleton_bool (δ v : BitString n) :
    v ∈ V ⊔ Submodule.span Bool {δ} ↔ v ∈ V ∨ v + δ ∈ V := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, _, hw, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    cases c
    · exact Or.inl (by simpa only [← Bool.zero_eq_false, zero_smul, add_zero] using hu)
    · exact Or.inr (by simpa only [← Bool.one_eq_true, one_smul, add_assoc,
        BitString.add_self, add_zero] using hu)
  · rintro (hv | hvd)
    · exact ⟨v, hv, 0, Submodule.zero_mem _, add_zero v⟩
    · exact ⟨v + δ, hvd, δ, Submodule.subset_span (Set.mem_singleton δ),
        by rw [add_assoc, BitString.add_self, add_zero]⟩

theorem finrank_sup_span_singleton_of_notMem {δ : BitString n} (hδ : δ ∉ V) :
    Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) = Module.finrank Bool V + 1 := by
  have hmod := BitString.finrank_sup_add_finrank_inf_bool V (Submodule.span Bool {δ})
  have hinf : V ⊓ Submodule.span Bool {δ} = ⊥ := eq_bot_iff.mpr fun y ⟨hyV, hyS⟩ => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyS
    cases c
    · simpa only [← Bool.zero_eq_false, zero_smul] using Submodule.zero_mem _
    · change (1 : Bool) • δ ∈ V at hyV
      exact absurd (one_smul Bool δ ▸ hyV) hδ
  have hspan1 : Module.finrank Bool (Submodule.span Bool {δ}) = 1 := by
    rw [← BitString.finrank_submoduleZModIso, BitString.submoduleZModIso_span, Set.image_singleton]
    exact finrank_span_singleton fun h0 =>
      hδ (((BitString.toZModSpace (Fin n)).injective (h0.trans (map_zero _).symm)) ▸ V.zero_mem)
  change Module.finrank Bool ↥(V ⊔ Submodule.span Bool {δ}) +
      Module.finrank Bool ↥(V ⊓ Submodule.span Bool {δ}) =
      Module.finrank Bool V + Module.finrank Bool (Submodule.span Bool {δ}) at hmod
  rw [hinf, finrank_bot, hspan1, add_zero] at hmod
  exact hmod

theorem finrank_le_arity_bool : Module.finrank Bool V ≤ n := by
  have h := BitString.finrank_orthogonal_add_finrank_bool V
  change Module.finrank Bool (BitString.orthogonal V) + Module.finrank Bool V =
    Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  omega

theorem two_mul_two_pow_finrank_le_of_notMem {δ : BitString n} (hδ : δ ∉ V) :
    2 * 2 ^ Module.finrank Bool V ≤ 2 ^ n := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right Nat.two_pos
    (finrank_sup_span_singleton_of_notMem V hδ ▸ finrank_le_arity_bool _)

end SubspaceRank

theorem affineSubspace_carrier_iff (x : MCSP.Instance) (v₀ : BitString x.arity)
    (V : Submodule Bool (BitString x.arity))
    (hcar : ∀ a : BitString x.arity, x.function a = true ↔ a + v₀ ∈ V) :
    x ∈ AffineSubspaceMCSP ↔ x.arity - Module.finrank Bool V ≤ x.threshold := by
  let A : AffineSubspace Bool (BitString x.arity) := AffineSubspace.mk' v₀ V
  have hAmem (a : BitString x.arity) : x.function a = true ↔ a ∈ A := by
    rw [hcar a, AffineSubspace.mem_mk', vsub_eq_sub, BitString.sub_eq_add]
  refine ⟨fun ⟨A', _, hcod, hA'iff⟩ => ?_, fun hcod =>
    ⟨A, ⟨v₀, AffineSubspace.self_mem_mk' v₀ V⟩, AffineSubspace.direction_mk' v₀ V ▸ hcod, hAmem⟩⟩
  have hEq : A' = A := SetLike.ext fun a => (hA'iff a).symm.trans (hAmem a)
  rwa [hEq, AffineSubspace.direction_mk'] at hcod

end Cslib.MCSP.PermOBDDAndAffineSubspace

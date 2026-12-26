/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.FreeAlg

/-!
# `X`-Fixing Automorphisms `FreeAut` and Operational Semantics `progAut`

Defines the group of `X`-fixing `K`-algebra automorphisms of `FreeAlg K m` and links it to
register-program execution:
- `FreeAut`: `X`-fixing automorphisms with identity, inverse, composition, conjugation, and
  list product (`FreeAut.id`, `FreeAut.symm`, `FreeAut.comp`, `FreeAut.conj`, `FreeAut.listProd`).
- `sigmaAut`, `outAut`, `IsPureTauAut`, `IsUnipotentAut`: linear call shifts, the clean-output
  automorphism, pure-`τ` automorphisms, and unipotent automorphisms with group closure
  (`isUnipotentAut_id`, `isUnipotentAut_symm`, `isUnipotentAut_comp`) and augmentation-shift
  bounds (`unipotentAut_word_sub_inAugPow`, `unipotentAut_sub_inAugPow`, `outAut_modAugEq_self`).
- `shearAut`, `instrAut`, `progAut`: instruction and program automorphisms with a full public
  equational API (`progAut_nil`, `progAut_cons_call`, `progAut_cons_shear`,
  `progAut_cons_shear_apply`, `progAut_append`) and the universal evaluation bridge
  (`evalProgInAlg_apply_eq`, `evalProgFree_eq_progAut`, `cleanlyComputesPowFree_iff_inAlg`).
-/

public section

noncomputable section
universe u

namespace Cslib.Catalytic.NoncommPowering

section FreeAutAndProgSemantics
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. `X`-Fixing Automorphisms `FreeAut` -/

/-- `X`-fixing `K`-algebra automorphism of `FreeAlg K m`, with left-to-right composition `comp`. -/
structure FreeAut (K : Type*) [CommRing K] (m : ℕ) where
  /-- Forward `K`-algebra endomorphism. -/
  hom : FreeAlg K m →ₐ[K] FreeAlg K m
  /-- Inverse `K`-algebra endomorphism. -/
  inv : FreeAlg K m →ₐ[K] FreeAlg K m
  hom_inv : hom.comp inv = AlgHom.id K (FreeAlg K m)
  inv_hom : inv.comp hom = AlgHom.id K (FreeAlg K m)
  hom_X : hom (genX K m) = genX K m

namespace FreeAut

@[ext] lemma ext {U V : FreeAut K m} (h : U.hom = V.hom) : U = V := by
  rcases U with ⟨hom, inv₁, hi₁, _, _⟩
  rcases V with ⟨_, inv₂, _, ih₂, _⟩
  cases h
  congr 1
  rw [← AlgHom.id_comp inv₁, ← ih₂, AlgHom.comp_assoc, hi₁, AlgHom.comp_id]

@[simp] lemma hom_inv_apply (U : FreeAut K m) (z : FreeAlg K m) : U.hom (U.inv z) = z :=
  DFunLike.congr_fun U.hom_inv z

@[simp] lemma inv_hom_apply (U : FreeAut K m) (z : FreeAlg K m) : U.inv (U.hom z) = z :=
  DFunLike.congr_fun U.inv_hom z

@[simp] lemma apply_hom_X (U : FreeAut K m) : U.hom (genX K m) = genX K m := U.hom_X

@[simp] lemma inv_X (U : FreeAut K m) : U.inv (genX K m) = genX K m := by
  calc U.inv (genX K m) = U.inv (U.hom (genX K m)) := by rw [U.hom_X]
    _ = genX K m := U.inv_hom_apply _

/-- Identity automorphism on `FreeAlg K m`. -/
@[expose] def id : FreeAut K m where
  hom := AlgHom.id K (FreeAlg K m)
  inv := AlgHom.id K (FreeAlg K m)
  hom_inv := rfl
  inv_hom := rfl
  hom_X := rfl

@[simp] lemma id_hom_apply (z : FreeAlg K m) : (FreeAut.id : FreeAut K m).hom z = z := rfl
@[simp] lemma id_inv_apply (z : FreeAlg K m) : (FreeAut.id : FreeAut K m).inv z = z := rfl

/-- Inverse automorphism `U⁻¹`. -/
@[expose] def symm (U : FreeAut K m) : FreeAut K m where
  hom := U.inv
  inv := U.hom
  hom_inv := U.inv_hom
  inv_hom := U.hom_inv
  hom_X := U.inv_X

@[simp] lemma symm_hom (U : FreeAut K m) : U.symm.hom = U.inv := rfl
@[simp] lemma symm_inv (U : FreeAut K m) : U.symm.inv = U.hom := rfl
@[simp] lemma symm_id : (FreeAut.id : FreeAut K m).symm = FreeAut.id := rfl
@[simp] lemma symm_symm (U : FreeAut K m) : U.symm.symm = U := rfl

/-- Composition `(U.comp V).hom = U.hom.comp V.hom` (`U ∘ V`). -/
@[expose] def comp (U V : FreeAut K m) : FreeAut K m where
  hom := U.hom.comp V.hom
  inv := V.inv.comp U.inv
  hom_inv := by
    rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc V.hom, V.hom_inv, AlgHom.id_comp, U.hom_inv]
  inv_hom := by
    rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc U.inv, U.inv_hom, AlgHom.id_comp, V.inv_hom]
  hom_X := by simp [V.hom_X, U.hom_X]

@[simp] lemma comp_assoc (A B C : FreeAut K m) : (A.comp B).comp C = A.comp (B.comp C) := rfl
@[simp] lemma id_comp (A : FreeAut K m) : (FreeAut.id (K := K) (m := m)).comp A = A :=
  FreeAut.ext rfl
@[simp] lemma comp_id (A : FreeAut K m) : A.comp (FreeAut.id (K := K) (m := m)) = A :=
  FreeAut.ext rfl
@[simp] lemma comp_symm (A : FreeAut K m) : A.comp A.symm = FreeAut.id :=
  FreeAut.ext A.hom_inv
@[simp] lemma symm_comp (A : FreeAut K m) : A.symm.comp A = FreeAut.id :=
  FreeAut.ext A.inv_hom
@[simp] lemma symm_comp_distrib (A B : FreeAut K m) : (A.comp B).symm = B.symm.comp A.symm := rfl

/-- Conjugation `S ∘ U ∘ S⁻¹`. -/
@[expose] def conj (S U : FreeAut K m) : FreeAut K m := (S.comp U).comp S.symm

lemma conj_comp (A B U : FreeAut K m) :
    FreeAut.conj (A.comp B) U = FreeAut.conj A (FreeAut.conj B U) :=
  FreeAut.ext rfl

lemma conj_comp_self (S U : FreeAut K m) :
    (FreeAut.conj S U).comp S = S.comp U := by
  rw [FreeAut.conj, FreeAut.comp_assoc, FreeAut.symm_comp, FreeAut.comp_id]

/-- Left-to-right composition of a list of automorphisms. -/
@[expose] def listProd : List (FreeAut K m) → FreeAut K m
  | [] => FreeAut.id
  | U :: rest => U.comp (listProd rest)

@[simp] lemma listProd_nil : listProd ([] : List (FreeAut K m)) = FreeAut.id := rfl
@[simp] lemma listProd_cons (U : FreeAut K m) (rest : List (FreeAut K m)) :
    listProd (U :: rest) = U.comp (listProd rest) := rfl
@[simp] lemma listProd_append (xs ys : List (FreeAut K m)) :
    listProd (xs ++ ys) = (listProd xs).comp (listProd ys) := by
  induction xs with
  | nil => simp
  | cons U rest ih => simp [ih]

end FreeAut

/-! ### 2. `sigmaAut`, `outAut`, `IsPureTauAut`, and `IsUnipotentAut` -/

/-- Linear substitution automorphism `Σ_φ` (`Definition 2.0`): `X ↦ X`, `τ_j ↦ τ_j + φ(j) X`. -/
@[expose] def sigmaAut (φ : Fin (m + 1) → K) : FreeAut K m where
  hom := mkEndo fun j => genTau K j + φ j • genX K m
  inv := mkEndo fun j => genTau K j + (-φ j) • genX K m
  hom_inv := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    simp [add_assoc]
  inv_hom := by
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    simp [add_assoc]
  hom_X := by simp

@[simp] lemma sigmaAut_zero : sigmaAut (0 : Fin (m + 1) → K) = FreeAut.id :=
  FreeAut.ext <| freeAlg_algHom_ext (by simp [sigmaAut]) fun _ => by simp [sigmaAut]

@[simp] lemma sigmaAut_comp (φ ψ : Fin (m + 1) → K) :
    (sigmaAut φ).comp (sigmaAut ψ) = sigmaAut (φ + ψ) :=
  FreeAut.ext <| freeAlg_algHom_ext (by simp [FreeAut.comp, sigmaAut]) fun _ => by
    simp [FreeAut.comp, sigmaAut, add_smul, add_assoc]

@[simp] lemma sigmaAut_symm (φ : Fin (m + 1) → K) : (sigmaAut φ).symm = sigmaAut (-φ) :=
  FreeAut.ext <| freeAlg_algHom_ext (by simp [FreeAut.symm, sigmaAut]) fun _ => by
    simp [FreeAut.symm, sigmaAut]

lemma sigmaAut_hom_comp_neg_self (ψ : Fin (m + 1) → K) :
    (sigmaAut (-ψ)).hom.comp (sigmaAut ψ).hom = AlgHom.id K (FreeAlg K m) := by
  have h := congrArg FreeAut.hom (sigmaAut_comp (-ψ) ψ)
  rw [neg_add_cancel, sigmaAut_zero] at h
  exact h

lemma sigmaAut_inAugPow_one (φ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    InAugPow 1 ((sigmaAut φ).hom (genTau K j)) := by
  simp only [sigmaAut, mkEndo_genTau]
  exact inAugPow_add (inAugPow_genTau j) (inAugPow_smul (φ j) inAugPow_genX)

lemma killXHom_comp_sigmaAut (φ : Fin (m + 1) → K) :
    (killXHom (K := K) (m := m)).comp (sigmaAut φ).hom = killXHom :=
  freeAlg_algHom_ext (by simp [sigmaAut]) (fun j => by simp [sigmaAut])

/-- Clean-output automorphism `Σ_out` (`X ↦ X`, `τ_0 ↦ τ_0 + X^k`, `τ_{j+1} ↦ τ_{j+1}`). -/
@[expose] def outAut (k : ℕ) : FreeAut K m where
  hom := mkEndo (Function.update (genTau K) 0 (genTau K 0 + (genX K m) ^ k))
  inv := mkEndo (Function.update (genTau K) 0 (genTau K 0 - (genX K m) ^ k))
  hom_inv := freeAlg_algHom_ext (by simp) fun j => by
    by_cases hj : j = 0 <;> simp [hj]
  inv_hom := freeAlg_algHom_ext (by simp) fun j => by
    by_cases hj : j = 0 <;> simp [hj]
  hom_X := by simp

@[simp] lemma outAut_hom_genTau_zero (k : ℕ) :
    (outAut (K := K) (m := m) k).hom (genTau K 0) = genTau K 0 + (genX K m) ^ k := by
  simp [outAut]

@[simp] lemma outAut_hom_genTau_of_ne (k : ℕ) {j : Fin (m + 1)} (hj : j ≠ 0) :
    (outAut (K := K) (m := m) k).hom (genTau K j) = genTau K j := by
  simp [outAut, Function.update_of_ne hj]

lemma killXHom_comp_outAut {k : ℕ} (hk : 1 ≤ k) :
    (killXHom (K := K) (m := m)).comp (outAut (K := K) (m := m) k).hom = killXHom :=
  freeAlg_algHom_ext (by simp [outAut]) fun j => by
    by_cases hj : j = 0 <;> simp [outAut, hj, zero_pow (by omega : k ≠ 0)]

/-- Key identity in `Theorem 34.1(2)–(3)`: `Σ_out(u) ≡ u (mod 𝔪^{k+1})` for `u ∈ 𝔪^2`, `k ≥ 2`. -/
lemma outAut_modAugEq_self {k : ℕ} (hk : 2 ≤ k) {u : FreeAlg K m} (hu : InAugPow 2 u) :
    ModAugEq (k + 1) ((outAut (K := K) (m := m) k).hom u) u :=
  inAugPow_mono (by omega) <| algHom_sub_inAugPow (Φ := (outAut (K := K) (m := m) k).hom)
    (d := k - 1) (by simpa [sub_self] using inAugPow_zero_elem (k - 1 + 1))
    (fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · simpa using inAugPow_mono (by omega) (pow_genX_inAugPow k)
      · simpa [hj, sub_self] using inAugPow_zero_elem (k - 1 + 1))
    hu

/-- Pure-`τ` automorphism (`B_e`, `S_r`, `G_r'`, `L_r`, `G̃_r`). -/
@[expose] def IsPureTauAut (S : FreeAut K m) : Prop :=
  (∀ j, IsPureTau (S.hom (genTau K j))) ∧ (∀ j, IsPureTau (S.inv (genTau K j)))

/-- Unipotent pure-`τ` automorphism (`Definition 2.0`): `G̃(X) = X`, `G̃(𝒜) = 𝒜`,
    and `G̃(τ_j) - τ_j ∈ 𝔪_τ^2`. -/
@[expose] def IsUnipotentAut (G : FreeAut K m) : Prop :=
  IsPureTauAut G ∧ (∀ j : Fin (m + 1), InAugPow 2 (G.hom (genTau K j) - genTau K j))

lemma isPureTauAut_id : IsPureTauAut (FreeAut.id (K := K) (m := m)) :=
  ⟨isPureTau_genTau, isPureTau_genTau⟩

lemma isPureTauAut_comp {A B : FreeAut K m} (hA : IsPureTauAut A) (hB : IsPureTauAut B) :
    IsPureTauAut (A.comp B) :=
  ⟨fun j => algHom_preserves_isPureTau hA.1 (hB.1 j),
   fun j => algHom_preserves_isPureTau hB.2 (hA.2 j)⟩

lemma isPureTauAut_symm {A : FreeAut K m} (hA : IsPureTauAut A) : IsPureTauAut A.symm :=
  ⟨hA.2, hA.1⟩

lemma inv_inAugPow_one_of_hom {G : FreeAut K m}
    (hHom : ∀ j, InAugPow 1 (G.hom (genTau K j))) (j : Fin (m + 1)) :
    InAugPow 1 (G.inv (genTau K j)) := by
  rw [inAugPow_one_iff_coeff_one]
  set c : K := (G.inv (genTau K j)).coeff 1
  set Q : FreeAlg K m := G.inv (genTau K j) - algebraMap K (FreeAlg K m) c
  have hGQ : InAugPow 1 (G.hom Q) :=
    algHom_preserves_inAugPow (by simpa [G.hom_X] using inAugPow_genX) hHom
      (inAugPow_one_iff_coeff_one.mpr (by simp [Q, c]))
  have happ : genTau K j = algebraMap K (FreeAlg K m) c + G.hom Q := by
    rw [← G.hom_inv_apply (genTau K j), ← AlgHom.commutes G.hom c, ← map_add]
    simp [Q]
  have h1 := congrArg (fun P => P.coeff 1) happ
  rw [inAugPow_genTau j 1 (by simp), MonoidAlgebra.coeff_add, add_apply,
    coeff_algebraMap_one, hGQ 1 (by simp), add_zero] at h1
  exact h1.symm

lemma isUnipotentAut_id : IsUnipotentAut (FreeAut.id (K := K) (m := m)) :=
  ⟨isPureTauAut_id, fun _ => by simpa [sub_self] using inAugPow_zero_elem 2⟩

lemma unipotentAut_inAugPow_one {G : FreeAut K m} (hG : IsUnipotentAut G) (j : Fin (m + 1)) :
    InAugPow 1 (G.hom (genTau K j)) :=
  (show G.hom (genTau K j) = (G.hom (genTau K j) - genTau K j) + genTau K j by abel) ▸
    inAugPow_add (inAugPow_mono (by omega) (hG.2 j)) (inAugPow_genTau j)

lemma isUnipotentAut_symm {G : FreeAut K m} (hG : IsUnipotentAut G) : IsUnipotentAut G.symm :=
  ⟨isPureTauAut_symm hG.1, fun j => by
    have hinv_f := algHom_preserves_inAugPow (by simpa [G.inv_X] using inAugPow_genX)
      (inv_inAugPow_one_of_hom (unipotentAut_inAugPow_one hG)) (hG.2 j)
    exact (show G.inv (genTau K j) - genTau K j = -G.inv (G.hom (genTau K j) - genTau K j) by
      rw [map_sub, G.inv_hom_apply]
      abel) ▸ inAugPow_neg hinv_f⟩

lemma isUnipotentAut_comp {G₁ G₂ : FreeAut K m}
    (h₁ : IsUnipotentAut G₁) (h₂ : IsUnipotentAut G₂) : IsUnipotentAut (G₁.comp G₂) :=
  ⟨isPureTauAut_comp h₁.1 h₂.1, fun j =>
    (show G₁.hom (G₂.hom (genTau K j)) - genTau K j =
        G₁.hom (G₂.hom (genTau K j) - genTau K j) + (G₁.hom (genTau K j) - genTau K j) by
      rw [map_sub]
      abel) ▸
    inAugPow_add
      (algHom_preserves_inAugPow (by simpa [G₁.hom_X] using inAugPow_genX)
        (unipotentAut_inAugPow_one h₁) (h₂.2 j))
      (h₁.2 j)⟩

lemma unipotentAut_word_sub_inAugPow {G : FreeAut K m} (hG : IsUnipotentAut G) (w : Word m) :
    InAugPow (wordLen w + 1)
      (G.hom (MonoidAlgebra.of K (Word m) w) - MonoidAlgebra.of K (Word m) w) :=
  algHom_word_sub_inAugPow (d := 1) (by simpa [sub_self] using inAugPow_zero_elem 2) hG.2 w

lemma unipotentAut_sub_inAugPow {G : FreeAut K m} (hG : IsUnipotentAut G) {q : ℕ}
    {P : FreeAlg K m} (hP : InAugPow q P) : InAugPow (q + 1) (G.hom P - P) :=
  algHom_sub_inAugPow (d := 1) (by simpa [sub_self] using inAugPow_zero_elem 2) hG.2 hP

lemma unipotentCall_inAugPow_one {G : FreeAut K m} (hG : IsUnipotentAut G)
    (φ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    InAugPow 1 ((FreeAut.conj G (sigmaAut φ)).hom (genTau K j)) :=
  algHom_preserves_inAugPow (by simpa [G.hom_X] using inAugPow_genX) (unipotentAut_inAugPow_one hG)
    (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX]) (sigmaAut_inAugPow_one φ)
      (inv_inAugPow_one_of_hom (unipotentAut_inAugPow_one hG) j))

lemma unipotentCall_symm {G : FreeAut K m} {φ : Fin (m + 1) → K} :
    (FreeAut.conj G (sigmaAut φ)).symm = FreeAut.conj G (sigmaAut (-φ)) := by
  simp [FreeAut.conj]

/-! ### 3. Instruction & Program Automorphisms (`shearAut`, `instrAut`, `progAut`) -/

lemma evalShearInAlg_map {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (Φ : A →ₐ[K] B) {dst : Fin (m + 1)} (p : ShearPoly K m dst) (regs : Fin (m + 1) → A) :
    Φ (evalShearInAlg p regs) = evalShearInAlg p (fun j => Φ (regs j)) :=
  DFunLike.congr_fun
    (MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun _ => by simp) (by ext) :
      Φ.comp (MonoidAlgebra.lift K A (FreeMonoid (OtherReg m dst))
        (FreeMonoid.lift fun u => regs u.val)) =
      MonoidAlgebra.lift K B (FreeMonoid (OtherReg m dst))
        (FreeMonoid.lift fun u => Φ (regs u.val))) p

lemma evalShearInAlg_isPureTau {dst : Fin (m + 1)} (poly : ShearPoly K m dst) :
    IsPureTau (evalShearInAlg poly (initRegsFree K m)) := by
  classical
  have hword (w : FreeMonoid (OtherReg m dst)) :
      IsPureTau (FreeMonoid.lift (fun u => initRegsFree K m u.val) w) := by
    induction w using FreeMonoid.mulRecOn with
    | one =>
      rw [map_one]
      exact isPureTau_one
    | of_mul u _ ih =>
      rw [map_mul]
      exact isPureTau_mul (isPureTau_genTau u.val) ih
  rw [evalShearInAlg, MonoidAlgebra.lift_apply, Finsupp.sum]
  exact isPureTau_sum _ fun w _ => isPureTau_smul _ (hword w)

lemma evalShearInAlg_congr {A : Type*} [Ring A] [Algebra K A] {dst : Fin (m + 1)}
    (poly : ShearPoly K m dst) {r₁ r₂ : Fin (m + 1) → A}
    (h : ∀ j, j ≠ dst → r₁ j = r₂ j) :
    evalShearInAlg poly r₁ = evalShearInAlg poly r₂ := by
  unfold evalShearInAlg
  congr 2
  ext u : 1
  exact h u.val u.property

private lemma shearEndo_comp_neg (dst : Fin (m + 1)) (poly : ShearPoly K m dst) (s : K) :
    (mkEndo (Function.update (genTau K) dst
        (genTau K dst + s • evalShearInAlg poly (initRegsFree K m)))).comp
      (mkEndo (Function.update (genTau K) dst
        (genTau K dst + (-s) • evalShearInAlg poly (initRegsFree K m)))) =
      AlgHom.id K (FreeAlg K m) := by
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  rcases eq_or_ne j dst with rfl | hj
  · simp only [AlgHom.comp_apply, mkEndo_genTau, Function.update_self, map_add, map_smul,
      AlgHom.id_apply, evalShearInAlg_map]
    have hev : evalShearInAlg poly (fun i =>
        mkEndo (Function.update (genTau K) j
          (genTau K j + s • evalShearInAlg poly (initRegsFree K m))) (initRegsFree K m i)) =
        evalShearInAlg poly (initRegsFree K m) :=
      evalShearInAlg_congr poly fun i hi => by simp [initRegsFree, Function.update_of_ne hi]
    rw [hev, neg_smul]
    abel
  · simp [Function.update_of_ne hj]

/-- Elementary shear automorphism `E_{dst, poly}`. -/
@[expose] def shearAut (dst : Fin (m + 1)) (poly : ShearPoly K m dst) : FreeAut K m where
  hom := mkEndo (Function.update (genTau K) dst
    (genTau K dst + evalShearInAlg poly (initRegsFree K m)))
  inv := mkEndo (Function.update (genTau K) dst
    (genTau K dst - evalShearInAlg poly (initRegsFree K m)))
  hom_inv := by
    simpa [one_smul, neg_one_smul, sub_eq_add_neg] using shearEndo_comp_neg dst poly 1
  inv_hom := by
    simpa [one_smul, neg_one_smul, sub_eq_add_neg] using shearEndo_comp_neg dst poly (-1)
  hom_X := by simp

@[simp] lemma shearAut_hom_genTau (dst : Fin (m + 1)) (poly : ShearPoly K m dst)
    (j : Fin (m + 1)) :
    (shearAut dst poly).hom (genTau K j) =
      Function.update (genTau K) dst
        (genTau K dst + evalShearInAlg poly (initRegsFree K m)) j := by
  simp [shearAut]

@[simp] lemma shearAut_inv_genTau (dst : Fin (m + 1)) (poly : ShearPoly K m dst)
    (j : Fin (m + 1)) :
    (shearAut dst poly).inv (genTau K j) =
      Function.update (genTau K) dst
        (genTau K dst - evalShearInAlg poly (initRegsFree K m)) j := by
  simp [shearAut]

lemma isPureTauAut_shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst) :
    IsPureTauAut (shearAut dst poly) :=
  ⟨fun j => by
    rcases eq_or_ne j dst with rfl | hj
    · simpa using isPureTau_add (isPureTau_genTau j) (evalShearInAlg_isPureTau poly)
    · simp [Function.update_of_ne hj, isPureTau_genTau],
   fun j => by
    rcases eq_or_ne j dst with rfl | hj
    · simpa using isPureTau_sub (isPureTau_genTau j) (evalShearInAlg_isPureTau poly)
    · simp [Function.update_of_ne hj, isPureTau_genTau]⟩

/-- Automorphism induced by a single instruction `I`. -/
@[expose] def instrAut : RegInstr K m → FreeAut K m
  | .shear dst poly => shearAut dst poly
  | .call dst lam   => sigmaAut (Pi.single dst lam)

@[simp] lemma instrAut_shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst) :
    instrAut (RegInstr.shear dst poly) = shearAut dst poly := rfl

@[simp] lemma instrAut_call (dst : Fin (m + 1)) (lam : K) :
    instrAut (RegInstr.call dst lam) = sigmaAut (Pi.single dst lam) := rfl

/-- Automorphism `B_0 ∘ K_1 ∘ B_1 ∘ ⋯ ∘ K_C ∘ B_C` induced by program `P`. -/
@[expose] def progAut : RegProg K m → FreeAut K m
  | [] => FreeAut.id
  | I :: rest => (instrAut I).comp (progAut rest)

@[simp] lemma progAut_nil : progAut ([] : RegProg K m) = FreeAut.id := rfl

@[simp] lemma progAut_cons (I : RegInstr K m) (rest : RegProg K m) :
    progAut (I :: rest) = (instrAut I).comp (progAut rest) := rfl

lemma progAut_cons_call (dst : Fin (m + 1)) (lam : K) (rest : RegProg K m) :
    progAut (RegInstr.call dst lam :: rest) =
      (sigmaAut (Pi.single dst lam)).comp (progAut rest) := rfl

lemma progAut_cons_shear (dst : Fin (m + 1)) (poly : ShearPoly K m dst)
    (rest : RegProg K m) :
    progAut (RegInstr.shear dst poly :: rest) =
      (shearAut dst poly).comp (progAut rest) := rfl

lemma progAut_cons_shear_apply (dst : Fin (m + 1)) (poly : ShearPoly K m dst)
    (rest : RegProg K m) (z : FreeAlg K m) :
    (progAut (RegInstr.shear dst poly :: rest)).hom z =
      (shearAut dst poly).hom ((progAut rest).hom z) := rfl

@[simp] lemma progAut_append (P₁ P₂ : RegProg K m) :
    progAut (P₁ ++ P₂) = (progAut P₁).comp (progAut P₂) := by
  induction P₁ with
  | nil => simp
  | cons I rest ih => simp [ih]

private lemma evalFreeInAlg_comp_instrAut {A : Type*} [Ring A] [Algebra K A]
    (x : A) (I : RegInstr K m) (regs : Fin (m + 1) → A) :
    (evalFreeInAlg x regs).comp (instrAut I).hom = evalFreeInAlg x (evalInstrInAlg x I regs) := by
  refine freeAlg_algHom_ext (by simp [(instrAut I).hom_X]) fun j => ?_
  cases I with
  | shear dst poly =>
    rcases eq_or_ne j dst with rfl | hj
    · simp only [AlgHom.comp_apply, instrAut_shear, shearAut_hom_genTau, Function.update_self,
        map_add, evalFreeInAlg_genTau, evalInstrInAlg, evalShearInAlg_map]
      congr 1
      exact evalShearInAlg_congr poly fun i _ => evalFreeInAlg_genTau x regs i
    · simp [evalInstrInAlg, Function.update_of_ne hj]
  | call dst lam =>
    by_cases hj : j = dst <;> simp [sigmaAut, evalInstrInAlg, hj]

/-- Universal evaluation theorem: executing `P` in any `K`-algebra `A` equals evaluating the
    symbolic output `(progAut P).hom (genTau K j)` via `evalFreeInAlg x tau`. -/
private theorem evalProgInAlg_eq_evalFreeInAlg {A : Type*} [Ring A] [Algebra K A]
    (x : A) (P : RegProg K m) (tau : Fin (m + 1) → A) :
    (evalFreeInAlg x tau).comp (progAut P).hom = evalFreeInAlg x (evalProgInAlg x P tau) := by
  induction P generalizing tau with
  | nil => rfl
  | cons I rest ih =>
    change (evalFreeInAlg x tau).comp ((instrAut I).hom.comp (progAut rest).hom) = _
    rw [← AlgHom.comp_assoc, evalFreeInAlg_comp_instrAut, ih]
    rfl

theorem evalProgInAlg_apply_eq {A : Type*} [Ring A] [Algebra K A]
    (x : A) (P : RegProg K m) (tau : Fin (m + 1) → A) (j : Fin (m + 1)) :
    evalProgInAlg x P tau j = evalFreeInAlg x tau ((progAut P).hom (genTau K j)) := by
  simpa using (DFunLike.congr_fun (evalProgInAlg_eq_evalFreeInAlg x P tau) (genTau K j)).symm

theorem evalProgFree_eq_progAut (P : RegProg K m) (j : Fin (m + 1)) :
    evalProgFree P j = (progAut P).hom (genTau K j) := by
  rw [evalProgFree, evalProgInAlg_apply_eq]
  have hid : evalFreeInAlg (genX K m) (initRegsFree K m) = AlgHom.id K (FreeAlg K m) :=
    freeAlg_algHom_ext (by simp) (fun _ => by simp [initRegsFree])
  rw [hid, AlgHom.id_apply]

theorem cleanlyComputesPowFree_to_inAlg {P : RegProg K m} {k : ℕ}
    (h : CleanlyComputesPowFree P k) (A : Type*) [Ring A] [Algebra K A] :
    CleanlyComputesPowInAlg A P k := fun x tau =>
  ⟨by rw [evalProgInAlg_apply_eq, ← evalProgFree_eq_progAut, h.1, map_add, map_pow,
      evalFreeInAlg_genTau, evalFreeInAlg_genX],
   fun j => by rw [evalProgInAlg_apply_eq, ← evalProgFree_eq_progAut, h.2 j, evalFreeInAlg_genTau]⟩

theorem cleanlyComputesPowFree_iff_inAlg {K : Type u} [CommRing K] {m : ℕ}
    (P : RegProg K m) (k : ℕ) :
    CleanlyComputesPowFree P k ↔
      ∀ (A : Type u) [Ring A] [Algebra K A], CleanlyComputesPowInAlg A P k :=
  ⟨fun h A _ _ => cleanlyComputesPowFree_to_inAlg h A,
   fun h => h (FreeAlg K m) (genX K m) (initRegsFree K m)⟩

end FreeAutAndProgSemantics
end Cslib.Catalytic.NoncommPowering

end

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryEvaluator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn

/-!
# Canonical binary guesses for Cartier entries

Each auxiliary-field unit is guessed by its vector of prime residues. The
coordinate checks and one nonzero-coordinate check give a unique accepted
encoding for each unit. An entry branch also guesses the final comparison word
from Section 18 of [OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.CartierRow

open FiniteField.Laurent

variable {p b : ℕ} [Fact p.Prime]

/-- Fixed-width binary words for the coordinates of a field unit. Each word
must be a canonical prime residue, and at least one coordinate must be nonzero. -/
abbrev UnitCoordinateWords (p b : ℕ) :=
  {bits : Fin b → BitString (Nat.clog 2 p) //
    (∀ i, (BitString.equivFin _ (bits i)).val < p) ∧
      ∃ i, (BitString.equivFin _ (bits i)).val ≠ 0}

private def residueBits (p : ℕ) [Fact p.Prime] (a : ZMod p) : BitString (Nat.clog 2 p) :=
  (BitString.equivFin _).symm ⟨a.val,
    (ZMod.val_lt a).trans_le (Nat.le_pow_clog Nat.one_lt_two p)⟩

@[simp] private theorem residueBits_val (a : ZMod p) :
    (BitString.equivFin _ (residueBits p a)).val = a.val := by
  simp [residueBits]

/-- Coordinate-wise binary decoding is a bijection on the words passing the
prime-residue and nonzero-coordinate checks. -/
noncomputable def unitCoordinateWordsEquiv {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) : Fˣ ≃ UnitCoordinateWords p b where
  toFun a := ⟨fun i => residueBits p (B.equivFun (a : F) i), by
    simp only [residueBits_val]
    refine ⟨fun i => ZMod.val_lt _, ?_⟩
    by_contra! h
    apply Units.ne_zero a
    apply B.equivFun.injective
    rw [map_zero]
    funext i
    exact ZMod.val_injective p (by simpa only [Pi.zero_apply, ZMod.val_zero] using h i)⟩
  invFun w := Units.mk0
    (B.equivFun.symm (fun i => (((BitString.equivFin _ (w.val i)).val : ℕ) : ZMod p))) (by
      intro h
      obtain ⟨i, hi⟩ := w.property.2
      apply hi
      have hv := congrFun (congrArg B.equivFun h) i
      rw [LinearEquiv.apply_symm_apply, map_zero] at hv
      have hzero := congrArg ZMod.val hv
      simpa only [Pi.zero_apply, ZMod.val_zero, ZMod.val_natCast_of_lt (w.property.1 i)]
        using hzero)
  left_inv a := by
    apply Units.ext
    change B.equivFun.symm (fun i =>
      (((BitString.equivFin _ (residueBits p (B.equivFun (a : F) i))).val : ℕ) : ZMod p)) = ↑a
    simp only [residueBits_val, ZMod.natCast_zmod_val, LinearEquiv.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    funext i
    apply (BitString.equivFin _).injective
    apply Fin.ext
    change (BitString.equivFin _ (residueBits p
      (B.equivFun (B.equivFun.symm (fun i =>
        (((BitString.equivFin _ (w.val i)).val : ℕ) : ZMod p))) i))).val = _
    simp only [LinearEquiv.apply_symm_apply, residueBits_val,
      ZMod.val_natCast_of_lt (w.property.1 i)]

/-- Decoding a canonical unit guess preserves every prime coordinate word. -/
theorem unitCoordinateWordsEquiv_symm_coordinate {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (w : UnitCoordinateWords p b) (i : Fin b) :
    (B.equivFun ((unitCoordinateWordsEquiv B).symm w : F) i).val =
      (BitString.equivFin _ (w.val i)).val := by
  change (B.equivFun (B.equivFun.symm (fun j =>
    (((BitString.equivFin _ (w.val j)).val : ℕ) : ZMod p))) i).val = _
  rw [LinearEquiv.apply_symm_apply, ZMod.val_natCast_of_lt (w.property.1 i)]


variable {k ι β : Type*} [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k]
  [Fintype ι] [DecidableEq ι]

/-- Accepting branches using canonical binary auxiliary-field words and a final
comparison word. The evaluator receives the unit coordinates decoded in its
specified prime-field basis. -/
noncomputable abbrev BinaryPolynomialEntryChoices
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :=
  Σ points : Option ι → UnitCoordinateWords p b,
    {r : BitString (Nat.clog 2 p) // (BitString.equivFin _ r).val <
      polynomialEntryThreshold B u S H g μ i j
        (fun i => (unitCoordinateWordsEquiv V).symm (points i))}

/-- All accepted choices of the Cartier matrix entry are preserved by the
canonical binary guesses and ordinary-equation evaluator. -/
noncomputable def binaryPolynomialEntryChoicesEquiv
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :
    MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l)) μ i j ≃
      BinaryPolynomialEntryChoices B u S H V g μ i j := by
  let e := Equiv.piCongrRight (fun _ : Option ι => unitCoordinateWordsEquiv V)
  refine (polynomialEntryChoicesEquiv B u S H g μ i j).trans ?_
  refine (Equiv.sigmaCongrLeft' (β := fun z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ =>
    {r : Fin (2 ^ Nat.clog 2 p) // r.val < polynomialEntryThreshold B u S H g μ i j z}) e).trans ?_
  apply Equiv.sigmaCongrRight
  intro points
  exact (BitString.equivFin _).symm.subtypeEquiv (fun r => by
    simp only [Equiv.apply_symm_apply]
    rfl)


/-- A torus branch reads one prime-field word for each basis coordinate of
each guessed field unit and one final comparison word. -/
theorem card_binaryPolynomialEntryChoices_le
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :
    Nat.card (BinaryPolynomialEntryChoices B u S H V g μ i j) ≤
      2 ^ (((Fintype.card ι + 1) * b + 1) * Nat.clog 2 p) := by
  let w := Nat.clog 2 p
  let raw (z : BinaryPolynomialEntryChoices B u S H V g μ i j) :
      (Option ι → Fin b → BitString w) × BitString w := (fun l => (z.1 l).val, z.2.val)
  have hinj : Function.Injective raw := by
    rintro ⟨a, ar⟩ ⟨b, br⟩ h
    have he : a = b := funext fun l => Subtype.ext (congrFun (congrArg Prod.fst h) l)
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext (congrArg Prod.snd h))
  have hn := Nat.card_le_card_of_injective raw hinj
  refine hn.trans_eq ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Option ι), Fintype.card_option,
    Nat.card_eq_fintype_card (α := BitString w), BitString.card,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

end Cslib.CartierRow

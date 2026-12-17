/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn

/-!
# Signed disagreement for the joint native dispatcher

The exact completed count for a common-clock dispatcher agrees with the column
of available physical coefficient and Cartier traces. This comparison happens
in natural numbers before reduction modulo the selected prime.
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

private def paramExponents {ι : Type*} [Fintype ι] {h L : ℕ} (param : ι ≃ Fin h) :
    {m : (Fin h → Fin (L + 1)) // InDegree m} ≃
    {m : (ι → Fin (L + 1)) // InDegree m} where
  toFun m := ⟨fun j => m.val (param j), by
    have eq : (∑ i, (m.val (param i)).val) = ∑ j, (m.val j).val :=
      Fintype.sum_equiv param _ _ (fun _ => rfl)
    simpa only [InDegree, eq] using m.property⟩
  invFun m := ⟨fun j => m.val (param.symm j), by
    have eq : (∑ j, (m.val (param.symm j)).val) = ∑ i, (m.val i).val :=
      Fintype.sum_equiv param.symm _ _ (fun _ => rfl)
    simpa only [InDegree, eq] using m.property⟩
  left_inv m := by
    apply Subtype.ext
    funext j
    simp only [Equiv.apply_symm_apply]
  right_inv m := by
    apply Subtype.ext
    funext j
    simp only [Equiv.symm_apply_apply]

/-- The guessed column cardinality in physical parameter order is the distinguished
indicator plus the sum of the two independent witness multiplicities. -/
theorem card_guessedColumnChoices_mixed {ι J RowBits ExpBits : Type*}
    [Fintype ι] [Fintype J] [Finite RowBits] [Finite ExpBits] [DecidableEq J]
    [DecidableEq RowBits] {h L : ℕ} (param : ι ≃ Fin h) (rowCode : J ≃ RowBits)
    (expCode : {m : (ι → Fin (L + 1)) // InDegree m} ≃ ExpBits)
    (C : J → (ι → Fin (L + 1)) → Type*) (E : (ι → Fin (L + 1)) → J → J → Type*)
    [∀ i m, Finite (C i m)] [∀ m i j, Finite (E m i j)] (seed target : J) :
    Nat.card (GuessedColumnChoices InDegree rowCode expCode C E seed target) =
      (decide (target = seed)).toNat +
        ∑ pair : J × {m : Fin h → Fin (L + 1) // InDegree m},
          Nat.card (C pair.1 (fun j => pair.2.val (param j))) *
            Nat.card (E (fun j => pair.2.val (param j)) pair.1 target) := by
  classical
  let : Fintype RowBits := Fintype.ofFinite _
  let : Fintype ExpBits := Fintype.ofFinite _
  have hEq : (if rowCode target = rowCode seed then 1 else 0) =
      (decide (target = seed)).toNat := by
    by_cases he : target = seed <;> simp [he]
  rw [GuessedColumnChoices, Nat.card_sum, Nat.card_fin, hEq, Nat.card_sigma, Fintype.sum_prod_type]
  congr 1
  apply Fintype.sum_equiv rowCode.symm
  intro row
  rw [Nat.card_sigma]
  apply Fintype.sum_equiv (expCode.symm.trans (paramExponents param).symm)
  intro exp
  rw [Nat.card_prod]
  have he : (fun j => ((paramExponents param).symm (expCode.symm exp)).val (param j)) =
      (expCode.symm exp).val := by
    funext j
    change (expCode.symm exp).val (param.symm (param j)) = _
    rw [param.symm_apply_apply]
  rw [Equiv.trans_apply, he]

section Native


variable {A : Type*} [Fintype A] {p n s h a H processors bits w clock coeffWidth coeffClock q : ℕ}
local notation "Par" => Param (n * 2) s n
local notation "Idx" => Index Par (Fin a) H
local notation "deg" => Fintype.card (Fin processors) * (2 * n - 1)

end Native

end Cslib.Circuits.Arithmetic.ParseTable

end

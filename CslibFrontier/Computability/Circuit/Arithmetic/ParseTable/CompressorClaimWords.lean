/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Physical guesses for the compressor exponents

The public machine can draw unrestricted words and reject those that exceed the
local exponent width. The accepted arrays encode the typed private-job claims
bijectively, including when the scalar list or the job list is empty.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

open WordRAM Cslib.Probability
open WordRAM.GuessFrame.PackedWords

/-- Hardware words in column-major order. -/
abbrev Words (k jobs w : ℕ) := Fin (k * jobs) → BitString w

/-- Every word can be supplied as a local exponent of the given width. -/
def Admitted {k jobs w : ℕ} (bits : ℕ) (xs : Words k jobs w) : Prop :=
  ∀ q, (BitString.equivFin w (xs q)).val < 2 ^ bits

/-- Decode a validated table into the private jobs' exponent claims. -/
def claimEquiv (k jobs w bits : ℕ) (hw : bits ≤ w) :
    {xs : Words k jobs w // Admitted bits xs} ≃ (Fin jobs → Claim k bits) where
  toFun xs j i := ⟨_, xs.property (finProdFinEquiv (i, j))⟩
  invFun g :=
    ⟨fun q => (BitString.equivFin w).symm
      ((g (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q).1).castLE
        (Nat.pow_le_pow_right (by decide) hw)), by
      intro q
      simp only [Equiv.apply_symm_apply, Fin.val_castLE]
      exact Fin.isLt _⟩
  left_inv xs := by
    apply Subtype.ext
    funext q
    apply (BitString.equivFin w).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, Fin.val_castLE, Prod.mk.eta]
  right_inv g := by
    funext j i
    apply Fin.ext
    simp

/-- In an exact-width array each word already fits. The entry of scalar `i` at job `j`
is at offset `i * jobs + j`. -/
@[expose] def guessedClaims {k jobs bits : ℕ} (xs : Words k jobs bits) (j : Fin jobs) :
    Claim k bits :=
  fun i => BitString.equivFin bits (xs ⟨i.val * jobs + j.val, by
    rw [Nat.mul_comm i.val]
    exact Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt⟩)

/-- Exact-width arrays enumerate all claim assignments in any numbering of the jobs. -/
def guessedClaimsEquiv (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs) :
    Words k jobs bits ≃ (V → Claim k bits) :=
  ((Equiv.subtypeUnivEquiv (p := Admitted (k := k) (jobs := jobs) (w := bits) bits)
    (fun xs i => (BitString.equivFin bits (xs i)).isLt)).symm.trans
      (claimEquiv k jobs bits bits le_rfl)).trans (Equiv.arrowCongr e.symm (Equiv.refl _))

theorem guessedClaimsEquiv_apply (k bits : ℕ) {jobs : ℕ} {V : Type*} (e : V ≃ Fin jobs)
    (xs : Words k jobs bits) :
    guessedClaimsEquiv k bits e xs = fun u => guessedClaims xs (e u) := by
  funext u i
  change BitString.equivFin bits (xs (finProdFinEquiv (i, e u))) = _
  unfold guessedClaims
  congr 2
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

/-- Reindexing the jobs leaves each scalar's total exponent unchanged. -/
theorem totals_guessedClaims {k jobs bits : ℕ} {V : Type*} [Fintype V]
    (e : V ≃ Fin jobs) (xs : Words k jobs bits) :
    totals (guessedClaims xs) = fun i => ∑ u, (guessedClaimsEquiv k bits e xs u i).val := by
  rw [guessedClaimsEquiv_apply]
  funext i
  unfold totals
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

open WordRAM.RegisterTrace.BinaryChoice

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

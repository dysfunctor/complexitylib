/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.RetainedIndex
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedEvaluation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed-radix indices for all coordinates of a packed row

A packed coordinate holds its retained rank, base-`D+1` slot addresses, exponent, sign
and bit position [OpenAI2026HamiltonianPermanent, Theorem 11.2]. Division and remainder
recover these parts of its row index.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.RowIndex

open RowLetters

/-- All grid addresses and one exponent, followed by the sign and bit position. -/
abbrev PackedLabel (q b M A D : ℕ) :=
  ((retained (midpointGrid q M) b A) × ((Fin q → Fin (D + 1)) × Fin (D ^ 2 + 1))) ×
    (Bool × Fin (D + 1))

/-- Number of mixed-radix labels for one row. -/
@[expose] def labelCount (q b M A D : ℕ) : ℕ :=
  (count (rowCosts M q b) (A * q) * ((D + 1) ^ q * (D ^ 2 + 1))) * (2 * (D + 1))

/-- The row indexing equivalence uses the budget decoder and ordinary positional digits. -/
@[expose] def packedLabelEquiv {q : ℕ} (b M A D : ℕ) :
    PackedLabel q b M A D ≃ Fin (labelCount q b M A D) :=
  let address := (finFunctionFinEquiv.prodCongr (Equiv.refl (Fin (D ^ 2 + 1)))).trans
    finProdFinEquiv
  let main := ((retainedEquivFin (q := q) b M A).prodCongr address).trans finProdFinEquiv
  let bit := (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin (D + 1)))).trans finProdFinEquiv
  (main.prodCongr bit).trans finProdFinEquiv

/-- A packed coordinate decoded into natural-number fields. -/
structure RowFields where
  /-- Rank of the retained letter. -/
  rank : ℕ
  /-- All slot addresses as one base-`D+1` numeral. -/
  addresses : ℕ
  /-- Exponent whose coefficient is read. -/
  exponent : ℕ
  /-- Whether the selected digit belongs to a negative coefficient. -/
  negative : Bool
  /-- Binary digit position. -/
  bit : ℕ
  deriving DecidableEq

/-- Decode the five fields from a row index. -/
@[expose] def readLabel (q D code : ℕ) : RowFields :=
  let block := 2 * (D + 1)
  let tags := code % block
  let main := code / block
  let power := D ^ 2 + 1
  let radix := (D + 1) ^ q * power
  let grid := main % radix
  ⟨main / radix, grid / power, grid % power, tags / (D + 1) == 1, tags % (D + 1)⟩

/-- Read the address in slot `j` from the address numeral. -/
@[expose] def RowFields.address (x : RowFields) (D j : ℕ) := x.addresses / (D + 1) ^ j % (D + 1)

/-- The integer decoder agrees with the five abstract labels used by the binary tensor. -/
theorem readLabel_encode {q b M A D : ℕ} (v : PackedLabel q b M A D) :
    let ((letter, (address, exponent)), (negative, bit)) := v
    readLabel q D (packedLabelEquiv (q := q) b M A D v) =
      ⟨rankRow M A letter.val, finFunctionFinEquiv address, exponent, negative, bit⟩ := by
  obtain ⟨⟨letter, address, exponent⟩, negative, bit⟩ := v
  change readLabel q D _ = _
  let main := finProdFinEquiv ((retainedEquivFin (q := q) b M A) letter,
    finProdFinEquiv (finFunctionFinEquiv address, exponent))
  let tags := finProdFinEquiv (finTwoEquiv.symm negative, bit)
  let grid := finProdFinEquiv (finFunctionFinEquiv address, exponent)
  have h (x : Fin (count (rowCosts M q b) (A * q) * ((D + 1) ^ q * (D ^ 2 + 1))))
      (y : Fin (2 * (D + 1))) :
      (finProdFinEquiv (x, y)).val / (2 * (D + 1)) = x.val ∧
      (finProdFinEquiv (x, y)).val % (2 * (D + 1)) = y.val := by
    exact ⟨congrArg (fun p => p.1.val) (finProdFinEquiv.symm_apply_apply (x, y)),
      congrArg (fun p => p.2.val) (finProdFinEquiv.symm_apply_apply (x, y))⟩
  change readLabel q D (finProdFinEquiv (main, tags)).val = _
  simp only [readLabel, (h main tags).1, (h main tags).2]
  have hmain := finProdFinEquiv.symm_apply_apply ((retainedEquivFin (q := q) b M A) letter, grid)
  have hgrid := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv address, exponent)
  have htags := finProdFinEquiv.symm_apply_apply (finTwoEquiv.symm negative, bit)
  change RowFields.mk _ _ _ _ _ = _
  congr 1
  · exact (congrArg (fun p => p.1.val) hmain).trans (retainedEquivFin_apply b M A letter)
  · exact (congrArg (fun p => p.2.val / (D ^ 2 + 1)) hmain).trans
      (congrArg (fun p => p.1.val) hgrid)
  · exact (congrArg (fun p => p.2.val % (D ^ 2 + 1)) hmain).trans
      (congrArg (fun p => p.2.val) hgrid)
  · exact (congrArg (fun p => finTwoEquiv p.1) htags).trans (finTwoEquiv.apply_symm_apply negative)
  · exact congrArg (fun p => p.2.val) htags

/-- Slotwise division agrees with the address function encoded in the label. -/
theorem address_encode {q b M A D : ℕ} (v : PackedLabel q b M A D) (j : Fin q) :
    let ((_, (address, _)), _) := v
    (readLabel q D (packedLabelEquiv (q := q) b M A D v)).address D j = address j := by
  obtain ⟨⟨letter, address, exponent⟩, negative, bit⟩ := v
  rw [readLabel_encode]
  exact congrArg (fun f : Fin q → Fin (D + 1) => (f j).val)
    (finFunctionFinEquiv.symm_apply_apply address)

theorem bit_encode {q b M A D : ℕ} (v : PackedLabel q b M A D) (j : Fin q)
    (e : Fin b) :
    let ((letter, _), _) := v
    decodeBit M A q b (readLabel q D (packedLabelEquiv (q := q) b M A D v)).rank j e =
      letter.val j e := by
  obtain ⟨⟨letter, address, exponent⟩, negative, bit⟩ := v
  rw [readLabel_encode]
  exact congrFun (congrFun (decodeRow_rankRow (x := letter.val) letter.property) j) e

end Cslib.PartyTensor.RowIndex

namespace Cslib.Circuits

open Cslib.PartyTensor RowIndex RowLetters

/-- The Boolean tensor on natural-number row labels, zero outside the mixed-radix format. -/
@[expose] def indexedPackedEntry {d : ℕ} (i₀ : Fin d) (q b M A : ℕ)
    (y : Fin d → ℕ) : Bool :=
  let D := b * (d * q) ^ 2
  let v i := readLabel q D (y i)
  if ∀ i, y i < labelCount q b M A D then
    let x (j : Fin (d * q)) (e : Fin b) :=
      let (row, slot) := finProdFinEquiv.symm j
      decodeBit M A q b (v row).rank slot e
    let a (j : Fin (d * q)) :=
      let (row, slot) := finProdFinEquiv.symm j
      (v row).address D slot
    signedDigit (PackedCoefficient.evaluate a x (v i₀).exponent)
      (v i₀).negative (v i₀).bit
  else false

/-- Packing with the consecutive, executable row indices realizes the same universal table. -/
theorem packedVandermondeBinary_le_indexed {K : Type} [Field K] {d q : ℕ} (i₀ : Fin d)
    (b M A s : ℕ) (hs : labelCount q b M A (b * (d * q) ^ 2) ≤ s) :
    packedVandermondeBinary (K := K) i₀ (fun _ => retained (midpointGrid q M) b A) ≤
      ({Index := fun _ => Fin s,
        entry := fun y => if indexedPackedEntry i₀ q b M A (fun i => (y i).val) then 1 else 0} :
        PartyTensor K (Fin d)) := by
  let D := b * (d * q) ^ 2
  let code := packedLabelEquiv (q := q) b M A D
  apply le_of_entry_eq (s := packedVandermondeBinary (K := K) i₀
    (fun _ => retained (midpointGrid q M) b A))
    (fun _ v => Fin.castLE hs (code v))
  intro v
  change (Fin d → PackedLabel q b M A D) at v
  change (if signedDigit _ _ _ then 1 else 0) =
    if indexedPackedEntry i₀ q b M A (fun i => (code (v i)).val) then (1 : K) else 0
  have hlt (i : Fin d) : (code (v i)).val < labelCount q b M A D := (code (v i)).isLt
  unfold indexedPackedEntry
  dsimp only
  rw [ite_eq_left hlt]
  have hA (j : Fin (d * q)) := address_encode (v (finProdFinEquiv.symm j).1)
    (finProdFinEquiv.symm j).2
  have hX (j : Fin (d * q)) (e : Fin b) := bit_encode (v (finProdFinEquiv.symm j).1)
    (finProdFinEquiv.symm j).2 e
  have htag := readLabel_encode (v i₀)
  change (readLabel q D (code (v i₀))) = _ at htag
  change ∀ j : Fin (d * q), (readLabel q D (code (v (finProdFinEquiv.symm j).1))).address D
    (finProdFinEquiv.symm j).2 = _ at hA
  change ∀ j : Fin (d * q), ∀ e : Fin b, decodeBit M A q b
    (readLabel q D (code (v (finProdFinEquiv.symm j).1))).rank
    (finProdFinEquiv.symm j).2 e = _ at hX
  simp only [← show D = b * (d * q) ^ 2 from rfl, hA, hX, htag, PackedCoefficient.evaluate_eq_coeff]
  rfl

end Cslib.Circuits

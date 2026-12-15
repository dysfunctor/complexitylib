/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedLabel
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PackingScales
import Mathlib.Data.List.GetD

/-!
# A list input for the common packed tensor

Natural-number row indices provide the uniform input for the common-side tensor at
the prescribed dimension and width [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor RowIndex RowLetters

/-- The entry evaluator on a list of binary row indices, at arbitrary packing parameters. -/
@[expose] def listPackedEntry (d q b M A i₀ : ℕ) (ys : List ℕ) : Bool :=
  let D := b * (d * q) ^ 2
  let v i := readLabel q D (ys.getD i 0)
  if (List.range d).all (fun i => decide (ys.getD i 0 < labelCount q b M A D)) then
    let x (j : ℕ) (e : ℕ) := decodeBit M A q b (v (j / q)).rank (j % q) e
    let a (j : ℕ) := (v (j / q)).address D (j % q)
    signedDigit (PackedCoefficient.evaluate (fun j : Fin (d * q) => a j)
      (fun j (e : Fin b) => x j e) (v i₀).exponent) (v i₀).negative (v i₀).bit
  else false

theorem listPackedEntry_eq_indexed {d : ℕ} (i₀ : Fin d) (q b M A : ℕ) (y : Fin d → ℕ) :
    listPackedEntry d q b M A i₀ (List.ofFn y) = indexedPackedEntry i₀ q b M A y := by
  have hy (i : Fin d) : (List.ofFn y).getD i.val 0 = y i := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hvalid (s : ℕ) : ((List.range d).all fun i => decide ((List.ofFn y).getD i 0 < s)) =
      decide (∀ i, y i < s) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h i => hy i ▸ h i i.isLt, fun h i hi => (hy ⟨i, hi⟩).symm ▸ h ⟨i, hi⟩⟩
  have hj (j : Fin (d * q)) : (List.ofFn y).getD (j.val / q) 0 =
      y (finProdFinEquiv.symm j).1 := hy (finProdFinEquiv.symm j).1
  simp only [listPackedEntry, indexedPackedEntry, hvalid, decide_eq_true_eq, hy i₀, hj]
  rfl

/-- The common `2^(64w)`-side tensor evaluated from its binary row coordinates. -/
@[expose] def packedEntryAtWidth (d w : ℕ) (ys : List ℕ) : Bool :=
  let m := Nat.clog 2 d
  listPackedEntry d (packingSlots w m) (m ^ 3) (500 * m) (4 * w) 0 ys

/-- The named Boolean tensor in the explicit packing witness. -/
@[expose] def commonPackedEntry {d w : ℕ} (y : Fin d → Fin (2 ^ (64 * w))) : Bool :=
  packedEntryAtWidth d w (List.ofFn fun i => (y i).val)

theorem commonPackedEntry_eq_indexed {d w : ℕ} [NeZero d]
    (y : Fin d → Fin (2 ^ (64 * w))) :
    let m := Nat.clog 2 d
    commonPackedEntry y = indexedPackedEntry 0 (packingSlots w m) (m ^ 3) (500 * m) (4 * w)
      (fun i => (y i).val) :=
  listPackedEntry_eq_indexed 0 _ _ _ _ _

end Cslib.Circuits

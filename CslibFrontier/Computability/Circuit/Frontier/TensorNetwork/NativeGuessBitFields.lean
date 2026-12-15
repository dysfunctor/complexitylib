/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGuessBits
public import CslibFrontier.Computability.WordRAM.PackedFieldStream

/-!
# Read fixed-length private bit tapes into their numbered word slots

The binary tape consumed by the guess decoder is also the literal input of the native packer.
Each field has exactly the orientation used by the decoder.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

open WordRAM

theorem bitFields_apply {Q : Type} {count b : ℕ} (order : Q ≃ Fin count)
    (values : Q → Fin (2 ^ b)) (i : Fin count) (j : Fin b) :
    bitFields order b values (finProdFinEquiv (i, j)) =
      (BitString.equivFin b).symm (values (order.symm i)) j := by
  simp [bitFields]

/-- A literal bit interval produces exactly the numerical words read by the bounded decoder. -/
theorem packBits_exec {Q : Type} {count b w : ℕ} (order : Q ≃ Fin count)
    (tape : BitString (count * b)) (src dst : ℕ) (mem : ℕ → ℕ)
    (two : Fits w 2) (width : b ≤ w) (sep : src + count * b ≤ dst)
    (room : Fits w (dst + count))
    (reads : ∀ i : Fin (count * b), mem (src + i.val) = (tape i).toNat) :
    ∃ y, ExecWithin w PackedFieldStream.code (PackedFieldStream.initial src dst count b mem) y
      (count * (11 * b + 16) + 2) ∧
      (∀ q, y.mem (dst + (order q).val) = ((bitFields order b).symm tape q).val) ∧
      ∀ k, k < dst ∨ dst + count ≤ k → y.mem k = mem k := by
  obtain ⟨values, rfl⟩ := (bitFields order b).surjective tape
  let fields (i : Fin count) := (BitString.equivFin b).symm (values (order.symm i))
  obtain ⟨y, run, nums, frame⟩ := PackedFieldStream.exec src dst fields mem two width sep room (by
    intro i j
    have h := reads (finProdFinEquiv (i, j))
    rw [bitFields_apply] at h
    simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using h)
  refine ⟨y, run, fun q => ?_, frame⟩
  simpa only [fields, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using nums (order q)

end Cslib.Circuits.Frontier.ShrinkPacking.SelectionDecoder

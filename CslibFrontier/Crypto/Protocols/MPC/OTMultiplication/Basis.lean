/-
Copyright (c) 2026 Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Arbitrary-Basis Gilboa OT-Multiplication Pairs and Mask Involution

Pure ring-algebra core for Gilboa-style 1-out-of-2 OT multiplication over an arbitrary additive
basis `basis : Fin k → R` (supporting both binary decomposition `basis i = 2^i` over `ZMod q` and
arbitrary field bases over characteristic-2 extension fields).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otMul2BasisPairs`: Gilboa 1-out-of-2 OT message pairs
  `m_{i, 0} = -r i`, `m_{i, 1} = a * basis i - r i`.
* `Cslib.Crypto.Protocols.MPC.otMul2BasisMaskEquiv`: involutive mask bijection sending a mask
  vector `r` to the OT receiver's chosen vector `fun i => otMul2BasisPairs basis a r i (bits i)`.

## Main results

* `Cslib.Crypto.Protocols.MPC.otMul2Basis_correct`: exact additive reconstruction
  `(∑ i, r i) + (∑ i, otMul2BasisPairs basis a r i (bits i))`
  `= a * ∑ i, if bits i then basis i else 0`.
* `Cslib.Crypto.Protocols.MPC.otMul2Basis_share0_maskEquiv`: sum of the inverted mask vector under
  `otMul2BasisMaskEquiv`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib
open scoped BigOperators

/-- Sender's 1-out-of-2 OT message pairs for Gilboa-style multiplication of `a : R` by a
`k`-bit vector decomposed against an arbitrary basis `basis : Fin k → R` using random masks
`r : Fin k → R`: for bit position `i`, `m_{i, 0} = -r i` and `m_{i, 1} = a * basis i - r i`. -/
abbrev otMul2BasisPairs {R : Type*} [Ring R] {k : ℕ} (basis : Fin k → R) (a : R)
    (r : Fin k → R) : Fin k → Bool → R :=
  fun i bit => (if bit then a * basis i else 0) - r i

/-- **Gilboa (1999) algebraic correctness (arbitrary basis):** for every `basis : Fin k → R`,
`a : R`, `bits : BitString k`, and mask vector `r : Fin k → R`, the local additive shares
`∑ i, r i` and `∑ i, otMul2BasisPairs basis a r i (bits i)` sum identically to
`a * ∑ i, if bits i then basis i else 0`. -/
theorem otMul2Basis_correct {R : Type*} [Ring R] {k : ℕ} (basis : Fin k → R) (a : R)
    (bits : BitString k) (r : Fin k → R) :
    (∑ i : Fin k, r i) + (∑ i : Fin k, otMul2BasisPairs basis a r i (bits i)) =
      a * ∑ i : Fin k, if bits i then basis i else 0 := by
  simp only [otMul2BasisPairs, ← Finset.sum_add_distrib, add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases bits i <;> simp

/-- Involutive mask bijection sending a mask vector `r` to the chosen OT answers
`fun i => otMul2BasisPairs basis a r i (bits i)`. -/
@[expose] def otMul2BasisMaskEquiv {R : Type*} [Ring R] {k : ℕ} (basis : Fin k → R) (a : R)
    (bits : BitString k) : (Fin k → R) ≃ (Fin k → R) :=
  Function.Involutive.toPerm (fun r i => otMul2BasisPairs basis a r i (bits i)) fun _ =>
    funext fun _ => sub_sub_cancel _ _

/-- Applying `otMul2BasisPairs` along `bits` to `otMul2BasisMaskEquiv basis a bits t` recovers
`t`. -/
theorem otMul2BasisPairs_maskEquiv {R : Type*} [Ring R] {k : ℕ} (basis : Fin k → R) (a : R)
    (bits : BitString k) (t : Fin k → R) :
    (fun i => otMul2BasisPairs basis a (otMul2BasisMaskEquiv basis a bits t) i (bits i)) = t :=
  (otMul2BasisMaskEquiv basis a bits).right_inv t

/-- Sum of the inverted mask vector `otMul2BasisMaskEquiv basis a bits t`. -/
theorem otMul2Basis_share0_maskEquiv {R : Type*} [Ring R] {k : ℕ} (basis : Fin k → R) (a : R)
    (bits : BitString k) (t : Fin k → R) :
    (∑ i : Fin k, otMul2BasisMaskEquiv basis a bits t i) =
      (a * ∑ i : Fin k, if bits i then basis i else 0) - ∑ i : Fin k, t i := by
  have h := otMul2Basis_correct basis a bits (otMul2BasisMaskEquiv basis a bits t)
  rw [otMul2BasisPairs_maskEquiv] at h
  exact eq_sub_of_add_eq h

end Cslib.Crypto.Protocols.MPC

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
public import CslibFrontier.Foundations.Data.ZMod.CRTUnits

/-!
# Polynomial-time two-modulus Chinese Remainder recombination

Polynomial-time certificate and unit-group CRT characterization for `Cslib.crtCombine` on binary
naturals (`Turing.MultiTapeTM.encNat`).

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.crtCombine'`: `Cslib.crtCombine` is computable in
  polynomial time whenever its five natural-number arguments are.
* `Cslib.crtCombine_modInv_units_val`: recombining canonical representatives of
  `(up, uq) : (ZMod p)ˣ × (ZMod q)ˣ` via `Cslib.crtCombine` and `BinaryGcd.modInv p q` computes the
  canonical representative of `(Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).symm (up, uq)`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Two-modulus Chinese Remainder recombination `Cslib.crtCombine` is computable in polynomial time
on binary naturals. -/
@[fun_prop, program_certificate]
theorem crtCombine' {α : Type} {input : α ↪ List Bool} {D L a xL inv : α → ℕ}
    (hD : ComputableInPolyTime D input encNat)
    (hL : ComputableInPolyTime L input encNat)
    (ha : ComputableInPolyTime a input encNat)
    (hxL : ComputableInPolyTime xL input encNat)
    (hinv : ComputableInPolyTime inv input encNat) :
    ComputableInPolyTime (fun x => Cslib.crtCombine (D x) (L x) (a x) (xL x) (inv x))
      input encNat := by
  unfold Cslib.crtCombine
  exact .binary_add' ha
    (.binary_mul' hD
      (.binary_mod'
        (.binary_mul' (.binary_add' hxL (.binary_sub' hL (.binary_mod' ha hL))) hinv) hL))

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib

/-- Recombining canonical natural-number representatives of `(up, uq) : (ZMod p)ˣ × (ZMod q)ˣ` via
`Cslib.crtCombine` and `Turing.MultiTapeTM.BinaryGcd.modInv p q` computes the canonical
representative of `(Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).symm (up, uq)`. -/
theorem crtCombine_modInv_units_val {p q : ℕ} [NeZero p] [NeZero q] (hcop : p.Coprime q)
    (up : (ZMod p)ˣ) (uq : (ZMod q)ˣ) :
    crtCombine p q up.val.val uq.val.val (Turing.MultiTapeTM.BinaryGcd.modInv p q) =
      ((Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).symm (up, uq)).val.val := by
  let u : (ZMod (p * q))ˣ := (Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).symm (up, uq)
  have hu := (Cslib.ForMathlib.ZMod.unitsChineseRemainder hcop).apply_symm_apply (up, uq)
  have hp : u.val.val % p = up.val.val := by
    have h := congrArg ZMod.val
      (Cslib.ForMathlib.ZMod.natCast_val_eq_unitsChineseRemainder_fst hcop u)
    rwa [ZMod.val_natCast, hu] at h
  have hq : u.val.val % q = uq.val.val := by
    have h := congrArg ZMod.val
      (Cslib.ForMathlib.ZMod.natCast_val_eq_unitsChineseRemainder_snd hcop u)
    rwa [ZMod.val_natCast, hu] at h
  have hinv : (Turing.MultiTapeTM.BinaryGcd.modInv p q : ZMod q) * p = 1 := by
    have hm := Turing.MultiTapeTM.BinaryGcd.mul_modInv_modEq_one (NeZero.pos q) hcop
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at hm
  exact crtCombine_eq u.val.val_lt hp.symm hq.symm _ hinv

end Cslib

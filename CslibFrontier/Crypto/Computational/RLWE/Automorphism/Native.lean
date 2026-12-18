/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Negacyclic Galois Automorphisms

Provides the polynomial-time native `List ℕ` realization `galoisAutomorphResidues` of the odd
Galois automorphism `galoisAutomorph` on `Negacyclic (ZMod q) d`, together with its exact
`polyResidues` equivalence and `ComputableInPolyTime` witness. This is original supporting
representation arithmetic; it makes no new hardness assumption or security claim.

## Main definitions

* `Cslib.Crypto.RLWE.galoisAutomorphResidues`: native residue-list realization of
  `galoisAutomorph k hk`.

## Main results

* `Cslib.Crypto.RLWE.galoisAutomorphResidues_polyResidues`: exact agreement with
  `galoisAutomorph k hk` on `polyResidues`.
* `Cslib.Crypto.RLWE.computableInPolyTime_galoisAutomorphResidues`: polynomial-time Turing
  machine witness for `galoisAutomorphResidues`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-- Native residue-list computation of `galoisAutomorph k hk` modulo `q`. -/
def galoisAutomorphResidues (d q k : ℕ) (p : List ℕ) : List ℕ :=
  (List.range d).map fun i =>
    ((List.range d).map fun j =>
      if (j * k) % d = i then
        if (j * k / d) % 2 = 0 then p.getD j 0 % q
        else (q - p.getD j 0 % q) % q
      else 0).sum % q

/-- `galoisAutomorphResidues` on `polyResidues p.coeffs` equals
`polyResidues (galoisAutomorph k hk p).coeffs` for every odd `k` and nonzero modulus `q`. -/
theorem galoisAutomorphResidues_polyResidues {d q : ℕ} [NeZero q] (k : ℕ) (hk : Odd k)
    (p : Negacyclic (ZMod q) d) :
    galoisAutomorphResidues d q k (polyResidues p.coeffs) =
      polyResidues (galoisAutomorph k hk p).coeffs := by
  apply List.ext_getElem (by simp [galoisAutomorphResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [galoisAutomorphResidues] using hi
  simp only [galoisAutomorphResidues, List.getElem_map, List.getElem_range, polyResidues,
    List.getElem_ofFn, coeffs_galoisAutomorph_eq_sum]
  have hsum (f : ℕ → ℕ) : ((List.range d).map f).sum = ∑ j : Fin d, f j.val := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod]
  congr 1
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
    Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  split_ifs with hmod hpar
  · rw [← Nat.mod_add_div (j.val * k / d) 2, hpar, zero_add, pow_mul, neg_one_sq, one_pow,
      one_mul, ZMod.natCast_zmod_val]
  · have hodd : (j.val * k / d) % 2 = 1 := by omega
    rw [← Nat.div_add_mod (j.val * k / d) 2, hodd, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one, neg_one_mul]
    have hval := ZMod.neg_val (p.coeffs j)
    rw [← ZMod.natCast_zmod_val (-p.coeffs j), hval]
    split_ifs with hz
    · simp [hz]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos q) (ZMod.val_pos.mpr hz))]
  · simp

/-- `galoisAutomorphResidues` is computable in polynomial time with unary `d`, `k` and binary
`q`. -/
@[fun_prop]
theorem computableInPolyTime_galoisAutomorphResidues {α : Type} {enc : α ↪ List Bool}
    {d q k : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => galoisAutomorphResidues (d x) (q x) (k x) (p x))
      enc (encList encNat) := by
  unfold galoisAutomorphResidues
  realize_ppt

end Cslib.Crypto.RLWE

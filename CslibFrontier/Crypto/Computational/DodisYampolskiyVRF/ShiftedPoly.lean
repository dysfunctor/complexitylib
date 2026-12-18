/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import Mathlib.Algebra.Field.ZMod
public import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Shifted Linear Polynomials for `q`-DBDHI

This module implements polynomial-time algorithms for building shifted linear-factor products
`∏_{j < bound, j ≠ xGuess, j ∉ skipSecond} (X + j - xGuess)` modulo `q` as coefficient lists
using `Cslib.Crypto.PrimeOrderGroupFamily.polyMulLinear`.

## Main definitions

- `Cslib.Crypto.DodisYampolskiyVRF.shiftedLinearPoly`

## Main results

- `Cslib.Crypto.DodisYampolskiyVRF.length_shiftedLinearPoly_le`
- `Cslib.Crypto.DodisYampolskiyVRF.length_shiftedLinearPoly_le_of_lt`
- `Cslib.Crypto.DodisYampolskiyVRF.length_shiftedLinearPoly_some_le_of_lt`
- `Cslib.Crypto.DodisYampolskiyVRF.ofCoeffList_shiftedLinearPoly`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_shiftedLinearPoly_aux`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_shiftedLinearPoly_none`
- `Cslib.Crypto.DodisYampolskiyVRF.evalCoeffList_shiftedLinearPoly_some`
- `Cslib.Crypto.DodisYampolskiyVRF.computableInPolyTime_shiftedLinearPoly`
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib.Crypto.PrimeOrderGroupFamily

namespace Detail

/-- Linear root shifts `(j - xGuess) mod q` for `j < bound` excluding `xGuess` and
`skipSecond`. -/
@[expose]
def shiftedRoots (q bound xGuess : ℕ) (skipSecond : Option ℕ) : List ℕ :=
  ((List.range bound).filter fun j =>
    decide (j ≠ xGuess) && match skipSecond with
      | none => true
      | some x => decide (j ≠ x)).map fun j => (j + q - xGuess % q) % q

end Detail

open Detail

/-- Builds the coefficient list modulo `q` of
`∏_{j < bound, j ≠ xGuess, j ∉ skipSecond} (X + j - xGuess)`. -/
@[expose]
def shiftedLinearPoly (q bound xGuess : ℕ) (skipSecond : Option ℕ) : List ℕ :=
  (shiftedRoots q bound xGuess skipSecond).foldl
    (fun acc c => polyMulLinear q c acc) [1 % q]

private lemma length_shiftedRoots_le (q bound xGuess : ℕ) (skipSecond : Option ℕ) :
    (shiftedRoots q bound xGuess skipSecond).length ≤ bound := by
  unfold shiftedRoots
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- The coefficient list produced by `shiftedLinearPoly` has length at most `bound + 1`. -/
theorem length_shiftedLinearPoly_le (q bound xGuess : ℕ) (skipSecond : Option ℕ) :
    (shiftedLinearPoly q bound xGuess skipSecond).length ≤ bound + 1 := by
  unfold shiftedLinearPoly
  have h := length_foldl_polyMulLinear_le q (shiftedRoots q bound xGuess skipSecond) [1 % q]
  simp only [List.length_singleton] at h
  have hr := length_shiftedRoots_le q bound xGuess skipSecond
  omega

private lemma length_shiftedLinearPoly_le_of_roots_lt {q bound xGuess : ℕ}
    {skipSecond : Option ℕ} (hr : (shiftedRoots q bound xGuess skipSecond).length < bound) :
    (shiftedLinearPoly q bound xGuess skipSecond).length ≤ bound := by
  unfold shiftedLinearPoly
  have h := length_foldl_polyMulLinear_le q (shiftedRoots q bound xGuess skipSecond) [1 % q]
  simp only [List.length_singleton] at h
  omega

private lemma length_filter_range_lt_of_false {bound x : ℕ} (hx : x < bound) (p : ℕ → Bool)
    (hp : p x = false) :
    ((List.range bound).filter p).length < bound := by
  simpa [List.length_range] using
    List.length_filter_lt_length_iff_exists.mpr ⟨x, List.mem_range.mpr hx, by simp [hp]⟩

/-- When `xGuess < bound`, `xGuess` is omitted from the linear factors so `shiftedLinearPoly` has
length at most `bound`. -/
theorem length_shiftedLinearPoly_le_of_lt (q : ℕ) {bound xGuess : ℕ} (hx : xGuess < bound)
    (skipSecond : Option ℕ) :
    (shiftedLinearPoly q bound xGuess skipSecond).length ≤ bound :=
  length_shiftedLinearPoly_le_of_roots_lt <| by
    unfold shiftedRoots
    rw [List.length_map]
    exact length_filter_range_lt_of_false hx _ (by simp)

/-- When `x < bound`, `x` is omitted from the linear factors so
`shiftedLinearPoly q bound xGuess (some x)` has length at most `bound` regardless of `xGuess`. -/
theorem length_shiftedLinearPoly_some_le_of_lt (q : ℕ) {bound x : ℕ} (xGuess : ℕ)
    (hx : x < bound) :
    (shiftedLinearPoly q bound xGuess (some x)).length ≤ bound :=
  length_shiftedLinearPoly_le_of_roots_lt <| by
    unfold shiftedRoots
    rw [List.length_map]
    exact length_filter_range_lt_of_false hx _ (by simp)

private lemma list_prod_range_filter {M : Type*} [CommMonoid M] (bound : ℕ) (p : ℕ → Bool)
    (g : ℕ → M) :
    (((List.range bound).filter p).map g).prod =
      ∏ j ∈ Finset.univ.filter (fun j : Fin bound => p j.val = true), g j.val := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map]
  have hnodup : ((List.finRange bound).filter (p ∘ Fin.val)).Nodup :=
    (List.nodup_finRange bound).filter _
  rw [← List.prod_toFinset _ hnodup]
  congr 1
  ext j
  simp

/-- The polynomial represented by `shiftedLinearPoly q bound xGuess skipSecond` over `ZMod q`
equals the product of linear factors `X + (j - xGuess)` over all `j < bound` with `j ≠ xGuess` and
`j ∉ skipSecond`. -/
theorem ofCoeffList_shiftedLinearPoly {q : ℕ} [NeZero q] (bound xGuess : ℕ)
    (skipSecond : Option ℕ) :
    Polynomial.ofCoeffList
        ((shiftedLinearPoly q bound xGuess skipSecond).map (Nat.cast : ℕ → ZMod q)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin bound =>
        (decide (j.val ≠ xGuess) && match skipSecond with
          | none => true
          | some x => decide (j.val ≠ x)) = true),
        (Polynomial.X + Polynomial.C ((j.val : ZMod q) - (xGuess : ZMod q))) := by
  unfold shiftedLinearPoly shiftedRoots
  rw [ofCoeffList_foldl_polyMulLinear]
  have hinit : Polynomial.ofCoeffList (([1 % q] : List ℕ).map (Nat.cast : ℕ → ZMod q)) = 1 := by
    simp [Polynomial.ofCoeffList_cons, ZMod.natCast_mod]
  rw [hinit, mul_one, List.map_map]
  have hfn : ((fun c : ℕ => Polynomial.X + Polynomial.C (c : ZMod q)) ∘
      fun j : ℕ => (j + q - xGuess % q) % q) =
      fun j : ℕ => Polynomial.X + Polynomial.C ((j : ZMod q) - (xGuess : ZMod q)) := by
    ext j
    dsimp only [Function.comp_apply]
    rw [ZMod.natCast_add_sub_mod_eq_sub]
  rw [hfn, list_prod_range_filter]

/-- Evaluating `shiftedLinearPoly q bound xGuess skipSecond` at `α : ZMod q` equals the product
of `α + j - xGuess` over filtered `j < bound`. -/
theorem evalCoeffList_shiftedLinearPoly_aux {q : ℕ} [NeZero q] (bound xGuess : ℕ)
    (skipSecond : Option ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α
      ((shiftedLinearPoly q bound xGuess skipSecond).map Nat.cast) =
    ∏ j ∈ Finset.univ.filter (fun j : Fin bound =>
      (decide (j.val ≠ xGuess) && match skipSecond with
        | none => true
        | some x => decide (j.val ≠ x)) = true),
      (α + ((j.val : ZMod q) - (xGuess : ZMod q))) := by
  rw [← Polynomial.eval_ofCoeffList, ofCoeffList_shiftedLinearPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- Evaluating `shiftedLinearPoly q bound xGuess none` at `α : ZMod q` yields the product of
`α + j - xGuess` over all `j < bound` with `j ≠ xGuess`. -/
theorem evalCoeffList_shiftedLinearPoly_none {q : ℕ} [NeZero q] (bound xGuess : ℕ)
    (α : ZMod q) :
    Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess none).map Nat.cast) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess),
        (α + ((j.val : ZMod q) - (xGuess : ZMod q))) := by
  rw [evalCoeffList_shiftedLinearPoly_aux]
  congr 1
  ext j
  simp

/-- Multiplying the evaluation of `shiftedLinearPoly q bound xGuess (some x)` by `α + x - xGuess`
recovers the evaluation of `shiftedLinearPoly q bound xGuess none`. -/
theorem evalCoeffList_shiftedLinearPoly_some {q : ℕ} [NeZero q] {bound xGuess x : ℕ}
    (hx : x < bound) (hne : x ≠ xGuess) (α : ZMod q) :
    (α + ((x : ZMod q) - (xGuess : ZMod q))) *
      Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess (some x)).map Nat.cast) =
    Polynomial.evalCoeffList α ((shiftedLinearPoly q bound xGuess none).map Nat.cast) := by
  rw [evalCoeffList_shiftedLinearPoly_aux, evalCoeffList_shiftedLinearPoly_none]
  let S := Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess ∧ j.val ≠ x)
  have hS : Finset.univ.filter (fun j : Fin bound =>
      (decide (j.val ≠ xGuess) && decide (j.val ≠ x)) = true) = S := by
    ext j
    simp [S]
  rw [hS]
  have hins : Finset.univ.filter (fun j : Fin bound => j.val ≠ xGuess) =
      insert ⟨x, hx⟩ S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    rcases eq_or_ne j.val x with hj | hj <;> simp [hj, hne]
  have hnotmem : ⟨x, hx⟩ ∉ S := by
    simp [S]
  rw [hins, Finset.prod_insert hnotmem]

private lemma computableInPolyTime_shiftedRoots {γ : Type} {encIn : γ ↪ List Bool}
    {q bound xGuess : γ → ℕ} {skipSecond : γ → Option ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hxGuess : ComputableInPolyTime xGuess encIn encUnary)
    (hskip : ComputableInPolyTime skipSecond encIn (encSilentOption encUnary)) :
    ComputableInPolyTime
      (fun a => shiftedRoots (q a) (bound a) (xGuess a) (skipSecond a))
      encIn (encList encNat) := by
  realize_ppt [shiftedRoots]

/-- Computing the shifted linear-factor product polynomial `shiftedLinearPoly` runs in
polynomial time. -/
theorem computableInPolyTime_shiftedLinearPoly {γ : Type} {encIn : γ ↪ List Bool}
    {q bound xGuess : γ → ℕ} {skipSecond : γ → Option ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hxGuess : ComputableInPolyTime xGuess encIn encUnary)
    (hskip : ComputableInPolyTime skipSecond encIn (encSilentOption encUnary)) :
    ComputableInPolyTime
      (fun a => shiftedLinearPoly (q a) (bound a) (xGuess a) (skipSecond a))
      encIn (encList encNat) := by
  have hinit : ComputableInPolyTime (fun a => ([1 % q a] : List ℕ)) encIn (encList encNat) := by
    realize_ppt
  exact computableInPolyTime_foldl_polyMulLinear hq
    (computableInPolyTime_shiftedRoots hq hbound hxGuess hskip) hinit

end Cslib.Crypto.DodisYampolskiyVRF

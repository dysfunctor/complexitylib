/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.BorderCover

/-!
# Coefficient extraction and degeneration for copying a common label

The copying construction of [OpenAI2026EuclideanSpectrum] imposes one bounded integer equation
with the supplied diagonal tensor. It then specializes local integral weights at zero to
retain the copied label and the independent residual diagonal.

## Main results

* `sumWeightSlice_le_mul_push` selects one weight sum by a diagonal restriction.
* `PricedSpace.price_zeroFace_le` specializes to the zero weights on the support.
* `PricedSpace.price_zeroFace_le_of_legs` lets several marked legs share a party.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Copying a common label
  ][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Finset Polynomial

variable {K : Type*} {I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A bounded equation on the sum of local nonnegative integers is a restriction of a
diagonal: each of its `N` labels selects one interpolation node. -/
private theorem sumWeightIndicator_le_unit [Nonempty J] (t : PartyTensor K J)
    (w : ∀ j, t.Index j → ℕ) {N : ℕ} (u : Fin N ↪ K) (m : ℕ)
    (hN : ∀ x : ∀ j, t.Index j, ∑ j, w j (x j) < N) :
    t.withEntry (fun x => if ∑ j, w j (x j) = m then 1 else 0) ≤ unit K J N := by
  let j₀ := Classical.choice ‹Nonempty J›
  refine le_unit_iff.mpr ⟨fun a j x =>
    (if j = j₀ then (Lagrange.basis univ u a).coeff m else 1) * u a ^ w j x, fun x => ?_⟩
  have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (s := univ) (R := K) u.injective.injOn
    (q := X ^ ∑ j, w j (x j)) (by simpa using hN x) m
  simp only [coeff_X_pow, eval_pow, eval_X, Algebra.algebraMap_self, RingHom.id_apply,
    smul_eq_mul] at h
  rw [withEntry_entry]
  refine (if_congr eq_comm rfl rfl).trans (h.trans (sum_congr rfl fun a _ => ?_))
  rw [prod_mul_distrib, Fintype.prod_ite_eq', ← Finset.prod_pow_eq_pow_sum]

/-- Filtering an array on an arbitrary family of legs costs a diagonal on exactly those legs.
Several marked legs may share a site. Only `N` distinct field elements are needed. -/
theorem sumWeightSlice_le_mul_push [Nonempty J] (t : PartyTensor K I) (π : J → I)
    (w : ∀ j, t.Index (π j) → ℕ) {N : ℕ} (u : Fin N ↪ K) (m : ℕ)
    (hN : ∀ x : ∀ j, t.Index (π j), ∑ j, w j (x j) < N) :
    t.withEntry (fun x => if ∑ j, w j (x (π j)) = m then t.entry x else 0) ≤
      t * push π (unit K J N) := by
  let a : PartyTensor K J := { Index := fun j => t.Index (π j), entry := fun _ => 1 }
  let b := a.withEntry (fun x => if ∑ j, w j (x j) = m then 1 else 0)
  refine le_trans (b := t * push π b) ?_
    (mul_le_mul' le_rfl (push_le_push π (sumWeightIndicator_le_unit a w u m hN)))
  apply le_of_entry_eq (s := t.withEntry fun x => if ∑ j, w j (x (π j)) = m then t.entry x else 0)
    (t := t * push π b) (fun i x => (x, fun j => cast (congrArg t.Index j.property.symm) x))
  intro x
  change (if ∑ j, w j (x (π j)) = m then _ else 0) =
    t.entry x * (if ∑ j, w j (x (π j)) = m then 1 else 0)
  split <;> simp

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Keeping the zero face of a sum of local integral weights preserves any upper price bound
if the sum is nonnegative on the tensor support and the zero face is nonzero. The weights on
individual legs may be negative. -/
theorem PricedSpace.price_zeroFace_le (P : PricedSpace K Y)
    (z : I → Y) (t : PartyTensor K I) (w : ∀ i, t.Index i → ℤ)
    (hw : ∀ x, t.entry x ≠ 0 → 0 ≤ ∑ i, w i (x i))
    (hne : ∃ x, t.entry x ≠ 0 ∧ ∑ i, w i (x i) = 0) :
    P.price z (t.withEntry fun x => if ∑ i, w i (x i) = 0 then t.entry x else 0) ≤
      P.price z t := by
  rcases isEmpty_or_nonempty I with h | h
  · simp only [Finset.sum_of_isEmpty, ↓reduceIte]
    exact le_rfl
  set s := t.withEntry fun x => if ∑ i, w i (x i) = 0 then t.entry x else 0
  -- Shift each leg's weights by `d i` to make them nonnegative. The zero face is then the
  -- coefficient of `ε ^ D` of a diagonal cover of `t` by itself, and no lower power occurs.
  let d (i : I) : ℕ := ∑ a, (w i a).natAbs
  have hd (i : I) (a : t.Index i) : 0 ≤ w i a + d i := by
    have : (w i a).natAbs ≤ d i :=
      single_le_sum (f := fun a => (w i a).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  let D := ∑ i, d i
  have hcover : s.BorderCoveredBy D fun _ : Unit => t := by
    refine ⟨fun _ i (a b : t.Index i) => if b = a then X ^ (w i a + d i).toNat else 0,
      fun (x : ∀ i, t.Index i) k hk => ?_⟩
    have hdeg : ((∑ i, (w i (x i) + d i).toNat : ℕ) : ℤ) = ∑ i, w i (x i) + D := by
      simp only [D, Nat.cast_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hd i (x i))
    rw [Fintype.sum_unique]
    change (localApply (fun i (a b : t.Index i) => if b = a then X ^ (w i a + d i).toNat else 0)
      (fun y => C (t.entry y)) x).coeff k = _
    rw [localApply_map (fun i a => X ^ (w i a + d i).toNat) (fun _ a => a), prod_pow_eq_pow_sum,
      mul_comm, coeff_C_mul_X_pow]
    by_cases hx : t.entry x = 0
    · simp [s, hx]
    have := hw x hx
    simp only [s, withEntry_entry]
    split_ifs <;> first | rfl | omega
  have hF := (P.point z).apply_le_of_borderCoveredBy id s (fun q hq => absurd ⟨q, rfl⟩ hq)
    hcover (M := P.point z t) fun _ => le_rfl
  rw [Fintype.card_unit, Nat.cast_one, Real.one_rpow, one_mul] at hF
  obtain ⟨x, hx, hx0⟩ := hne
  have hpos : 0 < P.point z s := zero_lt_one.trans_le <|
    (P.point z).toUpperFunctional.one_le (y := x) (by simpa [s, hx0] using hx)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hF) (P.scale_nonneg z)

omit [DecidableEq J] in
/-- A zero face also allows repeated marked legs at one party: their local weights add. -/
theorem PricedSpace.price_zeroFace_le_of_legs (P : PricedSpace K Y)
    (z : I → Y) (t : PartyTensor K I) (π : J → I) (w : ∀ j, t.Index (π j) → ℤ)
    (hw : ∀ x, t.entry x ≠ 0 → 0 ≤ ∑ j, w j (x (π j)))
    (hne : ∃ x, t.entry x ≠ 0 ∧ ∑ j, w j (x (π j)) = 0) :
    P.price z (t.withEntry fun x => if ∑ j, w j (x (π j)) = 0 then t.entry x else 0) ≤
      P.price z t := by
  let W (i : I) (a : t.Index i) :=
    ∑ j : {j // π j = i}, w j (cast (congrArg t.Index j.property.symm) a)
  have he (x : ∀ i, t.Index i) : ∑ i, W i (x i) = ∑ j, w j (x (π j)) := by
    rw [← Fintype.sum_fiberwise π (fun j => w j (x (π j)))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    subst i
    rfl
  simpa only [he] using P.price_zeroFace_le z t W
    (fun x hx => (he x).ge.trans' (hw x hx)) (by simpa only [he] using hne)

end Cslib.PartyTensor

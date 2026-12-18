/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Unit
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Extension
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin

/-!
# The dimension bound for spectral points

Slice a local program along any one of its input ports. A cover of a diagonal then gives a
slice decomposition, with a different slicing direction allowed for every supplier.
Tao's diagonal theorem [Tao2016SliceRank] bounds the sum of the selected dimensions below.
This supplies a cover inequality for the weighted geometric mean of local dimensions,
even for zero dimensions or zero weights.
-/

public section

namespace Cslib.PartyTensor

open Finset Cslib.Combinatorics.SliceRankMethod

variable {K : Type*} [Field K] {r n : ℕ}

/-- In any cover of the diagonal with at least two parties, choosing one port per supplier
gives a sum of local dimensions at least the size of the diagonal. -/
theorem CoveredBy.unit_le_sum_card {κ : Type} [Fintype κ] {b : κ → PartyTensor K (Fin r)}
    (h : (unit K (Fin r) n).CoveredBy b) (hr : 2 ≤ r) (q : κ → Fin r) :
    n ≤ ∑ k, Fintype.card ((b k).Index (q k)) := by
  classical
  obtain ⟨f, hf⟩ := h
  let J := Σ k, (b k).Index (q k)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let u (k : κ) (a : (b k).Index (q k)) (x : Fin n) := (f k).matrix (q k) x a
  let v (k : κ) (a : (b k).Index (q k)) (z : {i // i ≠ q k} → Fin n) :=
    ∑ y : {y : ∀ p, (b k).Index p // y (q k) = a},
      (∏ i : {i // i ≠ q k}, (f k).matrix i.val (z i) (y.val i.val)) * (b k).entry y.val
  let S (j : J) (x : Fin r → Fin n) :=
    u j.1 j.2 (x (q j.1)) * v j.1 j.2 (fun i => x i.val)
  have hdiag (x : Fin r → Fin n) : (unit K (Fin r) n).entry x ≠ 0 ↔ ∀ i j, x i = x j := by
    rw [unit_entry]
    simp
  suffices HasOrderSliceRankLe K r (A := Fin n) (unit K (Fin r) n).entry (Fintype.card J) by
    simpa only [J, Fintype.card_sigma, Fintype.card_fin] using
      (hasOrderSliceRankLe_diagonal_iff K hr hdiag _).mp this
  refine ⟨fun i => q (e i).1, fun i => S (e i), fun i =>
    ⟨u _ (e i).2, v _ (e i).2, fun _ => rfl⟩, fun x => ?_⟩
  refine (hf x).trans ?_
  refine Eq.trans ?_ (e.sum_comp (fun j => S j x)).symm
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  unfold LocalMap.eval
  rw [← Fintype.sum_fiberwise (fun y : ∀ p, (b k).Index p => y (q k))]
  refine sum_congr rfl fun a _ => ?_
  dsimp only [S, u, v]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ (q k), y.property, mul_assoc]

namespace SpectralPoint

/-- Every distribution of weights on at least two parties admits a spectral point normalized
on all diagonals and bounded on every tensor by the weighted product of its dimensions. -/
theorem exists_le_dimension (K : Type*) [Field K] (hr : 2 ≤ r)
    (θ : Fin r → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1) :
    ∃ F : SpectralPoint K (Fin r),
      (∀ t : PartyTensor K (Fin r), F t ≤ ∏ i, (Fintype.card (t.Index i) : ℝ) ^ θ i) ∧
      ∀ n, F (unit K (Fin r) n) = n := by
  classical
  have : NeZero r := ⟨by lia⟩
  let cost (t : PartyTensor K (Fin r)) := ∏ i, (Fintype.card (t.Index i) : ℝ) ^ θ i
  refine exists_le_of_cover_bound cost (fun _ => prod_nonneg fun _ _ => by positivity)
    ?_ (unit K (Fin r)) antisymmRel_unit_one antisymmRel_unit_mul
    (fun n : ℕ => (n : ℝ)) Nat.cast_one Nat.cast_mul ?_ ?_
  · intro s t
    change (∏ i, (Fintype.card (s.Index i × t.Index i) : ℝ) ^ θ i) = _
    simp only [cost, Fintype.card_prod, Nat.cast_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => Real.mul_rpow (by positivity) (by positivity)
  · intro n
    change (∏ i, (Fintype.card (Fin n) : ℝ) ^ θ i) = _
    rw [← Real.rpow_sum_of_nonneg (by positivity) (fun i _ => hθ i), hs, Real.rpow_one,
      Fintype.card_fin]
  · intro n κ _ b hb
    choose q _ hq using fun k => exists_min_image univ
      (fun i => Fintype.card ((b k).Index i)) univ_nonempty
    have h := Nat.cast_le (α := ℝ) |>.mpr (hb.unit_le_sum_card hr q)
    rw [Nat.cast_sum] at h
    refine h.trans (sum_le_sum fun k _ => ?_)
    let d := Fintype.card ((b k).Index (q k))
    calc
      (d : ℝ) = ∏ i, (d : ℝ) ^ θ i := by
        rw [← Real.rpow_sum_of_nonneg (by positivity) (fun i _ => hθ i), hs, Real.rpow_one]
      _ ≤ cost (b k) := prod_le_prod₀ (fun _ _ => by positivity) fun i hi =>
        Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hq k i hi)) (hθ i)

end SpectralPoint

end Cslib.PartyTensor

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.DiagonalCopying
public import Mathlib.Analysis.Normed.Affine.Convex
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Copying
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal

/-!
# The triangle diagonal and convex hulls

The diagonal on three sites costs at most half their perimeter
[OpenAI2026EuclideanSpectrum, Mean width on Euclidean flats]. Over an infinite field one
can impose the arithmetic progression condition on the three wire labels by a single
quadratic degeneration. Every quadratic cross term is local to one of the three vertices.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Mean width on Euclidean
  flats][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset

variable {K Y : Type} [Field K] [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y)

private def edge (i j : Fin 3) (n : ℕ) : PartyTensor K (Fin 3) where
  Index _ := Fin n
  entry x := if x i = x j then 1 else 0

private theorem edge_le_wire (i j : Fin 3) (n : ℕ) :
    edge (K := K) i j n ≤ wire K n i j := by
  apply le_of_entry_eq (s := edge i j n) (t := wire K n i j) (fun _ a _ => a)
  intro x
  change Fin 3 → Fin n at x
  simp only [edge, wire]
  congr 1
  apply propext
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [eq_comm]

private theorem triangle_scaled [Infinite K] (z : Fin 3 → Y) (q : ℕ) (hq : 0 < q) :
    S.delta (univ.image z) * Real.log (q * q : ℕ) ≤
      (dist (z 0) (z 1) + dist (z 1) (z 2) + dist (z 2) (z 0)) * Real.log (2 * q : ℕ) := by
  classical
  let n := 2 * q
  have hn : 0 < n := Nat.mul_pos (by decide) hq
  let zero : Fin n := ⟨0, hn⟩
  let T := (edge (K := K) 0 1 n * edge 1 2 n) * edge 2 0 n
  let α := (Fin n × Fin n) × Fin n
  let ok (x : Fin 3 → α) := (x 0).1.1 = (x 1).1.1 ∧ (x 1).1.2 = (x 2).1.2 ∧
    (x 2).2 = (x 0).2
  have hT (x : Fin 3 → α) : T.entry x = if ok x then 1 else 0 := by
    change ((if (x 0).1.1 = (x 1).1.1 then (1 : K) else 0) *
      (if (x 1).1.2 = (x 2).1.2 then 1 else 0)) *
      (if (x 2).2 = (x 0).2 then 1 else 0) = _
    simp only [ok, ite_mul, one_mul, zero_mul, ite_and]
  -- The edge labels are i on 01, j on 12 and k on 20.
  let w : Fin 3 → ((Fin n × Fin n) × Fin n) → ℤ := ![
    fun x => (x.1.1 : ℤ) ^ 2 + 2 * (x.1.1 : ℤ) * x.2,
    fun x => 4 * (x.1.2 : ℤ) ^ 2 - 4 * (x.1.1 : ℤ) * x.1.2,
    fun x => (x.2 : ℤ) ^ 2 - 4 * (x.1.2 : ℤ) * x.2]
  let f (x : Fin 3 → α) : ℤ := (x 0).1.1 - 2 * ((x 1).1.2 : ℤ) + (x 2).2
  have hw (x : Fin 3 → α) (hx : ok x) : ∑ i, w i (x i) = f x ^ 2 := by
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, f, ← hx.1, ← hx.2.1, ← hx.2.2]
    ring
  let U := T.withEntry fun x => if ∑ i, w i (x i) = 0 then T.entry x else 0
  let x₀ := fun _ : Fin 3 => ((zero, zero), zero)
  have hx₀ : T.entry x₀ ≠ 0 := by simp [hT, ok, x₀]
  have hp := S.toPricedSpace.price_zeroFace_le z T w (fun x hx => ?_) ⟨x₀, hx₀, ?_⟩
  case refine_1 =>
    change Fin 3 → α at x
    rw [hw x (by simpa [hT] using hx)]
    exact sq_nonneg _
  case refine_2 => rw [hw x₀ ⟨rfl, rfl, rfl⟩]; simp [f, x₀, zero]
  let i (s : Fin q × Fin q) : Fin n := ⟨2 * s.1, by dsimp [n]; omega⟩
  let j (s : Fin q × Fin q) : Fin n := ⟨s.1 + s.2, by dsimp [n]; omega⟩
  let k (s : Fin q × Fin q) : Fin n := ⟨2 * s.2, by dsimp [n]; omega⟩
  let reg (s : Fin q × Fin q) : (Fin n × Fin n) × Fin n := ((i s, j s), k s)
  let G (s : Fin (q * q)) := reg (finProdFinEquiv.symm s)
  have hle : unit K (Fin 3) (q * q) ≤ U := by
    apply le_of_entry_eq (s := unit K (Fin 3) (q * q)) (t := U) (fun _ s => G s)
    intro y
    change Fin 3 → Fin (q * q) at y
    let s := fun p => finProdFinEquiv.symm (y p)
    let x := fun p => reg (s p)
    have hface : ok x ∧ f x = 0 ↔ ∀ a b, y a = y b := by
      constructor
      · rintro ⟨hok, hf⟩
        simp only [ok, f, x, reg, i, j, k, Fin.ext_iff] at hok hf
        have paired : s 0 = s 1 ∧ s 1 = s 2 := by
          simp only [Prod.ext_iff, Fin.ext_iff]
          omega
        have e01 := finProdFinEquiv.symm.injective paired.1
        have e12 := finProdFinEquiv.symm.injective paired.2
        simp [Fin.forall_fin_succ, e01, e12]
      · intro ha
        have he : ∀ p, x p = reg (s 0) := fun p => congrArg G (ha p 0)
        simp only [ok, f, he, reg, i, j, k, and_self, true_and]
        omega
    rw [unit_entry]
    change _ = if ∑ p, w p (x p) = 0 then T.entry x else 0
    by_cases hok : ok x
    · simp only [← hface, hok, true_and, hw x hok, sq_eq_zero_iff, hT, ite_true]
    · simp [← hface, hT, hok]
  have hq' : 0 < q * q := Nat.mul_pos hq hq
  have hu : (unit K (Fin 3) (q * q)).entry (fun _ => ⟨0, hq'⟩) ≠ 0 := by simp [unit_entry]
  have huprice := (S.toPricedSpace.price_le_of_le z hle hu).trans hp
  have he (a b : Fin 3) : (edge (K := K) a b n).entry (fun _ => zero) ≠ 0 := by simp [edge]
  have heprice (a b : Fin 3) :
      S.toPricedSpace.price z (edge a b n) ≤ dist (z a) (z b) * Real.log n :=
    (S.toPricedSpace.price_le_of_le z (edge_le_wire a b n) (he a b)).trans_eq
      (S.toPricedSpace_hasExactWirePrices.price_wire z a b hn)
  change S.delta _ * Real.log (S.point z (unit K (Fin 3) (q * q))) ≤
    S.toPricedSpace.price z T at huprice
  rw [S.delta_mul_log_unit _ _ hq', show S.toPricedSpace.price z T = _ from
    S.toPricedSpace.price_mul z (y := fun _ => (zero, zero)) (mul_ne_zero (he 0 1) (he 1 2))
      (he 2 0),
    S.toPricedSpace.price_mul z (he 0 1) (he 1 2)] at huprice
  change _ ≤ _ * Real.log n
  linarith only [huprice, heprice 0 1, heprice 1 2, heprice 2 0]

/-- **The triangle diagonal costs at most half its perimeter.** Specializing the three
wires to an arithmetic progression leaves a diagonal of size `q²` for wires of size `2q`. -/
theorem two_mul_delta_triple_le [Infinite K] (a b c : Y) :
    2 * S.delta {a, b, c} ≤ dist a b + dist b c + dist c a := by
  classical
  let z : Fin 3 → Y := ![a, b, c]
  have him : univ.image z = {a, b, c} := by
    rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [z]
  apply Cslib.ForMathlib.Real.le_of_mul_log_le_mul_log_mul two_ne_zero
  intro q hq
  have hh := S.triangle_scaled z q hq
  rw [him, Nat.cast_mul q q, Real.log_mul (by positivity) (by positivity), ← two_mul,
    ← mul_assoc, mul_comm _ (2 : ℝ)] at hh
  push_cast at hh
  exact hh

/-- Adding a point on a metric segment between two members of a finite set leaves its
diagonal price unchanged. -/
theorem delta_insert_eq_of_between [Infinite K] {V : Finset Y} {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (c : Y) (hc : dist a c + dist c b = dist a b) : S.delta (insert c V) = S.delta V := by
  have hpair : ({a, b} : Finset Y) ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
  have hinc := S.delta_insert_le (R := {a, b}) (insert_nonempty ..) hpair c
  rw [S.delta_pair] at hinc
  have ht := S.two_mul_delta_triple_le c a b
  rw [dist_comm c a, dist_comm b c] at ht
  exact le_antisymm (by linarith) (S.delta_mono (subset_insert ..))

/-- Convex-hull invariance of the diagonal rate on every isometric Euclidean patch. -/
theorem delta_insert_eq_of_mem_convexHull [Infinite K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) (e : E → Y)
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) {V : Finset E}
    (hV : V.Nonempty) (hVC : ↑V ⊆ C) {x : E} (hx : x ∈ convexHull ℝ (V : Set E)) :
    S.delta (insert (e x) (V.image e)) = S.delta (V.image e) := by
  classical
  let W := V.image e
  have hW : W.Nonempty := hV.image _
  let Z := {y ∈ C | S.delta (insert (e y) W) = S.delta W}
  suffices hs : convexHull ℝ (V : Set E) ⊆ Z from (hs hx).2
  refine convexHull_min (t := Z)
    (fun y hy => ⟨hVC hy, insert_eq_of_mem (mem_image_of_mem e hy) ▸ rfl⟩) ?_
  apply convex_iff_segment_subset.mpr
  intro a ha b hb c hc
  have hcC := hC.segment_subset ha.1 hb.1 hc
  refine ⟨hcC, le_antisymm ?_ (S.delta_mono (subset_insert ..))⟩
  let F := insert (e a) (insert (e b) W)
  have hF : S.delta F ≤ S.delta W := by
    have hinc := S.delta_insert_le hW (subset_insert (e b) W) (e a)
    rw [ha.2, hb.2] at hinc
    exact sub_nonpos.mp (hinc.trans (sub_self _).le)
  have hmetric : dist (e a) (e c) + dist (e c) (e b) = dist (e a) (e b) := by
    rw [he a ha.1 c hcC, he c hcC b hb.1, he a ha.1 b hb.1]
    exact dist_add_dist_of_mem_segment hc
  have hfree := S.delta_insert_eq_of_between (V := F) (mem_insert_self ..)
    (mem_insert_of_mem (mem_insert_self ..)) (e c) hmetric
  have hWF : W ⊆ F := (subset_insert (e b) W).trans (subset_insert ..)
  exact (S.delta_mono (insert_subset_insert _ hWF)).trans (hfree.le.trans hF)

end Cslib.PartyTensor.SpectralSpace

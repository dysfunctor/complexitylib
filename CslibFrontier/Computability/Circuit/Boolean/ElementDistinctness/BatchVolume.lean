/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TrivalentVolume
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.Sorting
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Tactic.Ring

/-!
# Trivalent volume of joint element-distinctness tests

The minimum ranges over every internal graph on the given exterior bits. Compiling the
sort-and-compare circuit and taking disjoint copies bounds this minimum over every commutative
semiring, uniformly in the number of copies. This is the initial network in the proof of
[OpenAI2026MatrixExponentNineFourths, Proposition 2.3].
-/

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter Frontier Frontier.OpenBitNetwork BitonicSort

/-- Number of exterior bits of one list: `2 ^ w` records of `2 * w` bits each. -/
public abbrev listBits (w : ℕ) : ℕ := 2 ^ w * (2 * w)

public theorem tendsto_listBits : Tendsto listBits atTop atTop :=
  tendsto_atTop_mono (fun w => (show w ≤ 2 * w by lia).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w))) tendsto_id

/-- Minimum exact trivalent volume over all internal graphs realizing `t` lists of
`2 ^ w` records of `2 * w` bits. The lists can share internal wires. -/
@[expose] public noncomputable def batchVolume (K : Type) [CommSemiring K] (w t : ℕ) : ℕ :=
  minTrivalentVolume (fun z : Fin t × Fin (listBits w) → Bool =>
    ∏ i : Fin t, if elementDistinctness (2 ^ w) (2 * w) (fun q => z (i, q)) then (1 : K) else 0)

/-- A one-list network gives a candidate for the minimum over singleton batches.
The extra list index changes neither the vertex set nor the number of wires. -/
public theorem batchVolume_one_le {K V E : Type} [CommSemiring K] [Fintype V] [Fintype E]
    [DecidableEq E] {w : ℕ} {N : OpenBitNetwork K (Fin (listBits w)) V E} (hN : N.Trivalent)
    (hD : ∀ x, N.contraction x = if elementDistinctness (2 ^ w) (2 * w) x then 1 else 0) :
    batchVolume K w 1 ≤ N.volume := by
  let e : Fin 1 × Fin (listBits w) ≃ Fin (listBits w) := Equiv.uniqueProd _ _
  obtain ⟨M, ht, hv, hc⟩ := N.exists_reindex hN e
  rw [← hv]
  apply minTrivalentVolume_le _ M ht
  intro x
  rw [hc, hD, Fin.prod_univ_one]
  rfl

private theorem exists_sorting_network (K : Type) [CommSemiring K] (w t : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork K (Fin t × Fin (arity w * (2 * w))) V E), M.Trivalent ∧
      (∀ z, M.contraction z = ∏ i : Fin t,
        if elementDistinctness (arity w) (2 * w) (fun q => z (i, q)) then 1 else 0) ∧
      M.volume ≤ t * (2 * (arity w * (2 * w)) + 8 * (sortingCircuit w (2 * w)).size + 5) := by
  let B := sortingCircuit w (2 * w)
  obtain ⟨_, _, _, _, _, P, ht, hp, hD⟩ := Compiler.exists_trivalent_openBitNetwork B
    interpretation K (Circuit.fanInAtMost_of_arity_le arity_le_two B)
  obtain ⟨_, _, _, _, _, M, hM, hm, hprod⟩ := P.exists_tensorPower ht t
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, M, hM, fun z => ?_,
    hm.trans (Nat.mul_le_mul_left t hp)⟩
  simpa only [hD, B, eval_sortingCircuit] using hprod z

/-- For every width and batch count, some trivalent network realizes the minimum joint volume. -/
public theorem exists_network_eq_batchVolume (K : Type) [CommSemiring K] (w t : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork K (Fin t × Fin (listBits w)) V E), M.Trivalent ∧
      (∀ z, M.contraction z = ∏ i : Fin t,
        if elementDistinctness (2 ^ w) (2 * w) (fun q => z (i, q)) then 1 else 0) ∧
      M.volume = batchVolume K w t := by
  obtain ⟨_, _, _, _, _, N, ht, hD, _⟩ := exists_sorting_network K w t
  unfold batchVolume listBits
  rw [← arity_eq_two_pow w]
  exact exists_volume_eq_minTrivalentVolume _ N ht hD

private theorem sorting_volume_le {w : ℕ} (hw : 0 < w) :
    2 * (arity w * (2 * w)) + 8 * (sortingCircuit w (2 * w)).size + 5 ≤
      128 * (2 ^ w * (2 * w)) * w ^ 2 := by
  have hc := four_mul_size_sortingCircuit w (2 * w)
  have hn : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [Nat.mul_ne_zero (by decide : 2 ≠ 0) hw.ne', ↓reduceIte] at hc
  generalize (sortingCircuit w (2 * w)).size = g at hc ⊢
  rw [arity_eq_two_pow]
  generalize 2 ^ w = n at hn hc ⊢
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one] at hc
  simp only [Nat.succ_eq_add_one] at hc ⊢
  ring_nf at hc ⊢
  lia

/-- The sorting construction in the proof of [OpenAI2026MatrixExponentNineFourths,
Proposition 2.3] gives volume at most `128 * t * n * w²` for `t` independent lists with
`n = listBits w = 2 ^ w * (2 * w)` exterior bits each. The bound holds for every batch count
and every positive width over any commutative semiring. -/
public theorem batchVolume_le_sorting (K : Type) [CommSemiring K] {w : ℕ} (hw : 0 < w) (t : ℕ) :
    batchVolume K w t ≤ t * (128 * listBits w * w ^ 2) := by
  obtain ⟨_, _, _, _, _, N, ht, hD, hv⟩ := exists_sorting_network K w t
  have h := (minTrivalentVolume_le _ N ht hD).trans (hv.trans (Nat.mul_le_mul_left t
    (sorting_volume_le hw)))
  unfold batchVolume listBits
  conv_lhs => rw [← arity_eq_two_pow w]
  exact h

end Cslib.Circuits.Boolean.ElementDistinctness

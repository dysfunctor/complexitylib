/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowFits

/-! # Word bounds for static halo, seed and half-arc entries -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

private theorem stride_le {n m : ℕ} (r : ℕ) (h : 0 < n * 2 ^ m) :
    2 ^ (m - r) ≤ n * 2 ^ m := by
  have hn : 0 < n := Nat.pos_of_mul_pos_right h
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans (Nat.le_mul_of_pos_left _ hn)

private theorem rows_stride_le (r port suffix : ℕ) (js : List ℕ) (n : ℕ)
    (i : Fin (guessRows port suffix js n)) :
    (rowsPermAffine r port suffix js n i).2.2 ≤ guessRows port suffix js n := by
  induction js generalizing n with
  | nil => simp [rowsPermAffine]
  | cons j js ih =>
    dsimp only [rowsPermAffine]
    split
    · rename_i h
      dsimp only [scaleAffine, bundleShiftAffine]
      rw [guessRows]
      refine (Nat.mul_le_mul_right _ (stride_le r ?_)).trans (Nat.le_add_right ..)
      exact Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
    · dsimp only [addAffine]
      refine (ih _ _).trans ?_
      rw [guessRows]
      exact Nat.le_add_left ..

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

private theorem word_stride_le {T : BlockTables K D} (v : T.Valid) (r rB n : ℕ)
    (i : Fin (headWords T rB n)) : (wordShiftAffine T r rB n i).2.2 ≤ headWords T rB n := by
  have hc : headWords T rB n = guessRows T.port rB T.degrees n * 8 +
      beforeRefresh T.degrees n * 2 ^ rB * (2 ^ T.port * Fintype.card D) := by
    have eq := congrArg (fun js => guessRows T.port rB js n) (degrees_cons v)
    unfold headWords BitInput.gCount BitInput.iCount
    rw [← eq]
  dsimp only [wordShiftAffine]
  split
  · dsimp only [scaleAffine]
    refine (Nat.mul_le_mul_right 8 (rows_stride_le _ _ _ _ _ _)).trans ?_
    rw [hc]
    exact Nat.le_add_right ..
  · rename_i h
    dsimp only [addAffine, scaleAffine]
    have hpos : 0 < beforeRefresh T.degrees n * 2 ^ rB * (2 ^ T.port * Fintype.card D) := by
      have hi := i.isLt.trans_eq hc
      omega
    rw [hc]
    exact (Nat.mul_le_mul_right _ (stride_le r (Nat.pos_of_mul_pos_right hpos))).trans
      (Nat.le_add_left ..)

/-- The stride is bounded even for a zero-length suffix, when all XOR offsets vanish. -/
theorem diagonal_bit_stride_le {T : BlockTables K D} (v : T.Valid) (r depth n W : ℕ)
    (i : Fin (guessBitCharge T r depth n W)) :
    let (_, _, stride) := bitShiftEntry T r depth n W i
    stride ≤ guessBitCharge T r depth n W := by
  induction depth generalizing n W with
  | zero => simp [bitShiftEntry]
  | succ depth ih =>
    dsimp only [bitShiftEntry]
    split
    · dsimp only [scaleAffine]
      refine (Nat.mul_le_mul_right _ (word_stride_le v _ _ _ _)).trans ?_
      rw [guessBitCharge]
      exact Nat.le_add_right ..
    · dsimp only [addAffine]
      refine (ih _ _ _).trans ?_
      rw [guessBitCharge]
      exact Nat.le_add_left ..

/-- Each halo descriptor fits using just the tape and suffix limits. -/
theorem diagonal_halo_entries {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    {r depth : ℕ} (hhigh : 2 ≤ T.inputLanes r depth) (Wd wc : ℕ)
    (hG : Fits wc (guessBitCharge T r depth (T.inputLanes r depth) Wd))
    (hr : Fits wc (2 ^ r)) (b : Fin (T.outputBases depth (T.inputLanes r depth))) :
    let entries := List.ofFn (orbitHaloEntry v e hhigh Wd b)
    entries.length ≤ unionLengthBound T depth Wd ∧
      ∀ p ∈ entries,
        let (offset, mask, stride) := p
        Fits wc offset ∧ Fits wc mask ∧ Fits wc stride := by
  intro entries
  refine ⟨List.length_ofFn.le.trans (unionLength_le v e _ _), ?_⟩
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have h := orbitHaloEntry_bounds v e hhigh Wd b i
  refine ⟨hG.of_le h.1.le, hr.of_le h.2.1.le, hG.of_le ?_⟩
  exact diagonal_bit_stride_le v _ _ _ _ _

/-- Each half-arc descriptor fits using the prefix and suffix limits. -/
theorem diagonal_recv_entries {outB deg r : ℕ} (L : Level outB deg r) (wc : ℕ)
    (he : Fits wc (outB * deg * 2 ^ r)) (hr : Fits wc (2 ^ r)) (b : Fin outB) :
    let entries := List.ofFn (levelArcEntry L b)
    entries.length ≤ deg + deg ∧ ∀ p ∈ entries, Fits wc p.1 ∧ Fits wc p.2 := by
  intro entries
  refine ⟨List.length_ofFn.le, ?_⟩
  intro p hp
  obtain ⟨side, rfl⟩ := List.mem_ofFn.mp hp
  have h := levelArcEntry_bounds L b side
  exact ⟨he.of_le ((Nat.le_add_right ..).trans h.1), hr.of_le h.2.le⟩

section Seeds

variable [ScalarIndex K]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid)
  {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
  {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
  {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
  {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}

/-- The encoded cursor and lane values of every seed fit in a single word each. -/
theorem diagonal_seed_entries
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (wc : ℕ) (hf : Fits wc (2 ^ T.inputLanes r depth))
    (l : ℕ) (b : Fin (T.outputBases depth (T.inputLanes r depth))) :
    let entries := (orbitSeedBits canonicalOrders v fixed b l).map
      fun q => (q.1, BitString.lsbValue q.2)
    entries.length ≤ BinaryLane.divisor T.degrees ^ depth ∧
      ∀ p ∈ entries, Fits wc p.1 ∧ Fits wc p.2 := by
  simp only [orbitSeedBits, ownerSeedBits, List.length_map, List.getD_eq_getElem?_getD]
  cases h : (orbitOwnerTable canonicalOrders v fixed b)[l]? with
  | none => simp
  | some row =>
    have hrow := List.mem_of_getElem? h
    refine ⟨length_le_divisor_of_mem_orbitOwnerTable canonicalOrders v fixed hrow, ?_⟩
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    have hlt := cursor_lt_of_mem_orbitOwnerTable canonicalOrders v fixed hrow hq
    refine ⟨hf.of_le (hlt.le.trans Nat.lt_two_pow_self.le), hf.of_le ?_⟩
    rw [BitString.lsbValue_ofFn]
    exact (BitString.equivFin _ q.2).isLt.le

end Seeds

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

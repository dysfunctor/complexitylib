/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordHistory

/-!
# Counting contraction records in a weighted iteration

The record count follows the chosen history of the physical tensor network. At
depth zero an original vertex costs one occurrence. Each block's recursive
count charges its local maps and fields and all old vertices at their owners.
A fixed exponential bound applies independently of input size or term choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open RotationMap Finset

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- A common amplification for the records and maximum wire width in one full block. -/
def recordGrowth := max 2 (max B.fieldGrowth
  ((refreshRecordCount (2 ^ B.port) B.degree (Fintype.card D) + 1) *
    prefixRecordFactor B.port B.degrees))

namespace VertexIteration

variable {B}

/-- The total occurrences of old tensors, maps and fields at a terminal position
of the actual selected layout history. -/
noncomputable def recordCost {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F) :
    (Fin n × BitString (B.inputLanes r t) → ℕ) → Fin (B.outputBases t n) × BitString r → ℕ :=
  match history with
  | .nil _ => id
  | .cons block rest =>
    let next := recordCost rest
    fun old => next (block.recordCost old)
termination_by structural history

variable {r t n : ℕ} {L : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t L F)

/-- With at most `a` records initially at any vertex, each terminal contraction
has at most the block amplification to the depth times `a` records. -/
theorem recordCost_le : ∀ old {a : ℕ}, 0 < a → (∀ u, old u ≤ a) → ∀ v,
    history.recordCost old v ≤ B.recordGrowth ^ t * a := by
  induction history with
  | nil L =>
    intro old a _ h v
    simpa only [recordCost, id_eq, pow_zero, one_mul] using h v
  | cons block rest ih =>
    intro old a ha h v
    have hb (u) : block.recordCost old u ≤ B.recordGrowth * a :=
      (block.recordCost_le old ha h u).trans (Nat.mul_le_mul_right a
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hg : 0 < B.recordGrowth := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
    simpa only [recordCost, pow_succ, Nat.mul_assoc] using
      ih (block.recordCost old) (Nat.mul_pos hg ha) hb v

end VertexIteration

/-- Under binary ports, the same expanded network family satisfies the contraction
identity, total wire bound, maximum field width and recursive occurrence bound.
The finite coefficient field and both constants are chosen once. -/
theorem exists_binary_record_bound (h : PartyTensor.HasPorts (AlgebraicClosure (ZMod 2))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField 2 e) D) (_ : B.Valid) (C : ℝ), 0 ≤ C ∧ 2 ≤ B.recordGrowth ∧
      ∀ (r t n : ℕ) (_ : 0 < n) (L : Level n B.degree (B.inputLanes r t))
        (N : L.Network (GaloisField 2 e)),
        ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.outputBases t n) B.degree r)
          (M : (i : I) → (F i).Network (GaloisField 2 e))
          (paths : (i : I) → VertexIteration B r t L (F i)),
          N.value = ∑ i, (M i).value ∧
          (∀ i v, (paths i).recordCost (fun _ => 1) v ≤ B.recordGrowth ^ t) ∧
          (∀ i, (2 : ℝ) ^ t * (∑ a, ((M i).width a : ℝ)) ≤
            √N.energy + C * (n * 2 ^ B.inputLanes r t : ℕ)) ∧
          ∀ W, (∀ a, N.width a ≤ W) → ∀ i a,
            (M i).width a + 1 ≤ B.recordGrowth ^ t * (W + 1) := by
  obtain ⟨e, he, D, fi, de, B, v, C, hC, bounds⟩ := exists_binary_iteration h
  refine ⟨e, he, D, fi, de, B, v, C, hC, le_max_left _ _, fun r t n hn L N => ?_⟩
  obtain ⟨I, fi, F, M, paths, val, _, total, widths⟩ := bounds r t n hn L N
  refine ⟨I, fi, F, M, paths, val, fun i u => ?_, total, fun W hw i a => ?_⟩
  · simpa only [Nat.mul_one] using (paths i).recordCost_le (fun _ => 1) Nat.zero_lt_one
      (fun _ => le_rfl) u
  · have hg : B.fieldGrowth ≤ B.recordGrowth := (le_max_left _ _).trans (le_max_right _ _)
    exact (widths W hw i a).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg t))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnerQuery
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Reading a selected shrinking owner from allocated graph tables

For each old vertex index the placement scan reads its base color and offset,
and the target base and lane displacement at its extracted slot. The two-word
output is the exact placement record used by the stable preimage sort.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open BitString (zmodEquivFin)
open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

/-- Bases of the four input arrays. Entries in the two arc arrays are indexed in
base-major order with one record per outgoing slot. -/
structure Tables where
  colors : ℕ
  offsets : ℕ
  targets : ℕ
  shifts : ℕ

namespace Tables

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

/-- The input arrays occupy memory below the given limit. -/
structure Allocated (T : Tables) (n d limit : ℕ) : Prop where
  colors : T.colors + n ≤ limit
  offsets : T.offsets + n ≤ limit
  targets : T.targets + n * d ≤ limit
  shifts : T.shifts + n * d ≤ limit

/-- Increasing the memory limit preserves all four allocation bounds. -/
theorem Allocated.mono {T : Tables} {n d lo hi : ℕ} (h : T.Allocated n d lo)
    (le : lo ≤ hi) : T.Allocated n d hi :=
  ⟨h.colors.trans le, h.offsets.trans le, h.targets.trans le, h.shifts.trans le⟩

/-- Physical contents of the four input arrays for the selected shrinking layout. -/
structure Holds (mem : ℕ → ℕ) : Prop where
  color (x : Fin n) : mem (T.colors + x.val) = (step.geometry.color x).val
  offset (x : Fin n) : mem (T.offsets + x.val) = (zmodEquivFin _ (step.geometry.offset x)).val
  target (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.targets + (x.val * 2 ^ j + i.val)) = (A.base (x, i)).1.val
  shift (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.shifts + (x.val * 2 ^ j + i.val)) = (BitString.equivFin _ (A.shift (x, i))).val

private theorem arc_lt (x : Fin n) (i : Fin (2 ^ j)) : x.val * 2 ^ j + i.val < n * 2 ^ j :=
  calc
    _ < (x.val + 1) * 2 ^ j := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ x.isLt

/-- The four tables survive any changes at or beyond their allocation limit. -/
theorem holds_of_agree {limit : ℕ} {mem mem' : ℕ → ℕ}
    (alloc : T.Allocated n (2 ^ j) limit) (tables : T.Holds step mem)
    (agree : ∀ a < limit, mem' a = mem a) : T.Holds step mem' := by
  constructor
  · intro x
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.colors)).trans
      (tables.color x)
  · intro x
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.offsets)).trans
      (tables.offset x)
  · intro x i
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left (arc_lt x i) _) alloc.targets)).trans
      (tables.target x i)
  · intro x i
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left (arc_lt x i) _) alloc.shifts)).trans
      (tables.shift x i)

end Tables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

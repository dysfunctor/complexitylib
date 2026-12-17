/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitControl
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Relate the countdown of native visits to the actual public frame image
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep

namespace InputWords

/-- Exact contents of a write interval and preservation of all exterior addresses. -/
structure Writes (img : InputWords) (base : ℕ) (before after : ℕ → ℕ) : Prop where
  contents : img.At base after
  outside : ∀ a, a < base ∨ base + img.size ≤ a → after a = before a

theorem Writes.append {a b : InputWords} {addr : ℕ} {x y z : ℕ → ℕ}
    (h : a.Writes addr x y) (k : b.Writes (addr + a.size) y z) : (a.append b).Writes addr x z := by
  constructor
  · apply append_of_at _ k.contents
    intro j
    exact (k.outside _ (Or.inl (Nat.add_lt_add_left j.isLt _))).trans (h.contents j)
  · intro p loc
    change p < addr ∨ addr + (a.size + b.size) ≤ p at loc
    exact (k.outside p (by omega)).trans (h.outside p (by omega))

theorem writes_empty (addr : ℕ) (mem : ℕ → ℕ) : empty.Writes addr mem mem :=
  ⟨fun i => Fin.elim0 i, fun _ _ => rfl⟩

end InputWords

namespace Visit.Schedule

open Control

variable {K D : Type} [Fintype D]

theorem positive_next (T : BlockTables K D) {n : ℕ} (h : 0 < n) : 0 < T.nextBases n :=
  h.trans_le (T.le_nextBases n)

end Visit.Schedule
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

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

theorem Writes.eq_install {a : InputWords} {addr : ℕ} {x y : ℕ → ℕ} (h : a.Writes addr x y) :
    y = a.install addr x := by
  funext i
  by_cases inside : addr ≤ i ∧ i - addr < a.size
  · let j : Fin a.size := ⟨i - addr, inside.2⟩
    have eq : addr + j.val = i := by dsimp [j]; omega
    exact (eq ▸ h.contents j).trans (eq ▸ (a.installed addr x j).symm)
  · have out : i < addr ∨ addr + a.size ≤ i := by omega
    exact (h.outside _ out).trans (a.outside addr x out).symm

end InputWords

namespace Visit.Schedule

open Control

variable {K D : Type} [Fintype D]

def image (T : BlockTables K D) (i t : Params) (s : State) (depth : ℕ) :=
  publicFrames T i t s.suffix s.shapes depth s.n s.cursor s.raw

def following (T : BlockTables K D) (i t : Params) (s : State) (k : ℕ) :=
  advance T i t (counted s k)

theorem positive_next (T : BlockTables K D) {n : ℕ} (h : 0 < n) : 0 < T.nextBases n :=
  h.trans_le (T.le_nextBases n)

theorem image_one (T : BlockTables K D) (i t : Params) (s : State) :
    image T i t s 1 = (row T i t false (counted s 0)).append InputWords.empty := rfl

theorem image_step (T : BlockTables K D) (i t : Params) (s : State) (k : ℕ) (pos : 0 < s.n) :
    image T i t s (k + 2) = (row T i t true (counted s k)).append
      (image T i t (following T i t s k) (k + 1)) := by
  have ne := Nat.ne_of_gt (positive_next T pos)
  change _ = (InputWords.mk _ (if T.nextBases s.n = 0 then _ else _)).append _
  simp only [ne, ↓reduceIte]
  rfl

/-- Maximum of the phase bounds over the actual linked visits and the single terminal visit. -/
def peak (T : BlockTables K D) (i t : Params) (lb fb : State → ℕ) : ℕ → State → ℕ
  | 0, s => fb (counted s 0)
  | k + 1, s => max (lb (counted s k)) (peak T i t lb fb k (following T i t s k))

end Visit.Schedule
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

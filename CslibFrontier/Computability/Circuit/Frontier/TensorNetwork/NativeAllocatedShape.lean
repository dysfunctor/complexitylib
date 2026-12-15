/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionAllocator
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionAllocator
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables

/-!
# Initialize the shape grid at its computed butterfly address

The fixed driver first locates the end of both selected input tapes. Native register copies
feed its computed pointer to the grid writer, whose bank starts cleared.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.AllocatedShape

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Fintype D]

private def inputs : Fin 3 → Fin 19 := ![Allocator.shapes, 6, 7]

def code (T : BlockTables K D) : Code .exact 22 :=
  NativeOrdered.handoff Allocator.rootCode (NativeShapeGrid.code (fun z => (T.grid.shape z).bound))
    inputs 0

@[expose] def initial (T : BlockTables K D) (i t : Params) (b r depth : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (Allocator.initial T i t b r depth 0 mem) (fun _ : Fin 3 => 0)

/-- The four allocator outputs needed by the subsequent root and loop initialization. -/
structure Starts (y : Data 22) (h g wb base : ℕ) : Prop where
  height : y.regs 18 = h
  guessing : y.regs 12 = g
  widths : y.regs 15 = wb
  baseAddr : y.regs 17 = base

theorem exec [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (b r k : ℕ) (mem : ℕ → ℕ) {w : ℕ} :
    let depth := k + 1
    let h := T.inputLanes r depth
    let s := inputEnd T i t b r depth h
    let cells := (T.grid.resolution + 1) * (T.grid.resolution + 1)
    Fits w (h * 2 ^ h) → Fits w (s + cells) → (∀ z, Fits w (T.grid.shape z).bound) →
    ∃ y, ExecWithin w (code T) (initial T i t b r depth mem) y
        (6 * depth + 15 + (4 + (3 * cells + 1))) ∧
      y.mem = NativeShapeGrid.install (fun z => (T.grid.shape z).bound) s mem ∧
      Starts y h (b + rowSize i t T * depth) (s + cells) b := by
  intro depth h s cells volume room values
  obtain ⟨z, alloc, addr, same⟩ := Allocator.root_exec T v i t b r k mem volume room
  have zero : z.regs 6 = 0 := alloc.regs_eq (by decide)
  have one : z.regs 7 = 1 := alloc.regs_eq (by decide)
  obtain ⟨u, grid, data⟩ := NativeShapeGrid.exec (fun z => (T.grid.shape z).bound) s mem room values
  have view : (⟨fun j => z.regs (inputs j), z.mem⟩ : Data 3) = NativeShapeGrid.initial s mem := by
    apply Data.ext _ same
    funext j
    fin_cases j
    · exact addr.shape
    · exact zero
    · exact one
  obtain ⟨last, run, out, saved⟩ := NativeOrdered.handoff_exec inputs 0 alloc (view.symm ▸ grid)
  have baseAt : z.regs 17 = b := alloc.regs_eq (by decide)
  exact ⟨last, run, (congrArg Data.mem out).trans data,
    (congrFun saved 18).trans addr.lanes, (congrFun saved 12).trans addr.guessing,
    (congrFun saved 15).trans addr.widths, (congrFun saved 17).trans baseAt⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.AllocatedShape

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRoot
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compute the starting registers of the butterfly driver

The fixed startup program computes the arc count, the root array addresses, and all graph
workspace addresses. Its registers supply the complete root bank and the loop cursor.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.Startup

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock

private def result (h j port wb base guess : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  let d := 2 ^ j
  let bd := h * d
  let arcs := bd * 2 ^ h
  let rb := wb + arcs
  let graph := rb + arcs
  let inc := graph + bd + bd + bd
  let col := inc + 2 * bd
  ⟨![0, 1, h, d, 2 ^ h, rb, graph, bd, graph + bd, graph + bd + bd, inc, col, col + h,
    col + h + h, d + d, 2 * d + 1 + j, 2 ^ tagBits d, wb, port, guess, base, 2, arcs], mem⟩

private def rootSources : Fin 81 → Fin 23 :=
  Fin.append
    (Fin.append ![0, 22, 4, 3, 2, 17, 5, 18, 1, 21, 0, 0, 0, 0, 0, 0, 0]
      ![0, 7, 4, 3, 5, 6, 8, 9, 1, 0, 0, 0, 0, 0])
    (Fin.append ![0, 7, 3, 6, 9, 10, 1, 0, 0, 0]
      (Fin.append ![0, 0, 0, 0, 0, 0, 0, 10, 11, 13, 0, 2, 14, 1, 0, 0, 0]
        ![0, 3, 6, 9, 8, 12, 15, 16, 0, 0, 0, 0, 0, 13, 2, 1, 0, 0, 0, 0, 0, 0, 0]))

-- Reduce the registers of the four graph passes in their physical order.
private theorem rootView (h j r port wb base guess : ℕ) (mem : ℕ → ℕ) (bits : shrinkBits j r = h) :
    (fun i => (result h j port wb base guess mem).regs (rootSources i)) =
      (rootInitial h j r port wb mem).regs := by
  funext i
  fin_cases i <;> first
    | rfl
    | (change 2 ^ h = 2 ^ shrinkBits j r; rw [bits])
    | (change 2 ^ j + 2 ^ j = Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j)); simp)

/-- A scalar upper bound for all 81 root registers, including the graph scratch address. -/
def registerBound (h j port wb : ℕ) : ℕ :=
  let d := 2 ^ j
  rootBase h d wb + 5 * (h * d) + h + h + 2 ^ h + (2 * d + 1 + j) + 2 ^ tagBits d + port + 2

theorem rootRegs_le (h j r port wb : ℕ) (mem : ℕ → ℕ) (bits : shrinkBits j r = h) (i : Fin 81) :
    (rootInitial h j r port wb mem).regs i ≤ registerBound h j port wb := by
  let d := 2 ^ j
  let bd := h * d
  let arcs := bd * 2 ^ h
  let graph := wb + arcs + arcs
  let limit := graph + 5 * bd + h + h + 2 ^ h + (2 * d + 1 + j) + 2 ^ tagBits d + port + 2
  have small (q : Fin 23) : (result h j port wb 0 0 mem).regs q ≤ limit := by
    fin_cases q <;> dsimp [result, limit, graph, arcs, bd, d] <;>
      generalize 2 ^ tagBits (2 ^ j) = tags <;> generalize 2 ^ h = lanes <;>
      generalize 2 ^ j = deg <;> omega
  exact (congrFun (rootView h j r port wb 0 0 mem bits) i) ▸ small (rootSources i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.Startup

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRoot
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphRegisterRow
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

/-- Input scalars include the allocator's height, width-array base and guessing-tape base. -/
@[expose] def initial (h j port wb base guess : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  let d := 2 ^ j
  ⟨![0, 1, h, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, d + d, 2 * d + 1 + j, 2 ^ tagBits d,
    wb, port, guess, base, 2, 0], mem⟩

private abbrev unit : Fin 23 := 1
private abbrev height : Fin 23 := 2
private abbrev degree : Fin 23 := 3
private abbrev spanReg : Fin 23 := 4
private abbrev routes : Fin 23 := 5
private abbrev graphReg : Fin 23 := 6
private abbrev darts : Fin 23 := 7
private abbrev shifts : Fin 23 := 8
private abbrev inverse : Fin 23 := 9
private abbrev incoming : Fin 23 := 10
private abbrev colors : Fin 23 := 11
private abbrev offsets : Fin 23 := 12
private abbrev scratch : Fin 23 := 13
private abbrev widths : Fin 23 := 17
private abbrev count : Fin 23 := 22

def code : Code .exact 23 := ram_exact[
  spanReg ← unit <<< height; darts ← height * degree; count ← darts * spanReg;
  routes ← widths + count; graphReg ← routes + count;
  shifts ← graphReg + darts; inverse ← shifts + darts; incoming ← inverse + darts;
  colors ← incoming + darts; colors ← colors + darts;
  offsets ← colors + height; scratch ← offsets + height]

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

/-- The graph scratch address bounds every intermediate addition and multiplication. -/
private theorem computes {w : ℕ} (h j port wb base guess : ℕ) (mem : ℕ → ℕ)
    (span : Fits w (2 ^ h)) (room : Fits w ((result h j port wb base guess mem).regs 13)) :
    Exec w code (initial h j port wb base guess mem) (result h j port wb base guess mem) 12 := by
  let bd := h * 2 ^ j
  let arcs := bd * 2 ^ h
  let rb := wb + arcs
  let graph := rb + arcs
  let inc := graph + bd + bd + bd
  let col := inc + 2 * bd
  change Fits w (col + h + h) at room
  have fits_of_le (x : ℕ) (le : x ≤ col + h + h) := room.of_le le
  have arcFit := fits_of_le arcs (by dsimp [col, inc, graph, rb]; omega)
  have bdFit := fits_of_le bd (by dsimp [col, inc]; omega)
  have rbFit := fits_of_le rb (by dsimp [col, inc, graph]; omega)
  have graphFit := fits_of_le graph (by dsimp [col, inc]; omega)
  have shiftFit := fits_of_le (graph + bd) (by dsimp [col, inc]; omega)
  have invFit := fits_of_le (graph + bd + bd) (by dsimp [col, inc]; omega)
  have incFit := fits_of_le inc (by dsimp [col]; omega)
  have halfFit := fits_of_le (inc + bd) (by dsimp [col]; omega)
  have colFit := fits_of_le col (by omega)
  have offFit := fits_of_le (col + h) (by omega)
  let x := initial h j port wb base guess mem
  have o : x.regs 1 = 1 := rfl
  have n : x.regs 2 = h := rfl
  have d : x.regs 3 = 2 ^ j := rfl
  have b : x.regs 17 = wb := rfl
  change Exec w code x _ _
  apply WP.Exact.exec
  wram_exec [code, o, n, d, b, show 1 <<< h = 2 ^ h by simp [Nat.shiftLeft_eq], span,
    show h * 2 ^ j = bd from rfl, bdFit, show bd * 2 ^ h = arcs from rfl, arcFit,
    show wb + arcs = rb from rfl, rbFit, show rb + arcs = graph from rfl, graphFit,
    shiftFit, invFit, show graph + bd + bd + bd = inc from rfl, incFit, halfFit,
    show inc + bd + bd = col by dsimp [col]; omega, colFit, offFit, room]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def rootSources : Fin 81 → Fin 23 :=
  Fin.append
    (Fin.append ![0, 22, 4, 3, 2, 17, 5, 18, 1, 21, 0, 0, 0, 0, 0, 0, 0]
      ![0, 7, 4, 3, 5, 6, 8, 9, 1, 0, 0, 0, 0, 0])
    (Fin.append ![0, 7, 3, 6, 9, 10, 1, 0, 0, 0]
      (Fin.append ![0, 0, 0, 0, 0, 0, 0, 10, 11, 13, 0, 2, 14, 1, 0, 0, 0]
        ![0, 3, 6, 9, 8, 12, 15, 16, 0, 0, 0, 0, 0, 13, 2, 1, 0, 0, 0, 0, 0, 0, 0]))

/-- Every scratch register in the loop starts at zero. Its last three registers hold the
two public row boundaries and the unit increment. -/
def sources (rows : ℕ) : Fin (81 + (rows + 3)) → Fin 23 :=
  Fin.append rootSources (Fin.append (fun _ : Fin rows => 0) ![20, 19, 1])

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

/-- The twelve arithmetic instructions establish the exact arguments of the physical root
and of the first register reload, preserving memory. -/
theorem exec {w : ℕ} (h j r port wb base rows depth : ℕ) (mem : ℕ → ℕ)
    (bits : shrinkBits j r = h) (bounded : (rootInitial h j r port wb mem).Bounded w) :
    let g := base + rows * depth
    ∃ y, ExecWithin w code (initial h j port wb base g mem) y 12 ∧
      (⟨fun i => y.regs (sources rows i), y.mem⟩ : Data _) =
        NativeOrdered.banks (rootInitial h j r port wb mem)
          (Loop.initial (r := rows) base depth mem).regs := by
  intro g
  have span := bounded.1 (2 : Fin 81)
  have room := bounded.1 (50 : Fin 81)
  let y := result h j port wb base g mem
  refine ⟨y, (computes h j port wb base g mem span room).within, ?_⟩
  refine Data.ext ?_ rfl
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa only [sources, NativeOrdered.banks, Fin.append_left] using
      congrFun (rootView h j r port wb base g mem bits) a
  · simp only [sources, NativeOrdered.banks, Fin.append_right, Loop.initial]
    refine Fin.addCases (fun a => ?_) (fun c => ?_) b
    · simp only [Fin.append_left]
      rfl
    · simp only [Fin.append_right]
      fin_cases c <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.Startup

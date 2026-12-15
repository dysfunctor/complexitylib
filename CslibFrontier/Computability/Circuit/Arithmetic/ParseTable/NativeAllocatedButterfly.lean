/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAllocatedShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Start the physical butterfly program from public scalar inputs

The allocator supplies the dynamic addresses and height. Eight additional registers hold the
fixed degree parameters and the physical input port width. Native register copies initialize
the entire root and loop bank before the first visit.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.Startup

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock

variable {K D : Type} [Fintype D]

@[expose] def constants (j port : ℕ) : Fin 8 → ℕ :=
  let d := 2 ^ j
  Function.update ![0, 1, 2, d, d + d, 2 * d + 1 + j, 2 ^ tagBits d, 0] 7 port

private def inputs : Fin 23 → Fin 30 :=
  ![22, 23, 18, 25, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 26, 27, 28, 15, 29, 12, 17, 24, 22]

def prepare (T : BlockTables K D) : Code .exact 53 :=
  NativeOrdered.handoff ((AllocatedShape.code T).rename (Fin.castAdd 8)) code inputs 0

@[expose] def seed (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ)
    (mem : ℕ → ℕ) : Data 53 :=
  NativeOrdered.banks (NativeOrdered.banks (AllocatedShape.initial T i t base suffix depth mem)
    (constants (T.degrees.headD T.port) port)) (fun _ : Fin 23 => 0)

def driver {rows : ℕ} (T : BlockTables K D) (p : Code .exact (81 + (rows + 3))) :=
  NativeOrdered.handoff (prepare T) p (fun a => Fin.natAdd 30 (sources rows a)) 0

@[expose] def driverInitial (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ)
    (mem : ℕ → ℕ) := NativeOrdered.banks (seed T i t base suffix depth port mem)
      (fun _ : Fin (81 + (rowSize i t T + 3)) => 0)

/-- Supply the selected iteration with its actual initial memory and registers. -/
theorem driver_exec [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (i t : Params)
    (base suffix k port : ℕ) (mem : ℕ → ℕ) {w time : ℕ}
    {p : Code .exact (81 + (rowSize i t T + 3))} {z : Data _} :
    let depth := k + 1
    let h := T.inputLanes suffix depth
    let j := T.degrees.headD T.port
    let r := laneBits T.port (T.inputLanes suffix k) T.degrees.tail
    let rows := rowSize i t T
    let shapes := inputEnd T i t base suffix depth h
    let cells := (T.grid.resolution + 1) * (T.grid.resolution + 1)
    let wb := shapes + cells
    let installed := NativeShapeGrid.install (fun a => (T.grid.shape a).bound) shapes mem
    Fits w (h * 2 ^ h) → Fits w wb → (∀ a, Fits w (T.grid.shape a).bound) →
    (rootInitial h j r port wb installed).Bounded w →
    ExecWithin w p (NativeOrdered.banks (rootInitial h j r port wb installed)
      (Loop.initial (r := rows) base depth installed).regs) z time →
    ∃ y, ExecWithin w (driver T p) (driverInitial T i t base suffix depth port mem) y
        ((6 * depth + 15 + (4 + (3 * cells + 1)) + (24 + 12)) +
          ((81 + (rows + 3) + 1) + time)) ∧ y.mem = z.mem := by
  intro depth h j r rows shapes cells wb installed volume room values bounded next
  obtain ⟨u, grid, same, starts⟩ := AllocatedShape.exec T v i t base suffix k mem volume room values
  let extras := constants j port
  let state := NativeOrdered.banks u extras
  have banks := NativeOrdered.banks_exec grid extras
  let g := base + rows * depth
  have view : (⟨fun a => state.regs (inputs a), state.mem⟩ : Data 23) =
      initial h j port wb base g installed := by
    refine Data.ext (funext fun a => ?_) same
    fin_cases a <;> first | rfl | exact starts.height | exact starts.widths |
      exact starts.guessing | exact starts.baseAddr
  have bits : shrinkBits j r = h := by
    change _ = laneBits T.port (T.inputLanes suffix k) T.degrees
    conv_rhs => rw [degrees_cons v]
    rfl
  obtain ⟨a, setup, root⟩ := exec h j r port wb base rows depth installed bits bounded
  obtain ⟨b, prepared, upper, _⟩ := NativeOrdered.handoff_exec inputs 0 banks (view.symm ▸ setup)
  have registers (q : Fin 23) : b.regs (Fin.natAdd 30 q) = a.regs q :=
    congrFun (congrArg Data.regs upper) q
  have memEq : b.mem = a.mem := congrArg Data.mem upper
  have args : (⟨fun q => b.regs (Fin.natAdd 30 (sources rows q)), b.mem⟩ : Data _) =
      NativeOrdered.banks (rootInitial h j r port wb installed)
        (Loop.initial (r := rows) base depth installed).regs :=
    (Data.ext (funext fun q => registers (sources rows q)) memEq).trans root
  obtain ⟨y, entire, out, _⟩ := NativeOrdered.handoff_exec
    (fun q => Fin.natAdd 30 (sources rows q)) 0 prepared (args.symm ▸ next)
  exact ⟨y, entire, congrArg Data.mem out⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.Startup

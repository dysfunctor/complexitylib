/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshRegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit the refresh bank from the beginning of a shrinking visit

The old width and routing addresses are calculated from the full interior degree list.
Only the original count, suffix, workspace base, raw tape and destination are dynamic inputs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
namespace ComputedRefresh

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Fintype D]

private abbrev nodes : Fin 41 := 29
private abbrev factor : Fin 41 := 40
private def countCode : Code .exact 41 := ram_exact[nodes ← nodes * factor]

private def inputs : Fin 29 → Fin 41 :=
  ![27, 28, 29, 30, 31, 27, 32, 18, 19, 33, 34, 35, 36, 37, 38, 27, 27, 27, 27, 27, 27,
    27, 27, 27, 27, 27, 27, 39, 28]

def code : Code .exact (41 + 29) :=
  NativeOrdered.handoff (.seq (TerminalArena.code.rename (Fin.castAdd 14)) countCode)
    RefreshRow.code inputs 0

private def extra (T : BlockTables K D) (n suffix raw dst : ℕ) : Fin 14 → ℕ :=
  let out := 2 ^ T.port
  ![0, 1, n, out, suffix, T.degree, raw, (T.slots (.inl ())).val, out * Fintype.card D,
    out * T.degree, T.power * T.resolution, T.power, dst,
    beforeRefresh T.degrees.tail (2 ^ tagBits T.degree)]

def initial (T : BlockTables K D) (n suffix base raw dst : ℕ) (mem : ℕ → ℕ) :=
  let p := TerminalArena.plan T.port T.degrees.tail (T.degrees.headD T.port)
  let a := TerminalArena.initial p n T.port suffix base mem
  NativeOrdered.banks (NativeOrdered.banks a (extra T n suffix raw dst)) (fun _ : Fin 29 => 0)

/-- The resulting 93 words are the concrete refresh initial state in the selected driver
frame, including both addresses of the previous shrinking output. -/
theorem exec (T : BlockTables K D) (x : FrameLayout) (dst : ℕ) (mem : ℕ → ℕ) {w : ℕ}
    (span : Fits w (2 ^ (T.port + x.suffix)))
    (space : Fits w (x.work T).arrays.routes.route) (room : Fits w (dst + 93)) :
    ∃ y, ExecWithin w code (initial T x.n x.suffix x.cursor.base x.raw dst mem) y 258 ∧
      y.mem = ScratchInput.installPrefix mem ((List.ofFn (x.refreshWords T)).getD · 0) dst 93 ∧
      RefreshRow.Pointers (y.comap (Fin.natAdd 41)) (x.work T).arrays.routes.route
        (x.nodes T * 2 ^ T.port * T.degree * 2 ^ x.suffix) (dst + 93) := by
  let N := x.nodes T
  let a := x.arena T
  have cap := space
  change Fits w (workspace a N T.port x.suffix T.degree (Fintype.card D) x.raw).arrays.routes.route
    at cap
  have capRoutes : Fits w a.routes := cap.of_le (by simp only [workspace]; omega)
  have region : N * 2 ^ x.suffix ≤
      (workspace a N T.port x.suffix T.degree (Fintype.card D) x.raw).arrays.routes.route := by
    simp only [workspace]
    omega
  have capN := cap.of_le ((Nat.le_mul_of_pos_right N (Nat.two_pow_pos x.suffix)).trans region)
  have capSuffix := span.of_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left _ _))
  obtain ⟨z, calcArena, data, same⟩ := TerminalArena.exec T.grid T.port x.suffix T.degrees.tail
    x.n (T.degrees.headD T.port) x.cursor mem span capRoutes
  let extras := extra T x.n x.suffix x.raw dst
  let b := NativeOrdered.banks z extras
  have widths : b.regs 18 = a.widths := congrArg Arena.widths data
  have routes : b.regs 19 = a.routes := congrArg Arena.routes data
  have mult : x.n * beforeRefresh T.degrees.tail (2 ^ tagBits T.degree) = N :=
    (beforeRefresh_scale ..).symm
  have mul : Exec w countCode b (b.set nodes N) 1 := by
    have nAt : b.regs nodes = x.n := rfl
    have fAt : b.regs factor = beforeRefresh T.degrees.tail (2 ^ tagBits T.degree) := rfl
    apply WP.Exact.exec
    wram_exec [countCode, nAt, fAt, mult, capN]
    rfl
  have prep := (NativeOrdered.banks_exec calcArena extras).seq mul.within
  have view : (⟨fun q => (b.set nodes N).regs (inputs q), (b.set nodes N).mem⟩ : Data 29) =
      RefreshRow.initial a N T.port x.suffix T.degree (Fintype.card D) T.resolution T.power
        (T.slots (.inl ())).val x.raw dst mem := by
    refine Data.ext (funext fun q => ?_) same
    fin_cases q <;> first | rfl | exact widths | exact routes
  obtain ⟨u, write, bytes, ptrs⟩ := RefreshRow.exec a N T.port x.suffix T.degree (Fintype.card D)
    T.resolution T.power (T.slots (.inl ())).val x.raw dst mem capSuffix space room
  obtain ⟨y, run, endView, _⟩ := NativeOrdered.handoff_exec inputs 0 prep (view.symm ▸ write)
  exact ⟨y, run, (congrArg Data.mem endView).trans bytes, endView.symm ▸ ptrs⟩

end ComputedRefresh
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedRefreshRow
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphRegisterRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Emit the complete suffix of a driver row from visit dimensions

The refresh writer computes its own terminal arena. Its live route pointer, arc count, and
row pointer then feed the graph writer. No intermediate workspace pointers are inputs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
namespace ComputedSuffix

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Fintype D]

private abbrev route : Fin 82 := 66
private abbrev arcs : Fin 82 := 58
private abbrev suffixReg : Fin 82 := 74
private abbrev bits : Fin 82 := 75
private abbrev graph : Fin 82 := 80
private abbrev laneCount : Fin 82 := 81

private def bridge : Code .exact 82 := ram_exact[
  graph ← route + arcs; laneCount ← bits + suffixReg]

private def inputs : Fin 21 → Fin 82 :=
  ![70, 71, 72, 73, 70, 66, 80, 70, 70, 70, 70, 70, 70, 70, 76, 77, 78, 81, 79, 68, 71]

private def extra (T : BlockTables K D) (next suffix : ℕ) : Fin 12 → ℕ :=
  let j := T.degrees.headD T.port
  let d := 2 ^ j
  ![0, 1, next, d, suffix, laneBits T.port 0 T.degrees.tail, d + d, 2 * d + 1 + j,
    2 ^ tagBits d, shrinkBits j 0, 0, 0]

def code : Code .exact (82 + 21) := NativeOrdered.handoff
  (.seq (ComputedRefresh.code.rename (Fin.castAdd 12)) bridge) GraphRow.completeCode inputs 0

def initial (T : BlockTables K D) (n current start raw dst next suffix : ℕ) (mem : ℕ → ℕ) :=
  let low := ComputedRefresh.initial T n current start raw dst mem
  NativeOrdered.banks (NativeOrdered.banks low (extra T next suffix)) (fun _ : Fin 21 => 0)

/-- All 157 words follow the supplied shrinking prefix. The native computation preserves
that prefix and all memory past the row. -/
theorem exec (T : BlockTables K D) (i t : Params) (x : FrameLayout) (next suffix base : ℕ)
    (mem : ℕ → ℕ) {w : ℕ} :
    let dst := base + registers i t T.degrees.tail
    let j := T.degrees.headD T.port
    let r := laneBits T.port suffix T.degrees.tail
    let actual := if next = 0 then x.lastWords T i t else x.linkWords T i t next suffix
    (InputWords.mk _ (x.shrinkWords T i t)).At base mem →
    Fits w (2 ^ (T.port + x.suffix)) → Fits w (x.frontier T) → Fits w r →
    Fits w (dst + 93 + 64) →
    (0 < next → Fits w (x.frontier T + 5 * (next * 2 ^ j) + next + next) ∧
      Fits w (2 ^ shrinkBits j r)) →
    ∃ y, ExecWithin w code
        (initial T x.n x.suffix x.cursor.base x.raw dst next suffix mem) y 423 ∧
      (InputWords.mk (rowSize i t T) actual).At base y.mem ∧
      ∀ a, a < dst ∨ dst + 157 ≤ a → y.mem a = mem a := by
  intro dst j r actual shrink span space rFit room nextFit
  have routeFit := space.of_le (Nat.le_add_right (x.work T).arrays.routes.route _)
  obtain ⟨z, refresh, bytes, ptr⟩ := ComputedRefresh.exec T x dst mem span routeFit
    (room.of_le (Nat.le_add_right ..))
  have core : (InputWords.mk _ (x.words T i t)).At base z.mem := by
    rw [bytes]
    exact InputWords.complete_at _ _ _ _ _ shrink
      (List.ofFn_fin_append (x.shrinkWords T i t) (x.refreshWords T))
  let extras := extra T next suffix
  let b := NativeOrdered.banks z extras
  let after := (b.set graph (x.frontier T)).set laneCount r
  have rb : b.regs route = (x.work T).arrays.routes.route := ptr.route
  have arc : b.regs arcs = x.nodes T * 2 ^ T.port * T.degree * 2 ^ x.suffix := ptr.count
  have dest : b.regs 68 = dst + 93 := ptr.dest
  have moved : Exec w bridge b after 2 := by
    have fixed : b.regs bits = laneBits T.port 0 T.degrees.tail := rfl
    have rest : b.regs suffixReg = suffix := rfl
    apply WP.Exact.exec
    wram_exec [bridge, rb, arc, show (x.work T).arrays.routes.route +
      x.nodes T * 2 ^ T.port * T.degree * 2 ^ x.suffix = x.frontier T from rfl, space,
      fixed, rest, (laneBits_eq T.port suffix T.degrees.tail).symm, rFit]
    rfl
  have produced := (NativeOrdered.banks_exec refresh extras).seq moved.within
  obtain ⟨u, write, row, frame⟩ := GraphRow.complete_exec T i t x next suffix base z.mem
    core (by simpa only [dst, Nat.add_assoc] using room) nextFit
  have addr : base + (registers i t T.degrees.tail + 93) = dst + 93 := (Nat.add_assoc ..).symm
  rw [addr] at write frame
  have view : (⟨fun q => after.regs (inputs q), after.mem⟩ : Data 21) =
      GraphRow.initial next j r (x.work T).arrays.routes.route (x.frontier T) (dst + 93) z.mem := by
    refine Data.ext (funext fun q => ?_) rfl
    fin_cases q <;> first | rfl | exact rb | exact dest
  obtain ⟨y, run, out, _⟩ := NativeOrdered.handoff_exec inputs 0 produced (view.symm ▸ write)
  have same : y.mem = u.mem := congrArg Data.mem out
  refine ⟨y, run, same.symm ▸ row, ?_⟩
  intro a ha
  rw [same, frame _ (by omega), bytes]
  exact ScratchInput.installPrefix_outside (by omega)

end ComputedSuffix
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

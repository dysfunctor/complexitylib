/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyFrameSeed
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionAllocator
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration

/-!
# Generate the public register image from base, suffix, depth and port
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameAllocator

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock

variable {K D : Type} [Fintype D]

def scalars (base suffix depth port : ℕ) : Fin 4 → ℕ := ![depth, suffix, base, port]

def initial (T : BlockTables K D) (i t : Params) (extra base suffix depth port : ℕ)
    (mem : ℕ → ℕ) : Data (23 + (9 + extra)) :=
  NativeOrdered.banks (NativeOrdered.banks (Allocator.initial T i t base suffix depth 0 mem)
    (scalars base suffix depth port)) (fun _ => 0)

private def sources (extra : ℕ) : Fin (9 + extra) → Fin 23 :=
  Fin.append ![18, 12, 13, 14, 15, 21, 20, 19, 22] (fun _ => 0)

def frames (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ) :=
  let a := FrameSeed.fields T i t base suffix depth port
  Visit.Schedule.image T i t (FrameSeed.state T a) depth

theorem frames_eq (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ) :
    let a := FrameSeed.fields T i t base suffix depth port
    frames T i t base suffix depth port =
      layoutFrames T i t (rootLayouts T i t suffix depth a.height port base a.shapes a.widths) :=
  rfl

theorem frames_size (T : BlockTables K D) (i t : Params) (base suffix depth port : ℕ) :
    (frames T i t base suffix depth port).size = rowSize i t T * depth := publicFrames_size ..

/-- The native allocator and countdown write the actual complete register image, leaving the
private tape contents and every other exterior word intact. -/
theorem writer_with_capacity [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid)
    (i t : Params) :
    ∃ (extra cost : ℕ) (p : Code .exact (23 + (9 + extra))),
      ∀ base suffix k port (mem : ℕ → ℕ) w,
        let depth := k + 1
        let a := FrameSeed.fields T i t base suffix depth port
        Fits w (a.height * 2 ^ a.height) → Fits w a.widths →
        Fits w (FrameSeed.writerBound T i t a) →
        ∃ y, ExecWithin w p (initial T i t extra base suffix depth port mem) y
          (cost * (depth + 1)) ∧
          y.mem = (frames T i t base suffix depth port).install base mem := by
  obtain ⟨extra, per, prog, run⟩ := FrameSeed.writer_with_capacity T i t
  let alloc := Allocator.rootCode.rename (Fin.castAdd 4)
  refine ⟨extra, per + (6 + 15 + (9 + extra + 1)), NativeOrdered.handoff alloc prog
    (sources extra) 0, ?_⟩
  intro base suffix k port mem w depth a volume room capacity
  obtain ⟨z, start, addresses, kept⟩ := Allocator.root_exec T v i t base suffix k mem volume room
  let save := scalars base suffix depth port
  let u := NativeOrdered.banks z save
  let x : Data (9 + extra) := ⟨fun j => u.regs (sources extra j), u.mem⟩
  have input (j : Fin 9) : x.regs (j.castAdd extra) = FrameSeed.words a j := by
    change u.regs (Fin.append _ _ (j.castAdd extra)) = _
    rw [Fin.append_left]
    fin_cases j <;> first | rfl | exact addresses.lanes | exact addresses.guessing |
      exact addresses.indices | exact addresses.shape | exact addresses.widths
  have pos : 0 < a.height := Nat.zero_lt_two.trans_le
    (T.inputLanes_two_le v suffix depth (Nat.zero_lt_succ k))
  obtain ⟨out, written, content⟩ := run a x w input pos capacity
  obtain ⟨y, both, high, _⟩ := NativeOrdered.handoff_exec (sources extra) 0
    (NativeOrdered.banks_exec start save) written
  refine ⟨y, both.mono ?_, (congrArg Data.mem high).trans (content.trans ?_)⟩
  · change 6 * depth + 15 + ((9 + extra + 1) + per * (depth + 1)) ≤ _
    simp only [Nat.add_mul, Nat.mul_succ]
    omega
  · exact congrArg ((frames T i t base suffix depth port).install base) kept

/-- Package the allocator and writer with their root capacity. -/
theorem exists_writer [Field K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (i t : Params) :
    ∃ (extra cost : ℕ) (p : Code .exact (23 + (9 + extra))) (bound : FrameSeed.Fields → ℕ),
      ∀ base suffix k port (mem : ℕ → ℕ) w,
        let depth := k + 1
        let a := FrameSeed.fields T i t base suffix depth port
        Fits w (a.height * 2 ^ a.height) → Fits w a.widths → Fits w (bound a) →
        ∃ y, ExecWithin w p (initial T i t extra base suffix depth port mem) y
          (cost * (depth + 1)) ∧
          y.mem = (frames T i t base suffix depth port).install base mem := by
  obtain ⟨extra, cost, p, run⟩ := writer_with_capacity T v i t
  exact ⟨extra, cost, p, FrameSeed.writerBound T i t, run⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.FrameAllocator

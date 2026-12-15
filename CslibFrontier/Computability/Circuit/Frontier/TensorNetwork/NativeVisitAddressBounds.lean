/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames

/-!
# Linear space for all public visit frontiers

The terminal arena, refreshed arrays and next graph have fixed coefficients at each block.
Summing their allocation over the decreasing position counts gives a linear address bound.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Address

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

abbrev plan := TerminalArena.plan T.port T.degrees.tail (T.degrees.headD T.port)

def volumeFactor :=
  let p := plan T
  let d := 2 ^ T.port
  let a := ArenaSetup.scales p.degree d
  let u := beforeRefresh T.degrees.tail (2 ^ tagBits T.degree)
  p.volume + p.nodes * d * (a.widths + a.count) +
    u * (d * d + 4 + d * Fintype.card D + 2 * d * T.degree)

def nodeFactor :=
  (plan T).perNode + (beforeRefresh T.degrees 1 * 2 ^ T.port) *
    (5 * 2 ^ T.degrees.headD T.port + 2)

def fixed :=
  (plan T).fixed + 18 + 2 * 2 ^ T.port * T.degree + length (2 ^ T.degrees.headD T.port)

def unit := volumeFactor T + nodeFactor T + fixed T

/-- Exact space charged to a linked visit including its successor graph scratch. -/
theorem step_eq (x : FrameLayout) :
    (x.nextCursor T (T.nextBases x.n)).base = x.cursor.base +
      (x.n * 2 ^ x.suffix) * volumeFactor T + x.n * nodeFactor T + fixed T := by
  have nodes : x.nodes T = x.n * beforeRefresh T.degrees.tail (2 ^ tagBits T.degree) :=
    beforeRefresh_scale ..
  have bases : T.nextBases x.n = x.n * (beforeRefresh T.degrees 1 * 2 ^ T.port) :=
    T.nextBases_eq_mul_one x.n
  dsimp only [FrameLayout.nextCursor, entryCursor, NativeChildGraph.rawGraph,
    NativeNextLabels.frontier, NativeNextLabels.scratchBase, NativeNextLabels.labelBase,
    FrameLayout.frontier, FrameLayout.work, workspace]
  rw [nodes, bases]
  simp only [FrameLayout.arena, TerminalArena.finalArena_eq, ← ArenaSetup.layout_eq,
    ArenaSetup.layout, TerminalArena.Plan.base, volumeFactor, nodeFactor, fixed, plan, pow_add]
  ring

theorem step_le (x : FrameLayout) (pos : 0 < x.n) :
    (x.nextCursor T (T.nextBases x.n)).base ≤ x.cursor.base + (x.n * 2 ^ x.suffix) * unit T := by
  let V := x.n * 2 ^ x.suffix
  have nle : x.n ≤ V := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have node := Nat.mul_le_mul_right (nodeFactor T) nle
  have constant := Nat.le_mul_of_pos_left (fixed T) (pos.trans_le nle)
  rw [step_eq]
  dsimp only [unit]
  simp only [Nat.mul_add]
  dsimp only [V] at node constant
  omega

/-- The furthest address reached by any visit lies within a fixed number of words per
original position beyond the initial cursor. -/
theorem schedule_le [Field K] [DecidableEq D] (v : T.Valid) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) (hn : 0 < n) :
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      (x.nextCursor T (T.nextBases x.n)).base ≤
        c.base + 2 * (n * 2 ^ T.inputLanes suffix depth) * unit T := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    let r := T.inputLanes suffix k
    let vol := n * 2 ^ T.inputLanes suffix (k + 1)
    let child := T.nextBases n * 2 ^ r
    let s : FrameLayout := ⟨n, r, c, raw, shapes⟩
    let next := s.nextCursor T (T.nextBases n)
    have mono : r ≤ T.inputLanes suffix (k + 1) := by
      simp only [r, T.inputLanes_eq, Nat.succ_mul]
      omega
    have head : next.base ≤ c.base + vol * unit T :=
      (step_le T s hn).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) mono))) _)
    have half : child * 2 ≤ vol :=
      (Nat.mul_le_mul_left child v.positions.le).trans_eq (T.positions_eq n r).symm
    have saved : 2 * child * unit T ≤ vol * unit T := by
      simpa only [Nat.mul_comm 2 child] using Nat.mul_le_mul_right (unit T) half
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · change next.base ≤ c.base + 2 * vol * unit T
      rw [Nat.mul_assoc]
      omega
    · have bound := ih (T.nextBases n) next (raw + s.indexWords T)
        (Schedule.positive_next T hn) x tail
      change _ ≤ next.base + 2 * child * unit T at bound
      change _ ≤ c.base + 2 * vol * unit T
      rw [Nat.mul_assoc 2 vol]
      omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Address

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compute the terminal workspace of an entire shrinking block

For fixed tables the contribution of every interior degree can be collected in advance.
The terminal cursor is affine in the initial base, node count and suffix volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.TerminalArena

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

structure Plan where
  degree : ℕ
  nodes : ℕ
  volume : ℕ
  perNode : ℕ
  fixed : ℕ

def Plan.base (p : Plan) (n suffix start : ℕ) :=
  start + n * 2 ^ suffix * p.volume + n * p.perNode + p.fixed

/-- Contributions of one interior level, including the next graph and its coloring scratch. -/
def step (j next port : ℕ) (js : List ℕ) : Plan :=
  let d := 2 ^ next
  let nodes := 2 ^ tagBits (2 ^ j)
  let a := ArenaSetup.scales j d
  ⟨next, nodes, 2 ^ shrinkBits next (laneBits port 0 js) * (a.widths + 2 * a.count),
    nodes * (5 * d + 2), 18 + length d⟩

theorem step_base {K : Type} (S : ShrinkGrid K) (c : Cursor) (n j next port suffix : ℕ)
    (js : List ℕ) :
    (advance S c n j next (laneBits port suffix js)).base =
      (step j next port js).base n suffix c.base := by
  let d := 2 ^ next
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let r := shrinkBits next (laneBits port suffix js)
  let a := arena n j r d c.base
  change NativeNextLabels.frontier nodes next
    ((NativeChildGraph.rawGraph (a.routes + a.count) (nodes * d)).inverse + nodes * d) = _
  have bits : r = shrinkBits next (laneBits port 0 js) + suffix := by
    rw [show r = shrinkBits next (laneBits port suffix js) from rfl, laneBits_eq port suffix js]
    simp only [shrinkBits, Nat.add_assoc]
  dsimp only [NativeNextLabels.frontier, NativeNextLabels.scratchBase, NativeNextLabels.labelBase,
    NativeChildGraph.rawGraph, a]
  rw [← ArenaSetup.layout_eq n j r d c.base]
  simp only [ArenaSetup.layout, Plan.base, step, bits, pow_add, nodes, d]
  ring

def compose (a b : Plan) : Plan :=
  ⟨b.degree, a.nodes * b.nodes, a.volume + a.nodes * b.volume,
    a.perNode + a.nodes * b.perNode, a.fixed + b.fixed⟩

def plan (port : ℕ) : List ℕ → ℕ → Plan
  | [], j => ⟨j, 1, 0, 0, 0⟩
  | next :: js, j => compose (step j next port js) (plan port js next)

/-- Collapse the genuine sequence of cursor advances, including every intermediate graph. -/
theorem finalArena_eq {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ)
    (n j : ℕ) (c : Cursor) :
    let p := plan port js j
    finalArena S port suffix js n j c =
      arena (n * p.nodes) p.degree (port + suffix) (2 ^ port) (p.base n suffix c.base) := by
  induction js generalizing n j c with
  | nil => simp [plan, finalArena, Plan.base]
  | cons next js ih =>
    simp only [finalArena, ih, step_base, plan, compose]
    congr 1
    · change n * 2 ^ tagBits (2 ^ j) * _ = n * (2 ^ tagBits (2 ^ j) * _)
      exact Nat.mul_assoc ..
    · simp only [Plan.base, step]
      ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.TerminalArena

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets

/-!
# Physical handoff between two selected blocks of the same tables

A refreshed graph and network determine the next admitted widths and routes. The linking
program labels that graph above the completed block, preserving its full output region.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- First free word after the refreshed route array. -/
def FrameLayout.frontier (x : FrameLayout) (T : BlockTables K D) :=
  (x.work T).arrays.routes.route + x.nodes T * 2 ^ T.port * T.degree * 2 ^ x.suffix

namespace Capacity

omit [Field K] [DecidableEq D] in
/-- Every word of the final shrinking arena lies below the refreshed frontier. -/
theorem arenaEnd_le_frontier (T : BlockTables K D) (x : FrameLayout) :
    (x.arena T).routes + (x.arena T).count ≤ x.frontier T := by
  obtain ⟨count, _, _⟩ := final_layout T.grid T.port x.suffix T.degrees.tail x.n
    (T.degrees.headD T.port) x.cursor
  change (x.arena T).count = x.nodes T * 2 ^ T.port * 2 ^ (T.port + x.suffix) at count
  rw [count]
  dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
  omega

end Capacity

omit [Field K] [DecidableEq D] in
/-- The current workspace starts no later than its first free word. -/
theorem FrameLayout.base_le_frontier (x : FrameLayout) (T : BlockTables K D) :
    x.cursor.base ≤ x.frontier T := by
  have low : x.cursor.base ≤ (x.arena T).routes :=
    (final_layout T.grid T.port x.suffix T.degrees.tail x.n (T.degrees.headD T.port) x.cursor).2.2
  exact low.trans ((Nat.le_add_right ..).trans (Capacity.arenaEnd_le_frontier T x))

/-- Append the next routing and graph setup to the current core register bank. -/
def FrameLayout.linkWords (x : FrameLayout) (T : BlockTables K D) (i t : Params)
    (nextNodes nextSuffix : ℕ) :=
  (NativeNextLabels.routeInitial (⟨x.words T i t, fun _ => 0⟩ : Data _)
    nextNodes (T.degrees.headD T.port) (laneBits T.port nextSuffix T.degrees.tail)
    (x.work T).arrays.routes.route (x.frontier T)).regs

namespace Stage

def frontier (s : Stage T v) := s.layoutArgs.frontier T

theorem base_le_frontier (s : Stage T v) : s.cursor.base ≤ s.frontier :=
  s.layoutArgs.base_le_frontier T

/-- Adjacent stages share the actual refreshed mathematical network and its physical
width base. Graph initialization starts directly at the predecessor's first free word. -/
structure Follows (s u : Stage T v) : Prop where
  nodes : u.n = s.nodes * 2 ^ T.port
  lanes : shrinkBits (T.degrees.headD T.port) (laneBits T.port u.suffix T.degrees.tail) = s.suffix
  graph : HEq u.A s.graph
  network : HEq u.N s.network
  cursor : u.cursor = entryCursor u.n (T.degrees.headD T.port) s.frontier
    s.work.arrays.widths.width u.cursor.guesses u.cursor.widthBound

omit [Field K] in
/-- Transport dense widths and routes between equal numbered networks. -/
theorem transport_tapes {n m d r k : ℕ} {A : Level n d r} {B : Level m d k}
    {N : A.Network K} {M : B.Network K} (hn : n = m) (hr : r = k)
    (ha : HEq A B) (hm : HEq N M) (mem : ℕ → ℕ) (widths routes : ℕ)
    (ws : ∀ a, mem (widths + (arcNumber _ _ _ a).val) = M.width a)
    (rs : ∀ a, mem (routes + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) :
    (∀ a, mem (widths + (arcNumber _ _ _ a).val) = N.width a) ∧
    (∀ a, mem (routes + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (A.route a)).val) := by
  subst m k
  cases eq_of_heq ha
  cases eq_of_heq hm
  exact ⟨ws, rs⟩

/-- The native input row for a linked visit includes the two graph initializer banks. -/
def linkWords (s u : Stage T v) (i t : Params) :=
  s.layoutArgs.linkWords T i t u.n u.suffix

-- Compare register banks across the route scanner and graph label initializer.
/-- The selected block and the graph initializer give the next block its complete memory
precondition without receiving an intermediate graph or width tape as input. -/
theorem link_exec {s u : Stage T v} (h : Follows s u) {i t : Params} {w : ℕ}
    {edgeNumbers : D ≃ Fin (Fintype.card D)} {p : Code .exact (registers i t T.degrees.tail + 93)}
    {x y : Data _} (run : ExecWithin w p x y (s.cost i t)) (words : x.regs = s.words i t)
    (out : s.Output edgeNumbers x.mem y.mem)
    (bounded : ∀ a, u.N.width a ≤ u.cursor.widthBound)
    (matched : MatchesGuessTape T.grid (.cons u.step u.after) u.N u.M
      (fun a col => y.mem (u.cursor.guesses + a.val * 8 + col.val)))
    (shape : NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
      u.shapes y.mem)
    (gEnd : u.cursor.guesses + guessRows T.port u.suffix
      ((T.degrees.headD T.port) :: T.degrees.tail) u.n * 8 ≤ s.frontier)
    (sEnd : u.shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1) ≤ s.frontier)
    (room : Fits w u.cursor.base) (lanes : Fits w (2 ^ s.suffix))
    (tags : Fits w (2 ^ tagBits T.degree)) :
    ∃ z, ExecWithin w (NativeNextLabels.afterRoute p (T.degrees.headD T.port))
        ⟨s.linkWords u i t, x.mem⟩ z (s.cost i t + nextGraphTime u.n (T.degrees.headD T.port)) ∧
      Ready T.grid u.cursor u.shapes u.step u.after u.N u.M z.mem ∧
      ∀ a < s.frontier, z.mem a = y.mem a := by
  let j := T.degrees.headD T.port
  let r := laneBits T.port u.suffix T.degrees.tail
  obtain ⟨ws, rs⟩ := transport_tapes h.nodes h.lanes h.graph h.network y.mem
    s.work.arrays.widths.width s.work.arrays.routes.route out.widths out.routes
  have size : arcCount u.n j r = s.nodes * 2 ^ T.port * T.degree * 2 ^ s.suffix := by
    change u.n * T.degree * 2 ^ shrinkBits j r = _
    rw [h.nodes, h.lanes]
  have widthEnd : s.work.arrays.widths.width + arcCount u.n j r ≤ s.frontier := by
    rw [size]
    exact Nat.le_add_right ..
  have endFit : Fits w (entryCursor u.n j s.frontier s.work.arrays.widths.width
      u.cursor.guesses u.cursor.widthBound).base := h.cursor ▸ room
  obtain ⟨z, run, ready, kept, _⟩ := after_routes_ready T.grid u.step u.after u.N u.M run
    s.frontier s.work.arrays.widths.width s.work.arrays.routes.route u.cursor.guesses u.shapes
    u.cursor.widthBound rs ws bounded matched shape (by rw [size]; rfl)
    (by rw [size]; rfl) widthEnd gEnd sEnd endFit
    (h.lanes.symm ▸ lanes) tags
  refine ⟨z, ?_, h.cursor.symm ▸ ready, kept⟩
  convert run using 1
  cases x with
  | mk regs mem =>
    change regs = _ at words
    subst regs
    rfl

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

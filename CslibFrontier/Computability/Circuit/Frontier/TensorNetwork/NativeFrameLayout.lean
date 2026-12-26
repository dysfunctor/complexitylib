/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyBlockIteration

/-!
# The public frame of one block visit

A visit to a block of fixed tables is described by five public fields: the number of
bases, the lanes left after the block, the memory cursor, the next unread refresh index
and the shape table. From them one computes where the terminal shrinking arena lies,
where the refresh arrays follow it, where the next graph begins, and the cursor of the
next visit. The shape table is not read here; it is carried for the register banks of the
visit.

`Visit.advance` performs the same step on the fourteen public registers, with the frame
parameters given explicitly. `Visit.advance_eq` shows that it installs exactly the next
frame described here.

## Main definitions

* `FrameLayout`: the public numbers of one visit.
* `FrameLayout.arena`, `FrameLayout.work`, `FrameLayout.frontier`: the terminal arena,
  the refresh workspace after it, and the first word after the refreshed routes.
* `FrameLayout.nextCursor`: the cursor of the next visit.
* `Visit.layout`: the frame of a register state at a given remaining depth.

## Main results

* `FrameLayout.arenaEnd_le_frontier`, `FrameLayout.base_le_frontier`: the terminal arena
  and the cursor's base lie at or before the frontier.
* `FrameLayout.frontier_le_nextCursor`: the next visit starts at or after the frontier.
* `FrameLayout.words_eq`: on tables with at least one shrinking degree, a visit's guess words
  and refresh indices are the sizes of one block of the two flat selection tapes.
* `Visit.advance_eq`: on tables with at least one shrinking degree, `Visit.advance`
  moves a register state to the next frame of its layout.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open TerminalArena

variable {K D : Type} [Fintype D]

/-- The public numbers that determine one visit of a block. -/
structure FrameLayout where
  /-- Number of base vertices entering the block. -/
  n : ℕ
  /-- Lanes left after this block, in bits. -/
  suffix : ℕ
  /-- Graph, workspace and guess addresses. -/
  cursor : Cursor
  /-- First unread refresh index. -/
  raw : ℕ
  /-- Shape table address. -/
  shapes : ℕ

namespace FrameLayout

variable (x : FrameLayout) (T : BlockTables K D)

/-- Base vertices after the last shrinking step, before the port refresh. -/
@[expose] def nodes : ℕ :=
  beforeRefresh T.degrees.tail (x.n * 2 ^ tagBits (2 ^ T.degrees.headD T.port))

/-- The arena of the last shrinking step. -/
@[expose] def arena : Arena :=
  finalArena T.port x.suffix T.degrees.tail x.n (T.degrees.headD T.port) x.cursor.base

/-- The refresh arrays, allocated directly after the terminal routes. -/
@[expose] def work : RefreshWorkspace :=
  workspace (x.arena T).widths (x.arena T).routes (x.nodes T) T.port x.suffix
    (2 ^ T.degrees.headD T.port) (Fintype.card D) x.raw

/-- First free word after the refreshed route array. -/
@[expose] def frontier : ℕ :=
  (x.work T).arrays.routes.route +
    x.nodes T * 2 ^ T.port * 2 ^ T.degrees.headD T.port * 2 ^ x.suffix

/-- Guess words read by this visit. -/
@[expose] def guessWords : ℕ :=
  guessRows T.port x.suffix (T.degrees.headD T.port :: T.degrees.tail) x.n * 8

/-- Refresh indices read by this visit. -/
@[expose] def indexWords : ℕ :=
  x.nodes T * 2 ^ x.suffix * (2 ^ T.port * Fintype.card D)

/-- The cursor of the next visit, on `T.nextBases x.n` bases: the next graph starts at the
frontier, the guesses move past this visit and the width bound grows by `T.fieldGrowth`. -/
@[expose] def nextCursor : Cursor :=
  entryCursor (T.nextBases x.n) (T.degrees.headD T.port) (x.frontier T)
    (x.work T).arrays.widths.width (x.cursor.guesses + x.guessWords T)
    (T.fieldGrowth * (x.cursor.widthBound + 1))

/-- The two tapes of the terminal arena end at or before the frontier. -/
theorem arenaEnd_le_frontier : (x.arena T).routes + (x.arena T).count ≤ x.frontier T := by
  obtain ⟨-, arena, routes, -⟩ := linkedBase_layout T.port x.suffix T.degrees.tail x.n
    (T.degrees.headD T.port) (T.degrees.headD T.port) (Fintype.card D) x.cursor.base x.raw
  exact arena.trans ((Nat.le_add_right ..).trans_eq routes |>.trans (Nat.le_add_right ..))

/-- The base address of the cursor is at most the frontier. -/
theorem base_le_frontier : x.cursor.base ≤ x.frontier T :=
  (linkedBase_layout T.port x.suffix T.degrees.tail x.n (T.degrees.headD T.port)
    (T.degrees.headD T.port) (Fintype.card D) x.cursor.base x.raw).1.trans
      (x.arenaEnd_le_frontier T)

/-- The next visit starts at or after the frontier. -/
theorem frontier_le_nextCursor : x.frontier T ≤ (x.nextCursor T).base :=
  graphBase_le_frontier ..

/-- On tables with at least one shrinking degree, a visit's `guessWords` and `indexWords` are the
amounts by which `NativeBlock.readTape_succ` advances the two flat selection tapes. -/
theorem words_eq {T : BlockTables K D} (ne : T.degrees ≠ []) (x : FrameLayout) :
    x.guessWords T = guessRows T.port x.suffix T.degrees x.n * 8 ∧
      x.indexWords T = T.nextBases x.n * 2 ^ x.suffix * Fintype.card D := by
  obtain ⟨j, js, degrees⟩ := List.exists_cons_of_ne_nil ne
  refine ⟨by simp only [guessWords, degrees, List.headD_cons, List.tail_cons], ?_⟩
  simp only [indexWords, nodes, BlockTables.nextBases, degrees, List.headD_cons, List.tail_cons]
  ac_rfl

end FrameLayout

namespace Visit

/-- The frame of a register state followed by `depth` further visits. -/
@[expose] def layout (T : BlockTables K D) (s : State) (depth : ℕ) : FrameLayout :=
  ⟨s.n, T.inputLanes s.suffix depth, s.cursor, s.raw, s.shapes⟩

/-- On tables with at least one shrinking degree, `advance` with the next block starting
at the same first degree, `Fintype.card D` refresh edges and growth `T.fieldGrowth` moves
`s` to the next frame of its layout: `T.nextBases s.n` bases, the layout's next cursor,
the refresh indices after this visit, and the next row. -/
theorem advance_eq {T : BlockTables K D} (ne : T.degrees ≠ []) (s : State)
    (depth stride : ℕ) :
    let x := layout T s depth
    advance T.port (T.degrees.headD T.port) (T.degrees.headD T.port) (Fintype.card D)
        T.fieldGrowth stride T.degrees.tail s depth =
      { s with
        n := T.nextBases s.n
        cursor := x.nextCursor T
        raw := s.raw + x.indexWords T
        address := s.address + stride } := by
  obtain ⟨j, js, degrees⟩ := List.exists_cons_of_ne_nil ne
  have lanes : T.inputLanes s.suffix depth = depth * laneBits T.port 0 (j :: js) + s.suffix := by
    rw [BlockTables.inputLanes_eq, degrees]
  simp only [layout, lanes, BlockTables.nextBases, FrameLayout.nextCursor, FrameLayout.frontier,
    FrameLayout.work, FrameLayout.arena, FrameLayout.nodes, FrameLayout.guessWords,
    FrameLayout.indexWords, degrees, List.headD_cons, List.tail_cons]
  rfl

end Visit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

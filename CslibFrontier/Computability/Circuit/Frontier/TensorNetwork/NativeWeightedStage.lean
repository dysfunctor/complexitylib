/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationRuntime
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock

/-!
# Native stages for the actual weighted expansion

A selected block sum carries its input and output networks, the shrinking tape,
and the chosen indexed refresh term. It determines a stage of the physical iteration
at any public cursor and source addresses.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep RotationMap

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} {n r : ℕ}
  {L : Level n T.degree (laneBits T.port r T.degrees)} {F : Level (T.nextBases n) T.degree r}
  {h : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F}
  {N : L.Network K} {M : F.Network K}

/-- All numeric raw coordinates that the physical refresh at this stage will consume. -/
@[expose] def Stage.rawWords (s : Stage T v) (x : Fin s.nodes × BitString s.suffix)
    (a : Fin (2 ^ T.port) × D) := ((s.indexed.indices x).val a).val

/-- The stage uses the exact term, source network, target network and physical input words
of the chosen summand of the weighted contraction. -/
structure Represents (chosen : T.BlockSelection v h N M) (s : Stage T v) : Prop where
  nodes : s.n = n
  suffix : s.suffix = r
  inputGraph : HEq s.A L
  inputNetwork : HEq s.N N
  outputGraph : HEq s.graph F
  outputNetwork : HEq s.network M
  middleGraph : HEq s.Z h.middle
  history : HEq (ShrinkVertexHistory.cons s.step s.after) h.shrinking
  term : HEq s.term chosen.term
  indices : HEq s.indexed chosen.indexed
  guesses : HEq s.tape chosen.tape
  rawWords : HEq s.rawWords (chosen.words T).2

/-- The fixed port-grid descriptor at every retained pre-refresh region. -/
def Stage.FollowsFixedGrid (s : Stage T v) : Prop :=
  let plan := RefreshNumbering.plan s.Z s.M
  ∃ dir : (Fin s.nodes × BitString s.suffix) → RefreshTie (Fin (2 ^ T.port)) →
      Fin (T.resolution + 1),
    (∀ x a, (dir x a).val = WireEnergyGrid.direction (plan.blockWidth x a)
      (Finset.univ.sup (plan.blockWidth x)) T.resolution T.power) ∧
    s.term.FollowsGrid T.slot₀ T.table dir

/-- Install the selected summand at the public stage addresses and carry the descriptor
of its exact old network into the physically realized stage. -/
theorem exists_stage_with_grid (chosen : T.BlockSelection v h N M) (c : Cursor) (raw shapes : ℕ) :
    ∃ s : Stage T v, s.cursor = c ∧ s.raw = raw ∧ s.shapes = shapes ∧ Represents chosen s ∧
      (chosen.FollowsFixedGrid T → s.FollowsFixedGrid) := by
  cases T with
  | mk degrees port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
    cases degrees with
    | nil =>
      have bad := v.positions
      change 2 < 1 at bad
      omega
    | cons j js =>
      cases h with
      | mk middle shrinking restored =>
        cases shrinking with
        | cons step after =>
          let s : Stage _ v := ⟨n, r, c, raw, shapes, L, _, middle, step, after, N,
            chosen.middle, chosen.tape, chosen.matched, chosen.term, chosen.indexed⟩
          refine ⟨s, rfl, rfl, rfl, ⟨rfl, rfl, HEq.rfl, HEq.rfl, heq_of_eq restored,
            chosen.output.symm, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
          exact fun grid => grid

/-- Install an actual summand at the public addresses of the native program. -/
theorem exists_stage (chosen : T.BlockSelection v h N M) (c : Cursor) (raw shapes : ℕ) :
    ∃ s : Stage T v, s.cursor = c ∧ s.raw = raw ∧ s.shapes = shapes ∧ Represents chosen s := by
  obtain ⟨s, cursor, input, grid, exactChoice, _⟩ := exists_stage_with_grid chosen c raw shapes
  exact ⟨s, cursor, input, grid, exactChoice⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

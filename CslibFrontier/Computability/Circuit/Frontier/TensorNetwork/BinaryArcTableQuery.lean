/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping

/-!
# Reading the shrinking arc class and bundle key from physical tables

Six reads recover the base target, displacement, both colors and both tag
offsets for the actual numbered arc. All coordinates of its outgoing
identifier come directly from its ordinal.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.Tables

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure ShrinkVertexStep

/-- Splitting the arc number first recovers the graph row and lane. Splitting the row
then recovers the source vertex and outgoing slot. -/
theorem arcNumber_coordinates {n d bits : ℕ} (a : Fin n × Fin d) (b : BitString bits) :
    let idx := (arcNumber n d bits (a, b)).val
    let q := a.1.val * d + a.2.val
    idx / 2 ^ bits = q ∧ idx % 2 ^ bits = (BitString.equivFin _ b).val ∧
      q / d = a.1.val ∧ q % d = a.2.val ∧ q < n * d := by
  intro idx q
  have number : q = (finProdFinEquiv a).val := by
    change a.1.val * d + a.2.val = a.2.val + d * a.1.val
    ac_rfl
  have outer := finProdFinEquiv.symm_apply_apply (finProdFinEquiv a, BitString.equivFin _ b)
  have inner := finProdFinEquiv.symm_apply_apply a
  rw [number]
  exact ⟨congrArg (fun x => x.1.val) outer, congrArg (fun x => x.2.val) outer,
    congrArg (fun x => x.1.val) inner, congrArg (fun x => x.2.val) inner,
    (finProdFinEquiv a).isLt⟩

/-- Decode one source ordinal and read the two endpoints' physical graph data. -/
def readArcRecord (T : Tables) (j r i : ℕ) : Memory.Prog (Bool × ℕ) := do
  let span := 2 ^ shrinkBits j r
  let q := i / span
  let lane := i % span
  let d := 2 ^ j
  let v := q / d
  let dest ← Memory.read (T.targets + q)
  let shift ← Memory.read (T.shifts + q)
  let srcColor ← Memory.read (T.colors + v)
  let dstColor ← Memory.read (T.colors + dest)
  let srcOffset ← Memory.read (T.offsets + v)
  let dstOffset ← Memory.read (T.offsets + dest)
  pure (arcBundleWord j r v (q % d) lane dest shift srcColor dstColor srcOffset dstOffset)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

/-- The physical lookup returns both the class flag and the exact sorting key at its ordinal. -/
theorem readArcRecord_spec {w : ℕ} {s : Memory.State} (alloc : T.Allocated n (2 ^ j) s.frontier)
    (graph : T.Holds step s.mem) (u : Fin (arcCount n j r)) :
    let old := (arcNumber n (2 ^ j) (shrinkBits j r)).symm u
    Memory.FramedTriple w s (T.readArcRecord j r u.val) 6 ∅ fun pair t =>
      pair = step.arcRecord old.1 old.2 ∧ pair.2 = (step.arcGroup u).val ∧ t = s := by
  obtain ⟨⟨⟨v, i⟩, b⟩, rfl⟩ := (arcNumber n (2 ^ j) (shrinkBits j r)).surjective u
  let arc := v.val * 2 ^ j + i.val
  obtain ⟨getArc, getLane, getVertex, getSlot, ha⟩ := arcNumber_coordinates (v, i) b
  let b' := (A.base (v, i)).1
  have target : s.mem (T.targets + arc) = b'.val := graph.target v i
  simp only [readArcRecord, Equiv.symm_apply_apply, getArc, getLane, getVertex, getSlot]
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left ha _).trans_le alloc.targets)
  rw [target]
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left ha _).trans_le alloc.shifts)
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left v.isLt _).trans_le alloc.colors)
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left b'.isLt _).trans_le alloc.colors)
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left v.isLt _).trans_le alloc.offsets)
  apply Memory.FramedTriple.read_bind ((Nat.add_lt_add_left b'.isLt _).trans_le alloc.offsets)
  apply Memory.FramedTriple.pure
  rw [show s.mem (T.shifts + arc) = _ from graph.shift v i, graph.color, graph.color,
    graph.offset, graph.offset]
  exact ⟨rfl, step.arcRecord_group (v, i) b, rfl⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.Tables

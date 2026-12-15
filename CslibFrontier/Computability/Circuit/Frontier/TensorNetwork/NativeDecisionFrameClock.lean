/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingBlockClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock

/-!
# Uniform clock for deciding and restoring a compressor block

Graph admission scans the terminal graph once and pays a fixed table cost per region.
The complete bound scales linearly with the initial vertices and the free suffix volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock RefreshNumbering

private theorem scan_scale (n p r B edges u : ℕ) (hu : 0 < u) :
    RefreshNumbering.NativeGraphAdmission.time (u * n) p r B edges ≤ u * 2 ^ r *
      RefreshNumbering.NativeGraphAdmission.time n p 0 B edges := by
  let m := u * 2 ^ r
  have pos := Nat.mul_pos hu (Nat.two_pow_pos r)
  have fixed : 10 ≤ m * 10 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 10 pos
  have eq : RefreshNumbering.NativeGraphAdmission.time (u * n) p r B edges + m * 10 =
      m * RefreshNumbering.NativeGraphAdmission.time n p 0 B edges + 10 := by
    simp only [RefreshNumbering.NativeGraphAdmission.time, NativeShape.time, m, pow_add,
      Nat.add_zero, pow_zero]
    ring
  change _ ≤ m * _
  omega

/-- One-vertex zero-suffix reference clock for the full public degree schedule. -/
@[expose] def unitClock {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params) :=
  fullClock T i t ⟨1, 0, ⟨⟨0, 0, 0, 0⟩, 0, 0, 0, 0⟩, 0, 0⟩

/-- The native deciding and restoring clock has one public coefficient for all input sizes
and all candidate tapes. -/
theorem fullClock_le {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
    (i t : Params) (f : FrameLayout) (hn : 0 < f.n) :
    fullClock T i t f ≤ f.n * 2 ^ f.suffix * unitClock T i t := by
  let j := T.degrees.headD T.port
  let js := T.degrees.tail
  let n := beforeRefresh js (2 ^ tagBits T.degree)
  let m := f.n * 2 ^ f.suffix
  have nodes : f.nodes T = f.n * n := beforeRefresh_scale js f.n _
  have h₁ := ticks_le i t T.port f.suffix js f.n j hn
  have h₂ := scan_scale n T.port f.suffix T.resolution (Fintype.card D) f.n hn
  have h₃ := refresh_scale T.port T.degree (Fintype.card D) n f.n f.suffix hn
  have fixed : 3 ≤ m * 3 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right 3 (Nat.mul_pos hn (Nat.two_pow_pos _))
  rw [unitClock, fullClock, fullClock, nodes]
  change _ ≤ m * (ticks i t T.port 0 js 1 j +
    (RefreshNumbering.NativeGraphAdmission.time (beforeRefresh js (1 * 2 ^ tagBits T.degree))
      T.port 0 T.resolution (Fintype.card D) + 3) +
    (refreshTime T.port T.degree (Fintype.card D)
      (beforeRefresh js (1 * 2 ^ tagBits T.degree)) 0 + 3))
  simp only [Nat.one_mul, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₂ fixed)) (Nat.add_le_add h₃ fixed)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# A native butterfly admission program with literal input

Only the charged bit string is loaded in memory. The public register seed is independent of its
contents. The program constructs the grid and graph, generates the schedule, and decides the tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock NativeDecidingGraph.Block
open Visit.Control

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def literalMem {n : ℕ} (src : ℕ) (tape : BitString n) (a : ℕ) : ℕ :=
  if src ≤ a then if h : a - src < n then (tape ⟨a - src, h⟩).toNat else 0 else 0

theorem literal_at {n : ℕ} (src : ℕ) (tape : BitString n) (a : Fin n) :
    literalMem src tape (src + a.val) = (tape a).toNat := by
  simp [literalMem, a.isLt]

theorem literal_le {n : ℕ} (src : ℕ) (tape : BitString n) (a : ℕ) :
    literalMem src tape a ≤ 1 := by
  unfold literalMem
  split
  · split
    · exact Bool.toNat_le _
    · omega
  · omega

def rootState (s : Visit.State) (k W : ℕ) (mem : ℕ → ℕ) :=
  initial T.grid s.n (T.degrees.headD T.port)
    (laneBits T.port (T.inputLanes s.suffix k) T.degrees.tail) s.shapes W mem

def bodyState (i t : Params) (extra : ℕ) (s : Visit.State) (W : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (prepareState T extra s W 0 (source s.remaining) mem)
    (decisionState T i t s 0 mem).regs

def program (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (24 + regs extra))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :=
  NativeOrdered.followedBy (code T.grid (T.degrees.headD T.port))
    (NativeOrdered.followedBy prep (chargedCode T e shrink))

def flag (i t : Params) (extra : ℕ) :=
  Fin.natAdd 84 (Fin.natAdd (24 + regs extra) (Fin.natAdd 31 (Loop.bank (rowFlag T i t))))

/-- Word bound for the public tables and register banks at configuration and tape addresses
`cfg` and `src`. -/
abbrev boundAt (i t : Params) (extra cfg src r k W : ℕ) : ℕ :=
  let s := stateAt T i t src r (k + 1) W
  Capacity.largest (![2, Capacity.largest (fun z => (T.grid.shape z).bound), 2 ^ s.n,
    2 ^ tagBits T.degree, s.cursor.base, writerCapacity T i t s,
    tableBound T i t r s.shapes (k + 1) s.n s.cursor s.raw,
    Capacity.largest (rootState T s k W (fun _ => 0)).regs,
    Capacity.largest (prepareState T extra s W cfg src (fun _ => 0)).regs,
    Capacity.largest (decisionState T i t s cfg (fun _ => 0)).regs] : Fin 10 → ℕ)

def bound (i t : Params) (extra r k W : ℕ) : ℕ :=
  boundAt T i t extra 0 (source (k + 1)) r k W

variable [Field K] [DecidableEq D]

-- Use the actual nested register bank at the final verdict coordinate.

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

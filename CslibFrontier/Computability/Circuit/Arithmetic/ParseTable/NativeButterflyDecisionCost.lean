/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyBitDecision
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeGeneratedBitExecution
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIterationClock
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartupBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# BitString width and clock for the complete native butterfly admission program

The word width comes from the maximum of the public addresses and arithmetic words. The clock
includes the initial graph, both row writers, unpacking the literal input, and every deciding visit.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock NativeDecidingGraph.Block
open Visit.Control

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def wordSize (i t : Params) (extra r k W : ℕ) :=
  max (stageBits T W + (k + 1) * growthBits T + 2) (Nat.log 2 (bound T i t extra r k W) + 1)

variable [Field K] [DecidableEq D]

def ticksPerPosition (i t : Params) (per W : ℕ) :=
  let j := T.degrees.headD T.port
  let grid := 3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1
  let bits := 2 * (guessUnit T + indexUnit T) * (stageBits T W + growthBits T)
  grid + (26 * 2 ^ j + nextGraphTime 1 j + 2) + (per + 3) +
    ((5 * stageBits T W + 82 + 5 * growthBits T) +
      (11 * bits + 16 * (2 * selectionUnit T i t) + 67 + (visitUnit T i t + 2)))

-- The packing and deciding clocks use different summation orders.
theorem clock_le (v : T.Valid) (i t : Params) (per r k W : ℕ) :
    let s := state T i t r (k + 1) W
    time T.grid s.n (T.degrees.headD T.port) + preparedClock T i t per s W ≤
      s.n * 2 ^ s.n * ticksPerPosition T i t per W := by
  intro s
  let d := k + 1
  let h := T.inputLanes r d
  let V := h * 2 ^ h
  let j := T.degrees.headD T.port
  let grid := 3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1
  let b := stageBits T W
  let g := growthBits T
  let unit := visitUnit T i t + 2
  let packed := (5 * b + 82 + 5 * g) +
    (11 * (2 * (guessUnit T + indexUnit T) * (b + g)) + 16 * (2 * selectionUnit T i t) + 67 + unit)
  have pos : 0 < h := Nat.zero_lt_two.trans_le (T.inputLanes_two_le v r d (Nat.zero_lt_succ k))
  have depth : d ≤ V := depth_le_volume T v r k
  have one : 1 ≤ V := (Nat.zero_lt_succ k).trans_le depth
  have old := iterationClock_le T i t r s.shapes d h pos v.positions.le s.cursor s.raw
  have pack := generatedPackedClock_le T v i t r k W unit
  have body : (5 * (b + d * g) + 80) * d + 2 +
      (BitInput.cost T r d h W + 61 * d + 2 +
        (iterationClock T i t r s.shapes d h s.cursor s.raw + (2 * rowSize T i t + 8) * d + 2))
      ≤ V * packed := (Nat.add_le_add_left (Nat.add_le_add_left old _) _).trans pack
  have boot := rootTime_le h j pos
  have cells : grid ≤ V * grid := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right grid one
  have rows : per * d + 3 ≤ V * (per + 3) := by
    have count : per * d ≤ V * per := by
      rw [Nat.mul_comm per d]
      exact Nat.mul_le_mul_right per depth
    have fixed : 3 ≤ V * 3 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 3 one
    exact (Nat.add_le_add count fixed).trans_eq (Nat.mul_add ..).symm
  change grid + rootTime h j + ((5 * (b + d * g) + 80) * d + 2 + (per * d + 3) +
    (BitInput.cost T r d h W + 61 * d + 2 + (iterationClock T i t r s.shapes d h s.cursor s.raw +
      (2 * rowSize T i t + 8) * d + 2))) ≤
    V * (grid + (26 * 2 ^ j + nextGraphTime 1 j + 2) + (per + 3) + packed)
  change rootTime h j ≤ V * (26 * 2 ^ j + nextGraphTime 1 j + 2) at boot
  calc
    _ = grid + rootTime h j + (per * d + 3) +
        ((5 * (b + d * g) + 80) * d + 2 + (BitInput.cost T r d h W + 61 * d + 2 +
          (iterationClock T i t r s.shapes d h s.cursor s.raw + (2 * rowSize T i t + 8) * d +
            2))) :=
      by ac_rfl
    _ ≤ V * grid + V * (26 * 2 ^ j + nextGraphTime 1 j + 2) + V * (per + 3) + V * packed :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cells boot) rows) body
    _ = _ := by simp only [Nat.mul_add]

/-- Complete native behavior on the literal bits for a publicly chosen machine word. -/
def RunsAt (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (24 + regs extra))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) (per r k W w : ℕ) {I : Type}
    (binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I) : Prop :=
  let s := state T i t r (k + 1) W
  ∀ tape, let mem := literalMem (source (k + 1)) tape
    let args := NativeOrdered.banks (rootState T s k W mem) (bodyState T i t extra s W mem).regs
    args.Bounded w ∧ ∃ y, ExecWithin w (program T e prep shrink) args y
        (s.n * 2 ^ s.n * ticksPerPosition T i t per W) ∧
      y.regs (flag T i t extra) = (binary.read tape).isSome.toNat ∧
      ∀ q, y.mem (source (k + 1) + q.val) = (tape q).toNat

def Runs (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (24 + regs extra))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) (per r k W : ℕ) {I : Type}
    (binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I) : Prop :=
  RunsAt T e prep shrink per r k W (wordSize T i t extra r k W) binary

theorem runsAt_of_decides (v : T.Valid) (enc : T.Encoding) (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra per : ℕ} {prep : Code .exact (24 + regs extra)}
    (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (r k W : ℕ) (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1)
      (Nat.zero_lt_succ k)) T.degree).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    {I : Type} (binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I)
    (check : DecidesBits T e shrink N binary) (w : ℕ) (wide : wordSize T i t extra r k W ≤ w) :
    RunsAt T e prep shrink per r k W w binary := by
  intro tape
  have fit : Fits (Nat.log 2 (bound T i t extra r k W) + 1) (bound T i t extra r k W) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two _
  obtain ⟨y, exec, bit, kept⟩ := run T v enc e generate r k W N widths binary check
    w ((le_max_left ..).trans wide) (fit.mono ((le_max_right ..).trans wide)) tape
  let s := state T i t r (k + 1) W
  let mem := literalMem (source (k + 1)) tape
  have bounds : Fits w (bound T i t extra r k W) := fit.mono ((le_max_right ..).trans wide)
  have part := Capacity.entry bounds
  have two : Fits w 2 := part 0
  have cells (z) : Fits w (mem z) := two.of_le ((literal_le _ _ z).trans (by decide))
  have small : (rootState T s k W mem).Bounded w := ⟨Capacity.entry (part 7), cells⟩
  have packed : (prepareState T extra s W 0 (source (k + 1)) mem).Bounded w :=
    ⟨Capacity.entry (part 8), cells⟩
  have body : (bodyState T i t extra s W mem).Bounded w :=
    bankBounds packed (Capacity.entry (part 9))
  exact ⟨bankBounds small body.1, y, exec.mono (clock_le T v i t per r k W), bit, kept⟩

theorem runs_of_decides (v : T.Valid) (enc : T.Encoding) (e : D ≃ Fin (Fintype.card D))
    {i t : Params} {extra per : ℕ} {prep : Code .exact (24 + regs extra)}
    (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (r k W : ℕ) (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1)
      (Nat.zero_lt_succ k)) T.degree).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    {I : Type} (binary : SelectionDecoder
      (BitString (guessBitCharge T r (k + 1) (T.inputLanes r (k + 1)) W)) I)
    (check : DecidesBits T e shrink N binary) : Runs T e prep shrink per r k W binary :=
  runsAt_of_decides T v enc e generate r k W N widths binary check _ le_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

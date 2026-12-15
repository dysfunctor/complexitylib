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
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShapeGrid
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables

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

/-- The same time bound applies at every literal tape address. The row count depends on
the depth and the graph volumes, independently of the positions of the arrays. -/
theorem clock_le_at (v : T.Valid) (i t : Params) (per src r k W : ℕ) :
    let s := stateAt T i t src r (k + 1) W
    time T.grid s.n (T.degrees.headD T.port) + preparedClock T i t per s W ≤
      s.n * 2 ^ s.n * ticksPerPosition T i t per W := by
  intro s
  let V := s.n * 2 ^ s.n
  have pos : 0 < s.n :=
    Nat.zero_lt_two.trans_le (T.inputLanes_two_le v r (k + 1) (Nat.succ_pos _))
  have depth : k + 1 ≤ V := depth_le_volume T v r k
  have volume : 0 < V := (Nat.succ_pos k).trans_le depth
  have cells := Nat.le_mul_of_pos_left
    (3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1) volume
  have boot := rootTime_le s.n (T.degrees.headD T.port) pos
  have rows : per * (k + 1) + 3 ≤ V * (per + 3) := by
    rw [Nat.mul_comm per, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ depth) (Nat.le_mul_of_pos_left _ volume)
  have visits := iterationClock_le T i t r s.shapes (k + 1) s.n pos v.positions.le s.cursor s.raw
  have packed := generatedPackedClock_le T v i t r k W (visitUnit T i t + 2)
  have body := (Nat.add_le_add_left (Nat.add_le_add_left visits _) _).trans packed
  change _ ≤ V * _ at body
  have total := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cells boot) rows) body
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at total
  refine Eq.trans_le ?_ total
  unfold preparedClock prepareClock
  rw [Nat.add_comm _ (per * s.remaining + 3), Nat.add_assoc (per * s.remaining + 3),
    ← Nat.add_assoc (time ..)]
  rfl

theorem clock_le (v : T.Valid) (i t : Params) (per r k W : ℕ) :
    let s := state T i t r (k + 1) W
    time T.grid s.n (T.degrees.headD T.port) + preparedClock T i t per s W ≤
      s.n * 2 ^ s.n * ticksPerPosition T i t per W :=
  clock_le_at T v i t per (source (k + 1)) r k W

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

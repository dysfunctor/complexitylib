/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence

/-!
# Numeric capacity of the all-tape decision table

The disjoint input intervals, the initial frontier and one maximum of public arithmetic words
suffice for every schedule bound, including the successor's graph allocation.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock RefreshNumbering PortRefresh BundlePlan

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def scanBounds (f : FrameLayout) : Fin 11 → ℕ :=
  let W := middleBound T f
  let u := W + 1
  let ports := 2 ^ T.port
  let stride := ports * Fintype.card D
  let oldCount := 2 * (ports * ports)
  let regions := f.nodes T * 2 ^ f.suffix
  let shape := Finset.univ.sup fun z => (T.table z).bound
  let bound := u * T.power + u * shape
  let old := oldCount * W ^ 2
  let raw := stride * bound ^ 2
  ![u, refreshDemands (f.arena T) (f.nodes T) f.suffix + regions * oldCount + oldCount,
    f.raw + regions * stride + stride, W, T.resolution + 1, shape, bound, old, raw,
    (T.degree * T.portRate.den) * raw + ports * (-T.portRate.num).toNat * old,
    ports * T.portRate.num.toNat * old + ports * T.portRate.den * T.portCharge]

private theorem scan_fits (f : FrameLayout) {w : ℕ}
    (h : Fits w (Capacity.largest (scanBounds T f))) :
    RefreshRoom w (f.nodes T) T.port f.suffix (Fintype.card D) T.degree T.resolution T.power
      T.portCharge (middleBound T f) f.raw (Finset.univ.sup fun z => (T.table z).bound)
      T.portRate (f.arena T) :=
  ⟨Capacity.entry h 0, Capacity.entry h 1, Capacity.entry h 2, Capacity.entry h 3,
    Capacity.entry h 4, Capacity.entry h 5, Capacity.entry h 6, Capacity.entry h 7,
    Capacity.entry h 8, Capacity.entry h 9, Capacity.entry h 10⟩

def frameBounds (i t : Params) (f : FrameLayout) : Fin 5 → ℕ :=
  ![Capacity.largest (Capacity.stage T i t f), Capacity.largest (scanBounds T f),
    T.fieldGrowth * (f.cursor.widthBound + 1), (f.nextCursor T (T.nextBases f.n)).base,
    2 ^ f.suffix]

def tableBound (i t : Params) (r shapes : ℕ) : (depth n : ℕ) → Cursor → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    max (Capacity.largest (frameBounds T i t f)) (tableBound i t r shapes k (T.nextBases n)
      (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T))

private theorem space_grows (f : FrameLayout) :
    f.cursor.base ≤ f.frontier T ∧ f.frontier T ≤ (f.nextCursor T (T.nextBases f.n)).base := by
  have low := (final_layout T.grid T.port f.suffix T.degrees.tail f.n
    (T.degrees.headD T.port) f.cursor).2.2
  change f.cursor.base ≤ (f.arena T).routes at low
  constructor
  · dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
    omega
  · let base := f.frontier T
    let n := T.nextBases f.n
    let j := T.degrees.headD T.port
    change base ≤ (base + n * 2 ^ j + n * 2 ^ j + n * 2 ^ j) + 2 * (n * 2 ^ j) +
      n + n + ForbiddenRows.length (2 ^ j)
    omega

variable [Field K] [DecidableEq D]

-- Each head and tail uses the full schedule-dependent register count.
theorem table_limits (v : T.Valid) (enc : T.Encoding) (i t : Params)
    (r shapes depth n base raw low w : ℕ) (c : Cursor)
    (rows : base + rowSize T i t * depth ≤ low) (guesses : c.guesses + guessSize T r depth n ≤ low)
    (indices : raw + indexSize T r depth n ≤ low) (allocated : low ≤ c.base)
    (fit : Fits w (tableBound T i t r shapes depth n c raw)) :
    TableLimits T i t w low r shapes depth n base c raw := by
  induction depth generalizing n base c raw with
  | zero => trivial
  | succ k ih =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let next := f.nextCursor T (T.nextBases n)
    have head := Capacity.entry (f := frameBounds T i t f) (fit.of_le (le_max_left ..))
    have old := Capacity.stage_fits T enc i t f (head 0)
    have grow := space_grows T f
    have nodes : f.nodes T = beforeRefresh T.degrees n := by rw [degrees_cons v]; rfl
    have guessed : f.guessWords T = guessRows T.port f.suffix T.degrees n * 8 := by
      change guessRows _ _ (_ :: _) n * 8 = _
      conv_rhs => rw [degrees_cons v]
    have indexed : f.indexWords T = beforeRefresh T.degrees n * 2 ^ f.suffix *
        (2 ^ T.port * Fintype.card D) := by rw [FrameLayout.indexWords, nodes]
    change c.guesses + (f.guessWords T + guessSize T r k (T.nextBases n)) ≤ low at guesses
    change raw + (beforeRefresh T.degrees n * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D) +
      indexSize T r k (T.nextBases n)) ≤ low at indices
    rw [← indexed] at indices
    rw [Nat.mul_succ] at rows
    have rowHead : base + rowSize T i t ≤ low :=
      (Nat.add_le_add_left (Nat.le_add_left _ _) base).trans rows
    have rowTail : base + rowSize T i t + rowSize T i t * k ≤ low := by
      rw [Nat.add_assoc, Nat.add_comm (rowSize T i t)]
      exact rows
    have gEnd : c.guesses + guessRows T.port f.suffix T.degrees n * 8 ≤ low := by
      rw [← guessed]; omega
    have rEnd : raw + f.nodes T * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D) ≤ low :=
      show raw + f.indexWords T ≤ low by omega
    have len : T.degrees.length = T.degrees.tail.length + 1 :=
      congrArg List.length (degrees_cons v)
    have writer := old.envelope
    have fields : FrameLimits T w f := ⟨old.grid, old.room, gEnd.trans allocated,
      rEnd.trans allocated, old.denominator, scan_fits T f (head 1), by
        simpa only [middleBound, len] using writer, head 2⟩
    refine ⟨⟨fields, allocated, rowHead, gEnd, nodes ▸ rEnd⟩, ?_, ih (T.nextBases n)
      (base + rowSize T i t) (raw + f.indexWords T) next rowTail ?_ (by omega)
      (allocated.trans (grow.1.trans grow.2)) (fit.of_le (le_max_right ..))⟩
    · intro suffix h
      cases k with
      | zero => cases h
      | succ k =>
        obtain rfl := Option.some.inj h
        have bytes : next.guesses + guessRows T.port (T.inputLanes r k) T.degrees
            (T.nextBases n) * 8 ≤ low := by
          change c.guesses + f.guessWords T + _ ≤ _
          change c.guesses + (f.guessWords T + (guessRows T.port (T.inputLanes r k)
            (T.degrees.headD T.port :: T.degrees.tail) (T.nextBases n) * 8 + _)) ≤ low at guesses
          conv_lhs => rw [degrees_cons v]
          omega
        exact ⟨bytes.trans (allocated.trans grow.1), head 3, head 4, old.tagFit⟩
    · change c.guesses + f.guessWords T + _ ≤ _
      omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRoot
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCallbackGeometry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTableCapacity

/-!
# Public memory layout of the native butterfly decision

The bit string follows the packing configurations. The decision rows, guesses and raw indices
precede the root grid. Every address is determined before the bit string is read.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock NativeDecidingGraph.Block

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def source (d : ℕ) := 28 * d

/-- Lay out the rows, guesses, indices and root grid after a literal tape starting at `src`. -/
def stateAt (i t : Params) (src r d W : ℕ) : Visit.State :=
  let h := T.inputLanes r d
  let base := src + guessBitCharge T r d h W
  let g := base + rowSize T i t * d
  let raw := g + guessSize T r d h
  let shapes := raw + indexSize T r d h
  ⟨h, r, d, cursor T.grid h (T.degrees.headD T.port) shapes g W, raw, shapes, base⟩

def state (i t : Params) (r d W : ℕ) : Visit.State :=
  stateAt T i t (source d) r d W

theorem layout (i t : Params) (r d W : ℕ) :
    TapeLayout T i t (state T i t r d W) W 0 (source d) :=
  ⟨(Nat.zero_add _).le, le_rfl, le_rfl, le_rfl⟩

/-- The shape grid precedes the cursor for any placement of the workspace. -/
theorem shapes_le_cursor (S : ShrinkGrid K) (h j shapes g W : ℕ) :
    shapes ≤ (cursor S h j shapes g W).base := by
  change shapes ≤ ((rootBase h (2 ^ j) (widthBase S shapes) + h * 2 ^ j +
    h * 2 ^ j + h * 2 ^ j) + 2 * (h * 2 ^ j) + h + h + ForbiddenRows.length (2 ^ j))
  unfold rootBase widthBase
  omega

theorem shape_le (i t : Params) (r d W : ℕ) :
    let s := state T i t r d W
    s.shapes ≤ s.cursor.base :=
  shapes_le_cursor T.grid _ _ _ _ _

variable [Field K] [DecidableEq D]

/-- A decision tape with its grid immediately after the index array has enough
room for the entire schedule once the public table bound fits. -/
theorem limits_of_layout (v : T.Valid) (enc : T.Encoding)
    {i t : Params} {s : Visit.State} {W cfg src w : ℕ} (l : TapeLayout T i t s W cfg src)
    (indices : s.raw + indexSize T s.suffix s.remaining s.n ≤ s.shapes)
    (allocated : s.shapes ≤ s.cursor.base)
    (fit : Fits w (tableBound T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw)) :
    TableLimits T i t w s.shapes s.suffix s.shapes s.remaining s.n s.address s.cursor s.raw := by
  have guesses := l.guesses.trans ((Nat.le_add_right ..).trans indices)
  exact table_limits T v enc i t _ _ _ _ _ _ _ _ _
    (l.schedule.trans ((Nat.le_add_right ..).trans guesses)) guesses indices allocated fit

theorem limits (v : T.Valid) (enc : T.Encoding) (i t : Params) (r d W w : ℕ) :
    let s := state T i t r d W
    Fits w (tableBound T i t r s.shapes d s.n s.cursor s.raw) →
    TableLimits T i t w s.shapes r s.shapes d s.n s.address s.cursor s.raw := by
  intro s fit
  exact limits_of_layout T v enc (layout T i t r d W) le_rfl (shape_le T i t r d W) fit

/-- Initialize a decision root at any workspace offset. Only the order of the guess
and shape arrays matters for this first pass. -/
theorem starts_at (v : T.Valid) (r k W w g shapes : ℕ)
    (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1) (Nat.zero_lt_succ k))
      T.degree).Network K) (mem : ℕ → ℕ)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    (gridFits : ∀ z, Fits w (T.grid.shape z).bound)
    (lanes : Fits w (2 ^ T.inputLanes r (k + 1))) (tags : Fits w (2 ^ tagBits T.degree)) :
    let h := T.inputLanes r (k + 1)
    let j := T.degrees.headD T.port
    let tail := laneBits T.port (T.inputLanes r k) T.degrees.tail
    let c := cursor T.grid h j shapes g W
    g + guessSize T r (k + 1) h ≤ shapes → Fits w c.base →
    ∃ y, ExecWithin w (code T.grid j) (initial T.grid h j tail shapes W mem) y
        (time T.grid h j) ∧ Starts T r shapes y.mem c (k + 1) _ N ∧
      ∀ a < shapes, y.mem a = mem a := by
  cases T with
  | mk ds port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
    cases ds with
    | nil => have bad := v.positions; change 2 < 1 at bad; omega
    | cons j js =>
      let T : BlockTables K D := ⟨j :: js, port, graph, slot₀, slots, grid, resolution, power,
        table, rate, charge, portRate, portCharge⟩
      intro h _ _ _ lower room
      change g + (guessRows port (T.inputLanes r k) (j :: js) h * 8 + _) ≤ shapes at lower
      exact exec grid port (T.inputLanes r k) j js (T.inputLanes_two_le v r (k + 1)
        (Nat.zero_lt_succ k)) N W shapes g w mem widths gridFits
        ((Nat.add_le_add_left (Nat.le_add_right ..) g).trans lower) lanes tags room

/-- The same address layout supports the physical network independently of its coefficients. -/
theorem starts (v : T.Valid) (i t : Params) (r k W w : ℕ)
    (N : (paddedButterflyLevel (T.inputLanes_two_le v r (k + 1) (Nat.zero_lt_succ k))
      T.degree).Network K) (mem : ℕ → ℕ)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a)
    (gridFits : ∀ z, Fits w (T.grid.shape z).bound)
    (lanes : Fits w (2 ^ T.inputLanes r (k + 1))) (tags : Fits w (2 ^ tagBits T.degree)) :
    let s := state T i t r (k + 1) W
    let j := T.degrees.headD T.port
    let tail := laneBits T.port (T.inputLanes r k) T.degrees.tail
    Fits w s.cursor.base →
    ∃ y, ExecWithin w (code T.grid j) (initial T.grid s.n j tail s.shapes W mem) y
        (time T.grid s.n j) ∧ Starts T r s.shapes y.mem s.cursor (k + 1) _ N ∧
      ∀ a < s.shapes, y.mem a = mem a := by
  intro s _ _
  exact starts_at T v r k W w s.cursor.guesses s.shapes N mem widths gridFits lanes tags
    (Nat.le_add_right ..)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

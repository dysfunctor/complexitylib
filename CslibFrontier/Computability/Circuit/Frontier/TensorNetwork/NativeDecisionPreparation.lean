/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBitPackingRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Preparing both public tables for a charged decision

The packing-row generator and the decision-row countdown share one memory. Their destinations
are disjoint from the literal input and from the private arrays filled by the unpacker.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock Visit.Control

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def packingState (s : Visit.State) (W cfg src : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  PackingRows.initial (W + 1) (growthBits T) (s.n * 2 ^ T.inputLanes s.suffix s.remaining)
    (2 ^ laneBits T.port 0 T.degrees) (guessUnit T) (indexUnit T) src s.cursor.guesses s.raw cfg
    T.fieldGrowth (divisor T.degrees) s.remaining mem

def prepareState (e : ℕ) (s : Visit.State) (W cfg src : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (packingState T s W cfg src mem) (writerRegs e s)

def prepareClock (per : ℕ) (s : Visit.State) (W : ℕ) :=
  (5 * (stageBits T W + s.remaining * growthBits T) + 80) * s.remaining + 2 +
    (per * s.remaining + 3)

/-- Disjoint destinations for public rows and the two private arrays, in address order. -/
structure TapeLayout (i t : Params) (s : Visit.State) (W cfg src : ℕ) : Prop where
  configuration : cfg + 28 * s.remaining ≤ src
  literal : src + guessBitCharge T s.suffix s.remaining s.n W ≤ s.address
  schedule : s.address + rowSize T i t * s.remaining ≤ s.cursor.guesses
  guesses : s.cursor.guesses + guessSize T s.suffix s.remaining s.n ≤ s.raw

def PrepProgram (i t : Params) (e per : ℕ) (p : Code .exact (24 + regs e)) : Prop :=
  ∀ s W cfg src (mem : ℕ → ℕ) w, TapeLayout T i t s W cfg src →
    stageBits T W + s.remaining * growthBits T + 2 ≤ w →
    Fits w (s.raw + indexSize T s.suffix s.remaining s.n) →
    Fits w (writerCapacity T i t s) → (prepareState T e s W cfg src mem).Bounded w →
    ∃ y, ExecWithin w p (prepareState T e s W cfg src mem) y (prepareClock T per s W) ∧
      (BitInput.rows T s.suffix s.remaining s.n W src s.cursor.guesses s.raw).At cfg y.mem ∧
      (decisionRows T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw).At s.address y.mem ∧
      ∀ a, (a < cfg ∨ cfg + 28 * s.remaining ≤ a) →
        (a < s.address ∨ s.address + rowSize T i t * s.remaining ≤ a) → y.mem a = mem a

/-- Uniform native initialization of every public row used by the charged decoder. -/
theorem prepare_program [Field K] [DecidableEq D] (v : T.Valid) (i t : Params) :
    ∃ (e per : ℕ) (p : Code .exact (24 + regs e)), PrepProgram T i t e per p := by
  obtain ⟨e, per, writer, run⟩ := rows_program T i t
  refine ⟨e, per, NativeOrdered.followedBy PackingRows.code writer, ?_⟩
  intro s W cfg src mem w layout width room cap small
  obtain ⟨cfgEnd, srcEnd, rowsEnd, gEnd⟩ := layout
  have fits := bounded_left small
  have volume : Fits w (s.n * 2 ^ T.inputLanes s.suffix s.remaining) := fits.1 3
  let ceiling := stageBits T W + s.remaining * growthBits T
  have bits : ceiling ≤ w := by dsimp only [ceiling]; omega
  obtain ⟨a, pack, config, keep⟩ := PackingRows.exec v mem (le_refl ceiling)
    ((show Fits w w from Nat.lt_two_pow_self).of_le bits) (PackingRows.seed_fits width) volume
    (room.of_le (show src + guessBitCharge T s.suffix s.remaining s.n W ≤ _ by omega))
    (room.of_le (gEnd.trans (Nat.le_add_right ..))) room
    (room.of_le (show cfg + 28 * s.remaining ≤ _ by omega))
    (room.of_le (show s.remaining ≤ _ by omega))
  obtain ⟨b, rows, image⟩ := run s _ w (writer_live e s a.mem) cap
  obtain ⟨y, exec, ym⟩ := NativeOrdered.followedBy_exec pack rows
  refine ⟨y, exec, ?_, ym.symm ▸ image.contents, ?_⟩
  · intro j
    have top := j.isLt.trans_eq (BitInput.rows_size T ..)
    rw [ym]
    exact (image.outside _ (.inl (by omega))).trans (config j)
  · intro z hc hs
    rw [ym]
    rw [← decisionRows_size T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw] at hs
    exact (image.outside z hs).trans (keep z hc)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

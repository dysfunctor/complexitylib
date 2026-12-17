/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionPreparation
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChargedDecision
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# Executing the charged decision with generated public rows

One instruction tree prepares both tables, unpacks the bits and executes the dependent graph
decisions. The input contains literal bits and the initial graph at publicly separated addresses.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock Visit.Control

variable {K D : Type} [Fintype D] (T : BlockTables K D)
  (e : D ≃ Fin (Fintype.card D))

theorem RootTables.mono {P Q : ℕ → Prop} {c : Cursor} {shapes n d lanes res : ℕ}
    (tables : RootTables P c shapes n d lanes res) (h : ∀ a, P a → Q a) :
    RootTables Q c shapes n d lanes res :=
  ⟨fun a => h _ (tables.colors a), fun a => h _ (tables.offsets a),
    fun a b => h _ (tables.targets a b), fun a b => h _ (tables.shifts a b),
    fun a => h _ (tables.widths a), fun a b => h _ (tables.grid a b)⟩

def decisionState (i t : Params) (s : Visit.State) (cfg : ℕ) (mem : ℕ → ℕ) :=
  NativeOrdered.banks (Loop.initial (r := 28) cfg s.remaining mem)
    (DecisionLoop.initial (r := rowSize T i t) s.address s.remaining mem).regs

def preparedClock (i t : Params) (per : ℕ) (s : Visit.State) (W : ℕ) :=
  prepareClock T per s W + ((BitInput.cost T s.suffix s.remaining s.n W + 61 * s.remaining + 2) +
    (iterationClock T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw +
      (2 * rowSize T i t + 8) * s.remaining + 2))

/-- Words before the schedule are below both unpacking destinations. -/
theorem TapeLayout.before_arrays {i t : Params} {s : Visit.State} {W cfg src z : ℕ}
    (layout : TapeLayout T i t s W cfg src) (hz : z < s.address) :
    z < s.raw + indexSize T s.suffix s.remaining s.n ∧
      Outside s.cursor.guesses (guessSize T s.suffix s.remaining s.n) s.raw
        (indexSize T s.suffix s.remaining s.n) z := by
  have hg := hz.trans_le ((Nat.le_add_right ..).trans layout.schedule)
  have hr := hg.trans_le ((Nat.le_add_right ..).trans layout.guesses)
  exact ⟨hr.trans_le (Nat.le_add_right ..), .inl hg, .inl hr⟩

/-- Generating the schedule preserves the literal tape and the input graph, and
the graph's tables also lie outside the two destinations of the unpacking pass. -/
theorem TapeLayout.after_prepare {i t : Params} {s : Visit.State} {W cfg src : ℕ}
    {L : Level s.n T.degree (T.inputLanes s.suffix s.remaining)} {N : L.Network K}
    {mem prepared : ℕ → ℕ} (layout : TapeLayout T i t s W cfg src)
    (frame : ∀ a, (a < cfg ∨ cfg + 28 * s.remaining ≤ a) →
      (a < s.address ∨ s.address + rowSize T i t * s.remaining ≤ a) → prepared a = mem a)
    (root : Starts T s.suffix s.shapes mem s.cursor s.remaining L N)
    (tables : RootTables (s.raw + indexSize T s.suffix s.remaining s.n ≤ ·) s.cursor s.shapes s.n
      T.degree (T.inputLanes s.suffix s.remaining) T.grid.resolution)
    {tape : BitString (guessBitCharge T s.suffix s.remaining s.n W)}
    (bits : ∀ j, mem (src + j.val) = (tape j).toNat) :
    Starts T s.suffix s.shapes prepared s.cursor s.remaining L N ∧
    RootTables (Outside s.cursor.guesses (guessSize T s.suffix s.remaining s.n) s.raw
      (indexSize T s.suffix s.remaining s.n)) s.cursor s.shapes s.n T.degree
        (T.inputLanes s.suffix s.remaining) T.grid.resolution ∧
    ∀ j, prepared (src + j.val) = (tape j).toNat := by
  obtain ⟨cfgEnd, srcEnd, rowsEnd, gEnd⟩ := layout
  refine ⟨starts_of_frame T root ?_ tables, tables.mono ?_, ?_⟩
  · intro z hz
    exact frame z (.inr (by omega)) (.inr (by omega))
  · intro z hz
    exact ⟨.inr (by omega), .inr hz⟩
  · intro j
    have hj := j.isLt
    exact (frame _ (.inr (by omega)) (.inl (by omega))).trans (bits j)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

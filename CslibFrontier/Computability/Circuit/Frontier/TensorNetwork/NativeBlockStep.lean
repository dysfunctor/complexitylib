/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout

/-!
# The shrinking block invariant

At each call the machine reads its own graph, widths, grid, and residual guesses.
An interior call establishes the same invariant at its public successor addresses.
The terminal call reads the last guess row segment and numbers the specified terminal network.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K : Type} [Field K] {n j port suffix : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}

/-- The old network as physically addressed by the shrinking pass. -/
structure GraphInput {K : Type} (c : Cursor) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (mem : ℕ → ℕ) : Prop where
  allocated : c.graph.Allocated n (2 ^ j) c.base
  holds : c.graph.Holds step mem
  widthEnd : c.widths + arcCount n j r ≤ c.base
  widthAt : ∀ e, mem (c.widths + (arcNumber n _ _ e).val) = N.width e

theorem GraphInput.of_frame {K : Type} {c : Cursor} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K} {mem next : ℕ → ℕ}
    (input : GraphInput c step N mem) (frame : ∀ z < c.base, next z = mem z) :
    GraphInput c step N next := by
  exact ⟨input.allocated, input.holds.of_agree input.allocated frame,
    input.widthEnd, fun e => (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
      input.widthEnd)).trans (input.widthAt e)⟩

/-- The dense numbered tapes and departures of the selected child network. -/
structure ChildTapes {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (a : Arena)
    (width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ) (mem : ℕ → ℕ) : Prop where
  widths : ∀ e, mem (a.widths + (arcNumber _ _ _ e).val) = width e
  routes : ∀ e, mem (a.routes + (arcNumber _ _ _ e).val) =
    (arcNumber _ _ _ (B.route e)).val
  departureEnd : a.departureBase n j r + a.count ≤ a.widths
  departures : NativePairedDarts.DepartureImage step (a.departureBase n j r) mem

/-- Transport the child tapes through a later stage. -/
theorem ChildTapes.of_frame {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B} {a : Arena}
    {width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ} {mem next : ℕ → ℕ}
    (tapes : ChildTapes step a width mem) (count : n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r = a.count)
    (adj : a.widths + a.count ≤ a.routes)
    (keep : ∀ k < a.routes + a.count, next k = mem k) : ChildTapes step a width next := by
  have within (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) : (arcNumber _ _ _ e).val < a.count :=
    (arcNumber _ _ _ e).isLt.trans_le count.le
  refine ⟨fun e => ?_, fun e => ?_, tapes.departureEnd, tapes.departures.of_prefix ?_⟩
  · have bound := (Nat.add_lt_add_left (within e) a.widths).trans_le adj
    exact (keep _ (bound.trans_le (Nat.le_add_right ..))).trans (tapes.widths e)
  · exact (keep _ (Nat.add_lt_add_left (within e) a.routes)).trans (tapes.routes e)
  · intro k hk
    rw [count] at hk
    exact keep k (hk.trans_le (tapes.departureEnd.trans
      ((Nat.le_add_right ..).trans (adj.trans (Nat.le_add_right ..)))))

/-- The shared grid and the fixed admission instructions are valid at this word size. -/
structure GridBounds {K : Type} (S : ShrinkGrid K) (w : ℕ) : Prop where
  constant : Fits w 80
  resolution : 0 < S.resolution
  power : 0 < S.power
  product : Fits w (S.power * S.resolution)

/-- Every cell through the numbered route array lies below the next allocation frontier. -/
theorem tapes_before_advance {K : Type} (S : ShrinkGrid K) (c : Cursor) (n j next tail : ℕ) :
    let a := arena n j (shrinkBits next tail) (2 ^ next) c.base
    a.routes + a.count ≤ (advance S c n j next tail).base := by
  intro a
  change a.routes + a.count ≤ NativeNextLabels.frontier _ _ _
  dsimp only [a, advance, NativeChildGraph.rawGraph, NativeNextLabels.frontier,
    NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
  omega

theorem base_before_routes (n j r out base : ℕ) : base ≤ (arena n j r out base).routes := by
  exact (base_before_rankBase ..).trans (rankBase_before_routes ..)

/-- The selected grid carries the exact private admission words at their original addresses. -/
def StoredGrid {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))) (c : Cursor) (mem : ℕ → ℕ) : Prop :=
  let count := bundleCount n j r * (3 * quarter (2 ^ j))
  c.guesses + count * 8 ≤ c.base ∧
    ∃ grid : S.SelectedGridTerm (step.inputNetwork N) term, ∀ (i : Fin count) e,
      ((grid.choice (step.motifAt i)).val e).val =
        mem (c.guesses + i.val * 8 + (supplyOrder.symm e).val)

theorem StoredGrid.of_frame {K : Type} [Field K] {S : ShrinkGrid K} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))} {c : Cursor} {old newMem : ℕ → ℕ}
    (stored : StoredGrid S step N term c old) (frame : ∀ addr < c.base, newMem addr = old addr) :
    StoredGrid S step N term c newMem := by
  obtain ⟨cap, grid, words⟩ := stored
  refine ⟨cap, grid, fun i e => (words i e).trans (frame _ ?_).symm⟩
  have hi := i.isLt
  have he := (supplyOrder.symm e).isLt
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

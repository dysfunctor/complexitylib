/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshDemandOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Reading every charged candidate in the physical decision loop

The native bit packer and the deciding row loop use the same two word orders. The readback
identity applies to all candidates, including those rejected at an intermediate block.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock BlockTables RefreshNumbering
open PortRefresh BundlePlan BundlePlan.NativeRegionAdmission

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
  (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- Reading the two word arrays returned by the native packer recovers its precise structured
candidate through all public cursor advances. -/
theorem read_stored (r shapes depth n : ℕ) (c : Cursor) (raw : ℕ) (mem : ℕ → ℕ)
    (candidate : T.IterationTape r depth n) :
    let flat := selectionTapeEquiv T v e r depth n candidate
    (InputWords.mk _ flat.1).At c.guesses mem → (InputWords.mk _ flat.2).At raw mem →
    readTape T e r shapes mem depth n c raw = candidate := by
  induction depth generalizing n c raw with
  | zero =>
    intro _ _ _
    change () = (candidate : Unit)
    cases candidate
    rfl
  | succ k ih =>
    intro flat gs rs
    let suffix := T.inputLanes r k
    let f : FrameLayout := ⟨n, suffix, c, raw, shapes⟩
    let count := congrArg (fun ds => guessRows T.port suffix ds n) (degrees_cons v)
    let headG := matrixWords (finCongr count) (Equiv.refl (Fin 8)) candidate.1.1
    let headR := rawIndexWords e (beforeRefresh T.degrees n) suffix T.port candidate.1.2
    let tail := selectionTapeEquiv T v e r k (T.nextBases n) candidate.2
    change ((InputWords.mk _ headG).append ⟨_, tail.1⟩).At c.guesses mem at gs
    change ((InputWords.mk _ headR).append ⟨_, tail.2⟩).At raw mem at rs
    obtain ⟨gHead, gTail⟩ := InputWords.append_at gs
    obtain ⟨rHead, rTail⟩ := InputWords.append_at rs
    have middle : f.nodes T = beforeRefresh T.degrees n := by
      rw [degrees_cons v]
      rfl
    refine Prod.ext (Prod.ext ?_ ?_) (ih (T.nextBases n) (f.nextCursor T (T.nextBases n))
      (raw + f.indexWords T) candidate.2 gTail ?_)
    · funext row col
      let atCell := finProdFinEquiv (finCongr count row, col)
      have val : headG atCell = candidate.1.1 row col := by
        simp [headG, atCell, matrixWords]
      change mem (c.guesses + row.val * 8 + col.val) = _
      exact (show c.guesses + atCell.val = c.guesses + row.val * 8 + col.val by
        simp only [atCell, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
        omega) ▸ (gHead atCell).trans val
    · funext x edge
      obtain ⟨b, g⟩ := x
      obtain ⟨a, d⟩ := edge
      let region := finProdFinEquiv (b, BitString.equivFin suffix g)
      let edge := finProdFinEquiv (a, e d)
      let atCell := finProdFinEquiv (region, edge)
      have val := (rHead atCell).trans (rawIndexWords_read e _ _ _ candidate.1.2 b g a d)
      change mem (raw + (regionIndex _ _ (b, g)).val * (2 ^ T.port * Fintype.card D) +
        (arcOrder e (a, d)).val) = _
      have regio : regionIndex _ _ (b, g) = region := rfl
      have order : arcOrder e (a, d) = edge := rfl
      rw [regio, order]
      simpa only [atCell, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using val
    · change (InputWords.mk _ tail.2).At
        (raw + f.nodes T * 2 ^ suffix * (2 ^ T.port * Fintype.card D)) mem
      rw [middle]
      exact rTail

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

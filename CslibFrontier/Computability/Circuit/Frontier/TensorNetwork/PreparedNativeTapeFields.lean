/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeTapeReplay

/-!
# Read width-typed prepared words from the produced native tape

A present address identifies both the exact field width and the exact word,
including its zero-extension when it is a padded demand.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open SixPartyLayout NativeOccurrenceReplay
open SixPartyLayout.NativeMotifInput.TerminalRecordGather (destination)

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    (eval : PreparedContraction N M place Address) (v : W)
    (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))
    {n : ℕ} (order : Address v ≃ Fin n) {size : ℕ}
    (key : Address v) (word : BitString size)
    (present : eval.prepare v h bits key = some ⟨size, word⟩)

private theorem sigmaWord_cast (a b : PreparedWord) (same : a = b) (j : Fin b.1) :
    a.2 (Fin.cast (congrArg Sigma.fst same).symm j) = b.2 j := by
  subst b
  rfl

include present

/-- A present prepared field has the width of its actual dependent word. -/
theorem sourceWidth_of_prepare : (eval.sourceLayout v h bits order).width key = size := by
  change (eval.sourceWord v h bits key).1 = size
  rw [sourceWord, present, Option.getD_some]

/-- The padding descriptor of a specified present word uses its actual record width. -/
def PaddingDemand.ofPrepare (destination width : ℕ) (fits : size ≤ width) :
    PaddingDemand (eval.sourceLayout v h bits order) :=
  ⟨key, destination, width, (eval.sourceWidth_of_prepare v h bits order key word present).trans_le
    fits⟩

/-- The exact width of a present field fits within the tape at any physical base. -/
theorem gatheredAddressAt_end_of_prepare (base : ℕ) :
    destination (eval.sourceLayout v h bits order) base (order key) + size ≤
      base + (eval.sourceLayout v h bits order).extent := by
  rw [← eval.sourceWidth_of_prepare v h bits order key word present]
  let layout := eval.sourceLayout v h bits order
  have start : (layout.slice key).start = (layout.numberedSlice (order key)).start :=
    layout.slice_start key
  change base + (layout.numberedSlice (order key)).start + layout.width key ≤ base + layout.extent
  rw [← start, Nat.add_assoc]
  exact Nat.add_le_add_left (layout.slice key).endpoint base

/-- A gathered tape at any physical base supplies the literal bits of a present prepared field. -/
theorem gatheredWordAt_of_prepare (base : ℕ) (memory : ℕ → ℕ)
    (gathered : ∀ i : Fin ((eval.sourceLayout v h bits order).width key),
      memory (destination (eval.sourceLayout v h bits order) base (order key) + i.val) =
        (eval.sourceWords v h bits order key i).toNat) (j : Fin size) :
    memory (destination (eval.sourceLayout v h bits order) base (order key) + j.val) =
      (word j).toNat := by
  have same : eval.sourceWord v h bits key = ⟨size, word⟩ := by
    rw [sourceWord, present, Option.getD_some]
  have read := gathered (Fin.cast (congrArg Sigma.fst same).symm j)
  exact read.trans (congrArg Bool.toNat (sigmaWord_cast _ _ same j))

/-- Gathered memory contains the literal bits of a present prepared word at its absolute address. -/
theorem gatheredWord_of_prepare (memory : ℕ → ℕ)
    (gathered : ∀ i : Fin ((eval.sourceLayout v h bits order).width key),
      memory (eval.gatheredAddress v h bits order key + i.val) =
        (eval.sourceWords v h bits order key i).toNat) (j : Fin size) :
    memory (eval.gatheredAddress v h bits order key + j.val) = (word j).toNat :=
  eval.gatheredWordAt_of_prepare v h bits order key word present
    (eval.outputBase v h bits order) memory gathered j

/-- The produced padding of a present prepared word is its actual zero-extension. -/
theorem paddedWord_of_prepare (memory : ℕ → ℕ) (destination width : ℕ)
    (padded : ∀ j : Fin width, memory (destination + j.val) =
      (BitString.zeroExtend (eval.sourceWords v h bits order key) j).toNat) (j : Fin width) :
    memory (destination + j.val) = (BitString.zeroExtend word j).toNat := by
  have same : eval.sourceWord v h bits key = ⟨size, word⟩ := by
    rw [sourceWord, present, Option.getD_some]
  exact (padded j).trans (congrArg (fun a : PreparedWord =>
    (BitString.zeroExtend a.2 j).toNat) same)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

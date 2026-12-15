/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyVisits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout

/-!
# Typed meanings of the native party visit values

The selected record kind reads either an actual demand descriptor or the
admitted supply width of the very same selected motif. Empty words have width
zero, and the raw pointer follows the unsorted physical record ordinal.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedPartyVisits

open Geometry SixPartyLayout WordRAM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Sites" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Count" => localPartyCount j
local notation "wide" => WidthNetwork.width (step.inputNetwork N)

/-- Literal physical input widths of the actual selected motif descriptors. -/
structure WidthImage (T : Tables) (mem : ℕ → ℕ) : Prop where
  /-- The selected AB balanced slice width. -/
  ab : ∀ m : Fin Motifs, mem (T.party.descriptors + m.val * 4 + 1) =
    term.order.demandAt wide (step.motifAt m) .ab
  /-- The selected entire CD width. -/
  cd : ∀ m : Fin Motifs, mem (T.party.descriptors + m.val * 4 + 3) =
    term.order.demandAt wide (step.motifAt m) .cd
  /-- The actual admitted supply width, also used for an absorbed field. -/
  supply : ∀ (m : Fin Motifs) (e : Supply),
    mem (T.party.supplyWidths + (m.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
      term.width (step.motifAt m) e

/-- The raw width at the actual typed party address. -/
def typedWidth (m : step.geometry.Motif) (p : Party) : PartyRecord step.layout p → ℕ
  | .inl _ => 0
  | .inr (.inl _) => targetWidth (term.order.demandAt wide m) p
  | .inr (.inr (.inl e)) => term.width m e.val
  | .inr (.inr (.inr e)) => term.width m e.val

/-- The visit uses the raw source pointer of the actual selected party occurrence. -/
theorem words_pointer (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) (i : Fin Count) :
    words step T v mem i 1 = mem (T.raw + (step.partySortedOrdinal v i).val) := by
  rfl

/-- The native selected width agrees with the actual typed unpadded field. -/
theorem words_width (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) (i : Fin Count)
    (image : WidthImage step N term T mem) :
    words step T v mem i 2 =
      let ⟨p, m, k⟩ := (step.orderedPartyRows v i).val
      typedWidth step N term m p k := by
  let q := step.partySortedOrdinal v i
  let m := (finProdFinEquiv.symm q).1
  let c := (finProdFinEquiv.symm q).2
  rw [← step.partySortedOrdinal_record v i]
  let data := PartyRecordOrder.words step.layout c
  let col := PartyRecordOrder.column step.layout c
  change rawWidth T mem m.val (data 1) (data 2) (data 3) =
    typedWidth step N term (step.motifAt m) col.fst col.snd
  unfold data col
  rcases columnEq : PartyRecordOrder.column step.layout c with ⟨p, k⟩
  unfold PartyRecordOrder.words
  rw [columnEq]
  rcases k with ⟨⟩ | ⟨⟩ | e | e
  · rfl
  · cases p
    · exact image.ab m
    · exact image.ab m
    · exact image.cd m
    · exact image.cd m
    · rfl
    · rfl
  · exact image.supply m e.val
  · exact image.supply m e.val

end NativePreparedPartyVisits
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

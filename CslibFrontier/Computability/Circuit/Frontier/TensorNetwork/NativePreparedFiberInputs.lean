/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceWitness
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceWitness
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedCopy
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankBounds

/-!
# Native pointer inputs from the actual private ownership fiber

The graph metadata scan and full choice expansion feed the raw pointer and
absorbed payload passes on one memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedFiberInputs

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM
open NativePreparedPartyBanks

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop)
  [DecidablePred active]

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "ChildCount" => Nodes * out * 2 ^ r
local notation "OldCount" => n * H * (D + D)
local notation "AbsCount" => Motifs * 4
local notation "Child" => step.outputNumbering.network term.network
local notation "OldArc" => Arc n D (shrinkBits j r)
local notation "OldTape" => oldChoiceTape N
local notation "ChildTape" => step.childChoiceTape N term
local notation "AbsTape" => step.absorbedChoiceTape N term
local notation "SupplyTape" => step.supplyTape N term

/-- Graph-derived metadata, restricted choice expansion, and raw pointer generation. -/
def code : Code .exact 216 :=
  NativeOrdered.followedBy NativePreparedFiberMetadata.prepareCode NativePreparedChoiceWitness.code

/-- Public addresses for both passes in one physical memory. -/
def initial (G : NativePreparedFiberMetadata.Graph) (T : NativePreparedChoiceInputs.Arrays)
    (P : NativePreparedAbsorbedCopy.Tables) (bank raw base : ℕ) (mem : ℕ → ℕ) : Data 216 :=
  let prep := NativePreparedFiberMetadata.prepareInitial step N term active G bank raw T.oldBits mem
  let pointers := NativePreparedChoiceWitness.initial step N term T P base mem
  NativeOrdered.banks prep pointers.regs

/-- The deterministic scans are separately charged from the fiber-local choice length. -/
def ticks (oldCount childCount absCount oldSize absSize motifs supplySize U : ℕ) : ℕ :=
  NativePreparedFiberMetadata.prepareTicks oldCount absCount oldSize absSize U +
    (((8 * oldCount + 2) + (8 * childCount + 2)) +
      ((9 * supplySize + 2) + ((8 * (motifs * 8) + 2) + ((motifs * 4) * (7 * U + 18) + 2))))

/-- Raw pointer and payload images from one expanded fiber, including the gather's range. -/
structure Ready (T : NativePreparedChoiceInputs.Arrays) (gatherT : Inputs) (G : GatherInputs)
    (base floor start : ℕ) (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ) : Prop where
  absorbed : step.AbsorbedInputImage N term hidden base mem
  child : step.RawChildImage N term bits G.child.raw mem
  childEnd : ∀ a : Arc Nodes out r,
    mem (G.child.raw + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers
  old : ∀ v : Fin (Nodes * 2 ^ r),
    NativePreparedSupplyGather.OldInput step N term S grid v gatherT mem T.oldPointers
      (hidden ((positionNumber Nodes r).symm v)) bits
  values : ∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
    mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) mem a + i.val) =
      (NativePreparedChoiceInputs.arcChoiceWord step N term hidden a side i).toNat
  oldEnd : ∀ (a : OldArc) (side : Bool),
    NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) mem a +
      N.width a ≤ T.oldPointers
  rawRange : InputPointerRange gatherT G n j r out floor start mem

/-- The original child widths and assignment remain immutable while expanding the fiber. -/
structure Before (G : NativePreparedFiberMetadata.Graph) (T : NativePreparedChoiceInputs.Arrays)
    (P : NativePreparedAbsorbedCopy.Tables) (bank base : ℕ) : Prop where
  graph : NativePreparedFiberMetadata.Before G n j r bank
  oldWidths : T.oldWidths = bank
  supplyWidths : P.widths = G.supplyWidths
  childWidths : T.childWidths + ChildCount ≤ bank
  childBits : T.childBits + (ChildTape).extent ≤ bank
  metadata : NativePreparedFiberMetadata.limit bank OldCount AbsCount ≤ T.oldBits
  choices : NativePreparedChoiceWitness.Before T P base OldCount ChildCount Motifs
    (OldTape).extent (ChildTape).extent (AbsTape).extent

/-- From the actual graph and one compact guess, produce the immutable raw inputs for the
selected record gather, including the lower and upper bounds on every generated pointer. -/
theorem exec_with_offsets {w bank raw base floor start U : ℕ}
    (G : NativePreparedFiberMetadata.Graph)
    (T : NativePreparedChoiceInputs.Arrays) (P : NativePreparedAbsorbedCopy.Tables)
    (gatherT : Inputs) (gatherG : GatherInputs)
    (h : step.FiberChoice N term active)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (before : Before step N term G T P bank base)
    (graph : NativePreparedFiberMetadata.Inputs step N term active G mem)
    (rawBefore : raw + (step.fiberOldTape N active).extent +
      (step.fiberAbsorbedTape N term active).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits N term active h) raw mem)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (ChildTape).lengths i)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (oldAt : gatherT.old.hidden = T.oldPointers) (childAt : gatherG.child.raw = T.childPointers)
    (floorOld : floor ≤ T.oldBits) (floorChild : floor ≤ T.childBits)
    (floorSupply : floor ≤ gatherT.supplyPayload) (pointersBefore : T.oldPointers ≤ start)
    (dRoom : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (room : Fits w (base + (SupplyTape).extent))
    (oldBound : ∀ e, N.width e ≤ U) (absBound : ∀ m e, term.width m e ≤ U) :
    ∃ y, ExecWithin w code (initial step N term active G T P bank raw base mem) y
      (ticks OldCount ChildCount AbsCount (OldTape).extent (AbsTape).extent
        Motifs (SupplyTape).extent U) ∧
      Ready step N term S grid T gatherT gatherG base floor start
        (step.extendFiberChoice N term active h) bits y.mem ∧
      (∀ e : Arc Nodes out r, y.mem (gatherG.child.raw + (arcNumber Nodes out r e).val) =
        T.childBits + ((ChildTape).slice e).start) ∧
      (∀ q : NumberedPosition n (shrinkBits j r) × (Fin D ⊕ Fin D),
        y.mem (gatherT.old.hidden + (halfChoiceNumber n j r q).val) =
          T.oldBits + ((OldTape).slice q).start) ∧
      ∀ a < bank, y.mem a = mem a := by
  have bankLe : bank ≤ T.oldBits := by
    have cap := before.metadata
    change bank + 2 * OldCount + 2 * AbsCount ≤ T.oldBits at cap
    omega
  have pointerLe : T.oldPointers ≤ base :=
    (Nat.le_add_right ..).trans (before.choices.choices.pointers.trans
      ((Nat.le_add_right ..).trans (before.choices.pointerBands.trans
        ((Nat.le_add_right ..).trans before.choices.projection))))
  have fit : Fits w (T.oldBits + (OldTape).extent + (AbsTape).extent) :=
    room.of_le (before.choices.compact.trans (pointerLe.trans (Nat.le_add_right ..)))
  obtain ⟨a, prepare, choice, fields, frameA⟩ := NativePreparedFiberMetadata.prepare_exec
    step N term active G h mem before.graph graph rawBefore guess before.metadata dRoom small packed
    fit oldBound absBound
  have oldW (i : Fin OldCount) : a.mem (T.oldWidths + i.val) = (OldTape).lengths i := by
    rw [before.oldWidths]
    exact fields.oldWidths i
  have childW (i : Fin ChildCount) : a.mem (T.childWidths + i.val) = (ChildTape).lengths i :=
    (frameA _ ((Nat.add_lt_add_left i.isLt _).trans_le before.childWidths)).trans (childWidths i)
  have supplyW (i : Fin Motifs) (e : Supply) :
      a.mem (P.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e := by
    rw [before.supplyWidths]
    have mi := i.isLt
    have ei := (NativeAdmission.supplyOrder.symm e).isLt
    have cap := before.graph.supplyWidths
    exact (frameA _ (by omega)).trans (graph.supplyWidths i e)
  obtain ⟨b, pointers, oldPtr, childPtr, ab, ch, chEnd, old, reads, oldEnd, frameB⟩ :=
    NativePreparedChoiceWitness.execWithPointers step N term S grid T P gatherT _
      bits a.mem oldAt before.choices oldW childW supplyW choice
      (childInput.congr_before before.childBits frameA) room (small.of_le (by decide)) absBound
  obtain ⟨y, run, finalMem⟩ := NativeOrdered.followedBy_exec prepare pointers
  refine ⟨y, run, ?_, ?_, ?_, ?_⟩
  · rw [finalMem]
    refine ⟨ab, childAt ▸ ch, ?_, old, reads, oldEnd, ?_⟩
    · simpa only [childAt] using chEnd
    refine ⟨?_, ?_, floorSupply⟩
    · intro i hi
      let q := (halfChoiceNumber n j r).symm ⟨i, hi⟩
      have iq : (halfChoiceNumber n j r q).val = i :=
        congrArg Fin.val ((halfChoiceNumber n j r).apply_symm_apply ⟨i, hi⟩)
      rw [oldAt, ← iq, oldPtr]
      refine ⟨floorOld.trans (Nat.le_add_right ..), ?_⟩
      have endq := ((OldTape).slice q).endpoint
      have oldCap := before.choices.choices.oldBits
      omega
    · intro i hi
      let q := (arcNumber Nodes out r).symm ⟨i, hi⟩
      have iq : (arcNumber Nodes out r q).val = i :=
        congrArg Fin.val ((arcNumber Nodes out r).apply_symm_apply ⟨i, hi⟩)
      rw [childAt, ← iq, childPtr]
      refine ⟨floorChild.trans (Nat.le_add_right ..), ?_⟩
      have endq := ((ChildTape).slice q).endpoint
      have childCap := before.choices.choices.childBits
      omega
  · intro e
    rw [finalMem, childAt]
    exact childPtr e
  · intro q
    rw [finalMem, oldAt]
    exact oldPtr q
  · intro i hi
    rw [finalMem, frameB _ (hi.trans_le (bankLe.trans (by
      have cap := before.choices.compact
      omega))), frameA _ hi]

/-- From the actual graph and one compact guess, produce the immutable raw inputs for the
selected record gather, including the lower and upper bounds on every generated pointer. -/
theorem exec {w bank raw base floor start U : ℕ} (G : NativePreparedFiberMetadata.Graph)
    (T : NativePreparedChoiceInputs.Arrays) (P : NativePreparedAbsorbedCopy.Tables)
    (gatherT : Inputs) (gatherG : GatherInputs)
    (h : step.FiberChoice N term active)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (before : Before step N term G T P bank base)
    (graph : NativePreparedFiberMetadata.Inputs step N term active G mem)
    (rawBefore : raw + (step.fiberOldTape N active).extent +
      (step.fiberAbsorbedTape N term active).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits N term active h) raw mem)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (ChildTape).lengths i)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (oldAt : gatherT.old.hidden = T.oldPointers) (childAt : gatherG.child.raw = T.childPointers)
    (floorOld : floor ≤ T.oldBits) (floorChild : floor ≤ T.childBits)
    (floorSupply : floor ≤ gatherT.supplyPayload) (pointersBefore : T.oldPointers ≤ start)
    (dRoom : Fits w (D + D)) (small : Fits w 32) (packed : Fits w (2 ^ 20))
    (room : Fits w (base + (SupplyTape).extent))
    (oldBound : ∀ e, N.width e ≤ U) (absBound : ∀ m e, term.width m e ≤ U) :
    ∃ y, ExecWithin w code (initial step N term active G T P bank raw base mem) y
      (ticks OldCount ChildCount AbsCount (OldTape).extent (AbsTape).extent
        Motifs (SupplyTape).extent U) ∧
      Ready step N term S grid T gatherT gatherG base floor start
        (step.extendFiberChoice N term active h) bits y.mem ∧
      ∀ a < bank, y.mem a = mem a := by
  obtain ⟨y, run, ready, _, _, frame⟩ := exec_with_offsets step N term S grid active G T P
    gatherT gatherG h bits mem before graph rawBefore guess childWidths childInput oldAt childAt
    floorOld floorChild floorSupply pointersBefore dRoom small packed room oldBound absBound
  exact ⟨y, run, ready, frame⟩

/-- A later selected child tape gives the actual raw reads via the same canonical absolute
pointer column. Expanding the private fiber and recomputing pointers are unnecessary. -/
theorem rawChildImage_of_tape
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    {pointers tapeBase : ℕ}
    (offsets : ∀ e : Arc Nodes out r, mem (pointers + (arcNumber Nodes out r e).val) =
      tapeBase + ((ChildTape).slice e).start)
    (childTape : ChoiceTapeAt (step.childChoiceBits N term bits) tapeBase mem) :
    step.RawChildImage N term bits pointers mem := by
  intro a b
  rw [offsets a]
  exact ChoiceTapeAt.read (ChildTape) bits childTape a b

/-- The exact pointer layout puts each read under the whole prepared child tape's end. -/
theorem childEnd_of_offsets (mem : ℕ → ℕ) {pointers tapeBase limit : ℕ}
    (offsets : ∀ e : Arc Nodes out r, mem (pointers + (arcNumber Nodes out r e).val) =
      tapeBase + ((ChildTape).slice e).start)
    (before : tapeBase + (ChildTape).extent ≤ limit)
    (a : Arc Nodes out r) :
    mem (pointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ limit := by
  rw [offsets a]
  exact ((Nat.add_assoc ..).trans_le (Nat.add_le_add_left ((ChildTape).slice a).endpoint _)).trans
    before

end NativePreparedFiberInputs
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

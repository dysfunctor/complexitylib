/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedGuessInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows

/-!
# One native input producer for the selected shrinking gather

A single compact private bit guess and the numbered child boundary tape
give all the actual old, child and absorbed source images. The later
selected native gather can read the same populated memory directly.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedChoiceWitness

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM

/-- Consecutive pointer prefix passes and private absorbed projection. -/
def code : Code .exact 50 :=
  NativeOrdered.followedBy NativePreparedChoiceInputs.code NativePreparedAbsorbedProjection.code

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "ChildCount" => Nodes * out * 2 ^ r
local notation "HalfCount" => n * H * (D + D)
local notation "Child" => step.outputNumbering.network term.network
local notation "OldArc" => Arc n D (shrinkBits j r)
local notation "OldTape" => oldChoiceTape N
local notation "ChildTape" => step.childChoiceTape N term
local notation "AbsTape" => step.absorbedChoiceTape N term
local notation "SupplyTape" => step.supplyTape N term

/-- Keep the compact private guess and numbered widths ahead of both pointer banks. -/
structure Before (T : NativePreparedChoiceInputs.Arrays) (P : NativePreparedAbsorbedCopy.Tables)
    (outAbs halfCount childCount motifs oldSize childSize absSize : ℕ) : Prop where
  choices : NativePreparedChoiceInputs.Before T halfCount childCount oldSize childSize
  compact : T.oldBits + oldSize + absSize ≤ T.oldPointers
  supplyWidths : P.widths + motifs * 8 ≤ T.oldPointers
  pointerBands : T.childPointers + childCount ≤ P.pointers
  projection : P.pointers + motifs * 8 ≤ outAbs

/-- Both passes share the original private input base and actual field extents. -/
def initial (T : NativePreparedChoiceInputs.Arrays) (P : NativePreparedAbsorbedCopy.Tables)
    (base : ℕ) (mem : ℕ → ℕ) : Data 50 :=
  let no := NativePreparedChoiceInputs.initial T HalfCount ChildCount mem
  let np := NativePreparedAbsorbedProjection.initial P Motifs
    (NativePreparedAbsorbedProjection.groupStart step.layout) (T.oldBits + (OldTape).extent)
    base (SupplyTape).extent mem
  NativeOrdered.banks no np.regs

-- Normalize the physical combined register banks with the actual dependent tape dimensions.
/-- Produce all three raw input images for the full selected native pass using one compact
guess. The raw child assignment is boundary data shared by both incidences. -/
theorem execWithPointers {w base U : ℕ} (T : NativePreparedChoiceInputs.Arrays)
    (P : NativePreparedAbsorbedCopy.Tables) (gatherT : NativePreparedPartyBanks.Inputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (oldAt : gatherT.old.hidden = T.oldPointers)
    (before : Before T P base HalfCount ChildCount Motifs (OldTape).extent (ChildTape).extent
      (AbsTape).extent)
    (oldWidths : ∀ i : Fin HalfCount, mem (T.oldWidths + i.val) = (OldTape).lengths i)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (ChildTape).lengths i)
    (supplyWidths : ∀ (i : Fin Motifs) (e : Supply),
      mem (P.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (guess : ChoiceTapeAt (step.privateChoiceBits N term hidden) T.oldBits mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (room : Fits w (base + (SupplyTape).extent)) (small : Fits w 8)
    (bound : ∀ m e, term.width m e ≤ U) :
    let pointerTicks := (8 * HalfCount + 2) + (8 * ChildCount + 2)
    let absorbedTicks := (9 * (SupplyTape).extent + 2) +
      ((8 * (Motifs * 8) + 2) + ((Motifs * 4) * (7 * U + 18) + 2))
    ∃ y, ExecWithin w code (initial step N term T P base mem) y (pointerTicks + absorbedTicks) ∧
      (∀ q : NumberedPosition n (shrinkBits j r) × (Fin D ⊕ Fin D),
        y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) =
          T.oldBits + ((oldChoiceTape N).slice q).start) ∧
      (∀ e : Arc Nodes out r, y.mem (T.childPointers + (arcNumber Nodes out r e).val) =
        T.childBits + ((step.childChoiceTape N term).slice e).start) ∧
      step.AbsorbedInputImage N term hidden base y.mem ∧
      step.RawChildImage N term bits T.childPointers y.mem ∧
      (∀ a : Arc Nodes out r,
        y.mem (T.childPointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedSupplyGather.OldInput step N term S grid v gatherT y.mem T.oldPointers
          (hidden ((positionNumber Nodes r).symm v)) bits) ∧
      (∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
        y.mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a + i.val) =
          (NativePreparedChoiceInputs.arcChoiceWord step N term hidden a side i).toNat) ∧
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a +
          N.width a ≤ T.oldPointers) ∧
      ∀ a < T.oldPointers, y.mem a = mem a := by
  intro pointerTicks absorbedTicks
  have pToBase : P.pointers ≤ base := (Nat.le_add_right ..).trans before.projection
  have cToP : T.childPointers ≤ P.pointers :=
    (Nat.le_add_right ..).trans before.pointerBands
  have oToC : T.oldPointers ≤ T.childPointers :=
    (Nat.le_add_right ..).trans before.choices.pointers
  have oToP := oToC.trans cToP
  have ptrFit : Fits w (T.childPointers + ChildCount) :=
    room.of_le (before.pointerBands.trans (pToBase.trans (Nat.le_add_right ..)))
  obtain ⟨oldBits, absBits⟩ := step.privateChoiceBits_sections N term hidden guess
  obtain ⟨a, setup, oldPtrAt, childPtrAt, childRead, childEnd, oldRead, halves, halfEnd, frame⟩ :=
    NativePreparedChoiceInputs.execWithPointers step N term S grid T gatherT hidden bits mem oldAt
      before.choices oldWidths childWidths oldBits childInput ptrFit
  have widthAt (i : Fin Motifs) (e : Supply) :
      a.mem (P.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e := by
    have mi := i.isLt
    have ci := (NativeAdmission.supplyOrder.symm e).isLt
    have hw := before.supplyWidths
    exact (frame _ (by omega)).trans (supplyWidths i e)
  have absRead : ChoiceTapeAt (step.absorbedChoiceBits N term hidden)
      (T.oldBits + (OldTape).extent) a.mem := absBits.congr_before before.compact frame
  obtain ⟨z, expand, absorbed, absFrame⟩ := NativePreparedAbsorbedProjection.exec
    step N term P hidden a.mem widthAt absRead (before.supplyWidths.trans oToP)
    (before.compact.trans oToP) before.projection room small bound
  have zFrame (b : ℕ) (hb : b < P.pointers) : z.mem b = a.mem b :=
    absFrame _ (.inl hb) (.inl (hb.trans_le pToBase))
  have lowerFrame (p : ℕ) (hp : p < T.oldPointers) : z.mem p = a.mem p :=
    zFrame _ (hp.trans_le oToP)
  have childPtr (e : Arc Nodes out r) :
      z.mem (T.childPointers + (arcNumber Nodes out r e).val) =
        a.mem (T.childPointers + (arcNumber Nodes out r e).val) :=
    zFrame _ ((Nat.add_lt_add_left (arcNumber Nodes out r e).isLt _).trans_le before.pointerBands)
  have oldTable : gatherT.old.hidden + HalfCount ≤ P.pointers := by
    rw [oldAt]
    exact before.choices.pointers.trans cToP
  have halfPtr (e : OldArc) (s : Bool) :
      NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!s) z.mem e =
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!s) a.mem e := by
    dsimp only [NativePreparedABGatherRows.rawPointer]
    rw [← NativePreparedChoiceInputs.arcHalfKey_number e (!s)]
    exact zFrame _ ((Nat.add_lt_add_left (halfChoiceNumber n j r
      (NativePreparedChoiceInputs.arcHalfKey A e (!s))).isLt _).trans_le oldTable)
  have rawChild : step.RawChildImage N term bits T.childPointers z.mem := by
    intro e i
    rw [childPtr, lowerFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le (childEnd e))]
    exact childRead e i
  have oldLabel (v : Fin (Nodes * 2 ^ r)) :
      NativePreparedSupplyGather.OldInput step N term S grid v gatherT z.mem T.oldPointers
        (hidden ((positionNumber Nodes r).symm v)) bits := by
    constructor
    · intro u s word i b
      let q := (u.val, s)
      have num : (halfChoiceNumber n j r q).val = i := halfChoiceNumber_val q
      have address : gatherT.old.hidden + i < P.pointers := by
        rw [← num]
        exact (Nat.add_lt_add_left (halfChoiceNumber n j r q).isLt _).trans_le oldTable
      have sub : a.mem (gatherT.old.hidden + i) + word.fst ≤ T.oldPointers :=
        (oldRead v).intervals u s
      rw [zFrame _ address, lowerFrame _ ((Nat.add_lt_add_left b.isLt _).trans_le sub)]
      exact (oldRead v).values u s b
    · intro u s
      dsimp only
      rw [← halfChoiceNumber_val (u.val, s)]
      have index := (halfChoiceNumber n j r (u.val, s)).isLt
      have address := (Nat.add_lt_add_left index _).trans_le oldTable
      rw [zFrame _ address, halfChoiceNumber_val]
      exact (oldRead v).intervals u s
  let regs := (NativePreparedAbsorbedProjection.initial P Motifs
    (NativePreparedAbsorbedProjection.groupStart step.layout) (T.oldBits + (OldTape).extent)
    base (SupplyTape).extent mem).regs
  have right : ExecWithin w NativePreparedAbsorbedProjection.code ⟨regs, a.mem⟩ z absorbedTicks :=
    expand
  obtain ⟨y, run, output⟩ := NativeOrdered.followedBy_exec setup right
  refine ⟨y, run, ?_, ?_, output.symm ▸ absorbed, output.symm ▸ rawChild, ?_,
    output.symm ▸ oldLabel, ?_, ?_, ?_⟩
  · intro q
    rw [output]
    have qAt : T.oldPointers + (halfChoiceNumber n j r q).val < P.pointers :=
      (Nat.add_lt_add_left (halfChoiceNumber n j r q).isLt _).trans_le
        (before.choices.pointers.trans cToP)
    exact (zFrame _ qAt).trans (oldPtrAt q)
  · intro e
    rw [output, childPtr]
    exact childPtrAt e
  · intro e
    rw [output, childPtr]
    exact childEnd e
  · intro e s i
    rw [output, halfPtr, lowerFrame _ ((Nat.add_lt_add_left i.isLt _).trans_le (halfEnd e s))]
    exact halves e s i
  · intro e s
    rw [output, halfPtr]
    exact halfEnd e s
  · intro p hp
    exact (congrFun output _).trans ((lowerFrame p hp).trans (frame p hp))

/-- The physical raw-input witness on the full native choice bank. -/
theorem exec {w base U : ℕ} (T : NativePreparedChoiceInputs.Arrays)
    (P : NativePreparedAbsorbedCopy.Tables) (gatherT : NativePreparedPartyBanks.Inputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (oldAt : gatherT.old.hidden = T.oldPointers)
    (before : Before T P base HalfCount ChildCount Motifs (OldTape).extent (ChildTape).extent
      (AbsTape).extent)
    (oldWidths : ∀ i : Fin HalfCount, mem (T.oldWidths + i.val) = (OldTape).lengths i)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (ChildTape).lengths i)
    (supplyWidths : ∀ (i : Fin Motifs) (e : Supply),
      mem (P.widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (guess : ChoiceTapeAt (step.privateChoiceBits N term hidden) T.oldBits mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (room : Fits w (base + (SupplyTape).extent)) (small : Fits w 8)
    (bound : ∀ m e, term.width m e ≤ U) :
    let pointerTicks := (8 * HalfCount + 2) + (8 * ChildCount + 2)
    let absorbedTicks := (9 * (SupplyTape).extent + 2) +
      ((8 * (Motifs * 8) + 2) + ((Motifs * 4) * (7 * U + 18) + 2))
    ∃ y, ExecWithin w code (initial step N term T P base mem) y (pointerTicks + absorbedTicks) ∧
      step.AbsorbedInputImage N term hidden base y.mem ∧
      step.RawChildImage N term bits T.childPointers y.mem ∧
      (∀ a : Arc Nodes out r,
        y.mem (T.childPointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedSupplyGather.OldInput step N term S grid v gatherT y.mem T.oldPointers
          (hidden ((positionNumber Nodes r).symm v)) bits) ∧
      (∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
        y.mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a + i.val) =
          (NativePreparedChoiceInputs.arcChoiceWord step N term hidden a side i).toNat) ∧
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a +
          N.width a ≤ T.oldPointers) ∧
      ∀ a < T.oldPointers, y.mem a = mem a := by
  intro pointerTicks absorbedTicks
  obtain ⟨y, run, _, _, facts⟩ := execWithPointers step N term S grid T P gatherT hidden bits mem
    oldAt before oldWidths childWidths supplyWidths guess childInput room small bound
  exact ⟨y, run, facts⟩

end NativePreparedChoiceWitness
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

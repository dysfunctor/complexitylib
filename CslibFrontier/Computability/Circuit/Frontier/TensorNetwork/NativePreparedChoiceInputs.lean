/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-!
# Physical pointer banks for canonical recursive choice tapes

The fixed prefix passes read the actual oriented old widths and numbered
child widths. They produce absolute pointers to the packed choice bits.
Neither pointer image is supplied by the private input.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM

/-- A literal packed tape in a contiguous word-per-bit memory band. -/
def ChoiceTapeAt {w : ℕ} (bits : BitString w) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin w, mem (base + i.val) = (bits i).toNat

/-- A selected literal input band depends only on its own cells. -/
theorem ChoiceTapeAt.congr_before {w base stop : ℕ} {bits : BitString w} {mem next : ℕ → ℕ}
    (image : ChoiceTapeAt bits base mem) (before : base + w ≤ stop)
    (frame : ∀ a < stop, next a = mem a) : ChoiceTapeAt bits base next := by
  intro i
  exact (frame _ ((Nat.add_lt_add_left i.isLt _).trans_le before)).trans (image i)

/-- The physical interval of a field of a packed tape reads its exact dependent bits. -/
theorem ChoiceTapeAt.read {X : Type} {count base : ℕ} (L : FieldTape X count)
    (words : (q : X) → BitString (L.width q)) {mem : ℕ → ℕ}
    (image : ChoiceTapeAt (L.pack words) base mem) (q : X) (i : Fin (L.width q)) :
    mem (base + (L.slice q).start + i.val) = (words q i).toNat := by
  let z : Fin L.extent :=
    ⟨(L.slice q).start + i.val, (Nat.add_lt_add_left i.isLt _).trans_le (L.slice q).endpoint⟩
  rw [Nat.add_assoc]
  exact (image z).trans (congrArg Bool.toNat (congrFun (L.read_slice words q) i))

namespace NativePreparedChoiceInputs

/-- Physical bases of the two width vectors, payloads and fresh pointer bands. -/
structure Arrays where
  oldWidths : ℕ
  childWidths : ℕ
  oldBits : ℕ
  childBits : ℕ
  oldPointers : ℕ
  childPointers : ℕ

/-- The two pointer passes run in the same memory. -/
def code : Code .exact 16 :=
  NativeOrdered.followedBy NativePreparedOffsets.code NativePreparedOffsets.code

/-- Immutable width and guess bands followed by the two fresh pointer bands. -/
structure Before (T : Arrays) (oldCount childCount oldSize childSize : ℕ) : Prop where
  oldWidths : T.oldWidths + oldCount ≤ T.oldPointers
  childWidths : T.childWidths + childCount ≤ T.oldPointers
  oldBits : T.oldBits + oldSize ≤ T.oldPointers
  childBits : T.childBits + childSize ≤ T.oldPointers
  pointers : T.oldPointers + oldCount ≤ T.childPointers

/-- The fixed banks read their public bases and field counts. -/
def initial (T : Arrays) (oldCount childCount : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  let old := NativePreparedOffsets.initialAt T.oldWidths T.oldPointers oldCount T.oldBits mem
  let child := NativePreparedOffsets.initialAt T.childWidths T.childPointers childCount
    T.childBits mem
  NativeOrdered.banks old child.regs

/-- Produce one physical readback for both packed field tapes. -/
theorem pointers_exec {X Y : Type} {w n m : ℕ} (T : Arrays)
    (old : FieldTape X n) (child : FieldTape Y m) (mem : ℕ → ℕ)
    (before : Before T n m old.extent child.extent)
    (oldWidths : ∀ i : Fin n, mem (T.oldWidths + i.val) = old.lengths i)
    (childWidths : ∀ i : Fin m, mem (T.childWidths + i.val) = child.lengths i)
    (room : Fits w (T.childPointers + m)) :
    ∃ y, ExecWithin w code (initial T n m mem) y ((8 * n + 2) + (8 * m + 2)) ∧
      (∀ q, y.mem (T.oldPointers + (old.order q).val) = T.oldBits + (old.slice q).start) ∧
      (∀ q, y.mem (T.childPointers + (child.order q).val) =
        T.childBits + (child.slice q).start) ∧
      ∀ a, (a < T.oldPointers ∨ T.oldPointers + n ≤ a) →
        (a < T.childPointers ∨ T.childPointers + m ≤ a) → y.mem a = mem a := by
  have oldFit := room.of_le (before.pointers.trans (Nat.le_add_right ..))
  obtain ⟨p, runOld, _, atOld, oldFrame⟩ := NativePreparedOffsets.execAt old
    T.oldWidths T.oldPointers T.oldBits mem oldWidths before.oldWidths oldFit
    (oldFit.of_le (before.oldBits.trans (Nat.le_add_right ..)))
  have childWidths' (i : Fin m) : p.mem (T.childWidths + i.val) = child.lengths i :=
    (oldFrame _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le before.childWidths))).trans
      (childWidths i)
  have ptrOrder : T.oldPointers ≤ T.childPointers := (Nat.le_add_right ..).trans before.pointers
  obtain ⟨c, runChild, _, atChild, childFrame⟩ := NativePreparedOffsets.execAt child
    T.childWidths T.childPointers T.childBits p.mem childWidths' (before.childWidths.trans ptrOrder)
    room (room.of_le ((before.childBits.trans ptrOrder).trans (Nat.le_add_right ..)))
  let right := NativePreparedOffsets.initialAt T.childWidths T.childPointers m T.childBits mem
  have runChild' : ExecWithin w NativePreparedOffsets.code ⟨right.regs, p.mem⟩ c (8 * m + 2) :=
    runChild
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec runOld runChild'
  refine ⟨y, run, ?_, ?_, ?_⟩
  · intro q
    have b := (Nat.add_lt_add_left (old.order q).isLt _).trans_le before.pointers
    rw [same, childFrame _ (.inl b), atOld, FieldTape.slice_start]
    rfl
  · intro q
    rw [same, atChild, FieldTape.slice_start]
    rfl
  · intro a ha hb
    rw [same, childFrame a hb, oldFrame a ha]

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "ChildCount" => Nodes * out * 2 ^ r
local notation "HalfCount" => n * H * (D + D)
local notation "OldSite" => NumberedPosition n (shrinkBits j r)
local notation "HalfKey" => OldSite × (Fin D ⊕ Fin D)
local notation "Child" => step.outputNumbering.network term.network
local notation "OldArc" => Arc n D (shrinkBits j r)
local notation "old" => oldChoiceTape N
local notation "child" => step.childChoiceTape N term

/-- Actual outgoing or arriving slot of the original arc, in numbered physical coordinates. -/
def arcHalfKey (A : Level n D (shrinkBits j r)) (a : OldArc) (incoming : Bool) : HalfKey :=
  let d := if incoming then A.route a else a
  let ⟨⟨v, s⟩, g⟩ := d
  ((v, g), if incoming then .inr s else .inl s)

/-- Both oriented slots recover the original departure whose width they use. -/
theorem arcHalfKey_arc (a : OldArc) (side : Bool) :
    A.halfArc (arcHalfKey A a side).fst (arcHalfKey A a side).snd = a := by
  cases side
  · obtain ⟨⟨v, s⟩, g⟩ := a
    rfl
  · simp only [arcHalfKey, ite_true]
    generalize eq : A.route a = e
    obtain ⟨⟨v, s⟩, g⟩ := e
    change A.route.symm ((v, s), g) = a
    rw [← eq, Equiv.symm_apply_apply]

/-- The physical half-wire pointer lookup addresses the canonical old choice ordinal. -/
theorem arcHalfKey_number (a : OldArc) (side : Bool) :
    (halfChoiceNumber n j r (arcHalfKey A a side)).val =
      halfWireOrdinal D H (arcNumber n D (shrinkBits j r)
        (if side then A.route a else a)).val side := by
  let d := if side then A.route a else a
  rw [halfChoiceNumber_val]
  exact (halfWireOrdinal_arc d side).symm

/-- Old raw A/B and C/D values are the canonical two half-words of each original arc. -/
def arcChoiceWord (hidden : step.LevelHiddenAssignment N term)
    (a : OldArc) (outgoing : Bool) : BitString (N.width a) :=
  let q := arcHalfKey A a (!outgoing)
  cast (congrArg BitString (congrArg N.width (arcHalfKey_arc a (!outgoing))))
    (step.oldChoiceWord N term hidden q)

/-- Generate both raw pointer images consumed by the full selected gather. The private
bits are the actual packed old choices. Child wire words are stored once by outgoing arc. -/
theorem execWithPointerFrame {w : ℕ} (T : Arrays) (gatherT : NativePreparedPartyBanks.Inputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (oldAt : gatherT.old.hidden = T.oldPointers)
    (before : Before T HalfCount ChildCount (old).extent (child).extent)
    (oldWidths : ∀ i : Fin HalfCount, mem (T.oldWidths + i.val) = (old).lengths i)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (child).lengths i)
    (oldInput : ChoiceTapeAt (step.oldChoiceBits N term hidden) T.oldBits mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (room : Fits w (T.childPointers + ChildCount)) :
    ∃ y, ExecWithin w code (initial T HalfCount ChildCount mem) y
        ((8 * HalfCount + 2) + (8 * ChildCount + 2)) ∧
      (∀ q : HalfKey, y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) =
        T.oldBits + ((old).slice q).start) ∧
      (∀ e : Arc Nodes out r, y.mem (T.childPointers + (arcNumber Nodes out r e).val) =
        T.childBits + ((child).slice e).start) ∧
      step.RawChildImage N term bits T.childPointers y.mem ∧
      (∀ a : Arc Nodes out r,
        y.mem (T.childPointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedSupplyGather.OldInput step N term S grid v
          gatherT y.mem T.oldPointers
          (hidden ((positionNumber Nodes r).symm v)) bits) ∧
      (∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
        y.mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a + i.val) =
          (arcChoiceWord step N term hidden a side i).toNat) ∧
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a +
          N.width a ≤ T.oldPointers) ∧
      (∀ a < T.oldPointers, y.mem a = mem a) ∧
      ∀ a, T.childPointers + ChildCount ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, atOld, atChild, frame⟩ := pointers_exec T (old) (child) mem before oldWidths
    childWidths room
  have ptrOrder : T.oldPointers ≤ T.childPointers := (Nat.le_add_right ..).trans before.pointers
  have keep (a : ℕ) (h : a < T.oldPointers) : y.mem a = mem a :=
    frame a (.inl h) (.inl (h.trans_le ptrOrder))
  have oldRead : ChoiceTapeAt (step.oldChoiceBits N term hidden) T.oldBits y.mem :=
    oldInput.congr_before before.oldBits keep
  have childRead : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits y.mem :=
    childInput.congr_before before.childBits keep
  have oldPtr (q : HalfKey) :
      y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) = T.oldBits + ((old).slice q).start :=
    atOld q
  have childPtr (a : Arc Nodes out r) :
      y.mem (T.childPointers + (arcNumber Nodes out r a).val) =
        T.childBits + ((child).slice a).start := atChild a
  have typed (q : HalfKey) : ∀ i : Fin ((old).width q),
      y.mem (y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) + i.val) =
        (step.oldChoiceWord N term hidden q i).toNat := by
    intro i
    rw [oldPtr q]
    exact ChoiceTapeAt.read (old) (step.oldChoiceWord N term hidden) oldRead q i
  have ends (q : HalfKey) :
      y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) + (old).width q ≤ T.oldPointers := by
    rw [oldPtr q]
    exact ((Nat.add_assoc ..).trans_le (Nat.add_le_add_left ((old).slice q).endpoint _)).trans
      before.oldBits
  have keepHigh (a : ℕ) (h : T.childPointers + ChildCount ≤ a) : y.mem a = mem a :=
    frame a (.inr (before.pointers.trans ((Nat.le_add_right ..).trans h))) (.inr h)
  refine ⟨y, run, oldPtr, childPtr, ?_, ?_, ?_, ?_, ?_, keep, keepHigh⟩
  · intro a i
    rw [childPtr a]
    exact ChoiceTapeAt.read (child) bits childRead a i
  · intro a
    rw [childPtr a]
    exact ((Nat.add_assoc ..).trans_le (Nat.add_le_add_left ((child).slice a).endpoint _)).trans
      before.childBits
  · intro v
    constructor
    · intro u s word i b
      rw [oldAt]
      have exactWord := step.oldChoiceWord_selected N term S grid hidden
        ((positionNumber Nodes r).symm v) u s bits
      let R (w : PreparedWord) : Prop :=
        ∀ b : Fin w.fst, y.mem (y.mem (T.oldPointers + i) + b.val) = (w.snd b).toNat
      have h : R ⟨(old).width (u.val, s), step.oldChoiceWord N term hidden (u.val, s)⟩ := by
        intro b
        have ord := halfChoiceNumber_val (u.val, s)
        have hi := typed (u.val, s) b
        rw [ord] at hi
        exact hi
      have wordEq : word = ⟨(old).width (u.val, s), step.oldChoiceWord N term hidden (u.val, s)⟩ :=
        exactWord
      exact (wordEq.symm ▸ h : R word) b
    · intro u s
      dsimp only
      have widths := congrArg Sigma.fst (step.oldChoiceWord_selected N term S grid hidden
        ((positionNumber Nodes r).symm v) u s bits)
      change _ = (old).width (u.val, s) at widths
      rw [oldAt, widths, ← halfChoiceNumber_val (u.val, s)]
      exact ends (u.val, s)
  · intro a side i
    let q := arcHalfKey A a (!side)
    have e : (old).width q = N.width a := congrArg N.width (arcHalfKey_arc a (!side))
    dsimp only [NativePreparedABGatherRows.rawPointer]
    rw [oldAt, ← arcHalfKey_number a (!side)]
    have h := typed q (Fin.cast e.symm i)
    have b : (arcChoiceWord step N term hidden a side) i =
        step.oldChoiceWord N term hidden q (Fin.cast e.symm i) := by
      have cast_read {u v : ℕ} (eq : u = v) (w : BitString u) (j : Fin v) :
          (cast (congrArg BitString eq) w) j = w (Fin.cast eq.symm j) := by cases eq; rfl
      exact cast_read e _ i
    exact h.trans (congrArg Bool.toNat b).symm
  · intro a side
    let q := arcHalfKey A a (!side)
    have e : (old).width q = N.width a := congrArg N.width (arcHalfKey_arc a (!side))
    dsimp only [NativePreparedABGatherRows.rawPointer]
    rw [oldAt, ← arcHalfKey_number a (!side), ← e]
    exact ends q

/-- The original typed pointer run with its immutable input prefix. -/
theorem execWithPointers {w : ℕ} (T : Arrays) (gatherT : NativePreparedPartyBanks.Inputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (oldAt : gatherT.old.hidden = T.oldPointers)
    (before : Before T HalfCount ChildCount (old).extent (child).extent)
    (oldWidths : ∀ i : Fin HalfCount, mem (T.oldWidths + i.val) = (old).lengths i)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (child).lengths i)
    (oldInput : ChoiceTapeAt (step.oldChoiceBits N term hidden) T.oldBits mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (room : Fits w (T.childPointers + ChildCount)) :
    ∃ y, ExecWithin w code (initial T HalfCount ChildCount mem) y
        ((8 * HalfCount + 2) + (8 * ChildCount + 2)) ∧
      (∀ q : HalfKey, y.mem (T.oldPointers + (halfChoiceNumber n j r q).val) =
        T.oldBits + ((old).slice q).start) ∧
      (∀ e : Arc Nodes out r, y.mem (T.childPointers + (arcNumber Nodes out r e).val) =
        T.childBits + ((child).slice e).start) ∧
      step.RawChildImage N term bits T.childPointers y.mem ∧
      (∀ a : Arc Nodes out r,
        y.mem (T.childPointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedSupplyGather.OldInput step N term S grid v
          gatherT y.mem T.oldPointers
          (hidden ((positionNumber Nodes r).symm v)) bits) ∧
      (∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
        y.mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a + i.val) =
          (arcChoiceWord step N term hidden a side i).toNat) ∧
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a +
          N.width a ≤ T.oldPointers) ∧
      ∀ a < T.oldPointers, y.mem a = mem a := by
  obtain ⟨y, run, oldPtr, childPtr, childRead, childEnd, selected, values, oldEnd, frame, _⟩ :=
    execWithPointerFrame step N term S grid T gatherT hidden bits mem oldAt before
      oldWidths childWidths oldInput childInput room
  exact ⟨y, run, oldPtr, childPtr, childRead, childEnd, selected, values, oldEnd, frame⟩

/-- The same run supplies all old-half and child source reads and their interval bounds. -/
theorem exec {w : ℕ} (T : Arrays) (gatherT : NativePreparedPartyBanks.Inputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((Child).width a)) (mem : ℕ → ℕ)
    (oldAt : gatherT.old.hidden = T.oldPointers)
    (before : Before T HalfCount ChildCount (old).extent (child).extent)
    (oldWidths : ∀ i : Fin HalfCount, mem (T.oldWidths + i.val) = (old).lengths i)
    (childWidths : ∀ i : Fin ChildCount, mem (T.childWidths + i.val) = (child).lengths i)
    (oldInput : ChoiceTapeAt (step.oldChoiceBits N term hidden) T.oldBits mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) T.childBits mem)
    (room : Fits w (T.childPointers + ChildCount)) :
    ∃ y, ExecWithin w code (initial T HalfCount ChildCount mem) y
        ((8 * HalfCount + 2) + (8 * ChildCount + 2)) ∧
      step.RawChildImage N term bits T.childPointers y.mem ∧
      (∀ a : Arc Nodes out r,
        y.mem (T.childPointers + (arcNumber Nodes out r a).val) + (Child).width a ≤ T.oldPointers) ∧
      (∀ v : Fin (Nodes * 2 ^ r),
        NativePreparedSupplyGather.OldInput step N term S grid v
          gatherT y.mem T.oldPointers
          (hidden ((positionNumber Nodes r).symm v)) bits) ∧
      (∀ (a : OldArc) (side : Bool) (i : Fin (N.width a)),
        y.mem (NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a + i.val) =
          (arcChoiceWord step N term hidden a side i).toNat) ∧
      (∀ (a : OldArc) (side : Bool),
        NativePreparedABGatherRows.rawPointer (A := A) gatherT.old (!side) y.mem a +
          N.width a ≤ T.oldPointers) ∧
      ∀ a < T.oldPointers, y.mem a = mem a := by
  obtain ⟨y, run, _, _, facts⟩ := execWithPointers step N term S grid T gatherT hidden bits mem
    oldAt before oldWidths childWidths oldInput childInput room
  exact ⟨y, run, facts⟩

end NativePreparedChoiceInputs
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

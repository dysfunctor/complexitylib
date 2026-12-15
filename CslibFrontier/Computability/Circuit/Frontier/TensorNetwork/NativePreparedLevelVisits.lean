/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyVisitFields
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder

/-!
# Enumerate the full actual prepared visit level

The child prefix, original half-wire bank, and sorted party suffix are the
three disjoint intervals of the selected canonical prepared ordinal. Their
native loops write the complete visit tape with exact typed coverage.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout PlacementTable

namespace NativePreparedLevelVisits

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Child" => out + out
local notation "Old" => Fan * (D + D)
local notation "Party" => localPartyCount j
local notation "Count" => Child + (Old + Party)

/-- The level loop writes all three adjacent banks with fixed code and register space. -/
def code : Code .exact (17 + (35 + 27)) :=
  NativeOrdered.followedBy NativePreparedChildVisits.code
    (NativeOrdered.followedBy NativePreparedOldVisits.code NativePreparedPartyVisits.code)

/-- The concrete graph tables, including the live raw pointer banks. -/
structure Tables where
  child : NativePreparedChildVisits.Tables
  old : NativePreparedOldHalf.Arrays
  oldRaw : ℕ
  party : NativePreparedPartyVisits.Tables

/-- The actual visit word of each typed immediate prepared key. -/
def words {K L : Type} (N : A.Network K) (M : B.Network L)
    (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) :
    step.Records ((positionNumber _ _).symm v) → Fin 3 → ℕ
  | .inl s => NativePreparedChildVisits.words M T.child ((positionNumber _ _).symm v)
      mem (finSumFinEquiv s)
  | .inr (.inl (u, s)) => NativePreparedOldVisits.words step N v T.oldRaw mem
      (NativePreparedOldVisits.bankIndex ((step.sourceNumber v).symm u, s))
  | .inr (.inr m) => NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm m)

/-- No actual typed key is missed by the three physical banks. -/
theorem cover (v : Fin Sites) (P : step.Records ((positionNumber _ _).symm v) → Prop)
    (child : ∀ s : Fin out ⊕ Fin out, P (.inl s))
    (old : ∀ (i : Fin Fan) (s : Fin D ⊕ Fin D),
      P (step.halfKey _ (step.sourceNumber v i) s))
    (party : ∀ i : Fin Party, P (.inr (.inr (step.orderedPartyRows v i)))) :
    ∀ key, P key := by
  rintro (s | ⟨u, s⟩ | m)
  · exact child s
  · obtain ⟨i, rfl⟩ := (step.sourceNumber v).surjective u
    exact old i s
  · obtain ⟨i, rfl⟩ := (step.orderedPartyRows v).surjective m
    exact party i

/-- All three banks refer to the actual same canonical order. -/
theorem words_ordinal {K L : Type} (N : A.Network K) (M : B.Network L)
    (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) (key : step.Records ((positionNumber _ _).symm v)) :
    words step N M T v mem key 0 = (step.allPreparedRecords v key).val := by
  apply cover step v _ _ _ _ key
  · intro s
    cases s with
    | inl slot =>
      change slot.val = _
      exact (step.preparedRecordOrder_departure v (step.orderedPartyRows v).symm slot).symm
    | inr slot =>
      change out + slot.val = _
      exact (step.preparedRecordOrder_arrival v (step.orderedPartyRows v).symm slot).symm
  · intro i s
    change NativePreparedOldVisits.words step N v T.oldRaw mem
      (NativePreparedOldVisits.bankIndex ((step.sourceNumber v).symm
        (step.sourceNumber v i), s)) 0 = _
    rw [Equiv.symm_apply_apply]
    exact NativePreparedOldVisits.words_ordinal step N v T.oldRaw mem
      (step.orderedPartyRows v).symm i s
  · intro i
    change NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm (step.orderedPartyRows v i)) 0 = _
    rw [Equiv.symm_apply_apply]
    exact NativePreparedPartyVisits.words_ordinal step T.party v mem i

/-- The native input tables are all earlier than the reserved visit tape. -/
structure Before (T : Tables) (n j r out base : ℕ) : Prop where
  childInverse : T.child.inverse + (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r ≤ base
  childRaw : T.child.raw + (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r ≤ base
  childWidths : T.child.widths + (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r ≤ base
  oldOwners : T.old.owners + 2 * (((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) *
    (2 ^ (2 * 2 ^ j + 1) * 2 ^ j)) ≤ base
  oldWidths : T.old.widths + n * 2 ^ j * 2 ^ shrinkBits j r ≤ base
  oldInverse : T.old.inverse + n * 2 ^ j * 2 ^ shrinkBits j r ≤ base
  oldRaw : T.oldRaw + n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j) ≤ base
  party : NativePreparedPartyVisits.Before T.party n j r base

/-- Initial banks of the native child, old and party loops. -/
def initial (T : Tables) (v : Fin Sites) (base : ℕ) (mem : ℕ → ℕ) : Data (17 + (35 + 27)) :=
  let a := NativePreparedChildVisits.initial T.child v.val out (2 ^ r) base mem
  let b := NativePreparedOldVisits.initial T.old v.val Fan D H out T.oldRaw (base + 3 * Child) mem
  let c := NativePreparedPartyVisits.initial T.party v.val Party (Child + Old)
    (base + 3 * (Child + Old)) mem
  NativeOrdered.banks a (NativeOrdered.banks b c.regs).regs

/-- Enumerate the actual prepared records of one selected shrinking vertex in a fixed program. -/
theorem exec {w base : ℕ} {K L : Type} (N : A.Network K) (M : B.Network L)
    (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ)
    (childInverse : ∀ e, mem (T.child.inverse + (arcNumber Nodes out r e).val) =
      (arcNumber Nodes out r (B.route.symm e)).val)
    (childWidths : ∀ e, mem (T.child.widths + (arcNumber Nodes out r e).val) = M.width e)
    (ownerAt : ∀ i : Fin Fan, mem (T.old.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val)
    (oldInverse : ∀ e, mem (T.old.inverse + (arcNumber n D (shrinkBits j r) e).val) =
      (arcNumber n D (shrinkBits j r) (A.route.symm e)).val)
    (oldWidths : ∀ e, mem (T.old.widths + (arcNumber n D (shrinkBits j r) e).val) = N.width e)
    (sortedAt : ∀ i : Fin Party, mem (T.party.party.sorted + 2 * (v.val * Party + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (romAt : PartyRecordOrder.NativeRom.Stored step.layout T.party.party.rom mem)
    (before : Before T n j r out base)
    (lookupRoom : NativePreparedOldHalf.Room w T.old (n * H) Sites Fan D H out)
    (room : Fits w (base + 3 * Count)) (ordinalRoom : Fits w Count) :
    ∃ y, ExecWithin w code (initial (out := out) T v base mem) y
        ((24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2))) ∧
      (∀ (key : step.Records ((positionNumber _ _).symm v)) (k : Fin 3),
        y.mem (base + 3 * (step.allPreparedRecords v key).val + k.val) =
          words step N M T v mem key k) ∧
      ∀ a, a < base ∨ base + 3 * Count ≤ a → y.mem a = mem a := by
  let site := (positionNumber _ _).symm v
  let oldBase := base + 3 * Child
  let partyBase := base + 3 * (Child + Old)
  have siteEq : (positionNumber Nodes r site).val = v.val :=
    congrArg Fin.val ((positionNumber Nodes r).apply_symm_apply v)
  obtain ⟨a, child, childRead, childFrame⟩ :=
    NativePreparedChildVisits.exec (base := base) M T.child site mem
    childInverse childWidths before.childInverse before.childRaw before.childWidths
    (room.of_le (by omega))
  have ownerAt' (i : Fin Fan) : a.mem (T.old.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val := by
    have low := (NativePreparedPartyVisits.sorted_entry_bounds _ v i).2.trans_le before.oldOwners
    exact (childFrame _ (.inl low)).trans (ownerAt i)
  have widthAt' (e : Arc n D (shrinkBits j r)) :
      a.mem (T.old.widths + (arcNumber n D (shrinkBits j r) e).val) = N.width e :=
    (childFrame _ (.inl ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
      before.oldWidths))).trans (oldWidths e)
  have inverseAt' (e : Arc n D (shrinkBits j r)) :
      a.mem (T.old.inverse + (arcNumber n D (shrinkBits j r) e).val) =
        (arcNumber n D (shrinkBits j r) (A.route.symm e)).val :=
    (childFrame _ (.inl ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
      before.oldInverse))).trans (oldInverse e)
  obtain ⟨b, old, oldRead, oldFrame⟩ := NativePreparedOldVisits.exec
    (rawBase := T.oldRaw) (visitBase := oldBase) step N T.old v a.mem
    ownerAt' widthAt' inverseAt' lookupRoom (before.oldOwners.trans (Nat.le_add_right ..))
    (before.oldWidths.trans (Nat.le_add_right ..)) (before.oldInverse.trans (Nat.le_add_right ..))
    (before.oldRaw.trans (Nat.le_add_right ..)) (room.of_le (by omega))
  have memoryBefore (k : ℕ) (hk : k < base) : b.mem k = mem k :=
    (oldFrame k (.inl (hk.trans_le (Nat.le_add_right ..)))).trans (childFrame k (.inl hk))
  have sortedRead (i : Fin Party) : b.mem (T.party.party.sorted + 2 * (v.val * Party + i.val) + 1) =
      (step.partySortedOrdinal v i).val := by
    have low :=
      (NativePreparedPartyVisits.sorted_entry_bounds _ v i).2.trans_le before.party.sorted
    exact (memoryBefore _ low).trans (sortedAt i)
  have romRead := romAt.congr_prefix before.party.rom memoryBefore
  have beforeParty : NativePreparedPartyVisits.Before T.party n j r partyBase :=
    ⟨before.party.sorted.trans (Nat.le_add_right ..),
      before.party.descriptors.trans (Nat.le_add_right ..),
      before.party.supplies.trans (Nat.le_add_right ..),
      before.party.rom.trans (Nat.le_add_right ..),
      before.party.raw.trans (Nat.le_add_right ..)⟩
  obtain ⟨c, party, partyRead, partyFrame⟩ := NativePreparedPartyVisits.exec
    (base := partyBase) step T.party v b.mem
    sortedRead romRead beforeParty (room.of_le (by omega))
    (ordinalRoom.of_le (by omega))
  obtain ⟨tail, tailRun, tailMem⟩ := NativeOrdered.followedBy_exec old party
  rw [siteEq] at child
  obtain ⟨y', run', out'⟩ := NativeOrdered.followedBy_exec child tailRun
  have final' : y'.mem = c.mem := out'.trans tailMem
  refine ⟨y', run', ?_, ?_⟩
  · intro key k
    rw [final']
    apply cover step v _ _ _ _ key
    · intro s
      let i : Fin Child := finSumFinEquiv s
      have iLt := i.isLt
      have kLt := k.isLt
      have ordinal : (step.allPreparedRecords v (.inl s)).val = i.val := by cases s <;> rfl
      rw [ordinal, partyFrame _ (.inl (by omega)),
        oldFrame _ (.inl (by omega))]
      exact childRead i k
    · intro i s
      let q := NativePreparedOldVisits.bankIndex (j := j) (i, s)
      have qLt := q.isLt
      have kLt := k.isLt
      have ordinal : (step.allPreparedRecords v (step.halfKey _ (step.sourceNumber v i) s)).val =
          Child + q.val := by
        change (step.preparedRecordOrder v (step.orderedPartyRows v).symm
          (step.halfKey _ (step.sourceNumber v i) s)).val = Child + q.val
        rw [step.preparedRecordOrder_half]
        exact congrArg (fun x => Child + x) (NativePreparedOldVisits.bankIndex_val i s).symm
      rw [ordinal, partyFrame _ (.inl (by omega))]
      have address : base + 3 * (Child + q.val) + k.val = oldBase + 3 * q.val + k.val := by
        dsimp [oldBase]
        omega
      rw [address, oldRead]
      change NativePreparedOldVisits.words step N v T.oldRaw a.mem q k =
        NativePreparedOldVisits.words step N v T.oldRaw mem
          (NativePreparedOldVisits.bankIndex ((step.sourceNumber v).symm
            (step.sourceNumber v i), s)) k
      rw [Equiv.symm_apply_apply]
      have globalBound := NativePreparedOldVisits.rawHalfIndex_lt step v i s
      have rawRead := childFrame (T.oldRaw + NativePreparedOldVisits.rawHalfIndex step v i s)
        (.inl ((Nat.add_lt_add_left globalBound _).trans_le before.oldRaw))
      have twice : (NativePreparedOldVisits.bankIndex (j := j)).symm q = (i, s) :=
        (NativePreparedOldVisits.bankIndex (j := j)).symm_apply_apply _
      change NativePreparedOldVisits.words step N v T.oldRaw a.mem q k =
        NativePreparedOldVisits.words step N v T.oldRaw mem q k
      unfold NativePreparedOldVisits.words
      rw [twice, rawRead]
    · intro i
      have ordinal := step.allPreparedRecords_party v i
      rw [ordinal, show base + 3 * (Child + Old + i.val) + k.val =
        partyBase + 3 * i.val + k.val by dsimp [partyBase]; omega, partyRead]
      change NativePreparedPartyVisits.words step T.party v b.mem i k =
        NativePreparedPartyVisits.words step T.party v mem
          ((step.orderedPartyRows v).symm (step.orderedPartyRows v i)) k
      rw [Equiv.symm_apply_apply]
      exact congrFun (NativePreparedPartyVisits.words_frame step T.party v i
        before.party memoryBefore) k
  · intro a outside
    rw [final', partyFrame a (by omega),
      oldFrame a (by omega), childFrame a (by omega)]

end NativePreparedLevelVisits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

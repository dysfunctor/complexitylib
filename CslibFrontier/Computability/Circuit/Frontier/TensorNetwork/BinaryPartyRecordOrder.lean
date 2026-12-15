/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRecordOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoleAddress
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarKey

/-!
# Number every party record from the actual motif and role

A fixed finite list describes the 32 records of one motif in either layout.
Cross that list with the actual motif descriptors and stably group by the
physical role owner. This determines the party suffix of the prepared order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PartyRecordOrder

open SixPartyLayout

/-- A local column is the party and one of its dependent record labels. -/
abbrev Column (first : Bool) := (p : Party) × PartyRecord first p

private def labels (first : Bool) (p : Party) : List (PartyRecord first p) :=
  [.inl (), .inr (.inl ())] ++
    (List.ofFn NativeAdmission.supplyOrder).filterMap
      (fun e => if hi : supplySrc e = p ∨ supplyTgt e = p then
        some (.inr (.inr (.inl ⟨e, hi⟩))) else none) ++
    (List.ofFn NativeAdmission.supplyOrder).filterMap
      (fun e => if hi : supplySrc e = p ∧ firstGroup e = first then
        some (.inr (.inr (.inr ⟨e, hi⟩))) else none)

private def columns (first : Bool) : List (Column first) :=
  (List.ofFn NativeScalar.partyOrder).flatMap (fun p => (labels first p).map (Sigma.mk p))

private theorem columns_length (first : Bool) : (columns first).length = 32 := by
  cases first <;> decide

private theorem columns_nodup (first : Bool) : (columns first).Nodup := by
  cases first <;> decide

private theorem columns_complete (first : Bool) (a : Column first) : a ∈ columns first := by
  obtain ⟨p, k⟩ := a
  have partyMem : p ∈ List.ofFn NativeScalar.partyOrder :=
    List.mem_ofFn.mpr ⟨NativeScalar.partyOrder.symm p, NativeScalar.partyOrder.apply_symm_apply p⟩
  have supplyMem (e : Supply) : e ∈ List.ofFn NativeAdmission.supplyOrder :=
    List.mem_ofFn.mpr ⟨NativeAdmission.supplyOrder.symm e,
      NativeAdmission.supplyOrder.apply_symm_apply e⟩
  apply List.mem_flatMap.mpr
  refine ⟨p, partyMem, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
  rcases k with k | k
  · cases k
    simp [labels]
  · rcases k with k | k
    · cases k
      simp [labels]
    · rcases k with ⟨e, he⟩ | ⟨e, he⟩
      · apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨e, supplyMem e, by rw [dite_eq_left he]⟩
      · apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨e, supplyMem e, by rw [dite_eq_left he]⟩

/-- The computable fixed-column numbering, in scalar-key party and supply-bank order. -/
def column (first : Bool) : Fin 32 ≃ Column first :=
  (finCongr (columns_length first).symm).trans
    (List.Nodup.getEquivOfForallMemList _ (columns_nodup first) (columns_complete first))

/-- Scalar, demand, incident supply and absorbed source records have tags 0 through 3. -/
def kind {first : Bool} {p : Party} : PartyRecord first p → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

/-- The numbered supply edge of a supply or absorbed record, and zero for other records. -/
def supply {first : Bool} {p : Party} : PartyRecord first p → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr (.inl e)) => (NativeAdmission.supplyOrder.symm e.val).val
  | .inr (.inr (.inr e)) => (NativeAdmission.supplyOrder.symm e.val).val

/-- The four fixed ROM words are the role, party, record kind, and supply-edge numbers. -/
def words (first : Bool) (i : Fin 32) : Fin 4 → ℕ :=
  let ⟨p, key⟩ := column first i
  ![PlacementTable.NativeRoleAddress.roleWord (SixPartyLayout.site first p),
    (NativeScalar.partyOrder.symm p).val, kind key, supply key]

/-- The table stores the role of exactly the typed party at that column. -/
theorem words_role (first : Bool) (i : Fin 32) :
    words first i 0 =
      PlacementTable.NativeRoleAddress.roleWord
        (SixPartyLayout.site first (column first i).fst) := by
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PartyRecordOrder

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open SixPartyLayout Geometry Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Sites" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r

/-- Every physical packed site has the same number of immediate party records. -/
def localPartyCount (j : ℕ) : ℕ := 2 ^ j * (3 * quarter (2 ^ j)) * 32

/-- Scan the original motif descriptors, with the fixed record columns consecutive. -/
def partyRow : Fin (Motifs * 32) ≃
    ((p : Party) × step.geometry.Motif × PartyRecord step.layout p) :=
  finProdFinEquiv.symm.trans {
    toFun := fun (i, c) =>
      let ⟨p, k⟩ := PartyRecordOrder.column step.layout c
      ⟨p, step.motifAt i, k⟩
    invFun := fun ⟨p, m, k⟩ =>
      (step.motifAt.symm m, (PartyRecordOrder.column step.layout).symm ⟨p, k⟩)
    left_inv := by
      rintro ⟨i, c⟩
      change (step.motifAt.symm (step.motifAt i),
        (PartyRecordOrder.column step.layout).symm (PartyRecordOrder.column step.layout c)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    right_inv := by
      rintro ⟨p, m, k⟩
      let c := (PartyRecordOrder.column step.layout).symm ⟨p, k⟩
      change (let ⟨party, t⟩ := PartyRecordOrder.column step.layout c;
        (⟨party, step.motifAt (step.motifAt.symm m), t⟩ :
          (p : Party) × step.geometry.Motif × PartyRecord step.layout p)) = _
      rw [show PartyRecordOrder.column step.layout c = ⟨p, k⟩ from
        (PartyRecordOrder.column step.layout).apply_symm_apply _, Equiv.apply_symm_apply] }

/-- The physical row ordinal recovers its original motif descriptor and ROM column. -/
theorem partyRow_word (i : Fin Motifs) (c : Fin 32) :
    let row := finProdFinEquiv (i, c)
    row.val = i.val * 32 + c.val ∧
      step.partyRow row =
        ⟨(PartyRecordOrder.column step.layout c).fst, step.motifAt i,
          (PartyRecordOrder.column step.layout c).snd⟩ := by
  intro row
  constructor
  · change c.val + 32 * i.val = _
    omega
  · conv_lhs => unfold partyRow
    change (let (k, x) := finProdFinEquiv.symm row
      let ⟨p, t⟩ := PartyRecordOrder.column step.layout x
      (⟨p, step.motifAt k, t⟩ : (p : Party) × step.geometry.Motif × PartyRecord step.layout p)) = _
    rw [show finProdFinEquiv.symm row = (i, c) from finProdFinEquiv.symm_apply_apply _]


/-- Physical owner of a complete party record ordinal. -/
def partyRowOwner (a : Fin (Motifs * 32)) : Fin Sites :=
  step.slotPositionNumber
    (step.geometry.recordSite step.layout (SixPartyLayout.site step.layout) (step.partyRow a))

/-- Sorting a fixed vertex's owner fiber reads precisely its typed party records. -/
def partyRowFiber (v : Fin Sites) :
    {a // step.partyRowOwner a = v} ≃ step.PartyRecordsAt ((positionNumber _ _).symm v) :=
  Equiv.subtypeEquiv step.partyRow (fun _ => step.slotPositionNumber.eq_symm_apply.symm)

/-- Counting the actual fixed columns and role fibers determines the exact grouped length. -/
theorem card_partyRowFiber (v : Fin Sites) :
    Nat.card {a // step.partyRowOwner a = v} = localPartyCount j := by
  classical
  have cols : (∑ p : Party, Nat.card (PartyRecord step.layout p)) = 32 := by
    rw [← Nat.card_sigma, ← Nat.card_congr (PartyRecordOrder.column step.layout), Nat.card_fin]
  rw [Nat.card_congr (step.partyRowFiber v)]
  exact (step.geometry.card_roleRecords (PartyRecord step.layout)
    step.layout (SixPartyLayout.site step.layout) _).trans (by rw [cols]; rfl)

/-- Stable ranks within an actual physical owner's party records. -/
def orderedPartyRows (v : Fin Sites) :
    Fin (localPartyCount j) ≃ step.PartyRecordsAt ((positionNumber _ _).symm v) :=
  (PlacementTable.sourceAt step.partyRowOwner step.card_partyRowFiber v).trans
    (step.partyRowFiber v)

/-- All immediate records, with both oriented wire banks followed by the actual party suffix. -/
def allPreparedRecords (v : Fin Sites) :=
  step.preparedRecordOrder v (step.orderedPartyRows v).symm

/-- A sorted party rank lands at that same physical offset after both wire banks. -/
theorem allPreparedRecords_party (v : Fin Sites) (i : Fin (localPartyCount j)) :
    (step.allPreparedRecords v (.inr (.inr (step.orderedPartyRows v i)))).val =
      (out + out) + (2 ^ (2 * 2 ^ j + 1) * 2 ^ j * (2 ^ j + 2 ^ j)) + i.val := by
  change (out + out) + ((2 ^ (2 * 2 ^ j + 1) * 2 ^ j * (2 ^ j + 2 ^ j)) +
    ((step.orderedPartyRows v).symm (step.orderedPartyRows v i)).val) = _
  rw [Equiv.symm_apply_apply]
  ac_rfl

/-- The word stored at a sorted owner and local rank. -/
def partySortedOrdinal (v : Fin Sites) (i : Fin (localPartyCount j)) : Fin (Motifs * 32) :=
  (PlacementTable.sourceAt step.partyRowOwner step.card_partyRowFiber v i).val

/-- Decoding the stored word gives exactly the party suffix entry at this owner. -/
theorem partySortedOrdinal_record (v : Fin Sites) (i : Fin (localPartyCount j)) :
    step.partyRow (step.partySortedOrdinal v i) = (step.orderedPartyRows v i).val := by
  unfold partySortedOrdinal orderedPartyRows partyRowFiber
  rfl

/-- Inverting the sorted order recovers the physical motif row and ROM column. -/
theorem partySortedOrdinal_of_record (v : Fin Sites)
    (a : step.PartyRecordsAt ((positionNumber _ _).symm v)) (m : step.geometry.Motif)
    (c : PartyRecordOrder.Column step.layout) (key : a.val = ⟨c.fst, m, c.snd⟩) :
    step.partySortedOrdinal v ((step.orderedPartyRows v).symm a) =
      finProdFinEquiv (step.motifAt.symm m, (PartyRecordOrder.column step.layout).symm c) := by
  apply step.partyRow.injective
  rw [step.partySortedOrdinal_record v, Equiv.apply_symm_apply, key, (step.partyRow_word _ _).2,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Stable counting sort of the actual owner rows, with physical readback of each record ordinal. -/
theorem partySort_spec {w base : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (input : HoldsRecords 2 base (PlacementTable.rows step.partyRowOwner) s.mem)
    (allocated : base + 2 * (Motifs * 32) ≤ s.frontier)
    (fits : Fits w (s.frontier + Sites + 2 * (Motifs * 32))) :
    Memory.FramedTriple w s (countingSortProg ⟨Sites, Motifs * 32, 2, 0, base⟩)
      (10 * (Motifs * 32) + 3 * Sites + 2) ∅ fun table s' =>
        table.base = s.frontier + Sites ∧ table.Allocated s' ∧
        s'.frontier = s.frontier + Sites + 2 * (Motifs * 32) ∧ Memory.WellFormed w s' ∧
        ∀ (v : Fin Sites) (i : Fin (localPartyCount j)),
          s'.mem (table.base + 2 * (v.val * localPartyCount j + i.val) + 1) =
            (step.partySortedOrdinal v i).val :=
  PlacementTable.sort_spec step.partyRowOwner hwf step.card_partyRowFiber input allocated fits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

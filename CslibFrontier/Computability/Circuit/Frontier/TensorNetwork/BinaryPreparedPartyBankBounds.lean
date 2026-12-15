/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyBanks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABDescriptor
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDPointer
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyVisitFields
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# A physical address window for every generated request

Only the original child and old pointer tapes need address bounds.
Every generated party pointer lies between the common payload floor and
the end of the allocated party banks. A uniform raw width allowance
then separates all requests from the new gather scratch.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "P" => 3 * Q
local notation "Bundles" => bundleCount n j r
local notation "Motifs" => Bundles * P
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r

/-- Read-only input pointers are already in the original raw payload arena. -/
structure InputPointerRange (T : Inputs) (G : GatherInputs) (n j r out floor start : ℕ)
    (mem : ℕ → ℕ) : Prop where
  old : ∀ i < n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j),
    floor ≤ mem (T.old.hidden + i) ∧ mem (T.old.hidden + i) ≤ start
  child : ∀ i < (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r,
    floor ≤ mem (G.child.raw + i) ∧ mem (G.child.raw + i) ≤ start
  supply : floor ≤ T.supplyPayload

/-- All final party pointer columns lie in the same physical raw address window. -/
theorem partyPointerRange {start oldWidth floor : ℕ} (T : Inputs) (G : GatherInputs)
    (mem next : ℕ → ℕ) (result : Result step N term T (levelLayout n j r start oldWidth)
      (blankMemory (levelLayout n j r start oldWidth) mem) next)
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (range : InputPointerRange T G n j r out floor start mem)
    (startAfter : floor ≤ start)
    (supplyEnd : T.supplyPayload + (step.supplyTape N term).extent ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (positive : 0 < P) :
    let L := levelLayout n j r start oldWidth
    ∀ (i : Fin Motifs) (c : Fin 32), let addr := L.raw + (i.val * 32 + c.val)
      floor ≤ next addr ∧ next addr ≤ L.limit := by
  intro L i c addr
  have hr : start ≤ L.limit := L.prefixBase_le_limit
  have ha : start ≤ L.ab := by
    dsimp only [Layout.ab, Layout.rows, Layout.cd, Layout.supply, levelLayout, L]
    omega
  have hb : L.ab + (2 * Bundles) * L.capacity ≤ L.limit := by
    change L.compact ≤ L.limit
    unfold Layout.limit Layout.raw
    omega
  by_cases hSupply : NativePreparedSupplyPointers.usesSupply step.layout c
  · let col : Fin 8 := ⟨PartyRecordOrder.words step.layout c 3,
        PartyRecordOrder.NativeRom.words_lt step.layout c 3⟩
    let e := NativeAdmission.supplyOrder col
    let m := step.motifAt i
    have q := result.supply i c hSupply
    have ptr : next addr = supplyAddress step N term T.supplyPayload m e := by
      rw [q]
      unfold NativePreparedSupplyPointers.pointer
      have addrEq : L.supply + (i.val * 8 + PartyRecordOrder.words step.layout c 3) =
          step.supplyPointerAddress L.supply m e := by
        simp only [supplyPointerAddress, m, e, Equiv.symm_apply_apply, col]
      rw [addrEq, result.absolute]
      rfl
    rw [ptr]
    exact ⟨range.supply.trans (Nat.le_add_right ..),
      ((Nat.le_add_right ..).trans (supplyAddress_end step N term T.supplyPayload m e)).trans
        (supplyEnd.trans hr)⟩
  by_cases hCD : ∃ s, c = NativePreparedCDScatter.column step.layout s
  · obtain ⟨side, colEq⟩ := hCD
    let m := step.motifAt i
    have out : next addr =
        next (T.old.hidden + NativePreparedCDPointer.hiddenIndex step m side) := by
      rw [show addr = NativePreparedCDScatter.location L.raw step.layout i.val side by
        unfold addr NativePreparedCDScatter.location
        rw [colEq, Nat.add_assoc]]
      exact result.cd i side
    let incoming := step.geometry.cdIncoming m side
    let a := step.motifArc m
    have il : NativePreparedCDPointer.hiddenIndex step m side < n * H * (D + D) :=
      NativePreparedCDRawLookup.halfWire_lt (if incoming then A.route a else a) incoming
    have frame := originalFrame step N term result _ (.inl
      ((Nat.add_lt_add_left il _).trans_le below.hidden))
    rw [out, frame]
    obtain ⟨hlo, hhi⟩ := range.old _ il
    exact ⟨hlo, hhi.trans hr⟩
  by_cases hAB : ∃ s, c = NativePreparedABPointers.column step.layout s
  · obtain ⟨side, colEq⟩ := hAB
    have out : next addr =
        NativePreparedABPointers.pointer P L.capacity L.ab T.desc next i.val side := by
      rw [show addr = NativePreparedCDScatter.locationFor L.raw
        (NativePreparedABPointers.column step.layout) i.val side by
        unfold addr NativePreparedCDScatter.locationFor
        rw [colEq, Nat.add_assoc]]
      exact result.abPointer i side
    have il : i.val / P < Bundles := (Nat.div_lt_iff_lt_mul positive).2 i.isLt
    have sl : side.toNat < 2 := by cases side <;> decide
    have row : 2 * (i.val / P) + side.toNat + 1 ≤ 2 * Bundles := by omega
    have cuts : next (T.desc + i.val * 4) ≤ L.capacity :=
      RawABOffsets.bound step N term result.inputs.ab oldBound i.val i.isLt
    rw [out]
    unfold NativePreparedABPointers.pointer
    refine ⟨(startAfter.trans ha).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)), ?_⟩
    calc
      _ ≤ L.ab + (2 * (i.val / P) + side.toNat) * L.capacity + L.capacity :=
        Nat.add_le_add_left cuts _
      _ = L.ab + (2 * (i.val / P) + side.toNat + 1) * L.capacity := by ring
      _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_right _ row) _).trans hb
  have unused : UnusedColumn step.layout c :=
    ⟨hSupply, fun side h => hCD ⟨side, h⟩, fun side h => hAB ⟨side, h⟩⟩
  rw [emptyPointer step N term result i c unused]
  exact ⟨startAfter, hr⟩

variable [Field K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "child" => step.outputNumbering.network term.network

/-- Every selected request address stays in the common physical window. -/
theorem requestPointerRange {start oldWidth floor : ℕ} (T : Inputs) (G : GatherInputs)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem next : ℕ → ℕ)
    (result : Result step N term T (levelLayout n j r start oldWidth)
      (blankMemory (levelLayout n j r start oldWidth) mem) next)
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (payload : Payload step N term S grid v T (levelLayout n j r start oldWidth) G h bits mem)
    (range : InputPointerRange T G n j r out floor start mem)
    (startAfter : floor ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (positive : 0 < P) :
    let L := levelLayout n j r start oldWidth
    ∀ key : step.Records siteV,
      let q := step.levelVisitRequest N term S grid v h bits (gatherTables T L G) next key
      floor ≤ q.src ∧ q.src ≤ L.limit := by
  intro L key q
  have hr : start ≤ L.limit := L.prefixBase_le_limit
  have original {base size : ℕ} (before : base + size ≤ start)
      (bounds : ∀ i < size, floor ≤ mem (base + i) ∧ mem (base + i) ≤ start)
      (i : ℕ) (hi : i < size) : floor ≤ next (base + i) ∧ next (base + i) ≤ L.limit := by
    rw [originalFrame step N term result _ (.inl ((Nat.add_lt_add_left hi _).trans_le before))]
    exact ⟨(bounds i hi).1, (bounds i hi).2.trans hr⟩
  change floor ≤ q.src ∧ q.src ≤ L.limit
  rw [show q.src = _ from step.levelVisitRequest_pointer N term S grid v h bits _ next key]
  rcases key with s | ⟨u, s⟩ | a
  · let arc := B.halfArc siteV (finSumFinEquiv.symm (finSumFinEquiv s))
    let i := arcNumber Nodes out r arc
    exact original payload.childBefore range.child i.val i.isLt
  · let p := (step.sourceNumber v).symm u
    let k := NativePreparedOldVisits.bankIndex (p, s)
    change floor ≤ NativePreparedOldVisits.words step N v T.old.hidden next k 1 ∧
      NativePreparedOldVisits.words step N v T.old.hidden next k 1 ≤ L.limit
    unfold NativePreparedOldVisits.words
    rw [show (NativePreparedOldVisits.bankIndex (j := j)).symm k = (p, s) from
      Equiv.symm_apply_apply _ _]
    exact original below.hidden range.old _ (NativePreparedOldVisits.rawHalfIndex_lt step v p s)
  · let i := (step.orderedPartyRows v).symm a
    let e := step.partySortedOrdinal v i
    change floor ≤ next (L.raw + e.val) ∧ next (L.raw + e.val) ≤ L.limit
    obtain ⟨⟨m, c⟩, eq⟩ := finProdFinEquiv.surjective e
    rw [← eq, (step.partyRow_word m c).1]
    exact partyPointerRange step N term T G mem next result below range startAfter
      payload.supplyBefore oldBound positive m c

/-- One numerical cap on the input widths bounds every unpadded visit interval. -/
theorem requestOldWidth_le {U : ℕ} (T : NativePreparedLevelVisits.Tables)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (childBound : ∀ a, (child).width a ≤ U) (oldBound : ∀ a, N.width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U) :
    ∀ key, (step.levelVisitRequest N term S grid v h bits T mem key).old ≤ U := by
  intro key
  rw [step.levelVisitRequest_old N term S grid v h bits T mem image key]
  rcases key with s | ⟨u, s⟩ | a
  · exact childBound _
  · exact oldBound _
  · change NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm a) 2 ≤ _
    rw [NativePreparedPartyVisits.words_width step N term T.party v mem _ image,
      Equiv.apply_symm_apply]
    obtain ⟨⟨p, m, tag⟩, _⟩ := a
    rcases tag with ⟨⟩ | ⟨⟩ | e | e
    · exact Nat.zero_le _
    · cases p
      · exact demandBound m .ab
      · exact demandBound m .ab
      · exact demandBound m .cd
      · exact demandBound m .cd
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact supplyBound m e.val
    · exact supplyBound m e.val

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

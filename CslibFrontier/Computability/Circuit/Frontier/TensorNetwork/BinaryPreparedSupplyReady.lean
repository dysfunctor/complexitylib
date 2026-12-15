/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyWord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedAbsorbedSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# Exact selected supply requests on the native pointer bank

Incident and absorbed records decode to the same original motif and supply
slot. An incident request reads either its canonical retained concatenation
or its selected hidden absorbed word. The absorbed owner reads that same word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "order" => step.allPreparedRecords v

/-- Original motif-major pointer address, shared by both ends of the same supply. -/
def supplyPointerAddress (base : ℕ) (m : step.geometry.Motif) (e : Supply) : ℕ :=
  base + ((step.motifAt.symm m).val * 8 + (NativeAdmission.supplyOrder.symm e).val)

/-- Raw bank contents produced by the native ROM-directed projection. -/
def RawSupplyImage (partyRaw supplyBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin Motifs) (c : Fin 32), NativePreparedSupplyPointers.usesSupply step.layout c →
    mem (partyRaw + (i.val * 32 + c.val)) =
      NativePreparedSupplyPointers.pointer step.layout supplyBase mem i.val c

/-- The projection preserves the canonical pointer bank and exposes it on the same output tape. -/
theorem RawSupplyImage.of_frame {partyRaw supplyBase : ℕ} {mem next : ℕ → ℕ}
    (before : supplyBase + Motifs * 8 ≤ partyRaw)
    (frame : ∀ a < partyRaw, next a = mem a)
    (readback : ∀ (i : Fin Motifs) (c : Fin 32),
      NativePreparedSupplyPointers.usesSupply step.layout c →
      next (partyRaw + (i.val * 32 + c.val)) =
        NativePreparedSupplyPointers.pointer step.layout supplyBase mem i.val c) :
    step.RawSupplyImage partyRaw supplyBase next := by
  intro i c h
  rw [readback i c h]
  unfold NativePreparedSupplyPointers.pointer
  rw [frame]
  have eb := PartyRecordOrder.NativeRom.words_lt step.layout c 3
  have ib := i.isLt
  omega

/-- Each retained raw interval contains the entire canonical child concatenation. -/
def RawRetainedSupplyImage
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (m : step.geometry.Motif) (e : Shared step.layout) (b : Fin (term.width m e.val)),
    mem (mem (step.supplyPointerAddress base m e.val) + b.val) =
      (step.retainedRawWord N term bits m e b).toNat

/-- Each absorbed raw interval contains the selected hidden value at its true owner. -/
def RawPrivateSupplyImage (h : step.PreparedHidden N term siteV) (base : ℕ) (mem : ℕ → ℕ) :
    Prop :=
  ∀ (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm siteV))
      (e : Private step.layout (Prod.snd (Subtype.val a)))
      (b : Fin (term.width (Prod.fst (Subtype.val a)) e.val)),
    mem (mem (step.supplyPointerAddress base (Prod.fst (Subtype.val a)) e.val) + b.val) =
      (h.2 a e b).toNat

private theorem supplyPointer_read (a : step.PartyRecordsAt siteV)
    (m : step.geometry.Motif) (c : PartyRecordOrder.Column step.layout)
    (matchKey : a.val = ⟨c.fst, m, c.snd⟩)
    (e : Supply) (role : 2 ≤ PartyRecordOrder.kind c.snd)
    (edge : PartyRecordOrder.supply c.snd = (NativeAdmission.supplyOrder.symm e).val)
    (T : NativePreparedPartyVisits.Tables) (supplyBase : ℕ) (mem : ℕ → ℕ)
    (image : step.RawSupplyImage T.raw supplyBase mem) :
    NativePreparedPartyVisits.words step T v mem ((step.orderedPartyRows v).symm a) 1 =
      mem (step.supplyPointerAddress supplyBase m e) := by
  let i := step.motifAt.symm m
  let col := (PartyRecordOrder.column step.layout).symm c
  have chosen : PartyRecordOrder.column step.layout col = c :=
    (PartyRecordOrder.column step.layout).apply_symm_apply c
  have qEq := step.partySortedOrdinal_of_record v a m c matchKey
  have tag : PartyRecordOrder.words step.layout col 2 = PartyRecordOrder.kind c.snd := by
    unfold PartyRecordOrder.words
    rw [chosen]
    rfl
  have num :
      PartyRecordOrder.words step.layout col 3 = (NativeAdmission.supplyOrder.symm e).val := by
    unfold PartyRecordOrder.words
    rw [chosen]
    exact edge
  have h := image i col (show NativePreparedSupplyPointers.usesSupply step.layout col by
    unfold NativePreparedSupplyPointers.usesSupply
    rwa [tag])
  rw [NativePreparedPartyVisits.words_pointer, qEq, (step.partyRow_word i col).1]
  unfold NativePreparedSupplyPointers.pointer at h
  rw [num] at h
  exact h

local notation "LocalMap" =>
  step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm siteV)
local notation "request(" h "," bits "," T "," mem ")" =>
  step.levelVisitRequest N term S grid v h bits T mem

private theorem copyRequest_reads (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (key : step.Records siteV) (src width : ℕ) (word : BitString width) (mem : ℕ → ℕ)
    (asWord : (eval).sourceWord siteV h bits key = ⟨width, word⟩)
    (reads : ∀ i : Fin width, mem (src + i.val) = (word i).toNat) :
    let q := (eval).copyRequest siteV h bits (order) key src
    ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat := by
  change ∀ i : Fin (((eval).sourceWord siteV h bits key).fst),
    mem (src + i.val) = (((eval).sourceWord siteV h bits key).snd i).toNat
  rw [asWord]
  exact reads

/-- The selected incident-supply request reads its exact retained or absorbed value. -/
theorem supplyLevelVisitRequest_read (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (m : LocalMap) (e : Incident m.party)
    (T : NativePreparedLevelVisits.Tables) (supplyBase : ℕ) (mem : ℕ → ℕ)
    (image : step.RawSupplyImage T.party.raw supplyBase mem)
    (retained : step.RawRetainedSupplyImage N term bits supplyBase mem)
    (privateWords : step.RawPrivateSupplyImage N term v h supplyBase mem) :
    let key := step.partyKey siteV m (.inr (.inr (.inl e)))
    let q := request(h,bits,T,mem) key
    ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat := by
  intro key q
  let pkey : step.PartyRecordsAt siteV :=
    ⟨⟨m.party, m.motif, .inr (.inr (.inl e))⟩, m.roleSite_eq⟩
  let c : PartyRecordOrder.Column step.layout := ⟨m.party, .inr (.inr (.inl e))⟩
  let src := mem (step.supplyPointerAddress supplyBase m.motif e.val)
  have raw : q.src = src := by
    rw [show q.src = NativePreparedLevelVisits.words step N (child) T v mem key 1 from
      step.levelVisitRequest_pointer N term S grid v h bits T mem key]
    change NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm pkey) 1 = _
    exact supplyPointer_read step v pkey m.motif c rfl e.val (show 2 ≤ 2 from le_rfl) rfl T.party
      supplyBase mem image
  have copy : q = (eval).copyRequest siteV h bits (order) key src := by
    rw [← raw]
    rfl
  rw [copy]
  by_cases absorbed : firstGroup e.val = step.layout
  · let a := Sigma.fst m
    let privateEdge := step.absorbedArgument siteV m e absorbed
    have word := (step.sourceWord_supply N term S grid siteV h bits m e).trans
      (congrArg (fun s => (⟨term.width m.motif e.val, s⟩ : PreparedWord))
        (step.preparedMapSupply_absorbed N term siteV h bits m e absorbed))
    exact copyRequest_reads step N term S grid v h bits key src _ (h.2 a privateEdge) mem
      word (privateWords a privateEdge)
  · have word := (step.sourceWord_supply N term S grid siteV h bits m e).trans
      (congrArg (fun s => (⟨term.width m.motif e.val, s⟩ : PreparedWord))
        (step.preparedMapSupply_retainedRaw N term bits siteV h m e absorbed))
    exact copyRequest_reads step N term S grid v h bits key src _
      (step.retainedRawWord N term bits m.motif ⟨e.val, absorbed⟩) mem word
      (retained m.motif ⟨e.val, absorbed⟩)

/-- The selected canonical absorbed request reads the same private value as both incident maps. -/
theorem absorbedLevelVisitRequest_read (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm siteV))
    (e : Private step.layout (Prod.snd (Subtype.val a)))
    (T : NativePreparedLevelVisits.Tables) (supplyBase : ℕ) (mem : ℕ → ℕ)
    (image : step.RawSupplyImage T.party.raw supplyBase mem)
    (privateWords : step.RawPrivateSupplyImage N term v h supplyBase mem) :
    let key := step.absorbedKey siteV a e
    let q := request(h,bits,T,mem) key
    ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat := by
  intro key q
  let m := Prod.fst (Subtype.val a)
  let label : PartyRecord step.layout (supplySrc e.val) :=
    .inr (.inr (.inr ⟨e.val, rfl, e.property.1⟩))
  let c : PartyRecordOrder.Column step.layout := ⟨supplySrc e.val, label⟩
  let pkey : step.PartyRecordsAt siteV :=
    ⟨⟨supplySrc e.val, m, label⟩,
      (congrArg (step.geometry.roleSite step.layout m) e.property.2).trans a.property⟩
  let src := mem (step.supplyPointerAddress supplyBase m e.val)
  have raw : q.src = src := by
    rw [show q.src = NativePreparedLevelVisits.words step N (child) T v mem key 1 from
      step.levelVisitRequest_pointer N term S grid v h bits T mem key]
    change NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm pkey) 1 = _
    exact supplyPointer_read step v pkey m c rfl e.val (show 2 ≤ 3 by decide) rfl T.party
      supplyBase mem image
  have copy : q = (eval).copyRequest siteV h bits (order) key src := by
    rw [← raw]
    rfl
  rw [copy]
  have actual := step.prepare_absorbedField N term S grid siteV h bits a e
  have word : (eval).sourceWord siteV h bits key = ⟨term.width m e.val, h.2 a e⟩ := by
    unfold PreparedContraction.sourceWord
    change (((eval).prepare siteV h bits (step.absorbedKey siteV a e)).getD _) = _
    rw [actual, Option.getD_some]
  exact copyRequest_reads step N term S grid v h bits key src _ (h.2 a e) mem
    word (privateWords a e)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

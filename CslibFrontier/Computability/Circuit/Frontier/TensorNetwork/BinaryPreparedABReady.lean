/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABPointers
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABLevel
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABBundle
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder

/-!
# Actual A/B slice readiness in the selected shrinking gather

The parent bundle order agrees with the physical motif descriptor. Its
concatenation stores the live old-half words. Each typed demand therefore
reads exactly its own balanced slice through the generated pointer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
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
local notation "OldArc" => Arc n (2 ^ j) (shrinkBits j r)

omit [Field K] in
/-- The literal descriptor offset of the actual motif's balanced A/B slice. -/
def RawABOffsets (desc : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ m : step.geometry.Motif,
    mem (desc + (step.motifAt.symm m).val * 4) =
      Packing.offset (Fin.balancedBlockSize
        (∑ i, term.order.abWidths (step.inputNetwork N).width m i) P) id
          (term.order.motifOrder.symm m).snd

omit [Field K] in
/-- The final A/B pointer columns read the exact slice of the corresponding thick bundle. -/
def RawABPointerImage (desc base cap partyRaw : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin Motifs) (outgoing : Bool),
    mem (NativePreparedCDScatter.locationFor partyRaw
      (NativePreparedABPointers.column step.layout) i.val outgoing) =
        NativePreparedABPointers.pointer P cap base desc mem i.val outgoing

omit [Field K] in
/-- Turn the native pointer readback and descriptor frame into an exact live pointer image. -/
theorem RawABPointerImage.of_frame {desc base cap partyRaw limit : ℕ} {mem next : ℕ → ℕ}
    (before : desc + Motifs * 4 ≤ limit) (frame : ∀ a < limit, next a = mem a)
    (written : ∀ (i : Fin Motifs) (outgoing : Bool),
      next (NativePreparedCDScatter.locationFor partyRaw
        (NativePreparedABPointers.column step.layout) i.val outgoing) =
          NativePreparedABPointers.pointer P cap base desc mem i.val outgoing) :
    step.RawABPointerImage desc base cap partyRaw next := by
  intro i outgoing
  rw [written i outgoing]
  unfold NativePreparedABPointers.pointer
  rw [frame]
  have := i.isLt
  omega

omit [Field K] in
/-- Every thick piece in the packed tape holds the current original raw word. -/
def RawABBundleLinked (T : NativePreparedCDRawLookup.Arrays) (base cap : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (b : Fin Bundles) (outgoing : Bool) (i : Fin Q) (k : Fin (N.width (step.abBundleArc b i))),
    mem (abBundleBase (n := n) (j := j) (r := r) base cap b outgoing +
      ((step.abBundleTape N b).numberedSlice i).start + k.val) =
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem
        (step.abBundleArc b i) + k.val)

omit [Field K] in
/-- The completed bundle producer and retained original reads give the physical piece relation. -/
theorem RawABBundleLinked.of_words (T : NativePreparedCDRawLookup.Arrays)
    (words : (a : OldArc) → Bool → BitString (N.width a)) (base cap : ℕ) (mem : ℕ → ℕ)
    (bundles : step.RawABBundleImage N words base cap mem)
    (old : ∀ (a : OldArc) (outgoing : Bool) (k : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + k.val) =
        (words a outgoing k).toNat) :
    step.RawABBundleLinked N T base cap mem := by
  intro b outgoing i k
  let tape := step.abBundleTape N b
  let pieces (t : Fin Q) := words (step.abBundleArc b t) outgoing
  let loc := (tape.numberedSlice i).start + k.val
  have hloc : loc < tape.extent :=
    (Nat.add_lt_add_left k.isLt _).trans_le (tape.numberedSlice i).endpoint
  have bit := congrFun (tape.read_numberedSlice pieces i) k
  change tape.pack pieces ⟨loc, hloc⟩ = words (step.abBundleArc b i) outgoing k at bit
  have value := bundles b outgoing ⟨loc, hloc⟩
  change mem (abBundleBase base cap b outgoing + loc) = _ at value
  rw [Nat.add_assoc]
  exact value.trans ((congrArg Bool.toNat bit).trans (old _ _ k).symm)

variable (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "order" => step.allPreparedRecords v
local notation "MapAt" => step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm siteV)
local notation "key(" m ")" => step.partyKey siteV m (Sum.inr (Sum.inl ()))
local notation "wide" => WidthNetwork.width (step.inputNetwork N)

private theorem abPointer_atKey (m : MapAt) (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (T : NativePreparedLevelVisits.Tables) (desc base cap : ℕ) (mem : ℕ → ℕ)
    (image : step.RawABPointerImage desc base cap T.party.raw mem) :
    NativePreparedLevelVisits.words step N (child) T v mem (key(m)) 1 =
      NativePreparedABPointers.pointer P cap base desc mem
        (step.motifAt.symm m.motif).val outgoing := by
  let a : step.PartyRecordsAt siteV := ⟨⟨m.party, m.motif, .inr (.inl ())⟩, m.roleSite_eq⟩
  let i := step.motifAt.symm m.motif
  let c := NativePreparedABPointers.column step.layout outgoing
  let j := (step.orderedPartyRows v).symm a
  have q : step.partySortedOrdinal v j = finProdFinEquiv (i, c) := by
    apply step.partySortedOrdinal_of_record v a m.motif ⟨abParty outgoing, .inr (.inl ())⟩
    change (⟨m.party, m.motif, .inr (.inl ())⟩ :
      (p : Party) × step.geometry.Motif × PartyRecord step.layout p) = _
    rw [partyEq]
  change NativePreparedPartyVisits.words step T.party v mem j 1 = _
  rw [NativePreparedPartyVisits.words_pointer, q, (step.partyRow_word i c).1]
  simpa only [c, NativePreparedCDScatter.locationFor, Nat.add_assoc] using image i outgoing

private theorem abOldRaw_read (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (m : MapAt) (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (raw : step.RawOldHalfImage N term S grid v h bits T.hidden mem)
    (i : Fin Q) (k : Fin (term.order.abWidths wide m.motif i)) :
    mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem
      (step.abDeparture N term siteV m i) + k.val) =
        (term.order.abWords wide (extendArgs (Prod.fst h)) m.motif outgoing i k).toNat := by
  let e := term.order.abDart m.motif outgoing i
  let owner := step.abHalf_owner siteV N term m outgoing partyEq i
  let endpoint := step.cdNumbering.edges.symm e
  let u : {u // step.place u = siteV} :=
    ⟨BinaryLane.site endpoint, step.orientedOwner siteV e owner⟩
  let s := if !outgoing then Sum.inr (arcSlot endpoint) else Sum.inl (arcSlot endpoint)
  have endEq : endpoint = if !outgoing then A.route (step.abDeparture N term siteV m i)
      else step.abDeparture N term siteV m i := by
    change step.abNumberedEnd N term siteV m outgoing i = _
    rw [step.abDart_route]
    cases outgoing <;> rfl
  have data := step.sourceWord_abHalf siteV N term m outgoing S grid h bits partyEq i
  have listen := raw u s
  change ∀ bit : Fin (((eval).sourceWord siteV h bits
      (step.abHalfKey siteV N term m outgoing partyEq i)).fst),
    mem (mem (T.hidden + ((positionNumber n _ u.val).val * (D + D) +
      (finSumFinEquiv s).val)) + bit.val) =
        (((eval).sourceWord siteV h bits
          (step.abHalfKey siteV N term m outgoing partyEq i)).snd bit).toNat at listen
  rw [data] at listen
  unfold NativePreparedABGatherRows.rawPointer
  rw [← endEq]
  dsimp only
  rw [halfWireOrdinal_arc]
  exact listen k

/-- At any selected site, the actual native AB banks supply every A/B demand in its ready list. -/
theorem rawABRequests_of_bundle (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (old : NativePreparedCDRawLookup.Arrays)
    (base cap : ℕ) (mem : ℕ → ℕ)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (pointers : step.RawABPointerImage T.party.party.descriptors base cap T.party.raw mem)
    (descriptors : step.RawABOffsets N term T.party.party.descriptors mem)
    (bundleValues : step.RawABBundleLinked N old base cap mem)
    (original : step.RawOldHalfImage N term S grid v h bits old.hidden mem) :
    step.RawABRequests N term S grid v h bits T mem := by
  have one (m : MapAt) (outgoing : Bool) (partyEq : m.party = abParty outgoing) :
      ReadsRaw mem (step.levelVisitRequest N term S grid v h bits T mem (key(m))) := by
    let pos := term.order.motifOrder.symm m.motif
    let b := bundleNumber n j r pos.fst
    let width := term.order.demandAt wide m.motif
    let layout := step.abTape siteV N term m
    let thick := term.order.abWords wide (extendArgs (Prod.fst h)) m.motif outgoing
    let chunks := Fin.balancedBlockSize layout.extent P
    let offset := Packing.offset chunks id pos.snd
    let dst := abBundleBase base cap b outgoing
    let request := step.levelVisitRequest N term S grid v h bits T mem (key(m))
    have mEq : (step.motifAt.symm m.motif).val = b.val * P + pos.snd.val := by
      have eq := step.motifAt_index pos.fst pos.snd
      rw [← canonical, term.order.motifOrder.apply_symm_apply] at eq
      exact eq
    have divEq : (step.motifAt.symm m.motif).val / P = b.val := by
      have positive : 0 < P := Nat.zero_lt_of_lt pos.snd.isLt
      rw [mEq, Nat.mul_comm b.val, Nat.mul_add_div positive,
        Nat.div_eq_of_lt pos.snd.isLt, Nat.add_zero]
    have source : request.src = dst + offset := by
      rw [show request.src = NativePreparedLevelVisits.words step N (child) T v mem (key(m)) 1
        from step.levelVisitRequest_pointer N term S grid v h bits T mem (key(m))]
      rw [abPointer_atKey step N term v m outgoing partyEq T _ _ _ mem pointers]
      unfold NativePreparedABPointers.pointer
      rw [divEq, descriptors]
      rfl
    have equal := step.abBundleTape_eq N term siteV m canonical
    have packed (k : Fin layout.extent) : mem (dst + k.val) = (layout.pack thick k).toNat := by
      let pair := (finSigmaFinEquiv (n := layout.lengths)).symm k
      let i := pair.fst
      let bit := pair.snd
      let cut := (layout.numberedSlice i).start
      have addr := congrArg Fin.val ((finSigmaFinEquiv (n := layout.lengths)).apply_symm_apply k)
      change (finSigmaFinEquiv (n := layout.lengths) pair).val = k.val at addr
      rw [finSigmaFinEquiv_apply, ← Packing.offset_id_eq_sum] at addr
      change cut + bit.val = k.val at addr
      have locEq : ((step.abBundleTape N b).numberedSlice i).start = cut :=
        congrArg (fun l : FieldTape (Fin Q) Q => (l.numberedSlice i).start) equal
      have widthEq : N.width (step.abBundleArc b i) = layout.lengths i :=
        congrArg (fun l : FieldTape (Fin Q) Q => l.lengths i) equal
      let bit' := Fin.cast widthEq.symm bit
      have link := bundleValues b outgoing i bit'
      change mem (dst + ((step.abBundleTape N b).numberedSlice i).start + bit.val) =
        mem (NativePreparedABGatherRows.rawPointer (A := A) old (!outgoing) mem
          (step.abBundleArc b i) + bit.val) at link
      rw [locEq, step.abBundleArc_eq N term siteV m canonical i] at link
      have input := abOldRaw_read step N term S grid v h bits m outgoing partyEq old mem
        original i bit
      have stored := congrFun (layout.read_numberedSlice thick i) bit
      change layout.pack thick ⟨cut + bit.val, _⟩ = thick i bit at stored
      rw [show (⟨cut + bit.val, by rw [addr]; exact k.isLt⟩ : Fin layout.extent) =
        k from Fin.ext addr] at stored
      change mem (dst + cut + bit.val) =
        mem (NativePreparedABGatherRows.rawPointer (A := A) old (!outgoing) mem
          (step.abDeparture N term siteV m i) + bit.val) at link
      rw [← addr, ← Nat.add_assoc]
      exact link.trans (input.trans (congrArg Bool.toNat stored).symm)
    have demandRead (k : Fin (targetWidth width m.party)) :
        mem (request.src + k.val) =
          (step.demandWord siteV N term (ContractionReads.actual _ _) h.1 m k).toNat := by
      have link := step.abDemand_bit siteV N term m outgoing h partyEq k
      rw [source, Nat.add_assoc]
      exact (packed _).trans (congrArg Bool.toNat link.symm)
    change ReadsRaw mem request
    rw [show request = _ from step.levelVisitRequest_demand N term S grid v h bits T mem m]
    exact demandRead
  intro m p
  rcases p with a | b
  · exact one m true a
  · exact one m false b

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

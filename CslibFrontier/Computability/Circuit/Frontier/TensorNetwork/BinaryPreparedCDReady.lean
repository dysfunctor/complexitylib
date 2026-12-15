/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalEvaluator
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDPointer
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup

/-!
# Live CD words for the selected mixed gather

The typed demand record belongs to an exact original motif and local
column. After the native pointer pass, its request reads the already
stored old-half word of the same hidden contraction assignment.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout PlacementTable WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "order" => step.allPreparedRecords v

/-- The existing oriented old-half pointers read the actual selected hidden words. -/
def RawOldHalfImage (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (hidden : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (u : {u // step.place u = siteV}) (s : Fin D ⊕ Fin D),
    let word := (eval).sourceWord siteV h bits (step.halfKey siteV u s)
    let ix := (positionNumber n (shrinkBits j r) u.val).val * (D + D) + (finSumFinEquiv s).val
    ∀ i : Fin word.fst, mem (mem (hidden + ix) + i.val) = (word.snd i).toNat

/-- The two actual C and D pointer cells for each physical motif, after the native pass. -/
def RawCDImage (partyRaw oldRaw : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin Motifs) (atC : Bool),
    mem (NativePreparedCDScatter.location partyRaw step.layout i.val atC) =
      mem (oldRaw + NativePreparedCDPointer.hiddenIndex step (step.motifAt i) atC)

local notation "Local" => step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm siteV)

private def cdPartyRecord (m : Local) : step.PartyRecordsAt siteV :=
  ⟨⟨m.party, m.motif, .inr (.inl ())⟩, m.roleSite_eq⟩

private theorem cdPartyOrdinal (m : Local) (atC : Bool) (partyEq : m.party = cdParty atC) :
    step.partySortedOrdinal v ((step.orderedPartyRows v).symm (step.cdPartyRecord v m)) =
      finProdFinEquiv (step.motifAt.symm m.motif,
        NativePreparedCDScatter.column step.layout atC) := by
  apply step.partySortedOrdinal_of_record v _ m.motif ⟨cdParty atC, .inr (.inl ())⟩
  change (⟨m.party, m.motif, .inr (.inl ())⟩ :
    (p : Party) × step.geometry.Motif × PartyRecord step.layout p) = _
  rw [partyEq]

local notation "key(" m ")" => step.partyKey siteV m (Sum.inr (Sum.inl ()))

/-- The selected gather obtains this demand's exact raw pointer from the generated bank. -/
theorem cdLevelVisitRequest_pointer (m : Local) (atC : Bool)
    (partyEq : m.party = cdParty atC)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (oldRaw : ℕ) (mem : ℕ → ℕ)
    (image : step.RawCDImage T.party.raw oldRaw mem) :
    (step.levelVisitRequest N term S grid v h bits T mem (key(m))).src =
      mem (oldRaw + NativePreparedCDPointer.hiddenIndex step m.motif atC) := by
  rw [step.levelVisitRequest_pointer]
  let i := (step.orderedPartyRows v).symm (step.cdPartyRecord v m)
  change NativePreparedPartyVisits.words step T.party v mem i 1 = _
  rw [NativePreparedPartyVisits.words_pointer, step.cdPartyOrdinal v m atC partyEq]
  let a := step.motifAt.symm m.motif
  let c := NativePreparedCDScatter.column step.layout atC
  have num := (step.partyRow_word a c).1
  change mem (T.party.raw + (finProdFinEquiv (a, c)).val) = _
  rw [num]
  have found := image a atC
  unfold NativePreparedCDScatter.location at found
  rw [Nat.add_assoc] at found
  simpa only [a, Equiv.apply_symm_apply] using found

/-- Every native CD request reads the correct unpadded bits from the chosen old assignment. -/
theorem cdLevelVisitRequest_read (m : Local) (atC : Bool)
    (partyEq : m.party = cdParty atC)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (oldRaw : ℕ) (mem : ℕ → ℕ)
    (image : step.RawCDImage T.party.raw oldRaw mem)
    (source : step.RawOldHalfImage N term S grid v h bits oldRaw mem) :
    let q := step.levelVisitRequest N term S grid v h bits T mem (key(m))
    ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat := by
  let field := step.demandWord siteV N term (ContractionReads.actual _ _) h.1 m
  let q := step.levelVisitRequest N term S grid v h bits T mem (key(m))
  let endpoint := step.cdEndpoint siteV m atC
  let u : {u // step.place u = siteV} :=
    ⟨BinaryLane.site endpoint, step.cdEndpoint_owner siteV m atC partyEq⟩
  let slot := let ((_, s), _) := endpoint; s
  let oriented : Fin D ⊕ Fin D :=
    if step.geometry.cdIncoming m.motif atC then .inr slot else .inl slot
  have ix := step.cdHalfWireOrdinal siteV m atC
  change NativePreparedCDPointer.hiddenIndex step m.motif atC =
    (positionNumber n _ u.val).val * (D + D) + (finSumFinEquiv oriented).val at ix
  have data := step.sourceWord_cdHalf siteV m atC N term S grid h bits partyEq
  have read := source u oriented
  change ∀ i : Fin (((eval).sourceWord siteV h bits (step.cdHalfKey siteV m atC partyEq)).fst),
    mem (mem (oldRaw + ((positionNumber n _ u.val).val * (D + D) +
      (finSumFinEquiv oriented).val)) + i.val) =
      (((eval).sourceWord siteV h bits (step.cdHalfKey siteV m atC partyEq)).snd i).toNat at read
  rw [← ix, data] at read
  have pointer := step.cdLevelVisitRequest_pointer N term S grid v m atC partyEq h bits T
    oldRaw mem image
  change ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat
  rw [show q = _ from step.levelVisitRequest_demand N term S grid v h bits T mem m]
  exact fun i => by
    change mem (q.src + i.val) = (field i).toNat
    rw [pointer]
    exact read i

/-- The native readback and preserved old pointer bank give the live CD image in output memory. -/
theorem RawCDImage.of_frame {oldRaw partyRaw limit : ℕ} {mem next : ℕ → ℕ}
    (below : oldRaw + n * H * (D + D) ≤ limit)
    (frame : ∀ a < limit, next a = mem a)
    (written : ∀ (i : Fin Motifs) (atC : Bool),
      next (NativePreparedCDScatter.location partyRaw step.layout i.val atC) =
        mem (oldRaw + NativePreparedCDPointer.hiddenIndex step (step.motifAt i) atC)) :
    step.RawCDImage partyRaw oldRaw next := by
  intro i atC
  let incoming := step.geometry.cdIncoming (step.motifAt i) atC
  let a := step.motifArc (step.motifAt i)
  let endpoint := if incoming then A.route a else a
  have bound := NativePreparedCDRawLookup.halfWire_lt endpoint incoming
  have loc : oldRaw + NativePreparedCDPointer.hiddenIndex step (step.motifAt i) atC < limit :=
    (Nat.add_lt_add_left bound _).trans_le below
  exact (written i atC).trans (frame _ loc).symm

/-- A frame below the destination retains both the old pointers and their complete raw words. -/
theorem RawOldHalfImage.congr_below (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    {oldRaw limit : ℕ} {mem next : ℕ → ℕ}
    (source : step.RawOldHalfImage N term S grid v h bits oldRaw mem)
    (ptrBefore : oldRaw + n * H * (D + D) ≤ limit)
    (dataBefore : ∀ (u : {u // step.place u = siteV}) (s : Fin D ⊕ Fin D),
      let word := (eval).sourceWord siteV h bits (step.halfKey siteV u s)
      let i := (positionNumber n (shrinkBits j r) u.val).val * (D + D) + (finSumFinEquiv s).val
      mem (oldRaw + i) + word.fst ≤ limit)
    (frame : ∀ a < limit, next a = mem a) :
    step.RawOldHalfImage N term S grid v h bits oldRaw next := by
  intro u s word i k
  let p := positionNumber n (shrinkBits j r) u.val
  have good : i < n * H * (D + D) := by
    have slot : (finSumFinEquiv s).val < D + D := (finSumFinEquiv s).isLt
    have row := Nat.mul_le_mul_right (D + D) p.isLt
    rw [Nat.succ_mul] at row
    exact (Nat.add_lt_add_left slot _).trans_le row
  have ptr : oldRaw + i < limit := (Nat.add_lt_add_left good _).trans_le ptrBefore
  have bound : mem (oldRaw + i) + word.fst ≤ limit := dataBefore u s
  have bit := (Nat.add_lt_add_left k.isLt (mem (oldRaw + i))).trans_le bound
  rw [frame _ ptr, frame _ bit]
  exact source u s k

/-- A ready CD visit feeds the same ordinary request executor as any other prepared field. -/
theorem cdLevelVisitRequest_ready {w : ℕ} (m : Local) (atC : Bool)
    (partyEq : m.party = cdParty atC)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (oldRaw : ℕ) (mem : ℕ → ℕ)
    (image : step.RawCDImage T.party.raw oldRaw mem)
    (source : step.RawOldHalfImage N term S grid v h bits oldRaw mem) :
    let q := step.levelVisitRequest N term S grid v h bits T mem (key(m))
    (q.src + q.old ≤ q.dst ∨ q.dst + q.padded ≤ q.src) →
    Fits w (q.src + q.old) → Fits w (q.dst + q.padded) → Ready w [q] mem := by
  intro q apart size output
  exact .cons q [] mem apart size output
    (step.cdLevelVisitRequest_read N term S grid v m atC partyEq h bits T oldRaw mem image source)
    (.nil _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

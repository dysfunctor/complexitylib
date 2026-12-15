/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDReady
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRequestOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRequests
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedLevelVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOldVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalEvaluator

/-!
# Readiness of a complete selected shrinking job

The ready source schedule follows from its actual raw wires, C/D pointers,
retained and absorbed supply words, and the raw A/B slices. Each earlier
destination is disjoint from every raw source, so the literal reads persist.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open WordRAM

/-- A request reads its exact unpadded value from the current raw tape. -/
def ReadsRaw (mem : ℕ → ℕ) (q : Request) : Prop :=
  ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat

/-- Literal current reads remain ready under pairwise source-to-destination separation. -/
theorem Ready.of_readsRaw {w : ℕ} (xs : List Request) (mem : ℕ → ℕ)
    (reads : ∀ q ∈ xs, ReadsRaw mem q)
    (sourceFit : ∀ q ∈ xs, Fits w (q.src + q.old))
    (destFit : ∀ q ∈ xs, Fits w (q.dst + q.padded))
    (apart : ∀ (q : Request), q ∈ xs → ∀ (r : Request), r ∈ xs →
      q.src + q.old ≤ r.dst ∨ r.dst + r.padded ≤ q.src) : Ready w xs mem := by
  induction xs generalizing mem with
  | nil => exact .nil _
  | cons q tail ih =>
    have here : q ∈ q :: tail := .head _
    have incl (r : Request) (hr : r ∈ tail) : r ∈ q :: tail := .tail _ hr
    refine .cons q tail mem (apart q here q here) (sourceFit q here) (destFit q here)
      (reads q here) ?_
    apply ih (q.outputMemory mem) _ (fun r hr => sourceFit r (incl r hr))
      (fun r hr => destFit r (incl r hr))
      (fun r hr s hs => apart r (incl r hr) s (incl s hs))
    intro r hr b
    have disj := apart r (incl r hr) q here
    have bb := b.isLt
    rw [q.outputMemory_outside mem (by omega)]
    exact reads r (incl r hr) b

end Cslib.RotationMap.NativeRefreshPadding.Tape

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "D" => 2 ^ j
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "order" => step.allPreparedRecords v
local notation "MapAt" => step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm siteV)
local notation "request(" h "," bits "," T "," mem ")" =>
  step.levelVisitRequest N term S grid v h bits T mem

/-- True raw words at the child arcs, shared by their two numbered endpoints. -/
def RawChildImage
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (a : Arc Nodes out r) (i : Fin ((child).width a)),
    mem (mem (base + (arcNumber Nodes out r a).val) + i.val) = (bits a i).toNat

/-- The precise raw A/B slice condition for the remaining party demand cases. -/
def RawABRequests (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ) : Prop :=
  ∀ (m : MapAt), (m.party = .a ∨ m.party = .b) →
    ReadsRaw mem (request(h,bits,T,mem) (step.partyKey siteV m (.inr (.inl ()))))

/-- Every typed selected request has its exact raw value, provided the A/B slices and
canonical supply payloads of the same hidden assignment are present. -/
theorem levelVisitRequest_all_reads (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (supplyBase : ℕ) (mem : ℕ → ℕ)
    (childImage : step.RawChildImage N term bits T.child.raw mem)
    (oldImage : step.RawOldHalfImage N term S grid v h bits T.oldRaw mem)
    (cdImage : step.RawCDImage T.party.raw T.oldRaw mem)
    (supplyImage : step.RawSupplyImage T.party.raw supplyBase mem)
    (retained : step.RawRetainedSupplyImage N term bits supplyBase mem)
    (privateWords : step.RawPrivateSupplyImage N term v h supplyBase mem)
    (abImage : step.RawABRequests N term S grid v h bits T mem) :
    ∀ key, ReadsRaw mem (request(h,bits,T,mem) key) := by
  rintro (s | ⟨u, s⟩ | ⟨⟨p, motif, label⟩, owner⟩)
  · let a := B.halfArc siteV s
    let ptr := mem (T.child.raw + (arcNumber Nodes out r a).val)
    have readyWord : (eval).sourceWord siteV h bits (.inl s) = ⟨(child).width a, bits a⟩ := by
      cases s <;> rfl
    have basic := copyRequest_reads step N term S grid v h bits (.inl s) ptr _
      (bits a) mem readyWord (childImage a)
    have raw : (request(h,bits,T,mem) (.inl s)).src = ptr := by
      rw [step.levelVisitRequest_pointer]
      change mem (T.child.raw + (arcNumber Nodes out r
        (B.halfArc siteV (finSumFinEquiv.symm (finSumFinEquiv s)))).val) = _
      rw [Equiv.symm_apply_apply]
    change ReadsRaw mem ((eval).copyRequest siteV h bits (order) (.inl s)
      (request(h,bits,T,mem) (.inl s)).src)
    rw [raw]
    exact basic
  · let key := step.halfKey siteV u s
    let q := request(h,bits,T,mem) key
    have hptr : q.src = mem (T.oldRaw + ((positionNumber n (shrinkBits j r) u.val).val *
        (D + D) + (finSumFinEquiv s).val)) := by
      rw [show q.src = NativePreparedLevelVisits.words step N (child) T v mem key 1 from
        step.levelVisitRequest_pointer N term S grid v h bits T mem key]
      let i := (step.sourceNumber v).symm u
      let k := NativePreparedOldVisits.bankIndex (i, s)
      change NativePreparedOldVisits.words step N v T.oldRaw mem k 1 = _
      simp only [NativePreparedOldVisits.words, k, i, NativePreparedOldVisits.rawHalfIndex,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply, Matrix.cons_val]
    change ∀ i : Fin (((eval).sourceWord siteV h bits key).fst),
      mem (q.src + i.val) = (((eval).sourceWord siteV h bits key).snd i).toNat
    rw [hptr]
    exact oldImage u s
  rcases label with ⟨⟩ | ⟨⟩ | e | ⟨e, source, absorbed⟩
  · exact fun i => Fin.elim0 i
  · let m : MapAt := ⟨⟨(motif, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    change ReadsRaw mem (request(h,bits,T,mem) (step.partyKey siteV m (.inr (.inl ()))))
    cases p
    · exact abImage m (.inl rfl)
    · exact abImage m (.inr rfl)
    · exact step.cdLevelVisitRequest_read N term S grid v m true rfl h bits T T.oldRaw
        mem cdImage oldImage
    · exact step.cdLevelVisitRequest_read N term S grid v m false rfl h bits T T.oldRaw
        mem cdImage oldImage
    · exact fun i => Fin.elim0 i
    · exact fun i => Fin.elim0 i
  · let m : MapAt := ⟨⟨(motif, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    exact step.supplyLevelVisitRequest_read N term S grid v h bits m e T supplyBase mem
      supplyImage retained privateWords
  · subst p
    let a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm siteV) :=
      ⟨(motif, SixPartyLayout.site step.layout (supplySrc e)), owner⟩
    let privateField : Private step.layout (Prod.snd (Subtype.val a)) :=
      ⟨e, absorbed, rfl⟩
    exact step.absorbedLevelVisitRequest_read N term S grid v h bits a privateField T supplyBase mem
      supplyImage privateWords

/-- The fixed gather's exact visit list is ready once its typed words and physical bounds hold. -/
theorem levelVisitRequest_ready {w : ℕ} (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (reads : ∀ key, ReadsRaw mem (request(h,bits,T,mem) key)) :
    let xs := PreparedContraction.requestsIn siteV (order) (Equiv.refl _) (request(h,bits,T,mem))
    (∀ q ∈ xs, Fits w (q.src + q.old)) →
    (∀ q ∈ xs, Fits w (q.dst + q.padded)) →
    (∀ q ∈ xs, ∀ r ∈ xs, q.src + q.old ≤ r.dst ∨ r.dst + r.padded ≤ q.src) →
    Ready w xs mem := by
  intro xs srcFit dstFit apart
  apply Ready.of_readsRaw xs mem _ srcFit dstFit apart
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact reads ((order).symm i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

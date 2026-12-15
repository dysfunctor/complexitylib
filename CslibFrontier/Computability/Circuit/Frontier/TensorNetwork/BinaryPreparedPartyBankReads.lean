/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyInit
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedComputedGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets

/-!
# The complete selected request reads on the generated party banks

The raw old and child words are literal inputs. Retained and absorbed
supplies are placed in their canonical input intervals. The initialized
native party-bank producer constructs every pointer used by the gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

/-- Original physical metadata not produced by the party pointer passes. -/
structure GatherInputs where
  child : NativePreparedChildVisits.Tables
  sortedOwners : ℕ
  oldInverse : ℕ
  sortedParty : ℕ

/-- The actual gather tables share the produced raw party bank and original old pointer bank. -/
def gatherTables (T : Inputs) (L : Layout) (G : GatherInputs) : NativePreparedLevelVisits.Tables :=
  ⟨G.child, ⟨G.sortedOwners, T.old.widths, G.oldInverse⟩, T.old.hidden,
    ⟨⟨G.sortedParty, T.desc, T.supplyWidths, T.rom⟩, L.raw⟩⟩

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network

/-- Canonical interval start, before any raw supply pointer has been materialized. -/
def supplyAddress (base : ℕ) (m : step.geometry.Motif) (e : Supply) : ℕ :=
  base + ((step.supplyTape N term).slice (step.motifAt.symm m, e)).start

omit [Field K] in
/-- All actual supply intervals are inside the reserved literal input payload. -/
theorem supplyAddress_end (base : ℕ) (m : step.geometry.Motif) (e : Supply) :
    supplyAddress step N term base m e + term.width m e ≤
      base + (step.supplyTape N term).extent := by
  let key := (step.motifAt.symm m, e)
  let layout := step.supplyTape N term
  have width : layout.width key = term.width m e := by
    change term.width (step.motifAt (step.motifAt.symm m)) e = _
    rw [Equiv.apply_symm_apply]
  change base + (layout.slice key).start + term.width m e ≤ base + layout.extent
  rw [← width, Nat.add_assoc]
  exact Nat.add_le_add_left (layout.slice key).endpoint _

/-- The selected input contains each retained concatenation in its allocated interval. -/
def RetainedPayload
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (m : step.geometry.Motif) (e : Shared step.layout) (b : Fin (term.width m e.val)),
    mem (supplyAddress step N term base m e.val + b.val) =
      (step.retainedRawWord N term bits m e b).toNat

/-- The selected private absorbed words in their actual allocated intervals. -/
def AbsorbedPayload (h : step.PreparedHidden N term siteV) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm siteV))
      (e : Private step.layout (Prod.snd (Subtype.val a)))
      (b : Fin (term.width (Prod.fst (Subtype.val a)) e.val)),
    mem (supplyAddress step N term base (Prod.fst (Subtype.val a)) e.val + b.val) =
      (h.2 a e b).toNat

/-- Literal original raw source payloads on the chosen assignment, before pointer production. -/
structure Payload (T : Inputs) (L : Layout) (G : GatherInputs)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ) : Prop where
  retained : RetainedPayload step N term bits T.supplyPayload mem
  absorbed : AbsorbedPayload step N term v h T.supplyPayload mem
  childImage : step.RawChildImage N term bits G.child.raw mem
  old : step.RawOldHalfImage N term S grid v h bits T.old.hidden mem
  supplyBefore : T.supplyPayload + (step.supplyTape N term).extent ≤ L.prefixBase
  childBefore : G.child.raw + Nodes * out * 2 ^ r ≤ L.prefixBase
  childDataBefore : ∀ a : Arc Nodes out r,
    mem (G.child.raw + (arcNumber Nodes out r a).val) + (child).width a ≤ L.prefixBase
  oldDataBefore : ∀ (u : {u // step.place u = siteV}) (s : Fin D ⊕ Fin D),
    let word := (eval).sourceWord siteV h bits (step.halfKey siteV u s)
    let i := (positionNumber n (shrinkBits j r) u.val).val * (D + D) + (finSumFinEquiv s).val
    mem (T.old.hidden + i) + word.fst ≤ L.prefixBase

/-- The generated party pointer bank supplies all actual typed raw request reads. -/
theorem reads_from_banks (T : Inputs) (L : Layout) (G : GatherInputs)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem next : ℕ → ℕ)
    (below : Below T L n j r)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (payload : Payload step N term S grid v T L G h bits mem)
    (result : Result step N term T L (blankMemory L mem) next) :
    ∀ key, ReadsRaw next (step.levelVisitRequest N term S grid v h bits (gatherTables T L G)
      next key) := by
  have frame (a : ℕ) (ha : a < L.prefixBase) : next a = mem a :=
    originalFrame step N term result a (.inl ha)
  have childRead : step.RawChildImage N term bits G.child.raw next := by
    intro e i
    have ptr := (Nat.add_lt_add_left (arcNumber Nodes out r e).isLt _).trans_le payload.childBefore
    have data := payload.childDataBefore e
    have bit := i.isLt
    rw [frame _ ptr, frame _ (by omega)]
    exact payload.childImage e i
  have oldRead := RawOldHalfImage.congr_below step N term S grid v h bits payload.old
    below.hidden payload.oldDataBefore frame
  have readSupply (m : step.geometry.Motif) (e : Supply) (i : Fin (term.width m e)) :
      next (next (step.supplyPointerAddress L.supply m e) + i.val) =
        mem (supplyAddress step N term T.supplyPayload m e + i.val) := by
    rw [result.absolute]
    exact frame _ (((Nat.add_lt_add_left i.isLt _).trans_le
      (supplyAddress_end step N term T.supplyPayload m e)).trans_le payload.supplyBefore)
  have retained : step.RawRetainedSupplyImage N term bits L.supply next :=
    fun m e i => (readSupply m e.val i).trans (payload.retained m e i)
  have absorbed : step.RawPrivateSupplyImage N term v h L.supply next :=
    fun a e i => (readSupply a.val.1 e.val i).trans (payload.absorbed a e i)
  have abReady := step.rawABRequests_of_bundle N term S grid v h bits
    (gatherTables T L G) T.old L.ab L.capacity next canonical result.abPointer result.inputs.ab
    result.abPayload oldRead
  exact step.levelVisitRequest_all_reads N term S grid v h bits (gatherTables T L G) L.supply next
    childRead oldRead result.cd result.supply retained absorbed abReady

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

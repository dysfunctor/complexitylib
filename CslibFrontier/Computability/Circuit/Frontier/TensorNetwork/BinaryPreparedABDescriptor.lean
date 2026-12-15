/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABAssembly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleDemand
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDScatter
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder

/-!
# Native descriptor and frame bridges for actual A/B request readiness

The existing descriptor producer stores the exclusive sum of the preceding
A/B widths. Reading it in motif order recovers the exact typed slice start.
The native AB assembly keeps these descriptors and selected hidden words
available to the final mixed gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM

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

/-- The AB offset readback of NativePieceTable is the exact descriptor image used by the
prepared bundle and pointer assembly. -/
theorem RawABOffsets.of_pieceTable {desc : ℕ} {mem : ℕ → ℕ}
    (canonical : term.order = relativeBundleOrder step.geometry)
    (stored : ∀ b (i : Fin P),
      let O := relativeBundleOrder step.geometry
      let a := desc + (bundleNumber n j r b).val * (4 * P) + 4 * i.val
      mem a = ∑ t : Fin i.val,
        O.demandAt (step.inputNetwork N).width (O.motifOrder
          (b, ⟨t.val, t.isLt.trans i.isLt⟩)) .ab) :
    step.RawABOffsets N term desc mem := by
  intro m
  let O := relativeBundleOrder step.geometry
  obtain ⟨⟨b, i⟩, rfl⟩ := O.motifOrder.surjective m
  change mem (desc + (step.motifAt.symm (O.motifOrder (b, i))).val * 4) = _
  rw [step.motifAt_index b i]
  rw [show desc + ((bundleNumber n j r b).val * P + i.val) * 4 =
    desc + (bundleNumber n j r b).val * (4 * P) + 4 * i.val by ring, stored b i]
  simp only [canonical, O, BundleOrder.abWidths, Equiv.symm_apply_apply]
  rw [Packing.offset_id_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  simp only [BundleOrder.demandAt, Equiv.symm_apply_apply]
  rfl

/-- A lower-memory frame preserves the actual descriptor image without rebuilding any rows. -/
theorem RawABOffsets.congr_below {desc limit : ℕ} {mem next : ℕ → ℕ}
    (old : step.RawABOffsets N term desc mem) (below : desc + Motifs * 4 ≤ limit)
    (frame : ∀ a < limit, next a = mem a) :
    step.RawABOffsets N term desc next := by
  intro m
  have := (step.motifAt.symm m).isLt
  change next (desc + (step.motifAt.symm m).val * 4) = _
  rw [frame _ (by omega)]
  exact old m

/-- A maximum original arc width bounds every raw slice pointer's offset from its bundle. -/
theorem RawABOffsets.bound {wcap desc : ℕ} {mem : ℕ → ℕ}
    (image : step.RawABOffsets N term desc mem) (bound : ∀ a, N.width a ≤ wcap) :
    ∀ i < Motifs, mem (desc + i * 4) ≤ Q * wcap := by
  intro i h
  let m := step.motifAt ⟨i, h⟩
  let widths := term.order.abWidths (step.inputNetwork N).width m
  let cut := (term.order.motifOrder.symm m).snd
  have widthBound (k : Fin Q) : widths k ≤ wcap := by
    let e := term.order.abArc (term.order.motifOrder.symm m).fst k
    let number := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
    exact bound (number.edges.symm e)
  have totalBound : (∑ k, widths k) ≤ Q * wcap := by
    calc
      _ ≤ ∑ _ : Fin Q, wcap := Finset.sum_le_sum (fun k _ => widthBound k)
      _ = _ := by simp
  have positive : 0 < P := Nat.zero_lt_of_lt cut.isLt
  have stop := (Packing.offset_add_le_sum (Fin.balancedBlockSize (∑ k, widths k) P) id
    cut).trans_eq (Fin.sum_balancedBlockSize _ positive)
  have read := image m
  simp only [m, Equiv.symm_apply_apply] at read
  rw [read]
  exact (Nat.le_add_right ..).trans (stop.trans totalBound)

/-- The A/B scatter never writes one of the installed C/D demand columns. -/
theorem abColumn_ne_cd (layout outgoing atC : Bool) :
    NativePreparedABPointers.column layout outgoing ≠
      NativePreparedCDScatter.column layout atC := by
  intro eq
  have h := (PartyRecordOrder.column layout).symm.injective eq
  have parties := congrArg Sigma.fst h
  cases outgoing <;> cases atC <;> simp [abParty, cdParty] at parties

/-- A/B updates preserve the pointer bank prepared from the admitted supply widths. -/
theorem abColumn_not_supply (layout outgoing : Bool) :
    ¬ NativePreparedSupplyPointers.usesSupply layout
      (NativePreparedABPointers.column layout outgoing) := by
  unfold NativePreparedSupplyPointers.usesSupply PartyRecordOrder.words
  have col : PartyRecordOrder.column layout (NativePreparedABPointers.column layout outgoing) =
      ⟨abParty outgoing, .inr (.inl ())⟩ := (PartyRecordOrder.column layout).apply_symm_apply _
  rw [col]
  exact (by decide : ¬ 2 ≤ 1)

variable [Field K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "child" => step.outputNumbering.network term.network
local notation "eval" => step.preparedTerm N term S grid

/-- The native assembly's preserved inputs and produced A/B bank directly discharge the ready
slice premise of the selected gather. -/
theorem rawABRequests_after_frame (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (old : NativePreparedCDRawLookup.Arrays)
    (base cap limit : ℕ) (mem next : ℕ → ℕ)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (pointers : step.RawABPointerImage T.party.party.descriptors base cap T.party.raw next)
    (bundleValues : step.RawABBundleLinked N old base cap next)
    (descriptors : step.RawABOffsets N term T.party.party.descriptors mem)
    (original : step.RawOldHalfImage N term S grid v h bits old.hidden mem)
    (descBefore : T.party.party.descriptors + Motifs * 4 ≤ limit)
    (oldBefore : old.hidden + n * H * (D + D) ≤ limit)
    (dataBefore : ∀ (u : {u // step.place u = siteV}) (s : Fin D ⊕ Fin D),
      let word := (eval).sourceWord siteV h bits (step.halfKey siteV u s)
      let i := (positionNumber n (shrinkBits j r) u.val).val * (D + D) + (finSumFinEquiv s).val
      mem (old.hidden + i) + word.fst ≤ limit)
    (frame : ∀ a < limit, next a = mem a) :
    step.RawABRequests N term S grid v h bits T next :=
  step.rawABRequests_of_bundle N term S grid v h bits T old base cap next canonical pointers
    (RawABOffsets.congr_below step N term descriptors descBefore frame) bundleValues
    (RawOldHalfImage.congr_below step N term S grid v h bits original oldBefore dataBefore frame)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

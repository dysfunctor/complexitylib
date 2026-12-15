/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABRawDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# Actual outgoing and incoming thick bundle words

The thick prefix of the durable ordered bundle table determines the old
half-wire word for every A/B slice. Gathering once per side serves all
motifs belonging to that bundle.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM TerminalRecordGather

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "Bundles" => bundleCount n j r
local notation "OldArc" => Arc n (2 ^ j) (shrinkBits j r)

/-- The actual numbered outgoing arc in the bundle's thick prefix. -/
def abBundleArc (b : Fin Bundles) (i : Fin Q) : OldArc :=
  (arcNumber n D (shrinkBits j r)).symm
    (step.orderedAt b ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩).val

/-- Physical concatenation order of the actual thick arc widths. -/
@[expose] def abBundleTape (b : Fin Bundles) : FieldTape (Fin Q) Q :=
  ⟨Equiv.refl _, fun i => N.width (step.abBundleArc b i)⟩

/-- The actual ordered bundle cell already carries the departure ordinal. -/
theorem abBundleArc_ordinal (b : Fin Bundles) (i : Fin Q) :
    arcNumber n D (shrinkBits j r) (step.abBundleArc b i) =
      (step.orderedAt b ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩).val :=
  Equiv.apply_symm_apply _ _

/-- The bound on the literal old arc widths controls the physical stride of all bundle banks. -/
theorem abBundleTape_extent_le (b : Fin Bundles) (W : ℕ) (cap : ∀ a, N.width a ≤ W) :
    (step.abBundleTape N b).extent ≤ Q * W := by
  unfold FieldTape.extent
  calc
    _ ≤ ∑ _ : Fin Q, W := Finset.sum_le_sum (fun i _ => cap (step.abBundleArc b i))
    _ = _ := by simp

/-- Both sides use the same width layout at disjoint consecutive fixed-stride addresses. -/
def abBundleBase (base stride : ℕ) (b : Fin Bundles) (outgoing : Bool) : ℕ :=
  base + (2 * b.val + outgoing.toNat) * stride

/-- The two sides of each bundle occupy consecutive slots in the bank. -/
theorem abBundleRank_lt (b : Fin Bundles) (outgoing : Bool) :
    2 * b.val + outgoing.toNat < 2 * Bundles :=
  (Nat.mul_add_lt_mul_of_lt_of_lt b.isLt outgoing.toNat_lt).trans_eq (Nat.mul_comm ..)

/-- Either orientation of any bundle fits in the shared bank whenever its extent fits
one stride. -/
theorem abBundleBase_end_le (base : ℕ) (b : Fin Bundles) (outgoing : Bool) {len stride : ℕ}
    (h : len ≤ stride) :
    abBundleBase base stride b outgoing + len ≤ base + (2 * Bundles) * stride := by
  have stop := Nat.mul_le_mul_right stride (abBundleRank_lt b outgoing)
  rw [Nat.succ_mul] at stop
  rw [abBundleBase, Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left h _).trans stop) _

/-- The actual per-site bundle departure agrees with the common physical bundle prefix. -/
theorem abBundleArc_eq
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (canonical : term.order = relativeBundleOrder step.geometry) (i : Fin Q) :
    step.abBundleArc (bundleNumber n j r (term.order.motifOrder.symm m.motif).fst) i =
      step.abDeparture N term v m i := by
  apply (arcNumber n D (shrinkBits j r)).injective
  rw [step.abBundleArc_ordinal, step.abDeparture_ordinal N term v m canonical i]

/-- Both sides of a bundle use the same extent as the prepared argument's physical tape. -/
theorem abBundleTape_eq
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (canonical : term.order = relativeBundleOrder step.geometry) :
    step.abBundleTape N (bundleNumber n j r (term.order.motifOrder.symm m.motif).fst) =
      step.abTape v N term m := by
  unfold abBundleTape abTape
  congr 1
  funext i
  rw [step.abBundleArc_eq N term v m canonical i, step.abDeparture_width N term v m i]

/-- The raw payload image of both thick concatenations at each actual bundle row. -/
def RawABBundleImage (words : (a : OldArc) → Bool → BitString (N.width a))
    (base stride : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (b : Fin Bundles) (outgoing : Bool) (i : Fin (step.abBundleTape N b).extent),
    mem (abBundleBase (n := n) (j := j) (r := r) base stride b outgoing + i.val) =
      ((step.abBundleTape N b).pack (fun k => words (step.abBundleArc b k) outgoing) i).toNat

/-- The verified row/query and gather kernels for one full actual thick bundle side. -/
def abBundleCode : Code .exact 44 :=
  NativeOrdered.followedBy NativePreparedABGatherRows.code TerminalRecordGather.code

/-- The two kernel banks share the actual ordered graph, scratch rows and chosen raw memory. -/
def abBundleInitial (T : NativePreparedCDRawLookup.Arrays)
    (degree lanes count ordinals rows dst : ℕ) (outgoing : Bool) (mem : ℕ → ℕ) : Data 44 :=
  NativeOrdered.banks
    (NativePreparedABGatherRows.initial T degree lanes ordinals rows dst count (!outgoing) mem)
    (TerminalRecordGather.initial rows count mem).regs

/-- Gather one full thick bundle from its actual ordered arc table, for either A or B. -/
theorem abBundle_exec {w ordered rows dst : ℕ} (T : NativePreparedCDRawLookup.Arrays)
    (b : Fin Bundles) (outgoing : Bool) (words : (a : OldArc) → Bool → BitString (N.width a))
    (mem : ℕ → ℕ)
    (stored : ∀ k : Fin (bundleStride j), mem (ordered + (b.val * bundleStride j + k.val)) =
      Fin.val (Subtype.val (step.orderedAt b k)))
    (routes : ∀ a, mem (T.routes + (arcNumber n D (shrinkBits j r) a).val) =
      (arcNumber n D (shrinkBits j r) (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n D (shrinkBits j r) a).val) = N.width a)
    (reads : ∀ (i : Fin Q) (k : Fin (N.width (step.abBundleArc b i))),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem
        (step.abBundleArc b i) + k.val) = (words (step.abBundleArc b i) outgoing k).toNat)
    (ordBefore : ordered + b.val * bundleStride j + Q ≤ rows)
    (routeBefore : T.routes + n * D * H ≤ rows) (widthBefore : T.widths + n * D * H ≤ rows)
    (hiddenBefore : T.hidden + n * H * (D + D) ≤ rows)
    (sourceBefore : ∀ i, NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem
      (step.abBundleArc b i) + N.width (step.abBundleArc b i) ≤ rows)
    (rowsBefore : rows + 3 * Q ≤ dst) (one : Fits w 1)
    (fit : Fits w (dst + (step.abBundleTape N b).extent)) :
    ∃ y, ExecWithin w abBundleCode
      (abBundleInitial T D H Q (ordered + b.val * bundleStride j) rows dst outgoing mem) y
      (7 * (step.abBundleTape N b).extent + 62 * Q + 4) ∧
      (∀ i : Fin (step.abBundleTape N b).extent,
        y.mem (dst + i.val) =
          ((step.abBundleTape N b).pack (fun k => words (step.abBundleArc b k) outgoing) i).toNat) ∧
      ∀ a, (a < rows ∨ rows + 3 * Q ≤ a) →
        (a < dst ∨ dst + (step.abBundleTape N b).extent ≤ a) → y.mem a = mem a := by
  let ord := ordered + b.val * bundleStride j
  let layout := step.abBundleTape N b
  let src := fun i => NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem
    (step.abBundleArc b i)
  have ordAt (i : Fin Q) : mem (ord + i.val) =
      (arcNumber n D (shrinkBits j r) (step.abBundleArc b i)).val := by
    rw [step.abBundleArc_ordinal]
    unfold ord
    rw [Nat.add_assoc]
    exact stored ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩
  obtain ⟨a, runRows, image, frameRows⟩ := NativePreparedABGatherRows.exec N T layout
    (step.abBundleArc b) (!outgoing) ord rows dst mem ordAt routes widths (fun _ => rfl)
    ordBefore routeBefore widthBefore hiddenBefore rowsBefore fit sourceBefore
  have reads' (i : Fin Q) (k : Fin (layout.lengths i)) :
      a.mem (src i + k.val) = (words (step.abBundleArc b i) outgoing k).toNat := by
    have ends := sourceBefore i
    have kl : k.val < N.width (step.abBundleArc b i) := k.isLt
    exact (frameRows _ (.inl (by dsimp only [src]; omega))).trans (reads i k)
  obtain ⟨g, runGather, value, frameGather⟩ :=
    gatherPacked_exec layout (fun k => words (step.abBundleArc b k) outgoing) a.mem
      src image reads' one fit
  have run' : ExecWithin w TerminalRecordGather.code
      ⟨(TerminalRecordGather.initial rows Q mem).regs, a.mem⟩ g _ := runGather
  obtain ⟨y, linked, memG⟩ := NativeOrdered.followedBy_exec runRows run'
  refine ⟨y, linked.mono (by dsimp only [layout]; omega), ?_, ?_⟩
  · rw [memG]
    exact value
  · intro z hs hd
    rw [memG, frameGather z hd, frameRows z hs]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# Write the prepared AB demand directly from the raw hidden pointers

Read the stored thick ordinals, construct and gather their true raw input
intervals, and write the selected balanced slice with its actual padding.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

open WordRAM

/-- A physical gather of numbered source words is the exact packed bitstring. -/
theorem gatherPacked_exec {A : Type} {n w rows dst : ℕ} (layout : FieldTape A n)
    (word : (key : A) → BitString (layout.width key))
    (mem : ℕ → ℕ) (source : Fin n → ℕ) (image : RowImage layout rows dst mem source)
    (reads : ∀ (i : Fin n) (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (word (layout.order.symm i) j).toNat)
    (one : Fits w 1) (fit : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * layout.extent + 13 * n + 2) ∧
      (∀ j : Fin layout.extent, y.mem (dst + j.val) = (layout.pack word j).toNat) ∧
      ∀ a, a < dst ∨ dst + layout.extent ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, cells, frame⟩ := gather_exec layout mem source image one fit
  refine ⟨y, run, ?_, frame⟩
  intro j
  let cut := (finSigmaFinEquiv (n := layout.lengths)).symm j
  let i := cut.fst
  let bit := cut.snd
  have loc := congrArg Fin.val ((finSigmaFinEquiv (n := layout.lengths)).apply_symm_apply j)
  change (finSigmaFinEquiv (n := layout.lengths) cut).val = j.val at loc
  rw [← Packing.pack_id_eq_finSigmaFinEquiv, Packing.val_pack_apply] at loc
  change Packing.offset layout.lengths id i + bit.val = j.val at loc
  have wordAt := congrFun (layout.read_numberedSlice word i) bit
  have packed : layout.pack word j = word (layout.order.symm i) bit := by
    change layout.pack word ⟨Packing.offset layout.lengths id i + bit.val, _⟩ = _ at wordAt
    have key : (⟨Packing.offset layout.lengths id i + bit.val, by rw [loc]; exact j.isLt⟩ :
        Fin layout.extent) = j := Fin.ext loc
    rwa [key] at wordAt
  rw [← loc, ← Nat.add_assoc]
  exact (cells i bit).trans ((reads i bit).trans (congrArg Bool.toNat packed).symm)

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (outgoing : Bool) (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  {count : ℕ} (order : step.Records v ≃ Fin count)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "wires" => quarter D
local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "tape" => step.abTape v N term m
local notation "eval" => step.preparedTerm N term S grid
local notation "old" => term.order.demandAt wide m.motif
local notation "padded" =>
  gridCopies old S.resolution S.power *
    targetWidth (fun e => S.power * Fin.val (grid.direction m.motif e)) m.party
local notation "demand" => step.partyKey v m (Sum.inr (Sum.inl ()))
local notation "piece" => Prod.snd (term.order.motifOrder.symm m.motif)
local notation "chunks" =>
  fun i : Fin (3 * wires) => Fin.balancedBlockSize (FieldTape.extent (tape)) (3 * wires) i
local notation "bundle" => Prod.fst (term.order.motifOrder.symm m.motif)
local notation "arc" => step.abDeparture N term v m
local notation "rawWords" => term.order.abWords wide (extendArgs (Prod.fst h)) m.motif outgoing
local notation "rawSrc[" T "," mem "]" =>
  fun i => NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem ((arc) i)

omit [Field K] in
private theorem abGatherBanks_exec {w base rows scratch : ℕ}
    (canonical : term.order = relativeBundleOrder step.geometry)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (ordered : ∀ (b : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
      mem (base + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val ((step.orderedAt b) k)))
    (routes : ∀ a : Arc n D (shrinkBits j r), mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a : Arc n D (shrinkBits j r), mem (T.widths + (arcNumber n _ _ a).val) = N.width a)
    (reads : ∀ (i : Fin wires) (k : Fin ((tape).lengths i)),
      mem (rawSrc[T, mem] i + k.val) = ((rawWords) i k).toNat)
    (ordBefore : base + (bundleNumber n j r (bundle)).val * bundleStride j + wires ≤ rows)
    (routeBefore : T.routes + n * D * H ≤ rows) (widthBefore : T.widths + n * D * H ≤ rows)
    (hiddenBefore : T.hidden + n * H * (D + D) ≤ rows) (rowsBefore : rows + 3 * wires ≤ scratch)
    (rawBefore : ∀ i, rawSrc[T, mem] i + (tape).lengths i ≤ rows)
    (one : Fits w 1) (fit : Fits w (scratch + (tape).extent)) :
    let ord := base + (bundleNumber n j r (bundle)).val * bundleStride j
    ∃ a g, ExecWithin w NativePreparedABGatherRows.code
        (NativePreparedABGatherRows.initial T D H ord rows scratch wires (!outgoing) mem) a
        (49 * wires + 2) ∧
      ExecWithin w TerminalRecordGather.code (TerminalRecordGather.initial rows wires a.mem) g
        (7 * (tape).extent + 13 * wires + 2) ∧
      (∀ j : Fin (tape).extent, g.mem (scratch + j.val) = ((tape).pack (rawWords) j).toNat) ∧
      (∀ a', a' < rows ∨ rows + 3 * wires ≤ a' → a.mem a' = mem a') ∧
      ∀ a', a' < scratch ∨ scratch + (tape).extent ≤ a' → g.mem a' = a.mem a' := by
  intro ord
  have atArc (i : Fin wires) : mem (ord + i.val) = (arcNumber n _ _ ((arc) i)).val := by
    let k : Fin (bundleStride j) := ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩
    rw [show ord + i.val = base + ((bundleNumber n j r (bundle)).val * bundleStride j + k.val)
      by dsimp [ord, k]; rw [Nat.add_assoc], ordered,
      step.abDeparture_ordinal N term v m canonical i]
  have lengths (i : Fin wires) : (tape).lengths i = N.width ((arc) i) :=
    (step.abDeparture_width N term v m i).symm
  obtain ⟨a, prepare, image, rowFrame⟩ := NativePreparedABGatherRows.exec N T (tape) (arc)
    (!outgoing) ord rows scratch mem atArc routes widths lengths ordBefore routeBefore
    widthBefore hiddenBefore rowsBefore fit rawBefore
  have inputRead (i : Fin wires) (j : Fin ((tape).lengths i)) :
      a.mem (rawSrc[T, mem] i + j.val) = ((rawWords) i j).toNat := by
    have atEnd := rawBefore i
    have inField := j.isLt
    exact (rowFrame _ (Or.inl (by omega))).trans (reads i j)
  obtain ⟨g, runGather, packed, gatherFrame⟩ :=
    TerminalRecordGather.gatherPacked_exec (tape) (rawWords) a.mem rawSrc[T, mem]
      image inputRead one fit
  exact ⟨a, g, prepare, runGather, packed, rowFrame, gatherFrame⟩

omit [Field K] in
/-- Materialize the actual thick concatenation used as the raw source of an AB visit. -/
theorem abGatherFromRaw_exec {w base rows scratch : ℕ}
    (canonical : term.order = relativeBundleOrder step.geometry)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (ordered : ∀ (b : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
      mem (base + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val ((step.orderedAt b) k)))
    (routes : ∀ a : Arc n D (shrinkBits j r), mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a : Arc n D (shrinkBits j r), mem (T.widths + (arcNumber n _ _ a).val) = N.width a)
    (reads : ∀ (i : Fin wires) (k : Fin ((tape).lengths i)),
      mem (rawSrc[T, mem] i + k.val) = ((rawWords) i k).toNat)
    (ordBefore : base + (bundleNumber n j r (bundle)).val * bundleStride j + wires ≤ rows)
    (routeBefore : T.routes + n * D * H ≤ rows) (widthBefore : T.widths + n * D * H ≤ rows)
    (hiddenBefore : T.hidden + n * H * (D + D) ≤ rows) (rowsBefore : rows + 3 * wires ≤ scratch)
    (rawBefore : ∀ i, rawSrc[T, mem] i + (tape).lengths i ≤ rows)
    (one : Fits w 1) (fit : Fits w (scratch + (tape).extent)) :
    let ord := base + (bundleNumber n j r (bundle)).val * bundleStride j
    ∃ y, ExecWithin w (NativeOrdered.followedBy NativePreparedABGatherRows.code
        TerminalRecordGather.code)
      (NativeOrdered.banks
        (NativePreparedABGatherRows.initial T D H ord rows scratch wires (!outgoing) mem)
        (TerminalRecordGather.initial rows wires mem).regs) y
        (49 * wires + 2 + (7 * (tape).extent + 13 * wires + 2)) ∧
      (∀ j : Fin (tape).extent, y.mem (scratch + j.val) = ((tape).pack (rawWords) j).toNat) ∧
      ∀ a, (a < rows ∨ rows + 3 * wires ≤ a) →
        (a < scratch ∨ scratch + (tape).extent ≤ a) → y.mem a = mem a := by
  intro ord
  obtain ⟨a, g, prepare, runGather, packed, rowFrame, gatherFrame⟩ :=
    step.abGatherBanks_exec N term v m outgoing h canonical T mem ordered routes widths reads
      ordBefore routeBefore widthBefore hiddenBefore rowsBefore rawBefore one fit
  obtain ⟨y, run, output⟩ := NativeOrdered.followedBy_exec prepare runGather
  refine ⟨y, run, ?_, ?_⟩
  · rw [output]
    exact packed
  · intro addr rowGap gatherGap
    rw [output, gatherFrame addr gatherGap, rowFrame addr rowGap]

/-- Produce an actual prepared AB demand from the original ordered arc and raw hidden tapes. -/
theorem abDemandFromRaw_exec {w base rows scratch : ℕ}
    (partyEq : m.party = abParty outgoing)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (ordered : ∀ (b : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
      mem (base + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val ((step.orderedAt b) k)))
    (routes : ∀ a : Arc n D (shrinkBits j r), mem (T.routes + (arcNumber n _ _ a).val) =
      (arcNumber n _ _ (A.route a)).val)
    (widths : ∀ a : Arc n D (shrinkBits j r), mem (T.widths + (arcNumber n _ _ a).val) = N.width a)
    (reads : ∀ (i : Fin wires) (k : Fin ((tape).lengths i)),
      mem (rawSrc[T, mem] i + k.val) = ((rawWords) i k).toNat)
    (ordBefore : base + (bundleNumber n j r (bundle)).val * bundleStride j + wires ≤ rows)
    (routeBefore : T.routes + n * D * H ≤ rows) (widthBefore : T.widths + n * D * H ≤ rows)
    (hiddenBefore : T.hidden + n * H * (D + D) ≤ rows) (rowsBefore : rows + 3 * wires ≤ scratch)
    (rawBefore : ∀ i, rawSrc[T, mem] i + (tape).lengths i ≤ rows)
    (one : Fits w 1) (fit : Fits w (scratch + (tape).extent)) :
    let ord := base + (bundleNumber n j r (bundle)).val * bundleStride j
    let input := scratch + Packing.offset (chunks) id piece
    let dst := (eval).sourceAddress v h bits order (order demand)
    let pad := RotationMap.NativeRefreshPadding.initial input dst (targetWidth old m.party)
      padded mem
    let gather := NativeOrdered.banks (TerminalRecordGather.initial rows wires mem) pad.regs
    dst + padded ≤ scratch →
    ∃ y, ExecWithin w (NativeOrdered.followedBy NativePreparedABGatherRows.code
        (NativeOrdered.followedBy TerminalRecordGather.code RotationMap.NativeRefreshPadding.code))
      (NativeOrdered.banks
        (NativePreparedABGatherRows.initial T D H ord rows scratch wires (!outgoing) mem)
        gather.regs) y
        (49 * wires + 2 + (7 * (tape).extent + 13 * wires + 2 +
          (7 * targetWidth old m.party + 4 * (padded - targetWidth old m.party) + 6))) ∧
      (∀ j : Fin padded, y.mem (dst + j.val) = (eval).sourceMemory v h bits order (dst + j.val)) ∧
      ∀ a, (a < dst ∨ dst + padded ≤ a) → (a < rows ∨ rows + 3 * wires ≤ a) →
        (a < scratch ∨ scratch + (tape).extent ≤ a) → y.mem a = mem a := by
  intro ord input dst pad gather before
  obtain ⟨a, g, prepare, runGather, packed, rowFrame, gatherFrame⟩ :=
    step.abGatherBanks_exec N term v m outgoing h canonical T mem ordered routes widths reads
      ordBefore routeBefore widthBefore hiddenBefore rowsBefore rawBefore one fit
  obtain ⟨sourceFit, rawRead⟩ := step.abDemand_read v N term m outgoing h partyEq g.mem packed fit
  obtain ⟨z, runPad, read, padFrame⟩ := step.demandRecord_exec_separated N term S grid v h bits m
    order input g.mem rawRead one (Or.inr (before.trans (Nat.le_add_right ..))) sourceFit
    (fit.of_le (before.trans (Nat.le_add_right ..)))
  obtain ⟨b, rest, restViewMem⟩ := NativeOrdered.followedBy_exec runGather runPad
  obtain ⟨y, run, outMem⟩ := NativeOrdered.followedBy_exec prepare rest
  have output : y.mem = z.mem := outMem.trans restViewMem
  refine ⟨y, run, ?_, ?_⟩
  · rw [output]
    exact read
  · intro addr padGap rowGap gatherGap
    rw [output, padFrame addr padGap, gatherFrame addr gatherGap, rowFrame addr rowGap]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner

/-!
# Install and group the complete party-record order

The verified selected layout chooses the fixed column ROM. Native owner queries
emit all physical party rows and a stable native counting sort groups them into
the exact suffix of each vertex's prepared record order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePreparedPartyRows

open WordRAM WordRAM.Realization Geometry SixPartyLayout ShrinkVertexStep

/-- Four additional registers run the selected finite ROM installer. -/
abbrev Registers (k : ℕ) := 4 + NativeKeySort.Registers 50 k

/-- Register embedding of the stable party grouping phase. -/
abbrev groupedBank (k : ℕ) : Fin (NativeKeySort.Registers 50 k) → Fin (Registers k) :=
  Fin.natAdd 4

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r

/-- The physical descriptors precede the installed ROM and temporary sort rows. -/
structure Layout (T : Tables) (n j r descBase romBase base : ℕ) : Prop where
  graph : T.Allocated n (2 ^ j) romBase
  desc : descBase + bundleCount n j r * (3 * quarter (2 ^ j)) * 4 ≤ romBase
  rom : romBase + 128 ≤ base

/-- Initialize dimensions, the verified layout word, and tape addresses. -/
def groupedInitial (k : ℕ) (T : Tables) (n j r descBase romBase base : ℕ) (flag : Bool)
    (mem : ℕ → ℕ) : Data (Registers k) :=
  let count := (bundleCount n j r * (3 * quarter (2 ^ j))) * 32
  let sites := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
  let scan := initial T j r count descBase romBase base flag mem
  NativeOrdered.banks (PartyRecordOrder.NativeRom.dispatchInitial flag romBase mem)
    (NativeKeySort.initial k count sites base scan).regs

private theorem physicalRows {src dst : ℕ} (owner : Fin src → Fin dst) (base : ℕ)
    (mem : ℕ → ℕ) (cells : ∀ a : Fin src, mem (base + 2 * a.val) = (owner a).val ∧
      mem (base + 2 * a.val + 1) = a.val) :
    HoldsRecords 2 base (PlacementTable.rows owner) mem := by
  intro i hi k
  have len : (PlacementTable.rows owner).length = src := by simp [PlacementTable.rows]
  let j : Fin src := ⟨i, len ▸ hi⟩
  have hf : i < (List.finRange src).length := by
    rw [List.length_finRange]
    exact j.isLt
  have lookup : (PlacementTable.rows owner)[i] = PlacementTable.row owner j :=
    (List.getElem_map (PlacementTable.row owner) (l := List.finRange src) (h := hi)).trans
      (congrArg (PlacementTable.row owner) (List.getElem_finRange hf))
  rw [lookup]
  fin_cases k
  · exact (cells j).1
  · exact (cells j).2

/-- The fixed program produces the full party ordinal list of every actual owner. -/
theorem exists_grouped :
    ∃ (k C : ℕ) (program : Code .exact (Registers k)),
      ∀ {w descBase romBase base : ℕ} (T : Tables) (mem : ℕ → ℕ),
      Layout T n j r descBase romBase base → T.Holds step mem →
      (∀ i : Fin M, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      Fits w (arcCount n j r) → Fits w (n * 2 ^ shrinkBits j r) → Fits w V →
      Fits w (base + 2 * (M * 32) + V + 2 * (M * 32)) →
      (initial T j r (M * 32) descBase romBase base step.layout mem).Bounded w →
      ∃ y, ExecWithin w program
          (groupedInitial k T n j r descBase romBase base step.layout mem) y
          (387 + C * (M * 32 + V + 1)) ∧
        y.regs (groupedBank k NativeKeySort.output) = base + 2 * (M * 32) + V ∧
        y.regs (groupedBank k NativeKeySort.frontier) = base + 2 * (M * 32) + V + 2 * (M * 32) ∧
        PartyRecordOrder.NativeRom.Stored step.layout romBase y.mem ∧
        (∀ (v : Fin V) (i : Fin (localPartyCount j)),
          y.mem (y.regs (groupedBank k NativeKeySort.output) +
            2 * (v.val * localPartyCount j + i.val) + 1) = (step.partySortedOrdinal v i).val) ∧
        ∀ a < romBase, y.mem a = mem a := by
  obtain ⟨k, C, grouping, sorted⟩ := NativeKeySort.exists_builder_with_keys code 89
  refine ⟨k, C, NativeOrdered.followedBy PartyRecordOrder.NativeRom.dispatch grouping, ?_⟩
  intro w descBase romBase base T mem layout graph descriptors srcFit oldFit childFit room bound
  let count := M * 32
  have romRoom : Fits w (romBase + 128) := room.of_le (by have := layout.rom; omega)
  obtain ⟨a, inst, table, prior⟩ :=
    PartyRecordOrder.NativeRom.dispatch_exec step.layout romBase mem romRoom
  have instBound : (PartyRecordOrder.NativeRom.dispatchInitial step.layout romBase mem).Bounded w :=
    ⟨fun i => by
      have atBase := romRoom.of_le (Nat.le_add_right ..)
      have one : Fits w 1 := romRoom.of_le (by omega)
      have flag : Fits w step.layout.toNat :=
        one.of_le (by cases step.layout <;> decide)
      fin_cases i <;> first | assumption | exact fits_zero _, bound.2⟩
  let scan := initial T j r count descBase romBase base step.layout a.mem
  have scanBound : scan.Bounded w := ⟨bound.1, (inst.bounded instBound).2⟩
  have alloc := layout.graph.mono ((Nat.le_add_right ..).trans layout.rom)
  have graphAt := T.holds_of_agree step layout.graph graph (fun q hq => prior q (.inl hq))
  have descAt (i : Fin M) : a.mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val := by
    have hi : i.val * 4 + 2 < M * 4 := by have := i.isLt; omega
    have earlier : descBase + i.val * 4 + 2 < romBase := by
      simpa only [Nat.add_assoc] using (Nat.add_lt_add_left hi descBase).trans_le layout.desc
    exact (prior _ (.inl earlier)).trans (descriptors i)
  have scanRoom : Fits w (base + 2 * count) := room.of_le (by omega)
  have scanRun : ∃ y, ExecWithin w code scan y (89 * count + 2) ∧
      HoldsRecords 2 base (PlacementTable.rows step.partyRowOwner) y.mem ∧
        ∀ q, q < base ∨ base + 2 * count ≤ q → y.mem q = scan.mem q := by
    obtain ⟨z, run, cells, frame⟩ := exec step T descBase romBase base a.mem alloc graphAt
      (layout.desc.trans ((Nat.le_add_right ..).trans layout.rom)) layout.rom descAt table
      srcFit oldFit childFit scanRoom
    exact ⟨z, run, physicalRows step.partyRowOwner base z.mem cells, frame⟩
  have two : Fits w 2 := romRoom.of_le (by omega)
  obtain ⟨z, run, outAt, frontierAt, saved, _, readback⟩ :=
    sorted step.partyRowOwner step.card_partyRowFiber scan scanBound two room scanRun
  obtain ⟨y, together, resultReg, same⟩ := NativeOrdered.followedBy_exec_right inst run
  refine ⟨y, together, (resultReg _).trans outAt, (resultReg _).trans frontierAt, ?_, ?_, ?_⟩
  · intro c f
    have rowLt : c.val * 4 + f.val < 128 := by have := c.isLt; have := f.isLt; omega
    rw [same, saved _ ((Nat.add_lt_add_left rowLt _).trans_le layout.rom)]
    exact table c f
  · intro v i
    rw [same, resultReg]
    exact readback v i
  · intro i hi
    rw [same, saved _ (hi.trans_le ((Nat.le_add_right ..).trans layout.rom))]
    exact prior _ (.inl hi)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePreparedPartyRows

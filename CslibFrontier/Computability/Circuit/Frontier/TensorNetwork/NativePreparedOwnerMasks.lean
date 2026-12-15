/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Native ownership masks from the numbered placement rows

A terminal mask has one active numbered position. Each older level reads
the already computed activity of its actual child owner. The old half-wire
flags and absorbed-field flags read that same ownership map, with no local
guess about whether a field participates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedOwnerMasks

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

private abbrev seedIndex : Fin 3 := 0
private abbrev terminal : Fin 3 := 1
private abbrev seedOut : Fin 3 := 2

private def seedScalar : Code .exact 3 :=
  ram_exact[if seedIndex = terminal then [seedOut ← #1] else [seedOut ← #0]]

/-- Write the singleton terminal-owner mask. -/
def seedCode : Code .exact 10 := OutputTape.loop seedScalar seedIndex seedOut

/-- The selected terminal ordinal is a scalar input, not a baked-in mask. -/
def seedInitial (v base count : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  OutputTape.initial ![0, v, 0] seedIndex base count mem

/-- Generate exact terminal activity and preserve every cell outside its mask. -/
theorem seed_exec {w count base : ℕ} (v : Fin count) (mem : ℕ → ℕ)
    (one : Fits w 1) (room : Fits w (base + count)) :
    ∃ y, ExecWithin w seedCode (seedInitial v.val base count mem) y (12 * count + 2) ∧
      (∀ i : Fin count, y.mem (base + i.val) = (decide (i = v)).toNat) ∧
      ∀ a, a < base ∨ base + count ≤ a → y.mem a = mem a := by
  refine OutputTape.loop_exec_framed (ticks := 3) seedScalar ![0, v.val, 0] seedIndex seedOut
    base count mem (fun i => (decide (i = v)).toNat) ?_ room
  intro m i _
  wram_exec [seedScalar, seedIndex, terminal, one, fits_zero w]
  all_goals
    wram_simp
    simp_all [Fin.ext_iff]

/-- Decode a row in a two-word owner table. Four optional offsets are 5-bit digits. -/
structure Projection where
  group : ℕ
  stride : ℕ
  columns : ℕ

/-- Both numbered placement and party rows have their owner in the first column. -/
def rowAt (P : Projection) (i : ℕ) : ℕ :=
  (i / P.group) * P.stride + ((P.columns >>> ((i % 4) * 5)) % 32)

private abbrev qi : Fin 14 := 0
private abbrev rows : Fin 14 := 1
private abbrev activity : Fin 14 := 2
private abbrev group : Fin 14 := 3
private abbrev stride : Fin 14 := 4
private abbrev columns : Fin 14 := 5
private abbrev four : Fin 14 := 6
private abbrev five : Fin 14 := 7
private abbrev radix : Fin 14 := 8
private abbrev q : Fin 14 := 9
private abbrev c : Fin 14 := 10
private abbrev addr : Fin 14 := 11
private abbrev owner : Fin 14 := 12
private abbrev flagOut : Fin 14 := 13

private def project : Code .exact 14 := ram_exact[
  q ← qi / group; q ← q * stride; c ← qi % four; c ← c * five;
  c ← columns >>> c; c ← c % radix; q ← q + c;
  addr ← q + q; addr ← rows + addr; owner ← *addr; addr ← activity + owner; flagOut ← *addr]

private def params (P : Projection) (rowBase maskBase : ℕ) : Fin 14 → ℕ :=
  ![0, rowBase, maskBase, P.group, P.stride, P.columns, 4, 5, 32, 0, 0, 0, 0, 0]

/-- Propagate one suffix mask through a physical owner-row enumeration. -/
def projectCode : Code .exact 32 := OutputTape.loop project qi flagOut

/-- Runtime parameters for the exact row and mask lookups. -/
def projectInitial (P : Projection) (rowBase maskBase output count : ℕ)
    (mem : ℕ → ℕ) : Data 32 :=
  OutputTape.initial (params P rowBase maskBase) qi output count mem

private theorem project_lookup {w rowBase maskBase i ownerNum live : ℕ} (P : Projection)
    (mem : ℕ → ℕ)
    (hOwner : mem (rowBase + 2 * rowAt P i) = ownerNum)
    (hMask : mem (maskBase + ownerNum) = live)
    (rowsFit : Fits w (rowBase + 2 * rowAt P i)) (maskFit : Fits w (maskBase + ownerNum))
    (small : Fits w 32) (columnFit : Fits w P.columns) (iFit : Fits w i)
    (groupPos : 0 < P.group) :
    ∃ y, ExecWithin w project ⟨Function.update (params P rowBase maskBase) qi i, mem⟩ y 12 ∧
      y.mem = mem ∧ y.regs flagOut = live := by
  let x : Data 14 := ⟨Function.update (params P rowBase maskBase) qi i, mem⟩
  let offset := (i % 4) * 5
  let col := (P.columns >>> offset) % 32
  let m := (i / P.group) * P.stride
  let e := rowAt P i
  have bound : m ≤ e := Nat.le_add_right ..
  have eFit := rowsFit.of_le (by omega : e ≤ rowBase + 2 * e)
  have dFit := eFit.of_le bound
  have mulFit := rowsFit.of_le (Nat.le_add_left .. : 2 * e ≤ rowBase + 2 * e)
  have cFit := small.of_le (Nat.mod_lt (P.columns >>> offset) (by decide : 0 < 32)).le
  have rem : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have modFit := small.of_le (show i % 4 ≤ 32 by omega)
  have offFit := small.of_le (show offset ≤ 32 by dsimp [offset]; omega)
  have shift := columnFit.of_le (Nat.shiftRight_le P.columns offset)
  have hAddr : x.mem (rowBase + (e + e)) = ownerNum := by
    rw [← Nat.two_mul]
    exact hOwner
  have hFit : Fits w (rowBase + (e + e)) := by rw [← Nat.two_mul]; exact rowsFit
  have dTwo : Fits w (e + e) := by rw [← Nat.two_mul]; exact mulFit
  have d0 := iFit.of_le (Nat.div_le_self i P.group)
  have gNe : P.group ≠ 0 := Nat.ne_of_gt groupPos
  change ∃ y, ExecWithin w project x y 12 ∧ y.mem = mem ∧ y.regs flagOut = live
  wram_exec [project, x, params, Matrix.cons_val, qi, rows, activity, group, stride, columns,
    four, five, radix, Function.update_self, Function.update_of_ne,
    dFit, eFit, cFit, modFit, offFit, shift, dTwo, hFit, hAddr, hMask, maskFit, e, rowAt,
    offset, col, m, d0, gNe]
  all_goals first
    | exact eFit
    | exact dTwo
    | exact hFit
    | exact ⟨rfl, (congrArg (fun k => x.mem (maskBase + k)) hAddr).trans hMask⟩
    | exact (hAddr.symm ▸ maskFit : Fits w (maskBase + x.mem (rowBase + (e + e))))

/-- Apply the same live ownership test to each logical output field. -/
theorem project_exec {w rowsNum sites count rowBase maskBase output : ℕ}
    (P : Projection) (mem : ℕ → ℕ)
    (owner : Fin count → Fin sites) (active : Fin sites → Bool)
    (rIndex : ∀ i : Fin count, rowAt P i.val < rowsNum)
    (rowsAt : ∀ i : Fin count, mem (rowBase + 2 * rowAt P i.val) = (owner i).val)
    (maskAt : ∀ v : Fin sites, mem (maskBase + v.val) = (active v).toNat)
    (beforeRows : rowBase + 2 * rowsNum ≤ output) (beforeMask : maskBase + sites ≤ output)
    (room : Fits w (output + count)) (small : Fits w 32) (columnsFit : Fits w P.columns)
    (groupPos : 0 < P.group) :
    ∃ y, ExecWithin w projectCode (projectInitial P rowBase maskBase output count mem) y
        (32 * count + 2) ∧
      (∀ i : Fin count, y.mem (output + i.val) = (active (owner i)).toNat) ∧
      ∀ a, a < output ∨ output + count ≤ a → y.mem a = mem a := by
  refine OutputTape.loop_exec_framed (ticks := 12) project (params P rowBase maskBase) qi
    flagOut output count mem (fun i => (active (owner i)).toNat) ?_ room
  intro m i hm
  have rowLt : rowBase + 2 * rowAt P i.val < output := by have := rIndex i; omega
  have ownerLt := (Nat.add_lt_add_left (owner i).isLt maskBase).trans_le beforeMask
  exact project_lookup P m ((hm _ (.inl rowLt)).trans (rowsAt i))
    ((hm _ (.inl ownerLt)).trans (maskAt _))
    (room.of_le (rowLt.le.trans (Nat.le_add_right ..)))
    (room.of_le (ownerLt.le.trans (Nat.le_add_right ..))) small columnsFit
    (room.of_le (by omega)) groupPos

/-- One owner pair per old numbered position. The same pair serves both orientations. -/
def oldProjection (fieldsPerSite : ℕ) : Projection := ⟨fieldsPerSite, 1, 0⟩

/-- The original party column for a compact absorbed supply's own source record. -/
def absorbedPartyColumn (first : Bool) (c : Fin 4) : Fin 32 :=
  let e := NativeAdmission.supplyOrder (absorbedColumn first c)
  (PartyRecordOrder.column first).symm
    ⟨supplySrc e, .inr (.inr (.inr ⟨e, rfl, absorbedColumn_group first c⟩))⟩

/-- Four 5-bit indices in the existing, actual party-record column order. -/
def absorbedColumnsWord (first : Bool) : ℕ :=
  (if first then 4 else 8) + 32 * ((if first then 5 else 9) + 32 * (16 + 32 * 21))

/-- The two selected layouts use their correct compact-to-party column map. -/
theorem absorbedColumnsWord_read (first : Bool) (c : Fin 4) :
    (absorbedColumnsWord first >>> (c.val * 5)) % 32 = (absorbedPartyColumn first c).val := by
  cases first <;> fin_cases c <;> decide

/-- The absorbed query reads the exact source member of the existing 32-column owner rows. -/
def absorbedProjection (first : Bool) : Projection := ⟨4, 32, absorbedColumnsWord first⟩

theorem absorbedColumnsWord_le (first : Bool) : absorbedColumnsWord first ≤ 2 ^ 20 := by
  cases first <;> decide

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "D" => 2 ^ j
local notation "Nodes" => n * 2 ^ tagBits D
local notation "Sites" => Nodes * 2 ^ r
local notation "OldSites" => n * 2 ^ shrinkBits j r
local notation "OldCount" => OldSites * (D + D)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "OldVertex" => NumberedPosition n (shrinkBits j r)
local notation "ChildVertex" => NumberedPosition Nodes r

/-- Looking up a canonical party record really reads the absorbed supply's numbered owner. -/
theorem absorbedPartyOwner (i : Fin Motifs) (c : Fin 4) :
    step.partyRowOwner (finProdFinEquiv (i, absorbedPartyColumn step.layout c)) =
      positionNumber Nodes r (step.absorbedChoiceOwner (i, c)) := by
  let col := absorbedPartyColumn step.layout c
  let e := NativeAdmission.supplyOrder (absorbedColumn step.layout c)
  have label : PartyRecordOrder.column step.layout col =
      ⟨supplySrc e, .inr (.inr (.inr ⟨e, rfl, absorbedColumn_group step.layout c⟩))⟩ :=
    (PartyRecordOrder.column step.layout).apply_symm_apply _
  have row := (step.partyRow_word i col).2
  change step.partyRow (finProdFinEquiv (i, col)) = _ at row
  unfold partyRowOwner
  rw [row, label]
  rfl

private theorem old_row (q : OldVertex × (Fin D ⊕ Fin D)) :
    rowAt (oldProjection (D + D)) (halfChoiceNumber n j r q).val =
      (positionNumber n (shrinkBits j r) q.fst).val := by
  have h := (finSumFinEquiv q.snd).isLt
  have pos : 0 < D + D := by positivity
  rw [halfChoiceNumber_val]
  unfold rowAt oldProjection
  simp only [Nat.zero_shiftRight, Nat.zero_mod, Nat.add_zero, Nat.mul_one]
  rw [Nat.mul_comm ((positionNumber n (shrinkBits j r)) q.fst).val,
    Nat.mul_add_div pos, Nat.div_eq_of_lt h, Nat.add_zero]

private theorem abs_row (i : Fin Motifs) (c : Fin 4) :
    rowAt (absorbedProjection step.layout) (finProdFinEquiv (i, c)).val =
      (finProdFinEquiv (i, absorbedPartyColumn step.layout c)).val := by
  unfold rowAt absorbedProjection
  change (c.val + 4 * i.val) / 4 * 32 +
    (absorbedColumnsWord step.layout >>> (((c.val + 4 * i.val) % 4) * 5)) % 32 =
      (absorbedPartyColumn step.layout c).val + 32 * i.val
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt c.isLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt, absorbedColumnsWord_read]
  omega

variable (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop)
  [DecidablePred active]

/-- The stored suffix mask is indexed by the actual numbered child position. -/
def ChildMask (nodes lanes : ℕ) (eligible : NumberedPosition nodes lanes → Prop)
    [DecidablePred eligible] (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin (nodes * 2 ^ lanes),
    mem (base + i.val) = (decide (eligible ((positionNumber nodes lanes).symm i))).toNat

/-- The terminal initializer supplies the suffix mask at the selected numbered terminal site. -/
theorem terminal_exec {w base : ℕ} (v : ChildVertex) (mem : ℕ → ℕ)
    (one : Fits w 1) (room : Fits w (base + Sites)) :
    ∃ y, ExecWithin w seedCode (seedInitial ((positionNumber Nodes r) v).val base Sites mem) y
        (12 * Sites + 2) ∧
      ChildMask Nodes r (fun u => u = v) base y.mem ∧
      ∀ a, a < base ∨ base + Sites ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, cells, frame⟩ := seed_exec ((positionNumber Nodes r) v) mem one room
  refine ⟨y, run, ?_, frame⟩
  intro i
  rw [cells i]
  by_cases eq : (positionNumber Nodes r).symm i = v
  · have yes : i = positionNumber Nodes r v :=
      ((positionNumber Nodes r).apply_symm_apply i).symm.trans
        (congrArg (positionNumber Nodes r) eq)
    simp [yes]
  · have no : i ≠ positionNumber Nodes r v :=
      fun h => eq ((congrArg (positionNumber Nodes r).symm h).trans
        ((positionNumber Nodes r).symm_apply_apply v))
    simp [eq, no]

/-- Pull a suffix mask back to every old numbered vertex. This is the mask passed
to the preceding shrinking stage. -/
theorem parent_exec {w rowBase maskBase output : ℕ} (mem : ℕ → ℕ)
    (owners : ∀ u : Fin OldSites, mem (rowBase + 2 * u.val) = (step.ownerKey u).val)
    (mask : ChildMask Nodes r active maskBase mem)
    (rowsBefore : rowBase + 2 * OldSites ≤ output) (maskBefore : maskBase + Sites ≤ output)
    (room : Fits w (output + OldSites)) (small : Fits w 32) :
    ∃ y, ExecWithin w projectCode (projectInitial (oldProjection 1) rowBase maskBase
        output OldSites mem) y (32 * OldSites + 2) ∧
      (∀ u : Fin OldSites, y.mem (output + u.val) =
        (decide (active (step.place ((positionNumber n (shrinkBits j r)).symm u)))).toNat) ∧
      ∀ a, a < output ∨ output + OldSites ≤ a → y.mem a = mem a := by
  have row (i : Fin OldSites) : rowAt (oldProjection 1) i.val = i.val := by
    simp [rowAt, oldProjection]
  obtain ⟨y, run, proof, frame⟩ := project_exec (rowsNum := OldSites)
    (oldProjection 1) mem step.ownerKey
    (fun i => decide (active ((positionNumber Nodes r).symm i)))
    (fun i => by rw [row]; exact i.isLt)
    (fun i => by rw [row]; exact owners i)
    mask rowsBefore maskBefore room small (fits_zero w) (by decide)
  refine ⟨y, run, ?_, frame⟩
  intro i
  simpa only [ownerKey, Equiv.symm_apply_apply] using proof i

/-- Generate the ownership flags for the original oriented old half-wire width bank. -/
theorem oldFlags_exec {w rowBase maskBase output : ℕ} (mem : ℕ → ℕ)
    (owners : ∀ u : Fin OldSites, mem (rowBase + 2 * u.val) = (step.ownerKey u).val)
    (mask : ChildMask Nodes r active maskBase mem)
    (rowsBefore : rowBase + 2 * OldSites ≤ output) (maskBefore : maskBase + Sites ≤ output)
    (room : Fits w (output + OldCount)) (small : Fits w 32) :
    ∃ y, ExecWithin w projectCode (projectInitial (oldProjection (D + D)) rowBase maskBase
        output OldCount mem) y (32 * OldCount + 2) ∧
      (∀ i : Fin OldCount, y.mem (output + i.val) =
        (decide (active (step.place (Prod.fst ((halfChoiceNumber n j r).symm i))))).toNat) ∧
      ∀ a, a < output ∨ output + OldCount ≤ a → y.mem a = mem a := by
  let number (i : Fin OldCount) :=
    positionNumber n (shrinkBits j r) (Prod.fst ((halfChoiceNumber n j r).symm i))
  have row (i : Fin OldCount) : rowAt (oldProjection (D + D)) i.val = (number i).val := by
    obtain ⟨q, rfl⟩ := (halfChoiceNumber n j r).surjective i
    simp only [number, Equiv.symm_apply_apply]
    exact old_row q
  obtain ⟨y, run, proof, frame⟩ := project_exec (rowsNum := OldSites)
    (oldProjection (D + D)) mem
    (fun i => step.ownerKey (number i))
    (fun i => decide (active ((positionNumber Nodes r).symm i)))
    (fun i => by rw [row]; exact (number i).isLt)
    (fun i => by rw [row]; exact owners (number i))
    mask rowsBefore maskBefore room small (fits_zero w)
    (by unfold oldProjection; positivity)
  refine ⟨y, run, ?_, frame⟩
  intro i
  simpa only [ownerKey, number, Equiv.symm_apply_apply] using proof i

/-- Generate the absorbed ownership flags from the actual unsorted party-record owner rows. -/
theorem absorbedFlags_exec {w rowBase maskBase output : ℕ} (mem : ℕ → ℕ)
    (owners : ∀ u : Fin (Motifs * 32), mem (rowBase + 2 * u.val) = (step.partyRowOwner u).val)
    (mask : ChildMask Nodes r active maskBase mem)
    (rowsBefore : rowBase + 2 * (Motifs * 32) ≤ output)
    (maskBefore : maskBase + Sites ≤ output) (room : Fits w (output + Motifs * 4))
    (small : Fits w 32) (packed : Fits w (2 ^ 20)) :
    ∃ y, ExecWithin w projectCode (projectInitial (absorbedProjection step.layout) rowBase
        maskBase output (Motifs * 4) mem) y (32 * (Motifs * 4) + 2) ∧
      (∀ i : Fin (Motifs * 4), y.mem (output + i.val) =
        (decide (active (step.absorbedChoiceOwner (finProdFinEquiv.symm i)))).toNat) ∧
      ∀ a, a < output ∨ output + Motifs * 4 ≤ a → y.mem a = mem a := by
  let number (i : Fin (Motifs * 4)) : Fin (Motifs * 32) :=
    let q : Fin Motifs × Fin 4 := finProdFinEquiv.symm i
    finProdFinEquiv (q.fst, absorbedPartyColumn step.layout q.snd)
  have row (i : Fin (Motifs * 4)) :
      rowAt (absorbedProjection step.layout) i.val = (number i).val := by
    obtain ⟨⟨m,c⟩, rfl⟩ := finProdFinEquiv.surjective i
    simpa only [number, Equiv.symm_apply_apply] using abs_row step m c
  obtain ⟨y, run, proof, frame⟩ := project_exec (rowsNum := (Motifs * 32))
    (absorbedProjection step.layout) mem
    (fun i => step.partyRowOwner (number i))
    (fun i => decide (active ((positionNumber Nodes r).symm i)))
    (fun i => by rw [row]; exact (number i).isLt)
    (fun i => by rw [row]; exact owners (number i))
    mask rowsBefore maskBefore room small
    (packed.of_le (absorbedColumnsWord_le step.layout)) (by change 0 < 4; decide)
  refine ⟨y, run, ?_, frame⟩
  intro i
  have own : step.partyRowOwner (number i) =
      positionNumber Nodes r (step.absorbedChoiceOwner (finProdFinEquiv.symm i)) := by
    let q : Fin Motifs × Fin 4 := finProdFinEquiv.symm i
    exact absorbedPartyOwner step q.fst q.snd
  rw [proof i, own, Equiv.symm_apply_apply]


end NativePreparedOwnerMasks
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

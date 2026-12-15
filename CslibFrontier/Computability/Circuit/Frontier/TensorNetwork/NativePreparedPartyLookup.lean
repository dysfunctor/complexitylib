/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyWidths
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom

/-!
# Read the actual sorted party-record fields

Read a rank at its physical owner and recover its motif descriptor and fixed
column. The same words identify the party, operation kind and selected supply
width, including the identical width for an absorbed source field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace NativePreparedPartyLookup

open WordRAM SixPartyLayout Geometry PartyRecordOrder

/-- Bases of the four literal tables consulted by one sorted party record. -/
structure Tables where
  sorted : ℕ
  descriptors : ℕ
  supplyWidths : ℕ
  rom : ℕ

private abbrev owner : Fin 20 := 0
private abbrev perOwner : Fin 20 := 1
private abbrev rank : Fin 20 := 2
private abbrev sorted : Fin 20 := 3
private abbrev descriptors : Fin 20 := 4
private abbrev supplyWidths : Fin 20 := 5
private abbrev rom : Fin 20 := 6
private abbrev one : Fin 20 := 7
private abbrev four : Fin 20 := 8
private abbrev eight : Fin 20 := 9
private abbrev cols : Fin 20 := 10
private abbrev ptr : Fin 20 := 13

/-- Original motif descriptor row. -/
abbrev motif : Fin 20 := 11
/-- Fixed record column of that motif. -/
abbrev columnAt : Fin 20 := 12
/-- Physical role of the record's party. -/
abbrev role : Fin 20 := 14
/-- Party number in the native scalar-key order. -/
abbrev party : Fin 20 := 15
/-- Scalar, demand, incident supply or absorbed source field tag. -/
abbrev kindAt : Fin 20 := 16
/-- Selected supply column number. -/
abbrev supplyAt : Fin 20 := 17
/-- Address of this motif's actual demand descriptor. -/
abbrev demand : Fin 20 := 18
/-- Width read from the admitted supply column, used by both supply-record tags. -/
abbrev width : Fin 20 := 19

/-- The fixed lookup reads the same stable ordinal and ROM used by the row producer. -/
def code : Code .exact 20 := ram_exact[
  ptr ← owner * perOwner; ptr ← ptr + rank; ptr ← ptr + ptr; ptr ← ptr + one; ptr ← sorted + ptr;
  motif ← *ptr; columnAt ← motif % cols; motif ← motif / cols;
  demand ← motif * four; demand ← descriptors + demand;
  ptr ← columnAt * four; ptr ← rom + ptr; role ← *ptr;
  ptr ← ptr + one; party ← *ptr; ptr ← ptr + one; kindAt ← *ptr;
  ptr ← ptr + one; supplyAt ← *ptr;
  ptr ← motif * eight; ptr ← ptr + supplyAt; ptr ← supplyWidths + ptr; width ← *ptr]

/-- Public bases, owner ordinal and rank in its sorted record list. -/
@[expose] def initial (T : Tables) (owner count rank : ℕ) (mem : ℕ → ℕ) : Data 20 :=
  ⟨![owner, count, rank, T.sorted, T.descriptors, T.supplyWidths, T.rom, 1, 4, 8, 32,
    0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The four input intervals fit the same machine word size. -/
structure Room (w : ℕ) (T : Tables) (owners count motifs : ℕ) : Prop where
  sorted : Fits w (T.sorted + 2 * (owners * count))
  descriptors : Fits w (T.descriptors + 4 * motifs)
  widths : Fits w (T.supplyWidths + 8 * motifs)
  rom : Fits w (T.rom + 128)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Sites" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r

private theorem row_lt {m d : ℕ} (i : Fin m) (k : Fin d) : i.val * d + k.val < m * d := by
  rw [Nat.mul_comm, Nat.add_comm]
  exact (finProdFinEquiv (i, k)).isLt

/-- Read the physical fields for the exact party record at this sorted owner and rank. -/
theorem exec {w : ℕ} (T : Tables) (mem : ℕ → ℕ) (v : Fin Sites) (i : Fin (localPartyCount j))
    (sortedAt : mem (T.sorted + 2 * (v.val * localPartyCount j + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (table : PartyRecordOrder.NativeRom.Stored step.layout T.rom mem)
    (room : Room w T Sites (localPartyCount j) Motifs) :
    let raw := step.partySortedOrdinal v i
    let ⟨m, c⟩ := finProdFinEquiv.symm raw
    let e := words step.layout c 3
    ∃ y, ExecWithin w code (initial T v.val (localPartyCount j) i.val mem) y 23 ∧
      y.mem = mem ∧ y.regs motif = m.val ∧ y.regs columnAt = c.val ∧
      y.regs role = words step.layout c 0 ∧ y.regs party = words step.layout c 1 ∧
      y.regs kindAt = words step.layout c 2 ∧ y.regs supplyAt = e ∧
      y.regs demand = T.descriptors + m.val * 4 ∧
      y.regs width = mem (T.supplyWidths + (m.val * 8 + e)) := by
  intro raw
  let m := (finProdFinEquiv.symm raw).1
  let c := (finProdFinEquiv.symm raw).2
  have quo : raw.val / 32 = m.val := rfl
  have rem : raw.val % 32 = c.val := rfl
  let g := v.val * localPartyCount j + i.val
  let p := T.sorted + 2 * g + 1
  let r := T.rom + c.val * 4
  let e := words step.layout c 3
  have edgeLt : e < 8 := PartyRecordOrder.NativeRom.words_lt step.layout c 3
  have gLt : g < Sites * localPartyCount j := row_lt v i
  have rawAt : mem p = raw.val := sortedAt
  have sortedWord : T.sorted + (g + g + 1) = p := by dsimp [p]; omega
  have sFit : Fits w p := room.sorted.of_le (by dsimp [p]; omega)
  have gFit : Fits w g := sFit.of_le (by dsimp [p]; omega)
  have groupFit : Fits w (v.val * localPartyCount j) := gFit.of_le (Nat.le_add_right ..)
  have dFit : Fits w (g + g) := sFit.of_le (by dsimp [p]; omega)
  have dOneFit : Fits w (g + g + 1) := sFit.of_le (by dsimp [p]; omega)
  have descFit : Fits w (T.descriptors + m.val * 4) := room.descriptors.of_le
    (Nat.add_le_add_left ((Nat.mul_le_mul_right 4 m.isLt.le).trans_eq (Nat.mul_comm ..)) _)
  have descOff : Fits w (m.val * 4) := descFit.of_le (Nat.le_add_left ..)
  have motifFit : Fits w m.val := descOff.of_le (by omega)
  have rBound : r + 1 + 1 + 1 ≤ T.rom + 128 := by
    have := c.isLt
    dsimp [r]
    omega
  have rThree := room.rom.of_le rBound
  have rTwo : Fits w (r + 1 + 1) := rThree.of_le (by omega)
  have rOne : Fits w (r + 1) := rTwo.of_le (by omega)
  have rFit : Fits w r := rOne.of_le (Nat.le_add_right ..)
  have romOff : Fits w (c.val * 4) := rFit.of_le (Nat.le_add_left ..)
  have colFit : Fits w c.val := romOff.of_le (by omega)
  have vFits : Fits w (T.supplyWidths + (m.val * 8 + e)) := room.widths.of_le
    (Nat.add_le_add_left ((row_lt m ⟨e, edgeLt⟩).le.trans_eq (Nat.mul_comm ..)) _)
  have sOff : Fits w (m.val * 8 + e) := vFits.of_le (Nat.le_add_left ..)
  have mOff : Fits w (m.val * 8) := sOff.of_le (Nat.le_add_right ..)
  have row (k : Fin 4) : mem (r + k.val) = words step.layout c k := by
    simpa only [r, Nat.add_assoc] using table c k
  have r0 : mem r = words step.layout c 0 := row 0
  have r1 : mem (r + 1) = words step.layout c 1 := row 1
  have r2 : mem (r + 1 + 1) = words step.layout c 2 := row 2
  have r3 : mem (r + 1 + 1 + 1) = e := row 3
  dsimp only
  wram_exec [code, initial, Matrix.cons_val, owner, perOwner, rank, sorted, descriptors,
    supplyWidths, rom, one, four, eight, cols,
    groupFit, show v.val * localPartyCount j + i.val = g from rfl, gFit, dFit, dOneFit,
    sortedWord, sFit, rawAt, quo, rem, motifFit, colFit, descOff, descFit, romOff,
    show T.rom + c.val * 4 = r from rfl, rFit, rOne, rTwo, rThree, r0, r1, r2, r3,
    mOff, sOff, vFits]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- At either supply tag, the native lookup reads the exact prepared field width of its
typed record, from the selected admitted motif width tape. -/
theorem supply_exec {w : ℕ} (T : Tables) (mem : ℕ → ℕ) (v : Fin Sites) (i : Fin (localPartyCount j))
    (h : step.PreparedHidden N term ((positionNumber _ _).symm v))
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (sortedAt : mem (T.sorted + 2 * (v.val * localPartyCount j + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (table : PartyRecordOrder.NativeRom.Stored step.layout T.rom mem)
    (supplies : ∀ (m : Fin Motifs) (e : Supply),
      mem (T.supplyWidths + (m.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt m) e)
    (room : Room w T Sites (localPartyCount j) Motifs) :
    let site := (positionNumber _ _).symm v
    let order := step.allPreparedRecords v
    let key := step.orderedPartyRows v i
    let ix := order (.inr (.inr key))
    let fields := (step.preparedTerm N term S grid).sourceLayout site h bits order
    ∃ y, ExecWithin w code (initial T v.val (localPartyCount j) i.val mem) y 23 ∧
      y.mem = mem ∧
      (y.regs kindAt = 2 ∨ y.regs kindAt = 3 → y.regs width = fields.lengths ix) := by
  intro site order key ix fields
  let raw := step.partySortedOrdinal v i
  let m := (finProdFinEquiv.symm raw).1
  let c := (finProdFinEquiv.symm raw).2
  obtain ⟨y, run, bytes, _, _, _, _, kindEq, _, _, widthEq⟩ :=
    exec step T mem v i sortedAt table room
  change y.regs kindAt = words step.layout c 2 at kindEq
  change y.regs width = mem (T.supplyWidths + (m.val * 8 + words step.layout c 3)) at widthEq
  refine ⟨y, run, bytes, fun tags => ?_⟩
  have rawEq : finProdFinEquiv (m, c) = raw := finProdFinEquiv.apply_symm_apply raw
  have typed := (step.partyRow_word m c).2
  have eqWord := step.allPreparedRecords_partyWidth N term S grid bits v h i
  change fields.lengths ix = _ at eqWord
  change (let ⟨p, motif, key⟩ := step.partyRow raw
    fields.lengths ix = step.partyFieldWidth N term S grid motif p key) at eqWord
  rw [← rawEq, typed] at eqWord
  rcases colEq : PartyRecordOrder.column step.layout c with ⟨p, label⟩
  rw [colEq] at eqWord
  have tag : y.regs kindAt = PartyRecordOrder.kind label := by
    rw [kindEq, words, colEq]
    rfl
  have col : words step.layout c 3 = PartyRecordOrder.supply label := by
    rw [words, colEq]
    rfl
  rw [tag] at tags
  rw [widthEq, col, eqWord]
  rcases label with scalar | label
  · cases scalar
    rcases tags with no | no <;> contradiction
  · rcases label with demandLabel | label
    · cases demandLabel
      rcases tags with no | no
      · exact ((by decide : (1 : ℕ) ≠ 2) no).elim
      · exact ((by decide : (1 : ℕ) ≠ 3) no).elim
    · rcases label with e | e
      · exact supplies m e.val
      · exact supplies m e.val

end NativePreparedPartyLookup

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

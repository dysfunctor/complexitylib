/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyLookup
public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyRom

/-!
# Enumerate the selected party visits and dispatch their true source widths

The actual sorted owner row gives the original motif and party column.
The fixed pass selects the original AB/CD demand width, the admitted supply
width, or the empty field. It combines that width with the raw pointer of the
same original record, and writes its canonical ordinal in owner-local order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace NativePreparedPartyVisits

open WordRAM SixPartyLayout Geometry PartyRecordOrder

/-- The actual public role tables and raw source pointer bank by original record ordinal. -/
structure Tables where
  party : NativePreparedPartyLookup.Tables
  raw : ℕ

private abbrev cursor : Fin 27 := 0
private abbrev stop : Fin 27 := 1
private abbrev dest : Fin 27 := 2
private abbrev owner : Fin 27 := 3
private abbrev sorted : Fin 27 := 4
private abbrev descriptors : Fin 27 := 5
private abbrev supplies : Fin 27 := 6
private abbrev rom : Fin 27 := 7
private abbrev rawBase : Fin 27 := 8
private abbrev prefixSize : Fin 27 := 9
private abbrev zero : Fin 27 := 10
private abbrev one : Fin 27 := 11
private abbrev two : Fin 27 := 12
private abbrev three : Fin 27 := 13
private abbrev four : Fin 27 := 14
private abbrev eight : Fin 27 := 15
private abbrev cols : Fin 27 := 16
private abbrev ptr : Fin 27 := 17
private abbrev global : Fin 27 := 18
private abbrev motif : Fin 27 := 19
private abbrev col : Fin 27 := 20
private abbrev party : Fin 27 := 21
private abbrev kind : Fin 27 := 22
private abbrev supply : Fin 27 := 23
private abbrev source : Fin 27 := 24
private abbrev width : Fin 27 := 25
private abbrev key : Fin 27 := 26

private def fetch : Code .exact 27 := ram_exact[
  ptr ← owner * stop; ptr ← ptr + cursor; ptr ← ptr + ptr; ptr ← ptr + one;
  ptr ← sorted + ptr; global ← *ptr; motif ← global / cols; col ← global % cols;
  ptr ← col * four; ptr ← rom + ptr; ptr ← ptr + one; party ← *ptr;
  ptr ← ptr + one; kind ← *ptr; ptr ← ptr + one; supply ← *ptr;
  ptr ← rawBase + global; source ← *ptr]

private def abWidth : Code .exact 27 := ram_exact[
  ptr ← motif * four; ptr ← descriptors + ptr; ptr ← ptr + one; width ← *ptr]

private def cdWidth : Code .exact 27 := ram_exact[
  ptr ← motif * four; ptr ← descriptors + ptr; ptr ← ptr + three; width ← *ptr]

private def empty : Code .exact 27 := .op (.copy width zero)

private def demandWidth : Code .exact 27 :=
  .branch (.lt party two) abWidth (.branch (.lt party four) cdWidth empty)

private def supplyWidth : Code .exact 27 := ram_exact[
  ptr ← motif * eight; ptr ← ptr + supply; ptr ← supplies + ptr; width ← *ptr]

private def choose : Code .exact 27 :=
  .branch (.lt kind one) empty (.branch (.lt kind two) demandWidth supplyWidth)

private def save : Code .exact 27 := ram_exact[
  key ← prefixSize + cursor;
  *dest ← key; dest ← dest + one; *dest ← source; dest ← dest + one;
  *dest ← width; dest ← dest + one; cursor ← cursor + one]

private def visit : Code .exact 27 := .seq fetch (.seq choose save)

/-- Fixed party suffix pass on the actual sorted record list. -/
def code : Code .exact 27 := .loop (.lt cursor stop) visit

/-- The selected owner, complete suffix length, prefix length and physical bases. -/
@[expose] def initial (T : Tables) (site count prefixLength rowBase : ℕ) (mem : ℕ → ℕ) : Data 27 :=
  ⟨![0, count, rowBase, site, T.party.sorted, T.party.descriptors, T.party.supplyWidths,
    T.party.rom, T.raw, prefixLength, 0, 1, 2, 3, 4, 8, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private def Fixed (T : Tables) (site count prefixLength : ℕ) (x : Data 27) : Prop :=
  ∀ i : Fin 27, i.val = 1 ∨ 3 ≤ i.val ∧ i.val ≤ 16 →
    x.regs i = (initial T site count prefixLength 0 x.mem).regs i

/-- The source width chosen by the literal ROM and numbered tables. -/
def rawWidth (T : Tables) (mem : ℕ → ℕ) (motifId p tag field : ℕ) : ℕ :=
  if tag < 1 then 0 else if tag < 2 then
    if p < 2 then mem (T.party.descriptors + motifId * 4 + 1)
    else if p < 4 then mem (T.party.descriptors + motifId * 4 + 3)
    else 0
  else mem (T.party.supplyWidths + (motifId * 8 + field))

private theorem choose_exec {w : ℕ} (T : Tables) (x : Data 27)
    (m p tag field : ℕ) (motifAt : x.regs motif = m) (partyAt : x.regs party = p)
    (kindAt : x.regs kind = tag) (supplyAt : x.regs supply = field)
    {site count pfx : ℕ} (fixed : Fixed T site count pfx x)
    (dFit : Fits w (T.party.descriptors + m * 4 + 3))
    (sFit : Fits w (T.party.supplyWidths + (m * 8 + field))) :
    ∃ z, ExecWithin w choose x z 10 ∧
      z.regs width = rawWidth T x.mem m p tag field ∧ z.mem = x.mem := by
  have abPrev := dFit.of_le (show T.party.descriptors + m * 4 ≤ _ by omega)
  have abEnd := dFit.of_le (show T.party.descriptors + m * 4 + 1 ≤ _ by omega)
  have motif4 := abPrev.of_le (Nat.le_add_left ..)
  have supplyOffset := sFit.of_le (Nat.le_add_left ..)
  have motif8 := supplyOffset.of_le (Nat.le_add_right ..)
  unfold Fixed at fixed
  wram_exec [choose, empty, demandWidth, abWidth, cdWidth, supplyWidth, motifAt, partyAt,
    kindAt, supplyAt, fixed, initial, Matrix.cons_val, descriptors, supplies, zero, one, two,
    three, four, eight, abPrev, abEnd, motif4, supplyOffset, motif8, dFit, sFit]
  all_goals
    refine ⟨?_, rfl⟩
    simp only [rawWidth, *, ↓reduceIte]
    rfl

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Sites" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Count" => localPartyCount j
local notation "Prefix" =>
  (out + out) + (2 ^ (2 * 2 ^ j + 1) * 2 ^ j * (2 ^ j + 2 ^ j))

/-- The raw-pointer table uses the global selected party ordinal, before owner sorting. -/
def words (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) (i : Fin Count) : Fin 3 → ℕ :=
  let q := step.partySortedOrdinal v i
  let (m, c) := finProdFinEquiv.symm q
  let col := PartyRecordOrder.words step.layout c
  ![Prefix + i.val, mem (T.raw + q.val), rawWidth T mem m.val (col 1) (col 2) (col 3)]

/-- The placement, fixed ROM, admitted widths and raw pointer tables end before the visits. -/
structure Before (T : Tables) (n j r base : ℕ) : Prop where
  sorted : T.party.sorted + 2 * ((n * 2 ^ tagBits (2 ^ j) * 2 ^ r) * localPartyCount j) ≤ base
  descriptors : T.party.descriptors + 4 * (bundleCount n j r * (3 * quarter (2 ^ j))) ≤ base
  supplies : T.party.supplyWidths + 8 * (bundleCount n j r * (3 * quarter (2 ^ j))) ≤ base
  rom : T.party.rom + 128 ≤ base
  raw : T.raw + bundleCount n j r * (3 * quarter (2 ^ j)) * 32 ≤ base

private theorem ordinal_lt {n d : ℕ} (i : Fin n) (k : Fin d) :
    i.val * d + k.val < n * d := by
  rw [Nat.mul_comm, Nat.add_comm]
  exact (finProdFinEquiv (i, k)).isLt

/-- The second word of a sorted owner or party row lies inside the sorted table. -/
theorem sorted_entry_bounds {sites slots : ℕ} (base : ℕ) (v : Fin sites) (i : Fin slots) :
    let addr := base + 2 * (v.val * slots + i.val) + 1
    base ≤ addr ∧ addr < base + 2 * (sites * slots) := by
  have rank := ordinal_lt v i
  omega

private theorem field_lt {start rows stride limit k : ℕ}
    (h : start + stride * rows ≤ limit) (m : Fin rows) (hk : k < stride) :
    start + (m.val * stride + k) < limit := by
  rw [Nat.mul_comm] at h
  exact (Nat.add_lt_add_left (ordinal_lt m ⟨k, hk⟩) _).trans_le h

/-- The four descriptor fields precede every party visit write. -/
theorem Before.descriptor_lt {T : Tables} {base : ℕ} (h : Before T n j r base)
    (m : Fin Motifs) {k : ℕ} (hk : k < 4) :
    T.party.descriptors + m.val * 4 + k < base := by
  rw [Nat.add_assoc]
  exact field_lt h.descriptors m hk

/-- Each supply width is a cell of the immutable width table. -/
theorem Before.supply_lt {T : Tables} {base : ℕ} (h : Before T n j r base)
    (m : Fin Motifs) {k : ℕ} (hk : k < 8) :
    T.party.supplyWidths + (m.val * 8 + k) < base :=
  field_lt h.supplies m hk

private theorem visit_exec {w base dst : ℕ} (T : Tables) (v : Fin Sites) (i : Fin Count)
    (x : Data 27) (fixed : Fixed T v.val Count Prefix x)
    (idx : x.regs cursor = i.val) (addr : x.regs dest = dst)
    (sortedAt : x.mem (T.party.sorted + 2 * (v.val * Count + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (romAt : PartyRecordOrder.NativeRom.Stored step.layout T.party.rom x.mem)
    (before : Before T n j r base) (baseFit : Fits w base) (room : Fits w (dst + 3))
    (keyFit : Fits w (Prefix + i.val)) (nextFit : Fits w (i.val + 1)) :
    ∃ y, ExecWithin w visit x y 36 ∧ Fixed T v.val Count Prefix y ∧
      y.regs cursor = i.val + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst (words step T v x.mem i) := by
  let q := step.partySortedOrdinal v i
  let m := (finProdFinEquiv.symm q).1
  let c := (finProdFinEquiv.symm q).2
  have quo : q.val / 32 = m.val := rfl
  have rem : q.val % 32 = c.val := rfl
  let data := PartyRecordOrder.words step.layout c
  let rank := v.val * Count + i.val
  let ca := T.party.rom + c.val * 4
  have rankLt := ordinal_lt v i
  have qLt := q.isLt
  have cLt := c.isLt
  have arg (k : Fin 27) (hk : k.val = 1 ∨ 3 ≤ k.val ∧ k.val ≤ 16 := by decide) := fixed k hk
  have sortedEq : T.party.sorted + (rank + rank + 1) =
      T.party.sorted + 2 * (v.val * Count + i.val) + 1 := by dsimp [rank]; omega
  have sortedRead : x.mem (T.party.sorted + (rank + rank + 1)) = q.val := by
    rw [sortedEq]
    exact sortedAt
  have sortedRoom := before.sorted
  have romRoom := before.rom
  have rawRoom := before.raw
  have cap (k : ℕ) (hk : k ≤ base) := baseFit.of_le hk
  have readParty : x.mem (ca + 1) = data 1 := by
    simpa only [ca, data, Nat.add_assoc, show (1 : Fin 4).val = 1 from rfl] using romAt c 1
  have readKind : x.mem (ca + 1 + 1) = data 2 := by
    simpa only [ca, data, Nat.add_assoc, Nat.reduceAdd, show (2 : Fin 4).val = 2 from rfl]
      using romAt c 2
  have readSupply : x.mem (ca + 1 + 1 + 1) = data 3 := by
    simpa only [ca, data, Nat.add_assoc, Nat.reduceAdd, show (3 : Fin 4).val = 3 from rfl]
      using romAt c 3
  have fieldBound : data 3 < 8 := NativeRom.words_lt step.layout c 3
  obtain ⟨z, runFetch, mAt, pAt, tagAt, fAt, sourceAt, zMem⟩ : ∃ z,
      ExecWithin w fetch x z 18 ∧ z.regs motif = m.val ∧ z.regs party = data 1 ∧
      z.regs kind = data 2 ∧ z.regs supply = data 3 ∧
      z.regs source = x.mem (T.raw + q.val) ∧ z.mem = x.mem := by
    unfold Fixed at fixed
    wram_exec [fetch, fixed, initial, Matrix.cons_val, stop, owner, sorted, rom, rawBase,
      one, four, cols, idx, cap, sortedRead, quo, rem,
      show v.val * Count + i.val = rank from rfl, show T.party.rom + c.val * 4 = ca from rfl,
      readParty, readKind, readSupply]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have zKeep (k : Fin 27) (hk : k.val < 17) : z.regs k = x.regs k :=
    runFetch.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => k.val < 17) (by decide) k hk)
  have fixedZ : Fixed T v.val Count Prefix z :=
    fun k hk => (zKeep k (by omega)).trans (fixed k hk)
  have dFit := baseFit.of_le (before.descriptor_lt m (by decide : 3 < 4)).le
  have sFit := baseFit.of_le (before.supply_lt m fieldBound).le
  obtain ⟨u, runChoose, fieldAt, uMem⟩ := choose_exec T z m.val (data 1) (data 2) (data 3)
    mAt pAt tagAt fAt fixedZ dFit sFit
  have keepU (k : Fin 27) (hk : k.val < 17 ∨ k = source) : u.regs k = z.regs k :=
    runChoose.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => k.val < 17 ∨ k = source) (by decide) k hk)
  have preserved (k : Fin 27) (hk : k.val < 17) : u.regs k = x.regs k :=
    (keepU k (Or.inl hk)).trans (zKeep k hk)
  have dAt : u.regs dest = dst := (preserved dest (by decide)).trans addr
  have iAt : u.regs cursor = i.val := (preserved cursor (by decide)).trans idx
  have pfx : u.regs prefixSize = Prefix := (preserved prefixSize (by decide)).trans (arg prefixSize)
  have uOne : u.regs one = 1 := (preserved one (by decide)).trans (arg one)
  have ptrAt : u.regs source = x.mem (T.raw + q.val) := (keepU source (Or.inr rfl)).trans sourceAt
  have widthAt : u.regs width = rawWidth T x.mem m.val (data 1) (data 2) (data 3) := by
    rw [fieldAt, zMem]
  have memAt : u.mem = x.mem := uMem.trans zMem
  have fit1 := room.of_le (show dst + 1 ≤ dst + 3 by omega)
  have fit2 := room.of_le (show dst + 2 ≤ dst + 3 by omega)
  obtain ⟨y, runSave, next, output, cells⟩ : ∃ y, ExecWithin w save u y 8 ∧
      y.regs cursor = i.val + 1 ∧ y.regs dest = dst + 3 ∧
      y.mem = writeWords x.mem dst (words step T v x.mem i) := by
    wram_exec [save, dAt, iAt, pfx, uOne, ptrAt, widthAt, fit1, fit2, room, nextFit, keyFit]
    refine ⟨rfl, rfl, ?_⟩
    change writeWords u.mem dst (words step T v x.mem i) = _
    rw [memAt]
  refine ⟨y, runFetch.seq (runChoose.seq runSave), ?_, next, output, cells⟩
  intro k hk
  have safe := runSave.regs_eq (Code.preserves_of_preservesAllPred
    (P := fun k => k.val = 1 ∨ 3 ≤ k.val ∧ k.val ≤ 16) (by decide) k hk)
  exact safe.trans ((preserved k (by omega)).trans (arg k hk))

/-- The three selected values are unchanged as long as the input tables are preserved. -/
theorem words_frame {base : ℕ} (T : Tables) (v : Fin Sites) {mem next : ℕ → ℕ}
    (i : Fin Count) (before : Before T n j r base)
    (frame : ∀ a < base, next a = mem a) :
    words step T v next i = words step T v mem i := by
  let q := step.partySortedOrdinal v i
  let m := (finProdFinEquiv.symm q).1
  let c := (finProdFinEquiv.symm q).2
  let data := PartyRecordOrder.words step.layout c
  have rawRead := frame _ ((Nat.add_lt_add_left q.isLt _).trans_le before.raw)
  have ab := frame _ (before.descriptor_lt m (by decide : 1 < 4))
  have cd := frame _ (before.descriptor_lt m (by decide : 3 < 4))
  have field := frame _ (before.supply_lt m (NativeRom.words_lt step.layout c 3))
  change ![Prefix + i.val, next (T.raw + q.val),
    rawWidth T next m.val (data 1) (data 2) (data 3)] =
    ![Prefix + i.val, mem (T.raw + q.val), rawWidth T mem m.val (data 1) (data 2) (data 3)]
  rw [rawRead, rawWidth, rawWidth, ab, cd, field]

/-- The first party visit column is its actual typed canonical ordinal. -/
theorem words_ordinal (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ) (i : Fin Count) :
    words step T v mem i 0 =
      (step.allPreparedRecords v (.inr (.inr (step.orderedPartyRows v i)))).val := by
  exact (step.allPreparedRecords_party v i).symm

/-- Enumerate every actual local party row and write its three physical visit words. -/
theorem exec {w base : ℕ} (T : Tables) (v : Fin Sites) (mem : ℕ → ℕ)
    (sortedAt : ∀ i : Fin Count, mem (T.party.sorted + 2 * (v.val * Count + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (romAt : NativeRom.Stored step.layout T.party.rom mem)
    (before : Before T n j r base) (room : Fits w (base + 3 * Count))
    (ordinalFit : Fits w (Prefix + Count)) :
    ∃ y, ExecWithin w code (initial T v.val Count Prefix base mem) y (38 * Count + 2) ∧
      (∀ (i : Fin Count) (k : Fin 3),
        y.mem (base + 3 * i.val + k.val) = words step T v mem i k) ∧
      ∀ a, a < base ∨ base + 3 * Count ≤ a → y.mem a = mem a := by
  let x := initial T v.val Count Prefix base mem
  let state (z : Data 27) := Fixed T v.val Count Prefix z ∧
    z.regs dest = base + 3 * z.regs cursor
  have start : Fixed T v.val Count Prefix x := by
    intro k hk
    fin_cases k <;> first | rfl | simp at hk
  refine ExecWithin.loop_writeWords (ticks := 36) visit cursor stop x base mem
    (words step T v mem) state ⟨start, rfl⟩ rfl rfl (fun _ ok => ok.1 stop (by decide)) ?_
  intro z ok frame go
  obtain ⟨fixed, atDest⟩ := ok
  have baseFit := room.of_le (Nat.le_add_right ..)
  let i : Fin Count := ⟨z.regs cursor, go⟩
  let dst := base + 3 * i.val
  have ilt := i.isLt
  have sortedRead : z.mem (T.party.sorted + 2 * (v.val * Count + i.val) + 1) =
      (step.partySortedOrdinal v i).val :=
    (frame _ (.inl ((sorted_entry_bounds _ v i).2.trans_le before.sorted))).trans (sortedAt i)
  have romRead := romAt.congr_prefix before.rom (fun a ha => frame a (.inl ha))
  obtain ⟨y, run, fixed', yCursor, yDest, memory⟩ := visit_exec step T v i z fixed rfl atDest
    sortedRead romRead before baseFit (room.of_le (by omega))
    (ordinalFit.of_le (Nat.add_le_add_left ilt.le _)) (room.of_le (by omega))
  refine ⟨y, run, ⟨fixed', ?_⟩, yCursor, ?_⟩
  · change y.regs cursor = z.regs cursor + 1 at yCursor
    rw [yDest, yCursor, Nat.mul_succ, Nat.add_assoc]
  · rw [memory, words_frame step T v i before (fun a h => frame a (.inl h))]

end NativePreparedPartyVisits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

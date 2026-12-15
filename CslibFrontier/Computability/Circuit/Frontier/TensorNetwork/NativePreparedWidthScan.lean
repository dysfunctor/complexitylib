/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Native canonical widths from raw visits

Ordinary fields keep their raw width. At a demand, the public role table
selects the grid padding computed from the two actual motif descriptor widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedWidthScan

open WordRAM
open WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

/-- Three input tables for the width scan after native visit enumeration. -/
structure Tables where
  visits : ℕ
  sortedStart : ℕ
  rom : ℕ
  descriptors : ℕ

private abbrev index : Fin 25 := 0
private abbrev visits : Fin 25 := 1
private abbrev prefixSize : Fin 25 := 2
private abbrev sorted : Fin 25 := 3
private abbrev rom : Fin 25 := 4
private abbrev descBase : Fin 25 := 5
private abbrev power : Fin 25 := 6
private abbrev resolution : Fin 25 := 7
private abbrev one : Fin 25 := 8
private abbrev two : Fin 25 := 9
private abbrev three : Fin 25 := 10
private abbrev four : Fin 25 := 11
private abbrev columns : Fin 25 := 12
private abbrev width : Fin 25 := 13
private abbrev key : Fin 25 := 14
private abbrev motif : Fin 25 := 15
private abbrev column : Fin 25 := 16
private abbrev ptr : Fin 25 := 17
private abbrev party : Fin 25 := 18
private abbrev kind : Fin 25 := 19
private abbrev ab : Fin 25 := 20
private abbrev cd : Fin 25 := 21
private abbrev maximum : Fin 25 := 22
private abbrev span : Fin 25 := 23
private abbrev header : Fin 25 := 24

private def readRaw : Code .exact 25 := ram_exact[
  ptr ← index * three; ptr ← visits + ptr; ptr ← ptr + two; width ← *ptr]

private def readRole : Code .exact 25 := ram_exact[
  ptr ← index - prefixSize; ptr ← ptr + ptr; ptr ← sorted + ptr; key ← *ptr;
  motif ← key / columns; column ← key % columns;
  ptr ← column * four; ptr ← rom + ptr; ptr ← ptr + one; party ← *ptr;
  ptr ← ptr + one; kind ← *ptr]

private def pad : Code .exact 25 := ram_exact[
  ptr ← motif * four; ptr ← descBase + ptr; ptr ← ptr + one; ab ← *ptr;
  ptr ← ptr + two; cd ← *ptr;
  if ab < cd then [maximum ← cd] else [maximum ← ab];
  span ← power * resolution; header ← maximum / span; header ← header + one;
  header ← header * power; width ← width / header; width ← width + one;
  width ← header * width]

private def keep : Code .exact 25 := .op (.copy width width)

private def demand : Code .exact 25 :=
  .branch (.eq kind one) (.branch (.lt party four) pad keep) keep

private def scalar : Code .exact 25 :=
  .seq readRaw (.branch (.lt index prefixSize) keep (.seq readRole demand))

private def params (T : Tables) (pfx B N i : ℕ) : Fin 25 → ℕ :=
  ![i, T.visits, pfx, T.sortedStart, T.rom, T.descriptors, N, B, 1, 2, 3, 4, 32,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The fixed width writer emits one canonical word per visit. -/
def code : Code .exact 54 := OutputTape.loop scalar index width

/-- Only physical pointers, the selected dimensions and grid parameters initialize the banks. -/
def initial (T : Tables) (pfx B N base count : ℕ) (mem : ℕ → ℕ) : Data 54 :=
  OutputTape.initial (params T pfx B N 0) index base count mem

/-- Literal copy-major padded width for one live demand argument. -/
def padded (B N oldAB oldCD raw : ℕ) : ℕ :=
  let h := (max oldAB oldCD / (N * B) + 1) * N
  h * (raw / h + 1)

/-- Word-size requirements for the address calculations and the rounded width. -/
structure Room (w : ℕ) (T : Tables) (B N base count parties motifs : ℕ) : Prop where
  visits : Fits w (T.visits + 3 * count)
  sorted : Fits w (T.sortedStart + 2 * parties)
  rom : Fits w (T.rom + 128)
  descriptors : Fits w (T.descriptors + 4 * motifs)
  span : Fits w (N * B)
  write : Fits w (base + count)
  constants : Fits w 32

private theorem padded_le (B N a c raw : ℕ) :
    padded B N a c raw ≤ raw + (max a c + 1) * N := by
  let h := (max a c / (N * B) + 1) * N
  have hs : h ≤ (max a c + 1) * N :=
    Nat.mul_le_mul_right N (Nat.add_le_add_right (Nat.div_le_self ..) _)
  change h * (raw / h + 1) ≤ _
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h (raw / h)]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) hs

private theorem pad_exec {w B N a c raw m : ℕ} (T : Tables) (x : Data 25)
    (mAt : x.regs motif = m) (atDesc : x.regs descBase = T.descriptors)
    (abAt : x.mem (T.descriptors + m * 4 + 1) = a)
    (cdAt : x.mem (T.descriptors + m * 4 + 3) = c)
    (rawAt : x.regs width = raw) (pAt : x.regs power = N) (rAt : x.regs resolution = B)
    (hOne : x.regs one = 1) (hTwo : x.regs two = 2) (hFour : x.regs four = 4)
    (address : Fits w (T.descriptors + m * 4 + 3)) (den : Fits w (N * B))
    (space : Fits w (raw + (max a c + 1) * N)) (pPos : 0 < N) (bPos : 0 < B) :
    ∃ y, ExecWithin w pad x y 16 ∧ y.mem = x.mem ∧ y.regs width = padded B N a c raw := by
  let M := max a c
  let u := M / (N * B) + 1
  let h := u * N
  have rowFit := address.of_le (show T.descriptors + m * 4 ≤ _ by omega)
  have offset := rowFit.of_le (Nat.le_add_left ..)
  have abFit := address.of_le (show T.descriptors + m * 4 + 1 ≤ _ by omega)
  have cdAt' : x.mem (T.descriptors + m * 4 + 1 + 2) = c := by simpa only [Nat.add_assoc] using cdAt
  have cdFit : Fits w (T.descriptors + m * 4 + 1 + 2) := by simpa only [Nat.add_assoc] using address
  have denPos := Nat.mul_ne_zero pPos.ne' bPos.ne'
  have countBound : u ≤ M + 1 := Nat.add_le_add_right (Nat.div_le_self ..) _
  have countFit : Fits w u := space.of_le (countBound.trans
    ((Nat.le_mul_of_pos_right _ pPos).trans (Nat.le_add_left ..)))
  have quotFit : Fits w (M / (N * B)) := countFit.of_le (Nat.le_add_right ..)
  have headFit : Fits w h := space.of_le ((Nat.mul_le_mul_right N countBound).trans
    (Nat.le_add_left ..))
  have headPos : h ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) pPos.ne'
  have sizeFit : Fits w (h * (raw / h + 1)) := space.of_le (padded_le ..)
  have roundedFit : Fits w (raw / h + 1) :=
    sizeFit.of_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero headPos))
  have divFit : Fits w (raw / h) := roundedFit.of_le (Nat.le_add_right ..)
  apply WP.exists_execWithin
  by_cases ordered : a < c
  case' pos => have hm : c = M := (max_eq_right ordered.le).symm
  case' neg => have hm : a = M := (max_eq_left (Nat.le_of_not_gt ordered)).symm
  all_goals
    wram_exec [pad, mAt, atDesc, rawAt, pAt, rAt, hOne, hTwo, hFour, offset, rowFit, abAt,
      abFit, cdAt', cdFit, ordered, hm, den, denPos, quotFit, countFit, headFit, headPos,
      divFit, roundedFit, sizeFit]
    exact ⟨rfl, rfl⟩

private def rawAddress (T : Tables) (i : ℕ) : ℕ := T.visits + 3 * i + 2
private def sortedAddress (T : Tables) (pfx i : ℕ) : ℕ := T.sortedStart + 2 * (i - pfx)
private def romAddress (T : Tables) (q : ℕ) : ℕ := T.rom + (q % 32) * 4
private def descriptor (T : Tables) (q : ℕ) : ℕ := T.descriptors + (q / 32) * 4

/-- The scalar result in terms of the actual physical input tables. -/
def value (T : Tables) (pfx B N : ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let raw := mem (rawAddress T i)
  if i < pfx then raw else
    let q := mem (sortedAddress T pfx i)
    let role := romAddress T q
    let d := descriptor T q
    if mem (role + 2) = 1 ∧ mem (role + 1) < 4 then
      padded B N (mem (d + 1)) (mem (d + 3)) raw
    else raw

private theorem scalar_exec {w pfx B N base count parties motifs : ℕ} (T : Tables) (i : ℕ)
    (mem : ℕ → ℕ) (room : Room w T B N base count parties motifs)
    (hi : i < count) (countEq : count = pfx + parties) (pp : 0 < N) (bp : 0 < B)
    (keyLt : pfx ≤ i → mem (sortedAddress T pfx i) < motifs * 32)
    (sizeFit : pfx ≤ i →
      let q := mem (sortedAddress T pfx i)
      let d := descriptor T q
      Fits w (mem (rawAddress T i) + (max (mem (d + 1)) (mem (d + 3)) + 1) * N)) :
    ∃ y, ExecWithin w scalar ⟨Function.update (params T pfx B N 0) index i, mem⟩ y 36 ∧
      y.mem = mem ∧ y.regs width = value T pfx B N mem i := by
  let x : Data 25 := ⟨Function.update (params T pfx B N 0) index i, mem⟩
  let raw := mem (rawAddress T i)
  have atRead : Fits w (T.visits + 3 * i + 2) := room.visits.of_le (by omega)
  have fitRow : Fits w (T.visits + 3 * i) := atRead.of_le (by omega)
  have fitOffset : Fits w (i * 3) := fitRow.of_le (by omega)
  obtain ⟨u, read, memU, rawU⟩ : ∃ u, ExecWithin w readRaw x u 4 ∧
      u.mem = mem ∧ u.regs width = raw := by
    wram_exec [readRaw, x, params, Matrix.cons_val, index, visits, two, three, Function.update_self,
      Function.update_of_ne, fitOffset, Nat.mul_comm i 3, fitRow, atRead, rawAddress]
    exact ⟨rfl, rfl⟩
  have bankU (k : Fin 25) (hk : k.val < 13) : u.regs k = x.regs k :=
    read.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val < 13) (by decide) k hk)
  have idx : u.regs index = i := bankU index (by decide)
  have pre : u.regs prefixSize = pfx := bankU prefixSize (by decide)
  have guard : (Cond.lt index prefixSize).Holds u ↔ i < pfx := by
    change u.regs index < u.regs prefixSize ↔ _
    rw [idx, pre]
  by_cases early : i < pfx
  · have run : ExecWithin w keep u u 1 := ExecWithin.copy_self
    refine ⟨u, (read.seq (ExecWithin.branch_pos (guard.mpr early) run)).mono (by decide),
      memU, ?_⟩
    rw [rawU, value, ite_eq_left early]
  have later := Nat.le_of_not_gt early
  let q := mem (sortedAddress T pfx i)
  let ra := romAddress T q
  let rb := descriptor T q
  let m := q / 32
  let col := q % 32
  let role := mem (ra + 1)
  let tag := mem (ra + 2)
  have qBound : q < motifs * 32 := keyLt later
  have mBound : m < motifs := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2 qBound
  have colBound : col < 32 := Nat.mod_lt _ (by decide)
  have hs : Fits w (sortedAddress T pfx i) := room.sorted.of_le (by
    unfold sortedAddress
    omega)
  have hs0 : Fits w (2 * (i - pfx)) := hs.of_le (by unfold sortedAddress; omega)
  have hs1 : Fits w (i - pfx) := hs0.of_le (by omega)
  have hrom : Fits w (ra + 2) := room.rom.of_le (by
    unfold ra romAddress
    change q % 32 < 32 at colBound
    omega)
  have hrom1 : Fits w (ra + 1) := hrom.of_le (by omega)
  have hrom0 : Fits w ra := hrom.of_le (by omega)
  have hcol4 : Fits w (col * 4) := hrom0.of_le (by
    unfold ra romAddress col
    exact Nat.le_add_left ..)
  have hcol : Fits w col := room.constants.of_le colBound.le
  have hd : Fits w (rb + 3) := room.descriptors.of_le (by
    unfold rb descriptor
    change _ / 32 < _ at mBound
    omega)
  have hm : Fits w m := hd.of_le (by unfold rb descriptor m; omega)
  have atSort : u.mem (T.sortedStart + (i - pfx + (i - pfx))) = q := by
    rw [memU, ← two_mul]
    rfl
  have pRead : u.mem (ra + 1) = role := by rw [memU]
  have kRead : u.mem (ra + 1 + 1) = tag := by rw [memU]
  have hs' : Fits w (T.sortedStart + (i - pfx + (i - pfx))) := by rwa [← two_mul]
  have hs0' : Fits w (i - pfx + (i - pfx)) := by rwa [← two_mul]
  have hr' : Fits w (T.rom + q % 32 * 4 + 1 + 1) := hrom
  have so : u.regs sorted = T.sortedStart := bankU sorted (by decide)
  have ro : u.regs rom = T.rom := bankU rom (by decide)
  have c32 : u.regs columns = 32 := bankU columns (by decide)
  have o : u.regs one = 1 := bankU one (by decide)
  have fo : u.regs four = 4 := bankU four (by decide)
  obtain ⟨z, fetch, memZ, atMotif, atParty, atKind⟩ : ∃ z,
      ExecWithin w readRole u z 12 ∧ z.mem = mem ∧ z.regs motif = m ∧
      z.regs party = role ∧ z.regs kind = tag := by
    wram_exec [readRole, idx, pre, hs1, hs0', so, hs', atSort, c32, hm, hcol, fo, hcol4, ro,
      hrom0, ra, romAddress, o, hrom1, pRead, hr', kRead, m, col, memU]
    exact ⟨memU, rfl, rfl, rfl⟩
  have bankZ (k : Fin 25) (hk : k.val < 14) : z.regs k = u.regs k :=
    fetch.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val < 14) (by decide) k hk)
  have zRaw : z.regs width = raw := (bankZ width (by decide)).trans rawU
  have zOne : z.regs one = 1 := (bankZ one (by decide)).trans o
  have zFour : z.regs four = 4 := (bankZ four (by decide)).trans fo
  have finish (y : Data 25) (run : ExecWithin w demand z y 18) :
      ExecWithin w scalar x y 36 :=
    (read.seq (ExecWithin.branch_neg (mt guard.mp early) (fetch.seq run))).mono (by decide)
  have tg : (Cond.eq kind one).Holds z ↔ tag = 1 := by
    change z.regs kind = z.regs one ↔ _
    rw [atKind, zOne]
  have pg : (Cond.lt party four).Holds z ↔ role < 4 := by
    change z.regs party < z.regs four ↔ _
    rw [atParty, zFour]
  by_cases selected : tag = 1 ∧ role < 4
  · have fixed (k : Fin 25) (hk : k.val < 13) : z.regs k = x.regs k :=
      (bankZ k (by omega)).trans (bankU k hk)
    obtain ⟨y, run, ym, yv⟩ := pad_exec T z atMotif (fixed descBase (by decide))
      (congrFun memZ (rb + 1)) (congrFun memZ (rb + 3)) zRaw
      (fixed power (by decide)) (fixed resolution (by decide)) zOne
      (fixed two (by decide)) zFour hd room.span (sizeFit later) pp bp
    refine ⟨y, finish y (ExecWithin.branch_pos (tg.mpr selected.1)
        (ExecWithin.branch_pos (pg.mpr selected.2) run)),
      ym.trans memZ, yv.trans ?_⟩
    rw [value, ite_eq_right early, ite_eq_left selected]
    rfl
  have stay : ExecWithin w keep z z 1 := ExecWithin.copy_self
  have final : ExecWithin w demand z z 18 := by
    by_cases tagged : tag = 1
    · have long := mt pg.mp (fun short => selected ⟨tagged, short⟩)
      exact (ExecWithin.branch_pos (neg := keep) (tg.mpr tagged)
        (ExecWithin.branch_neg (pos := pad) long stay)).mono (by decide)
    exact (ExecWithin.branch_neg (pos := .branch (.lt party four) pad keep)
      (mt tg.mp tagged) stay).mono (by decide)
  exact ⟨z, finish z final, memZ,
    zRaw.trans (by rw [value, ite_eq_right early, ite_eq_right selected])⟩

/-- The four input spans remain available throughout the output-width write. -/
structure Apart (T : Tables) (base count parties motifs : ℕ) : Prop where
  visits : T.visits + 3 * count ≤ base ∨ base + count ≤ T.visits
  sorted : T.sortedStart + 2 * parties ≤ base ∨ base + count ≤ T.sortedStart
  rom : T.rom + 128 ≤ base ∨ base + count ≤ T.rom
  descriptors : T.descriptors + 4 * motifs ≤ base ∨ base + count ≤ T.descriptors

/-- All sorted original record identifiers refer to one of the actual motif descriptors. -/
def KeysFit (T : Tables) (parties motifs : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < parties, mem (T.sortedStart + 2 * i) < motifs * 32

/-- A uniform arithmetic bound on the actual raw-width and grid-padding query. -/
def GridFits (w : ℕ) (T : Tables) (pfx N parties : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < parties, let q := mem (T.sortedStart + 2 * i)
    let d := descriptor T q
    Fits w (mem (rawAddress T (pfx + i)) + (max (mem (d + 1)) (mem (d + 3)) + 1) * N)

/-- Read the visit tape and actual party metadata, and fill every width word in linear time. -/
theorem exec {w pfx B N base parties motifs : ℕ} (T : Tables) (mem : ℕ → ℕ)
    (room : Room w T B N base (pfx + parties) parties motifs)
    (apart : Apart T base (pfx + parties) parties motifs)
    (pp : 0 < N) (bp : 0 < B) (keys : KeysFit T parties motifs mem)
    (grid : GridFits w T pfx N parties mem) :
    ∃ y, ExecWithin w code (initial T pfx B N base (pfx + parties) mem) y
        (67 * (pfx + parties) + 2) ∧
      (∀ i < pfx + parties, y.mem (base + i) = value T pfx B N mem i) ∧
      ∀ a, a < base ∨ base + (pfx + parties) ≤ a → y.mem a = mem a := by
  obtain ⟨y, run, data, frame⟩ := OutputTape.loop_exec_framed (ticks := 36) scalar
    (params T pfx B N 0) index width base (pfx + parties) mem
    (fun i => value T pfx B N mem i.val) (by
      intro m j outside
      let i := j.val
      have hi : i < pfx + parties := j.isLt
      have raw : m (rawAddress T i) = mem (rawAddress T i) := outside _ (by
        have := apart.visits
        unfold rawAddress
        omega)
      have atSorted (h : pfx ≤ i) :
          m (sortedAddress T pfx i) = mem (sortedAddress T pfx i) := outside _ (by
        have := apart.sorted
        unfold sortedAddress
        omega)
      have qBound (h : pfx ≤ i) : m (sortedAddress T pfx i) < motifs * 32 := by
        rw [atSorted h]
        exact keys (i - pfx) (by omega)
      have des (h : pfx ≤ i) (k : ℕ) (hk : k ≤ 3) :
          m (descriptor T (m (sortedAddress T pfx i)) + k) =
            mem (descriptor T (mem (sortedAddress T pfx i)) + k) := by
        have qb := qBound h
        have dm := (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2 qb
        rw [atSorted h] at dm ⊢
        apply outside
        have := apart.descriptors
        unfold descriptor
        omega
      have romRead (h : pfx ≤ i) (k : ℕ) (hk : k ≤ 3) :
          m (romAddress T (m (sortedAddress T pfx i)) + k) =
            mem (romAddress T (mem (sortedAddress T pfx i)) + k) := by
        rw [atSorted h]
        apply outside
        have := apart.rom
        have := Nat.mod_lt (mem (sortedAddress T pfx i)) (by decide : 0 < 32)
        unfold romAddress
        omega
      have gFits (h : pfx ≤ i) :
          let q := m (sortedAddress T pfx i)
          let d := descriptor T q
          Fits w (m (rawAddress T i) + (max (m (d + 1)) (m (d + 3)) + 1) * N) := by
        dsimp only
        rw [raw, des h 1 (by decide), des h 3 (by decide)]
        have e : pfx + (i - pfx) = i := Nat.add_sub_of_le h
        simpa only [e, sortedAddress] using grid (i - pfx) (by omega)
      obtain ⟨y, run, preserved, out⟩ := scalar_exec T i m room hi rfl pp bp qBound gFits
      refine ⟨y, run, preserved, out.trans ?_⟩
      unfold value
      split
      · exact raw
      · rename_i later
        have h := Nat.le_of_not_gt later
        dsimp only
        rw [raw, romRead h 1 (by decide), romRead h 2 (by decide), des h 1 (by decide),
          des h 3 (by decide)]) room.write
  exact ⟨y, run, fun i hi => data ⟨i, hi⟩, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedWidthScan

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnerQuery
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Reading a selected shrinking owner from allocated graph tables

For each old vertex index the placement scan reads its base color and offset,
and the target base and lane displacement at its extracted slot. The two-word
output is the exact placement record used by the stable preimage sort.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open Algorithms.WordRAM WordRAM WordRAM.Realization DataStructure

/-- Bases of the four input arrays. Entries in the two arc arrays are indexed in
base-major order with one record per outgoing slot. -/
structure Tables where
  colors : ℕ
  offsets : ℕ
  targets : ℕ
  shifts : ℕ

namespace Tables

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)

/-- The input arrays occupy memory below the given limit. -/
structure Allocated (T : Tables) (n d limit : ℕ) : Prop where
  colors : T.colors + n ≤ limit
  offsets : T.offsets + n ≤ limit
  targets : T.targets + n * d ≤ limit
  shifts : T.shifts + n * d ≤ limit

/-- Increasing the memory limit preserves all four allocation bounds. -/
theorem Allocated.mono {T : Tables} {n d lo hi : ℕ} (h : T.Allocated n d lo)
    (le : lo ≤ hi) : T.Allocated n d hi :=
  ⟨h.colors.trans le, h.offsets.trans le, h.targets.trans le, h.shifts.trans le⟩

/-- Physical contents of the four input arrays for the selected shrinking layout. -/
structure Holds (mem : ℕ → ℕ) : Prop where
  color (x : Fin n) : mem (T.colors + x.val) = (step.geometry.color x).val
  offset (x : Fin n) : mem (T.offsets + x.val) = (tagNumbers _ (step.geometry.offset x)).val
  target (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.targets + (x.val * 2 ^ j + i.val)) = (A.base (x, i)).1.val
  shift (x : Fin n) (i : Fin (2 ^ j)) :
    mem (T.shifts + (x.val * 2 ^ j + i.val)) = (BitString.equivFin _ (A.shift (x, i))).val

/-- Read one owner key using four table accesses; the per-lane inputs are obtained
by decoding the old vertex number. -/
def readKey (j r : ℕ) (first : Bool) (i : ℕ) : Memory.Prog ℕ := do
  let span := 2 ^ shrinkBits j r
  let x := i / span
  let lane := i % span
  let arc := x * 2 ^ j + ShrinkVertexStep.slotKey j lane
  let color ← Memory.read (T.colors + x)
  let offset ← Memory.read (T.offsets + x)
  let target ← Memory.read (T.targets + arc)
  let shift ← Memory.read (T.shifts + arc)
  pure (ShrinkVertexStep.ownerWord j r first x lane color offset target shift)

private theorem arc_lt (x : Fin n) (i : Fin (2 ^ j)) : x.val * 2 ^ j + i.val < n * 2 ^ j :=
  calc
    _ < (x.val + 1) * 2 ^ j := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ x.isLt

/-- Allocated tables yield the selected owner's number in four memory operations,
preserving the whole memory. -/
theorem readKey_spec {w : ℕ} {s : Memory.State} (alloc : T.Allocated n (2 ^ j) s.frontier)
    (tables : T.Holds step s.mem) (u : Fin (n * 2 ^ shrinkBits j r)) :
    Memory.FramedTriple w s (T.readKey j r step.layout u.val) 4 ∅
      (fun key t => key = (step.ownerKey u).val ∧ t = s) := by
  obtain ⟨⟨x, b⟩, rfl⟩ := (positionNumber _ _).surjective u
  let lane := (BitString.equivFin _ b).val
  let slot : Fin (2 ^ j) := ⟨ShrinkVertexStep.slotKey j lane, Nat.mod_lt _ (by positivity)⟩
  have hi := arc_lt x slot
  have hx : (positionNumber _ _ (x, b)).val / 2 ^ shrinkBits j r = x.val :=
    congrArg Fin.val (congrArg Prod.fst ((positionNumber _ _).symm_apply_apply (x, b)))
  have hg : (positionNumber _ _ (x, b)).val % 2 ^ shrinkBits j r = lane := by
    have h := congrArg Prod.snd ((positionNumber _ _).symm_apply_apply (x, b))
    exact congrArg Fin.val ((BitString.equivFin _).symm_apply_eq.mp h)
  dsimp only [readKey]
  rw [hx, hg]
  apply Memory.FramedTriple.read_bind (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.colors)
  apply Memory.FramedTriple.read_bind (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.offsets)
  apply Memory.FramedTriple.read_bind (lt_of_lt_of_le (Nat.add_lt_add_left hi _) alloc.targets)
  apply Memory.FramedTriple.read_bind (lt_of_lt_of_le (Nat.add_lt_add_left hi _) alloc.shifts)
  apply Memory.FramedTriple.pure
  refine ⟨?_, rfl⟩
  rw [tables.color, tables.offset, tables.target x slot, tables.shift x slot]
  exact (step.ownerKey_eq_word x b).symm

/-- The four tables survive any changes at or beyond their allocation limit. -/
theorem holds_of_agree {limit : ℕ} {mem mem' : ℕ → ℕ}
    (alloc : T.Allocated n (2 ^ j) limit) (tables : T.Holds step mem)
    (agree : ∀ a < limit, mem' a = mem a) : T.Holds step mem' := by
  constructor
  · intro x
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.colors)).trans
      (tables.color x)
  · intro x
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) alloc.offsets)).trans
      (tables.offset x)
  · intro x i
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left (arc_lt x i) _) alloc.targets)).trans
      (tables.target x i)
  · intro x i
    exact (agree _ (lt_of_lt_of_le (Nat.add_lt_add_left (arc_lt x i) _) alloc.shifts)).trans
      (tables.shift x i)

/-- Scan one source into the next destination/source record. -/
def emit (j r : ℕ) (first : Bool) (base i : ℕ) : Memory.Prog ℕ := do
  let key ← T.readKey j r first i
  Memory.write (base + 2 * i) key
  Memory.write (base + 2 * i + 1) i
  pure (i + 1)

/-- Fill the placement records in increasing order of the source number. -/
def writeRows (j r : ℕ) (first : Bool) (base count : ℕ) : Memory.Prog ℕ :=
  Realization.iterate (fun p : Unit × ℕ => T.emit j r first base p.2) () count 0

/-- Four input reads and two output writes per source fill the counting sort's input
from the physical tables. All previous allocations outside the output interval are framed. -/
theorem writeRows_spec {base w : ℕ} {s : Memory.State} (alloc : T.Allocated n (2 ^ j) base)
    (tables : T.Holds step s.mem) (space : base + 2 * (n * 2 ^ shrinkBits j r) ≤ s.frontier)
    (srcFits : Fits w (n * 2 ^ shrinkBits j r))
    (dstFits : Fits w (n * 2 ^ tagBits (2 ^ j) * 2 ^ r)) :
    let count := n * 2 ^ shrinkBits j r
    Memory.FramedTriple w s (T.writeRows j r step.layout base count) (6 * count)
      (Set.Ico base (base + 2 * count)) fun _ t =>
        t.frontier = s.frontier ∧ HoldsRecords 2 base (rows step.ownerKey) t.mem := by
  let count := n * 2 ^ shrinkBits j r
  let region := Set.Ico base (base + 2 * count)
  let inv (k a : ℕ) (t : Memory.State) := a = k ∧ t.frontier = s.frontier ∧
    ∀ i : Fin count, i.val < k → t.mem (base + 2 * i.val) = (step.ownerKey i).val ∧
      t.mem (base + 2 * i.val + 1) = i.val
  apply (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (S := region)
    (body := fun p : Unit × ℕ => T.emit j r step.layout base p.2) (d := ()) inv
    (show inv 0 0 s from ⟨rfl, rfl, fun _ h => by omega⟩) ?_ ?_).2
  · rintro k hk a t ⟨rfl, hf, prev⟩ frame
    have hb : base ≤ s.frontier := by omega
    have bounds : T.Allocated n (2 ^ j) t.frontier := by
      rw [hf]
      exact alloc.mono hb
    have ht := T.holds_of_agree step alloc tables (mem' := t.mem) fun addr ha =>
      frame.mem_eq_of_not_mem (lt_of_lt_of_le ha hb) (fun h => (Nat.not_le_of_lt ha) h.1)
    let u : Fin count := ⟨a, hk⟩
    refine ⟨trivial, Memory.FramedTriple.bind_same (c₁ := 4) (c₂ := 2) ?_⟩
    apply ((T.readKey_spec step bounds ht u).frame_mono (Set.empty_subset region)).mono le_rfl
    rintro _ t' ⟨rfl, ht'⟩
    subst t'
    have hcap : base + 2 * count ≤ t.frontier := hf ▸ space
    apply Memory.FramedTriple.write_bind_of_mem (by omega)
      (lt_trans (step.ownerKey u).isLt dstFits) (show _ ∈ region from ⟨by omega, by omega⟩)
    apply Memory.FramedTriple.write_bind_of_mem (by change _ < t.frontier; omega)
      (lt_trans hk srcFits) (show _ ∈ region from ⟨by omega, by omega⟩)
    apply Memory.FramedTriple.pure
    refine ⟨rfl, hf, fun i hi => ?_⟩
    by_cases eq : i.val = a
    · have e : i = u := Fin.ext eq
      subst i
      simp [u, Function.update_of_ne]
    · have h := prev i (by omega)
      dsimp only
      simpa only [Function.update_of_ne (show base + 2 * i.val ≠ base + 2 * a + 1 by omega),
        Function.update_of_ne (show base + 2 * i.val ≠ base + 2 * a by omega),
        Function.update_of_ne (show base + 2 * i.val + 1 ≠ base + 2 * a + 1 by omega),
        Function.update_of_ne (show base + 2 * i.val + 1 ≠ base + 2 * a by omega)] using h
  · rintro _ t ⟨_, hf, stored⟩ _
    refine ⟨hf, fun i hi col => ?_⟩
    have h : i < count := by simpa [rows, count] using hi
    have hv := stored ⟨i, h⟩ h
    have lookup : (rows step.ownerKey)[i] = row step.ownerKey ⟨i, h⟩ := by
      have hf : i < (List.finRange count).length := by simpa using h
      exact (List.getElem_map (row step.ownerKey) (l := List.finRange count) (h := hi)).trans
        (congrArg (row step.ownerKey) (List.getElem_finRange hf))
    rw [lookup]
    fin_cases col
    · exact hv.1
    · exact hv.2

/-- Allocate the source records, fill them from the graph, and group them by owner. -/
def build (j r : ℕ) (first : Bool) (src dst : ℕ) : Memory.Prog Block := do
  let base ← Memory.allocDirty (2 * src)
  let _ ← T.writeRows j r first base src
  countingSortProg ⟨dst, src, 2, 0, base⟩

/-- Starting with only the four allocated graph arrays, return the contiguous lists
of physical sources at each destination. All old cells are preserved. -/
theorem build_spec {w : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (alloc : T.Allocated n (2 ^ j) s.frontier) (tables : T.Holds step s.mem)
    (fits : Fits w (s.frontier + 2 * (n * 2 ^ shrinkBits j r) +
      (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r + 2 * (n * 2 ^ shrinkBits j r))) :
    let src := n * 2 ^ shrinkBits j r
    let dst := (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
    let q := 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
    Memory.FramedTriple w s (T.build j r step.layout src dst) (16 * src + 3 * dst + 3) ∅
      fun table t => table.base = s.frontier + 2 * src + dst ∧ table.Allocated t ∧
        t.frontier = s.frontier + 2 * src + dst + 2 * src ∧ Memory.WellFormed w t ∧
        ∀ (v : Fin dst) (k : Fin q), t.mem (table.base + 2 * (v.val * q + k.val) + 1) =
          (positionNumber _ _ (step.sourceNumber v k).val).val := by
  let src := n * 2 ^ shrinkBits j r
  let dst := (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
  let start : Memory.State := ⟨s.mem, s.frontier + 2 * src⟩
  let region := Set.Ico s.frontier (s.frontier + 2 * src)
  change Fits w (s.frontier + 2 * src + dst + 2 * src) at fits
  have hfit : Fits w (s.frontier + 2 * src) := lt_of_le_of_lt (by omega) fits
  have hstart : Memory.WellFormed w start := ⟨hfit, hwf.mem_fits⟩
  have emitRows := (T.writeRows_spec step (s := start) alloc tables le_rfl
    (lt_of_le_of_lt (show src ≤ s.frontier + 2 * src by omega) hfit)
    (lt_of_le_of_lt (show dst ≤ s.frontier + 2 * src + dst + 2 * src by omega) fits)).wellFormed
      hstart
  unfold build
  apply Memory.Triple.mono (c := (6 * src + (10 * src + 3 * dst + 2)) + 1)
    (Q := fun table t => Memory.Modifies region s t ∧ _) ?_ (by omega)
  · rintro table t ⟨frame, post⟩
    exact ⟨⟨frame.1, fun a ha _ => frame.mem_eq_of_not_mem ha (fun h => (Nat.not_le_of_lt ha)
      h.1)⟩, post⟩
  · apply Memory.FramedTriple.allocDirty_bind hfit
    apply Memory.FramedTriple.bind_same (c₁ := 6 * src) (c₂ := 10 * src + 3 * dst + 2)
    apply emitRows.mono le_rfl
    rintro _ t ⟨⟨hf, stored⟩, ht⟩
    have hfront : t.frontier = s.frontier + 2 * src := hf
    have hsort := step.placementTable_spec ht stored (le_of_eq hfront.symm) (hfront ▸ fits)
    exact (hsort.frame_mono (Set.empty_subset region)).mono le_rfl fun table u post => by
      simpa only [hfront] using post

end Tables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

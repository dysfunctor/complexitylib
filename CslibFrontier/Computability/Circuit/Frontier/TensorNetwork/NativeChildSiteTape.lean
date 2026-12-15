/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSourceRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSparseGather
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildHalfSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildVisits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedAbsorbedProjection
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords

/-!
# Produce the complete child input tape for one numbered site

Each site's oriented half-edge sources are independent of its neighbors' sources.
Absolute edge offsets and the routed incidences determine the only copied fields.
The off-incidence words in the site's tape are zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeChildSiteTape

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable
open NativePreparedAbsorbedProjection TerminalRecordGather

variable {K : Type} {n d r : ℕ} {B : Level n d r} (M : B.Network K)
  (v : NumberedPosition n r)

local notation "Arcs" => n * d * 2 ^ r
local notation "HalfCount" => d + d

/-- The canonical child tape has one field per actual numbered departing arc. -/
@[expose] def tape : FieldTape (Arc n d r) Arcs :=
  ⟨arcNumber n d r, M.width⟩

/-- Recover the actual edge of an outgoing or incoming slot of this site. -/
def incidence (B : Level n d r) (u : NumberedPosition n r) (i : Fin HalfCount) : Arc n d r :=
  B.halfArc u (finSumFinEquiv.symm i)

private theorem halfArc_injective : Function.Injective (B.halfArc v) := by
  rintro (left | left) (right | right) eq
  · exact congrArg Sum.inl (congrArg (fun e : Arc n d r => Prod.snd e.fst) eq)
  · have atRight : B.route ((v.fst, left), v.snd) = ((v.fst, right), v.snd) := by
      change ((v.fst, left), v.snd) = B.route.symm ((v.fst, right), v.snd) at eq
      rw [eq, Equiv.apply_symm_apply]
    exact False.elim (B.loopless (v.fst, left)
      (congrArg (fun e : Arc n d r => Prod.fst e.fst) atRight))
  · have atLeft : B.route ((v.fst, right), v.snd) = ((v.fst, left), v.snd) := by
      change B.route.symm ((v.fst, left), v.snd) = ((v.fst, right), v.snd) at eq
      rw [← eq, Equiv.apply_symm_apply]
    exact False.elim (B.loopless (v.fst, right)
      (congrArg (fun e : Arc n d r => Prod.fst e.fst) atLeft))
  · have darts : ((v.fst, left), v.snd) = ((v.fst, right), v.snd) :=
      B.route.symm.injective eq
    exact congrArg Sum.inr (congrArg (fun e : Arc n d r => Prod.snd e.fst) darts)

/-- No two local half-ports share a child tape interval in a loopless level. -/
theorem incidence_injective : Function.Injective (incidence B v) :=
  (halfArc_injective v).comp finSumFinEquiv.symm.injective

/-- An arc absent from the local half-port list has neither endpoint at the site. -/
theorem nonincident_endpoints (B : Level n d r) (v : NumberedPosition n r)
    (a : Arc n d r) (off : ∀ i : Fin HalfCount, incidence B v i ≠ a) :
    site a ≠ v ∧ site (B.route a) ≠ v := by
  constructor
  · intro eq
    subst v
    obtain ⟨⟨x, k⟩, g⟩ := a
    apply off (finSumFinEquiv (.inl k))
    rw [incidence, Equiv.symm_apply_apply]
    rfl
  · intro eq
    subst v
    let arrived := B.route a
    apply off (finSumFinEquiv (.inr (Prod.snd arrived.fst)))
    rw [incidence, Equiv.symm_apply_apply]
    have dart : (((site arrived).fst, Prod.snd arrived.fst), (site arrived).snd) = arrived := by
      obtain ⟨⟨x, k⟩, g⟩ := arrived
      rfl
    change B.route.symm (((site arrived).fst, Prod.snd arrived.fst), (site arrived).snd) = a
    rw [dart]
    exact B.route.symm_apply_apply a

private theorem disjointSlices {base : ℕ} {e f : Arc n d r} (different : e ≠ f)
    (b : Fin (M.width e)) :
    ¬(base + ((tape M).slice f).start ≤ base + ((tape M).slice e).start + b.val ∧
      base + ((tape M).slice e).start + b.val < base + ((tape M).slice f).start + M.width f) := by
  let L := tape M
  have widths : L.lengths (L.order e) = M.width e := by
    simp only [FieldTape.lengths, Equiv.symm_apply_apply]
    rfl
  have distinct : L.order e ≠ L.order f := fun h => different (L.order.injective h)
  have disjoint := destination_disjoint L base distinct (Fin.cast widths.symm b)
  change ¬(destination L base (L.order f) ≤ destination L base (L.order e) + b.val ∧
    destination L base (L.order e) + b.val <
      destination L base (L.order f) + L.lengths (L.order f)) at disjoint
  simpa only [destination, FieldTape.slice_start, FieldTape.lengths, Equiv.symm_apply_apply,
    FieldTape.numberedSlice, L, tape] using disjoint

/-- The child metadata is read in a prefix and the lower scratch is reserved for
absolute offsets and the three-word oriented copy rows. -/
structure Below (T : NativePreparedChildVisits.Tables) (halfBase rows base : ℕ) : Prop where
  inverse : T.inverse + Arcs ≤ T.raw
  widths : T.widths + Arcs ≤ T.raw
  half : halfBase + HalfCount ≤ T.raw
  offsets : T.raw + Arcs ≤ rows
  rows : rows + 3 * HalfCount ≤ base

/-- The child inverse may also follow the writable child preparation arrays. -/
structure DisjointLayout (T : NativePreparedChildVisits.Tables) (halfBase rows base : ℕ) :
    Prop where
  /-- The inverse lies before both descriptor passes or above their written cells. -/
  inverse : T.inverse + Arcs ≤ T.raw ∨ rows + 3 * HalfCount ≤ T.inverse
  /-- Numbered widths precede the absolute offsets. -/
  widths : T.widths + Arcs ≤ T.raw
  /-- Oriented pointers precede the absolute offsets. -/
  half : halfBase + HalfCount ≤ T.raw
  /-- Absolute offsets precede the copy descriptors. -/
  offsets : T.raw + Arcs ≤ rows
  /-- Copy descriptors precede the complete child tape. -/
  rows : rows + 3 * HalfCount ≤ base

private theorem Below.disjoint {T : NativePreparedChildVisits.Tables} {halfBase rows base : ℕ}
    (h : Below (n := n) (d := d) (r := r) T halfBase rows base) :
    DisjointLayout (n := n) (d := d) (r := r) T halfBase rows base :=
  ⟨.inl h.inverse, h.widths, h.half, h.offsets, h.rows⟩

/-- Both descriptor intervals lie between the raw scratch start and the output base. -/
theorem Below.outside {T : NativePreparedChildVisits.Tables} {halfBase rows base a : ℕ}
    (layout : Below (n := n) (d := d) (r := r) T halfBase rows base)
    (outside : a < T.raw ∨ base ≤ a) :
    (a < T.raw ∨ T.raw + Arcs ≤ a) ∧ (a < rows ∨ rows + 3 * HalfCount ≤ a) := by
  rcases outside with low | high
  · have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans layout.offsets
    exact ⟨.inl low, .inl (low.trans_le rawBefore)⟩
  · have rowsEnd := layout.rows.trans high
    have offsetsEnd := layout.offsets.trans ((Nat.le_add_right ..).trans rowsEnd)
    exact ⟨.inr offsetsEnd, .inr rowsEnd⟩

/-- The source of each local argument is the actual oriented half-wire pointer. -/
structure Source (bits : (a : Arc n d r) → BitString (M.width a))
    (halfBase limit : ℕ) (mem : ℕ → ℕ) : Prop where
  ends : ∀ i : Fin HalfCount, mem (halfBase + i.val) + M.width (incidence B v i) ≤ limit
  values : ∀ (i : Fin HalfCount) (b : Fin (M.width (incidence B v i))),
    mem (mem (halfBase + i.val) + b.val) = (bits (incidence B v i) b).toNat
  offsite : ∀ (e : Arc n d r), (∀ i : Fin HalfCount, incidence B v i ≠ e) →
    ∀ b : Fin (M.width e), bits e b = false

/-- The oriented child arguments stay available when the pointer row and all its pointees are in
the protected interval. The source's upper bound may be widened on the resulting memory. -/
theorem Source.of_interval {K : Type} {n d r : ℕ} {B : Level n d r} {M : B.Network K}
    {v : NumberedPosition n r} {bits : (a : Arc n d r) → BitString (M.width a)}
    {halfBase limit newLimit lo hi : ℕ} {old new : ℕ → ℕ}
    (source : Source M v bits halfBase limit old)
    (pointerStart : lo ≤ halfBase) (pointerEnd : halfBase + (d + d) ≤ hi)
    (pointeeStart : ∀ i : Fin (d + d), lo ≤ old (halfBase + i.val))
    (pointeesBeforeHi : limit ≤ hi) (widen : limit ≤ newLimit)
    (frame : ∀ b, lo ≤ b → b < hi → new b = old b) :
    Source M v bits halfBase newLimit new := by
  have pointer (i : Fin (d + d)) : new (halfBase + i.val) = old (halfBase + i.val) :=
    frame _ (pointerStart.trans (Nat.le_add_right ..))
      ((Nat.add_lt_add_left i.isLt _).trans_le pointerEnd)
  refine ⟨fun i => ?_, fun i b => ?_, source.offsite⟩
  · rw [pointer i]
    exact (source.ends i).trans widen
  · rw [pointer i]
    have before : old (halfBase + i.val) + b.val < hi :=
      (Nat.add_lt_add_left b.isLt _).trans_le ((source.ends i).trans pointeesBeforeHi)
    exact (frame _ ((pointeeStart i).trans (Nat.le_add_right ..)) before).trans
      (source.values i b)

/-- The absolute child offsets and sparse copy descriptors use fixed native passes. -/
def rowsCode : Code .exact 33 :=
  NativeOrdered.followedBy NativePreparedOffsets.code
    (NativeOrdered.followedBy NativePreparedChildVisits.code NativeChildSourceRows.code)

/-- Public dimensions and live array addresses for the descriptor producers. -/
def rowsInitial (T : NativePreparedChildVisits.Tables) (halfBase rows base : ℕ)
    (mem : ℕ → ℕ) : Data 33 :=
  let offsets := NativePreparedOffsets.initialAt T.widths T.raw Arcs base mem
  let desc := NativePreparedChildVisits.initial T (positionNumber n r v).val d (2 ^ r) rows mem
  NativeOrdered.banks offsets
    (NativeOrdered.banks desc (NativeChildSourceRows.initial halfBase rows HalfCount mem).regs).regs

/-- The fixed address preparation cost in the actual child dimensions. -/
def rowsTicks (arcs halfCount : ℕ) : ℕ :=
  (8 * arcs + 2) + ((24 * halfCount + 2) + (7 * halfCount + 2))

private structure RowImage {n : ℕ} (rows low high : ℕ) (mem : ℕ → ℕ)
    (source target width : Fin n → ℕ) : Prop where
  destinationAfter : ∀ i, low ≤ target i
  destinationBefore : ∀ i, target i + width i ≤ high
  sources : ∀ i, mem (rows + 3 * i.val) = source i
  targets : ∀ i, mem (rows + 3 * i.val + 1) = target i
  widths : ∀ i, mem (rows + 3 * i.val + 2) = width i
  disjoint : ∀ i j, i ≠ j → ∀ k : Fin (width i),
    ¬(target j ≤ target i + k.val ∧ target i + k.val < target j + width j)

-- Match the three native register banks with the checked component initializers.
/-- Produce the actual sparse copy rows from the numbered inverse, widths and oriented
half-edge sources. No caller supplies absolute output offsets or a copy row image. -/
private theorem rows_exec_image {w halfBase rows base : ℕ}
    (T : NativePreparedChildVisits.Tables)
    (mem : ℕ → ℕ)
    (below : DisjointLayout (n := n) (d := d) (r := r) T halfBase rows base)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (inverseRoom : Fits w (T.inverse + Arcs))
    (room : Fits w (base + (tape M).extent)) :
    ∃ y, ExecWithin w rowsCode (rowsInitial (d := d) v T halfBase rows base mem) y
        (rowsTicks Arcs HalfCount) ∧
      RowImage rows base (base + (tape M).extent) y.mem
        (fun i => mem (halfBase + i.val))
        (fun i => base + ((tape M).slice (incidence B v i)).start)
        (fun i => M.width (incidence B v i)) ∧
      ∀ a, (a < T.raw ∨ T.raw + Arcs ≤ a) →
        (a < rows ∨ rows + 3 * HalfCount ≤ a) → y.mem a = mem a := by
  let L := tape M
  have low : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  have rowsEnd : Fits w (rows + 3 * HalfCount) :=
    room.of_le (below.rows.trans (Nat.le_add_right ..))
  have offsetEnd : Fits w (T.raw + Arcs) :=
    rowsEnd.of_le (below.offsets.trans (Nat.le_add_right ..))
  have widths (i : Fin Arcs) : mem (T.widths + i.val) = L.lengths i := by
    have h := widthAt ((arcNumber n d r).symm i)
    simpa only [L, tape, FieldTape.lengths, Equiv.apply_symm_apply] using h
  obtain ⟨a, offsetRun, _, offsets, offsetFrame⟩ :=
    NativePreparedOffsets.execAt L T.widths T.raw base mem widths below.widths offsetEnd room
  have beforeOffsets (k : ℕ) (hk : k < T.raw) : a.mem k = mem k := offsetFrame k (.inl hk)
  have route (e : Arc n d r) : a.mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val :=
    (offsetFrame _ (below.inverse.imp
      ((Nat.add_lt_add_left (arcNumber n d r e).isLt _).trans_le ·)
      (fun late => below.offsets.trans ((Nat.le_add_right ..).trans
        (late.trans (Nat.le_add_right ..)))))).trans (routeAt e)
  have width (e : Arc n d r) : a.mem (T.widths + (arcNumber n d r e).val) = M.width e :=
    (beforeOffsets _ ((Nat.add_lt_add_left (arcNumber n d r e).isLt _).trans_le
      below.widths)).trans (widthAt e)
  obtain ⟨b, descRun, columns, descFrame⟩ :=
    NativePreparedChildVisits.exec_disjoint_inverse M T v a.mem route width
      (below.inverse.imp (·.trans low) id) below.offsets (below.widths.trans low) inverseRoom
      rowsEnd
  obtain ⟨c, sourceRun, written, sourceFrame⟩ :=
    NativeChildSourceRows.exec b.mem (below.half.trans low) rowsEnd
  have pointer (i : Fin HalfCount) :
      c.mem (rows + 3 * i.val) = mem (halfBase + i.val) := by
    have prior := (Nat.add_lt_add_left i.isLt halfBase).trans_le below.half
    exact (written i).trans ((descFrame _ (.inl (prior.trans_le low))).trans
      (beforeOffsets _ prior))
  have preserved (k : ℕ) (offsetsOutside : k < T.raw ∨ T.raw + Arcs ≤ k)
      (rowsOutside : k < rows ∨ rows + 3 * HalfCount ≤ k) : c.mem k = mem k := by
    have sourceOutside (i : Fin HalfCount) : k ≠ rows + 3 * i.val := by
      have bound := i.isLt
      omega
    exact (sourceFrame k sourceOutside).trans
      ((descFrame k rowsOutside).trans (offsetFrame k offsetsOutside))
  have copiedColumn (i : Fin HalfCount) (j : Fin 3) (hj : j.val ≠ 0) :
      c.mem (rows + 3 * i.val + j.val) = NativePreparedChildVisits.words M T v a.mem i j := by
    exact (sourceFrame _ (fun k h => by have := j.isLt; omega)).trans (columns i j)
  have destAt (i : Fin HalfCount) :
      c.mem (rows + 3 * i.val + 1) = base + (L.slice (incidence B v i)).start := by
    have column : c.mem (rows + 3 * i.val + 1) =
        NativePreparedChildVisits.words M T v a.mem i 1 := copiedColumn i 1 (by decide)
    rw [column]
    change a.mem (T.raw + (L.order (incidence B v i)).val) = _
    rw [offsets, FieldTape.slice_start]
    rfl
  have widthOut (i : Fin HalfCount) : c.mem (rows + 3 * i.val + 2) =
      M.width (incidence B v i) := copiedColumn i 2 (by decide)
  let descRegs :=
    (NativePreparedChildVisits.initial T (positionNumber n r v).val d (2 ^ r) rows mem).regs
  let sourceRegs := (NativeChildSourceRows.initial halfBase rows HalfCount mem).regs
  have head : ExecWithin w NativePreparedChildVisits.code ⟨descRegs, a.mem⟩ b
      (24 * HalfCount + 2) := descRun
  have tail : ExecWithin w NativeChildSourceRows.code ⟨sourceRegs, b.mem⟩ c
      (7 * HalfCount + 2) := sourceRun
  obtain ⟨z, together, view⟩ := NativeOrdered.followedBy_exec head tail
  have continuation : ExecWithin w
      (NativeOrdered.followedBy NativePreparedChildVisits.code NativeChildSourceRows.code)
      ⟨(NativeOrdered.banks ⟨descRegs, mem⟩ sourceRegs).regs, a.mem⟩ z
      ((24 * HalfCount + 2) + (7 * HalfCount + 2)) := together
  obtain ⟨y, run, output⟩ := NativeOrdered.followedBy_exec offsetRun continuation
  have yc := output.trans view
  refine ⟨y, run, ?_, yc.symm ▸ preserved⟩
  rw [yc]
  refine ⟨fun _ => Nat.le_add_right .., ?_, pointer, destAt, widthOut, ?_⟩
  · intro i
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (L.slice (incidence B v i)).endpoint _
  · intro i j different b₀
    exact disjointSlices M (fun h => different (incidence_injective v h)) b₀

/-- Produce the exact copy rows with the inverse in the source prefix. -/
theorem rows_exec_framed {w halfBase rows base : ℕ} (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : Below (n := n) (d := d) (r := r) T halfBase rows base)
    (src : Source M v bits halfBase T.raw mem)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (room : Fits w (base + (tape M).extent)) :
    ∃ y, ExecWithin w rowsCode (rowsInitial (d := d) v T halfBase rows base mem) y
        (rowsTicks Arcs HalfCount) ∧
      Intervals rows base (base + (tape M).extent) y.mem
        (fun i => mem (halfBase + i.val))
        (fun i => base + ((tape M).slice (incidence B v i)).start)
        (fun i => M.width (incidence B v i)) ∧
      ∀ a, (a < T.raw ∨ T.raw + Arcs ≤ a) →
        (a < rows ∨ rows + 3 * HalfCount ≤ a) → y.mem a = mem a := by
  have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  have rowsBefore : rows ≤ base := (Nat.le_add_right ..).trans below.rows
  have inverseFit := room.of_le (below.inverse.trans
    (rawBefore.trans (rowsBefore.trans (Nat.le_add_right ..))))
  obtain ⟨y, run, image, frame⟩ :=
    rows_exec_image M v T mem below.disjoint routeAt widthAt inverseFit room
  exact ⟨y, run, ⟨below.rows, fun i => (src.ends i).trans (rawBefore.trans rowsBefore),
    image.destinationAfter, image.destinationBefore, image.sources, image.targets, image.widths,
    image.disjoint⟩, frame⟩

/-- Produce the ordered copy rows while preserving the physical source prefix. -/
theorem rows_exec {w halfBase rows base : ℕ} (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : Below (n := n) (d := d) (r := r) T halfBase rows base)
    (src : Source M v bits halfBase T.raw mem)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (room : Fits w (base + (tape M).extent)) :
    ∃ y, ExecWithin w rowsCode (rowsInitial (d := d) v T halfBase rows base mem) y
        (rowsTicks Arcs HalfCount) ∧
      Intervals rows base (base + (tape M).extent) y.mem
        (fun i => mem (halfBase + i.val))
        (fun i => base + ((tape M).slice (incidence B v i)).start)
        (fun i => M.width (incidence B v i)) ∧
      ∀ a < T.raw, y.mem a = mem a := by
  obtain ⟨y, run, image, frame⟩ := rows_exec_framed M v T bits mem below src routeAt widthAt room
  have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  exact ⟨y, run, image, fun a ha => frame a (.inl ha) (.inl (ha.trans_le rawBefore))⟩

/-- Materialize child arguments from the original oriented sources into a fresh site tape. -/
def code : Code .exact 51 :=
  NativeOrdered.followedBy rowsCode (NativeOrdered.followedBy zeroCode TerminalRecordGather.code)

/-- Public scalar banks for the complete adapter. -/
def initial (T : NativePreparedChildVisits.Tables) (halfBase rows base : ℕ)
    (mem : ℕ → ℕ) : Data 51 :=
  NativeOrdered.banks (rowsInitial (d := d) v T halfBase rows base mem)
    (NativeOrdered.banks (zeroInitial base (tape M).extent mem)
      (TerminalRecordGather.initial rows HalfCount mem).regs).regs

/-- Include the tape initialization, every copied bit and all half-port row visits. -/
def ticks : ℕ :=
  rowsTicks Arcs HalfCount + ((9 * (tape M).extent + 2) +
    (7 * (∑ i : Fin HalfCount, M.width (incidence B v i)) + 13 * HalfCount + 2))

/-- The clock is linear in the numbered arcs, their tape extent bound, and the
site's total possible half-edge width. -/
theorem ticks_le (U : ℕ) (width : ∀ a, M.width a ≤ U) :
    ticks M v ≤ rowsTicks Arcs HalfCount +
      ((9 * (Arcs * U) + 2) + (7 * (HalfCount * U) + 13 * HalfCount + 2)) := by
  have extent := (tape M).extent_le U width
  have localWidths : (∑ i : Fin HalfCount, M.width (incidence B v i)) ≤ HalfCount * U := by
    calc
      (∑ i : Fin HalfCount, M.width (incidence B v i)) ≤ ∑ _ : Fin HalfCount, U :=
        Finset.sum_le_sum (fun i _ => width (incidence B v i))
      _ = HalfCount * U := by simp
  unfold ticks
  omega

-- Normalize the two native banks after the descriptor phases.
/-- The original launcher receives its exact canonical child tape, with independent
values from both orientations and zero outside this site's physical incidence.
Sources can be in the checked prefix or in archives above the child tape. -/
theorem exec_disjoint_sources {w halfBase rows base sourceLimit : ℕ}
    (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : DisjointLayout (n := n) (d := d) (r := r) T halfBase rows base)
    (source : Source M v bits halfBase sourceLimit mem)
    (sourceOutside : ∀ i : Fin HalfCount,
      mem (halfBase + i.val) + M.width (incidence B v i) ≤ T.raw ∨
        base + (tape M).extent ≤ mem (halfBase + i.val))
    (sourceRoom : Fits w sourceLimit)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (inverseRoom : Fits w (T.inverse + Arcs))
    (room : Fits w (base + (tape M).extent)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (initial M v T halfBase rows base mem) y (ticks M v) ∧
      ChoiceTapeAt ((tape M).pack bits) base y.mem ∧
      ∀ a, (a < T.raw ∨ T.raw + Arcs ≤ a) →
        (a < rows ∨ rows + 3 * HalfCount ≤ a) →
        (a < base ∨ base + (tape M).extent ≤ a) → y.mem a = mem a := by
  classical
  let L := tape M
  obtain ⟨rowsOut, writeRows, image, rowsFrame⟩ :=
    rows_exec_image M v T mem below routeAt widthAt inverseRoom room
  have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  have metadataBefore : T.raw ≤ base := rawBefore.trans
    ((Nat.le_add_right ..).trans below.rows)
  obtain ⟨cleared, clearRun, empty⟩ := zero_exec rowsOut.mem room
  have clearFrame (a : ℕ) (_ : a < base ∨ base + (tape M).extent ≤ a) :
      cleared.mem a = rowsOut.mem a := by
    rw [empty]
    exact WordRAM.fill_of_not_owns
      (show ¬(base ≤ a ∧ a < base + (tape M).extent) by omega)
  have sources (i : Fin HalfCount) :
      cleared.mem (rows + 3 * i.val) = mem (halfBase + i.val) :=
    (clearFrame _ (.inl (by have := below.rows; have := i.isLt; omega))).trans (image.sources i)
  have targets (i : Fin HalfCount) :
      cleared.mem (rows + 3 * i.val + 1) = base + (L.slice (incidence B v i)).start :=
    (clearFrame _ (.inl (by have := below.rows; have := i.isLt; omega))).trans (image.targets i)
  have widths (i : Fin HalfCount) :
      cleared.mem (rows + 3 * i.val + 2) = M.width (incidence B v i) :=
    (clearFrame _ (.inl (by have := below.rows; have := i.isLt; omega))).trans (image.widths i)
  obtain ⟨copied, copyRun, copiedAt, copyFrame⟩ :=
    gather_intervals_exec_of_source_separated below.rows
      (fun i => (sourceOutside i).imp (·.trans metadataBefore) id)
      (fun i => sourceRoom.of_le (source.ends i)) image.destinationAfter image.destinationBefore
      sources targets widths image.disjoint one
      (by simpa only [max_eq_right (Nat.le_add_right ..)] using room)
  have gather : ExecWithin w TerminalRecordGather.code
      ⟨(TerminalRecordGather.initial rows HalfCount mem).regs, cleared.mem⟩ copied
      (7 * (∑ i : Fin HalfCount, M.width (incidence B v i)) + 13 * HalfCount + 2) := copyRun
  obtain ⟨tail, tailRun, tailMem⟩ := NativeOrdered.followedBy_exec clearRun gather
  have suffix : ExecWithin w (NativeOrdered.followedBy zeroCode TerminalRecordGather.code)
      ⟨(NativeOrdered.banks (zeroInitial base L.extent mem)
        (TerminalRecordGather.initial rows HalfCount mem).regs).regs, rowsOut.mem⟩ tail
      ((9 * L.extent + 2) + (7 * (∑ i : Fin HalfCount, M.width (incidence B v i)) +
        13 * HalfCount + 2)) := tailRun
  obtain ⟨y, run, outMem⟩ := NativeOrdered.followedBy_exec writeRows suffix
  have finalMem := outMem.trans tailMem
  refine ⟨y, run, ?_, ?_⟩
  · apply choiceTapeAt_of_fields
    intro e b
    by_cases incident : ∃ i : Fin HalfCount, incidence B v i = e
    · obtain ⟨i, rfl⟩ := incident
      let addr := mem (halfBase + i.val) + b.val
      have outside : addr < T.raw ∨ base + L.extent ≤ addr := (sourceOutside i).imp
        ((Nat.add_lt_add_left b.isLt _).trans_le ·) (·.trans (Nat.le_add_right ..))
      have lowOrHigh := outside.imp (·.trans_le metadataBefore) id
      have offsetsOutside := outside.imp id (fun hi =>
        below.offsets.trans ((Nat.le_add_right ..).trans (below.rows.trans
          ((Nat.le_add_right ..).trans hi))))
      have rowsOutside := outside.imp (·.trans_le rawBefore)
        (fun hi => below.rows.trans ((Nat.le_add_right ..).trans hi))
      rw [finalMem]
      exact (copiedAt i b).trans ((clearFrame addr lowOrHigh).trans
        ((rowsFrame addr offsetsOutside rowsOutside).trans (source.values i b)))
    · have disjoint (i : Fin HalfCount) : ¬(base + (L.slice (incidence B v i)).start ≤
          base + (L.slice e).start + b.val ∧
          base + (L.slice e).start + b.val <
            base + (L.slice (incidence B v i)).start + M.width (incidence B v i)) := by
        exact disjointSlices M (fun h => incident ⟨i, h.symm⟩) b
      have within : (L.slice e).start + b.val < L.extent :=
        (Nat.add_lt_add_left (show b.val < L.width e from b.isLt) _).trans_le (L.slice e).endpoint
      have owns : base ≤ base + (L.slice e).start + b.val ∧
          base + (L.slice e).start + b.val < base + L.extent :=
        ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),
          (Nat.add_assoc ..).trans_lt (Nat.add_lt_add_left within base)⟩
      have zero : cleared.mem (base + (L.slice e).start + b.val) = 0 := by
        rw [empty]
        exact WordRAM.fill_of_owns owns
      rw [finalMem, copyFrame _ disjoint, zero]
      exact congrArg Bool.toNat (source.offsite e (fun i h => incident ⟨i, h⟩) b).symm
  · intro a offsetsOutside rowsOutside tapeOutside
    have outsideCopies (i : Fin HalfCount) : ¬(base + (L.slice (incidence B v i)).start ≤ a ∧
        a < base + (L.slice (incidence B v i)).start + M.width (incidence B v i)) := by
      intro inside
      rcases tapeOutside with low | high
      · exact (Nat.not_le_of_lt low) ((image.destinationAfter i).trans inside.1)
      · exact (Nat.not_lt_of_ge ((image.destinationBefore i).trans high)) inside.2
    have outsideZero : ¬(base ≤ a ∧ a < base + (tape M).extent) := by omega
    rw [finalMem, copyFrame _ outsideCopies, empty]
    exact (WordRAM.fill_of_not_owns outsideZero).trans (rowsFrame a offsetsOutside rowsOutside)

/-- Materialize the child tape from oriented sources in the lower prefix. -/
theorem exec_disjoint_inverse {w halfBase rows base : ℕ} (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : DisjointLayout (n := n) (d := d) (r := r) T halfBase rows base)
    (source : Source M v bits halfBase T.raw mem)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (inverseRoom : Fits w (T.inverse + Arcs))
    (room : Fits w (base + (tape M).extent)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (initial M v T halfBase rows base mem) y (ticks M v) ∧
      ChoiceTapeAt ((tape M).pack bits) base y.mem ∧
      ∀ a, (a < T.raw ∨ T.raw + Arcs ≤ a) →
        (a < rows ∨ rows + 3 * HalfCount ≤ a) →
        (a < base ∨ base + (tape M).extent ≤ a) → y.mem a = mem a :=
  exec_disjoint_sources M v T bits mem below source (fun i => .inl (source.ends i))
    (room.of_le ((Nat.le_add_right ..).trans (below.offsets.trans
      ((Nat.le_add_right ..).trans (below.rows.trans (Nat.le_add_right ..))))))
    routeAt widthAt inverseRoom room one

/-- Materialize the child tape with all three source arrays in the lower prefix. -/
theorem exec_framed {w halfBase rows base : ℕ} (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : Below (n := n) (d := d) (r := r) T halfBase rows base)
    (source : Source M v bits halfBase T.raw mem)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (room : Fits w (base + (tape M).extent)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (initial M v T halfBase rows base mem) y (ticks M v) ∧
      ChoiceTapeAt ((tape M).pack bits) base y.mem ∧
      ∀ a, (a < T.raw ∨ T.raw + Arcs ≤ a) →
        (a < rows ∨ rows + 3 * HalfCount ≤ a) →
        (a < base ∨ base + (tape M).extent ≤ a) → y.mem a = mem a := by
  have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  have rowsBefore : rows ≤ base := (Nat.le_add_right ..).trans below.rows
  have inverseFit := room.of_le (below.inverse.trans
    (rawBefore.trans (rowsBefore.trans (Nat.le_add_right ..))))
  exact exec_disjoint_inverse M v T bits mem below.disjoint source routeAt widthAt
    inverseFit room one

/-- Materialize the site's canonical child tape while keeping the input prefix. -/
theorem exec {w halfBase rows base : ℕ} (T : NativePreparedChildVisits.Tables)
    (bits : (a : Arc n d r) → BitString (M.width a)) (mem : ℕ → ℕ)
    (below : Below (n := n) (d := d) (r := r) T halfBase rows base)
    (source : Source M v bits halfBase T.raw mem)
    (routeAt : ∀ e, mem (T.inverse + (arcNumber n d r e).val) =
      (arcNumber n d r (B.route.symm e)).val)
    (widthAt : ∀ e, mem (T.widths + (arcNumber n d r e).val) = M.width e)
    (room : Fits w (base + (tape M).extent)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (initial M v T halfBase rows base mem) y (ticks M v) ∧
      ChoiceTapeAt ((tape M).pack bits) base y.mem ∧
      ∀ a < T.raw, y.mem a = mem a := by
  obtain ⟨y, run, input, frame⟩ := exec_framed M v T bits mem below source routeAt widthAt room one
  have rawBefore : T.raw ≤ rows := (Nat.le_add_right ..).trans below.offsets
  have rowsBefore : rows ≤ base := (Nat.le_add_right ..).trans below.rows
  refine ⟨y, run, input, fun a ha => ?_⟩
  have beforeRows := ha.trans_le rawBefore
  exact frame a (.inl ha) (.inl beforeRows) (.inl (beforeRows.trans_le rowsBefore))

end NativeChildSiteTape
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

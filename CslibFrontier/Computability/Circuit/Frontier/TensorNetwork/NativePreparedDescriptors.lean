/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOffsets
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# Produce the complete descriptor tape for prepared records

A native exclusive scan computes the exact field offsets and total extent.
A second fixed loop writes the canonical source address, destination address
and width of every numbered record read by the private gatherer. Both loops
preserve the source bit area.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedDescriptors

open WordRAM SixPartyLayout.NativeMotifInput TerminalRecordGather BinaryLane.PlacementTable

private abbrev cursor : Fin 14 := 0
private abbrev stop : Fin 14 := 1
private abbrev widths : Fin 14 := 2
private abbrev offsets : Fin 14 := 3
private abbrev extent : Fin 14 := 4
private abbrev one : Fin 14 := 5
private abbrev three : Fin 14 := 6
private abbrev firstBit : Fin 14 := 7
private abbrev ptr : Fin 14 := 8
private abbrev row : Fin 14 := 9
private abbrev startAt : Fin 14 := 10
private abbrev width : Fin 14 := 11
private abbrev source : Fin 14 := 12
private abbrev target : Fin 14 := 13

private def visit : Code .exact 14 := ram_exact[
  ptr ← widths + cursor; width ← *ptr;
  ptr ← offsets + cursor; startAt ← *ptr; row ← cursor * three;
  source ← firstBit + startAt; target ← source + extent;
  *row ← source; row ← row + one; *row ← target; row ← row + one; *row ← width;
  cursor ← cursor + one]

/-- The descriptor pass consumes the dense width and prefix offset tables. -/
def code : Code .exact 14 := .loop (.lt cursor stop) visit

/-- Public dimensions and computed field extent for the descriptor pass. -/
@[expose] def initial (src off count size : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, count, src, off, size, 1, 3, 3 * count, 0, 0, 0, 0, 0, 0], mem⟩

/-- Write the exact descriptor for every key of the same prepared field layout. -/
theorem exec {A : Type} {w count : ℕ} (layout : FieldTape A count) (src off : ℕ)
    (mem : ℕ → ℕ) (widthAt : ∀ i : Fin count, mem (src + i.val) = layout.lengths i)
    (offsetAt : ∀ i : Fin count, mem (off + i.val) = (layout.numberedSlice i).start)
    (srcAfter : 3 * count ≤ src) (offAfter : 3 * count ≤ off)
    (srcRoom : Fits w (src + count)) (offRoom : Fits w (off + count))
    (endRoom : Fits w (3 * count + layout.extent + layout.extent)) :
    ∃ y, ExecWithin w code (initial src off count layout.extent mem) y (15 * count + 2) ∧
      RowImage layout 0 (3 * count + layout.extent) y.mem (destination layout (3 * count)) ∧
      ∀ a, 3 * count ≤ a → y.mem a = mem a := by
  let x := initial src off count layout.extent mem
  let C (z : Data 14) := ∀ k : Fin 14, 1 ≤ k.val ∧ k.val ≤ 7 → z.regs k = x.regs k
  let fields (i : Fin count) : Fin 3 → ℕ :=
    ![destination layout (3 * count) i, destination layout (3 * count + layout.extent) i,
      layout.lengths i]
  obtain ⟨y, run, table, frame⟩ := ExecWithin.loop_writeWords (ticks := 13) visit cursor stop
    x 0 mem fields C (fun _ _ => rfl) rfl rfl (fun _ stable => stable stop (by decide)) (by
      intro z stable frame go
      have arg (k : Fin 14) (hk : 1 ≤ k.val ∧ k.val ≤ 7 := by decide) := stable k hk
      let i : Fin count := ⟨z.regs cursor, go⟩
      let localStart := (layout.numberedSlice i).start
      let localWidth := layout.lengths i
      let u := 3 * count + localStart
      let v := 3 * count + layout.extent + localStart
      let atRow := 3 * i.val
      have endpoint : localStart + localWidth ≤ layout.extent := (layout.numberedSlice i).endpoint
      have iLt := i.isLt
      have atI : z.regs cursor = i.val := rfl
      have atSrc : z.regs widths = src := arg widths
      have atOff : z.regs offsets = off := arg offsets
      have atExtent : z.regs extent = layout.extent := arg extent
      have atOne : z.regs one = 1 := arg one
      have atThree : z.regs three = 3 := arg three
      have atFirst : z.regs firstBit = 3 * count := arg firstBit
      have readsW : z.mem (src + i.val) = localWidth := (frame _ (by omega)).trans (widthAt i)
      have readsO : z.mem (off + i.val) = localStart := (frame _ (by omega)).trans (offsetAt i)
      have srcFit := srcRoom.of_le (by omega : src + i.val ≤ src + count)
      have offFit := offRoom.of_le (by omega : off + i.val ≤ off + count)
      have fit (a : ℕ) (ha : a ≤ 3 * count + layout.extent + layout.extent) : Fits w a :=
        endRoom.of_le ha
      obtain ⟨y, run, yRow, yMem⟩ : ∃ y, ExecWithin w visit z y 13 ∧
          y.regs cursor = i.val + 1 ∧ y.mem = writeWords z.mem atRow ![u, v, localWidth] := by
        wram_exec [visit, atI, atSrc, atOff, atExtent, atOne, atThree, atFirst, readsW, readsO,
          srcFit, offFit, fit, show 3 * count + localStart = u
            from rfl]
        refine ⟨rfl, ?_⟩
        rw [show i.val * 3 = atRow by dsimp [atRow]; omega,
          show u + layout.extent = v by dsimp [u, v]; omega]
        rfl
      refine ⟨y, run, ?_, yRow, ?_⟩
      · intro k hk
        exact (run.regs_eq (Code.preserves_of_preservesAllPred
          (P := fun k => 1 ≤ k.val ∧ k.val ≤ 7) (by decide) k hk)).trans (stable k hk)
      · rw [Nat.zero_add]
        exact yMem)
  refine ⟨y, run, ⟨by simp, ?_, ?_, ?_, ?_⟩, fun a ha => frame a (.inr (by omega))⟩
  · intro i
    simpa only [destination, Nat.add_assoc] using
      Nat.add_le_add_left (layout.numberedSlice i).endpoint (3 * count)
  · exact fun i => table i 0
  · exact fun i => table i 1
  · exact fun i => table i 2

private abbrev prefixBank : Fin 8 → Fin 22 := Fin.castAdd 14
private abbrev descBank : Fin 14 → Fin 22 := Fin.natAdd 8

/-- The measured total survives the descriptor writer in its original prefix register. -/
abbrev measuredExtent : Fin 22 := NativePreparedOffsets.total.castAdd 14

/-- The descriptor pass receives its extent directly from the native prefix accumulator. -/
def withOffsets : Code .exact 22 :=
  .seq (NativePreparedOffsets.code.rename prefixBank)
    (.seq (.op (.copy (descBank extent) (prefixBank NativePreparedOffsets.total)))
      (code.rename descBank))

/-- Only the bases and count are supplied initially. -/
def withOffsetsInitial (src off count : ℕ) (mem : ℕ → ℕ) : Data 22 :=
  NativeOrdered.banks (NativePreparedOffsets.initial src off count mem)
    (initial src off count 0 mem).regs

/-- From the literal widths, compute all offsets and the full gather descriptor.
The private source bits and every cell outside the two written intervals survive. -/
theorem withOffsets_exec {A : Type} {w count : ℕ} (layout : FieldTape A count) (src off : ℕ)
    (mem : ℕ → ℕ) (widthAt : ∀ i : Fin count, mem (src + i.val) = layout.lengths i)
    (srcAfter : 3 * count ≤ src) (offsetAfter : src + count ≤ off)
    (offRoom : Fits w (off + count))
    (endRoom : Fits w (3 * count + layout.extent + layout.extent)) :
    ∃ y, ExecWithin w withOffsets (withOffsetsInitial src off count mem) y (23 * count + 5) ∧
      RowImage layout 0 (3 * count + layout.extent) y.mem (destination layout (3 * count)) ∧
      (∀ i : Fin count, y.mem (off + i.val) = (layout.numberedSlice i).start) ∧
      y.regs measuredExtent = layout.extent ∧
      ∀ a, 3 * count ≤ a → (a < off ∨ off + count ≤ a) → y.mem a = mem a := by
  let input := withOffsetsInitial src off count mem
  have extentFit := endRoom.of_le (Nat.le_add_left ..)
  have srcRoom := offRoom.of_le (offsetAfter.trans (Nat.le_add_right ..))
  have offAfter : 3 * count ≤ off := srcAfter.trans
    ((Nat.le_add_right ..).trans offsetAfter)
  obtain ⟨a, prefixRun, sizeEq, atOffset, preserveWidth⟩ :=
    NativePreparedOffsets.exec layout src off mem widthAt offsetAfter offRoom extentFit
  have prefixStart : input.comap prefixBank = NativePreparedOffsets.initial src off count mem :=
    Data.ext (funext fun i => Fin.append_left ..) rfl
  let b := a.extend prefixBank input
  have prefixLift : ExecWithin w (NativePreparedOffsets.code.rename prefixBank) input b
      (8 * count + 2) :=
    (prefixStart.symm ▸ prefixRun).rename (Fin.castAdd_injective 8 14)
  have prefixView : b.comap prefixBank = a :=
    Data.comap_extend (Fin.castAdd_injective 8 14) a input
  have live : b.regs (prefixBank NativePreparedOffsets.total) = layout.extent :=
    (congrFun (congrArg Data.regs prefixView) _).trans sizeEq
  have separate (k : Fin 8) (i : Fin 14) : prefixBank k ≠ descBank i := by
    intro eq
    have h : k.val = 8 + i.val := congrArg Fin.val eq
    omega
  have high (i : Fin 14) : b.regs (descBank i) = (initial src off count 0 mem).regs i :=
    (Data.extend_regs_of_forall_ne a input _ (fun k => separate k i)).trans (Fin.append_right ..)
  let c := b.set (descBank extent) layout.extent
  have assign : ExecWithin w
      (.op (.copy (descBank extent) (prefixBank NativePreparedOffsets.total)) : Code .exact 22)
      b c 1 := by
    change ExecWithin w _ b (b.set (descBank extent) layout.extent) 1
    rw [← live]
    exact ExecWithin.copy
  have descStart : c.comap descBank = initial src off count layout.extent a.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    by_cases he : i = extent
    · subst i
      rfl
    · have unequal : descBank i ≠ descBank extent := fun h => he (Fin.natAdd_injective 14 8 h)
      change Function.update b.regs (descBank extent) layout.extent (descBank i) = _
      rw [Function.update_of_ne unequal, high]
      fin_cases i <;> first | rfl | exact (he rfl).elim
  have widthsKept (i : Fin count) : a.mem (src + i.val) = layout.lengths i :=
    (preserveWidth _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le offsetAfter))).trans (widthAt i)
  obtain ⟨d, emit, image, keep⟩ := exec layout src off a.mem widthsKept atOffset
    srcAfter offAfter srcRoom offRoom endRoom
  let y := d.extend descBank c
  have finish : ExecWithin w (code.rename descBank) c y (15 * count + 2) :=
    (descStart.symm ▸ emit).rename (Fin.natAdd_injective 14 8)
  have total : ExecWithin w withOffsets input y ((8 * count + 2) + (1 + (15 * count + 2))) :=
    prefixLift.seq (assign.seq finish)
  have extentAt : y.regs measuredExtent = layout.extent := by
    rw [Data.extend_regs_of_forall_ne d c _ (fun i => (separate _ i).symm)]
    change Function.update b.regs (descBank extent) layout.extent measuredExtent = layout.extent
    rw [Function.update_of_ne (separate NativePreparedOffsets.total extent)]
    exact live
  refine ⟨y, total.mono (by omega), image, ?_, extentAt, ?_⟩
  · intro i
    exact (keep _ (offAfter.trans (Nat.le_add_right ..))).trans (atOffset i)
  · intro a' ha ho
    exact (keep a' ha).trans (preserveWidth a' ho)

/-- Compute the descriptors, then run the private gather on those same rows. -/
def gatherCode : Code .exact 32 :=
  NativeOrdered.followedBy withOffsets TerminalRecordGather.code

/-- Both phases use the same source bits, with the descriptor fixed at address zero. -/
def gatherInitial (src off count : ℕ) (mem : ℕ → ℕ) : Data 32 :=
  NativeOrdered.banks (withOffsetsInitial src off count mem)
    (TerminalRecordGather.initial 0 count mem).regs

/-- A physical source payload for one layout, in exclusive-prefix order. -/
def SourceBits {A : Type} {count : ℕ} (layout : FieldTape A count)
    (word : (a : A) → BitString (layout.width a)) (mem : ℕ → ℕ) : Prop :=
  ∀ (i : Fin count) (b : Fin (layout.lengths i)),
    mem (destination layout (3 * count) i + b.val) =
      (word (layout.order.symm i) b).toNat

/-- Complete the native private tape from physically prepared bits and literal record widths. -/
theorem gather_exec {A : Type} {w count : ℕ} (layout : FieldTape A count)
    (word : (a : A) → BitString (layout.width a)) (src off : ℕ) (mem : ℕ → ℕ)
    (widthAt : ∀ i : Fin count, mem (src + i.val) = layout.lengths i)
    (bitAt : SourceBits layout word mem)
    (srcAfter : 3 * count + layout.extent + layout.extent ≤ src)
    (offsetAfter : src + count ≤ off)
    (offRoom : Fits w (off + count)) (unit : Fits w 1) :
    let dst := 3 * count + layout.extent
    ∃ y, ExecWithin w gatherCode (gatherInitial src off count mem) y
        (7 * layout.extent + 36 * count + 7) ∧
      RowImage layout 0 dst y.mem (destination layout (3 * count)) ∧
      (∀ (i : Fin count) (b : Fin (layout.lengths i)),
        y.mem (destination layout dst i + b.val) = (word (layout.order.symm i) b).toNat) ∧
      (∀ i : Fin count, y.mem (off + i.val) = (layout.numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < dst ∨ dst + layout.extent ≤ a) →
        (a < off ∨ off + count ≤ a) → y.mem a = mem a := by
  intro dst
  have cap : Fits w (dst + layout.extent) :=
    offRoom.of_le (by dsimp [dst]; omega)
  obtain ⟨a, makeRows, image, prefixRead, _, preserve⟩ :=
    withOffsets_exec layout src off mem widthAt (by omega) offsetAfter offRoom cap
  obtain ⟨b, gather, read, frame⟩ :=
    TerminalRecordGather.gather_exec layout a.mem _ image unit cap
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec
    (regs := (TerminalRecordGather.initial 0 count mem).regs) makeRows gather
  refine ⟨y, run.mono (by omega), ?_, ?_, ?_, ?_⟩
  · have kept (addr : ℕ) (below : addr < 3 * count) : y.mem addr = a.mem addr :=
      (congrFun same _).trans (frame addr (.inl (below.trans_le (Nat.le_add_right ..))))
    refine ⟨image.before, image.sourceBefore, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · exact (kept _ (by omega)).trans (image.sourceWord i)
    · exact (kept _ (by omega)).trans (image.destinationWord i)
    · exact (kept _ (by omega)).trans (image.widthWord i)
  · intro i b'
    let addr := destination layout (3 * count) i + b'.val
    have before : addr < dst :=
      (Nat.add_lt_add_left b'.isLt _).trans_le (image.sourceBefore i)
    have after : 3 * count ≤ addr := by dsimp [addr, destination]; omega
    have offBound : addr < off := before.trans_le (by dsimp [dst]; omega)
    exact (congrFun same _).trans
      ((read i b').trans ((preserve addr after (.inl offBound)).trans (bitAt i b')))
  · intro i
    have outside : dst + layout.extent ≤ off + i.val := by dsimp [dst]; omega
    rw [same, frame _ (.inr outside), prefixRead]
  · intro a' ha hd ho
    rw [same, frame _ hd, preserve _ ha ho]

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedDescriptors

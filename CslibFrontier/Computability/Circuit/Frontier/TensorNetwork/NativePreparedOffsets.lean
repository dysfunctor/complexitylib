/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native offsets for the prepared source record layout

A dense width tape produces the exclusive prefix offsets of the prepared
fields. Starting the accumulator at the payload base gives absolute addresses.
Starting it at zero gives relative offsets and the total field extent.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedOffsets

open WordRAM SixPartyLayout.NativeMotifInput

private abbrev cursor : Fin 8 := 0
private abbrev stop : Fin 8 := 1
private abbrev widths : Fin 8 := 2
private abbrev offsets : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev ptr : Fin 8 := 5
private abbrev width : Fin 8 := 6

/-- On loop exit this contains the initial accumulator plus the total field width. -/
abbrev total : Fin 8 := 7

private def visit : Code .exact 8 := ram_exact[
  ptr ← widths + cursor; width ← *ptr;
  ptr ← offsets + cursor; *ptr ← total;
  total ← total + width; cursor ← cursor + one]

/-- Fixed exact-basis exclusive prefix sum with separate input and output arrays. -/
def code : Code .exact 8 := .loop (.lt cursor stop) visit

/-- Public tape bases and record count. -/
@[expose] def initial (src dst count : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![0, count, src, dst, 1, 0, 0, 0], mem⟩

private def prefixWidth (raw : ℕ → ℕ) (count : ℕ) : ℕ := ∑ i : Fin count, raw i.val

private theorem prefixWidth_succ (raw : ℕ → ℕ) (i : ℕ) :
    prefixWidth raw (i + 1) = prefixWidth raw i + raw i := by
  simp only [prefixWidth, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

private theorem prefixWidth_mono (raw : ℕ → ℕ) : Monotone (prefixWidth raw) :=
  monotone_nat_of_le_succ fun i => by rw [prefixWidth_succ]; exact Nat.le_add_right ..

/-- Run the same exact prefix program with an absolute initial address. -/
@[expose] def initialAt (src dst count payload : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  (initial src dst count mem).set total payload

/-- Compute absolute pointers from literal widths, preserving the underlying payload. -/
theorem execAt {A : Type} {w count : ℕ} (layout : FieldTape A count) (src dst payload : ℕ)
    (mem : ℕ → ℕ) (widthAt : ∀ i : Fin count, mem (src + i.val) = layout.lengths i)
    (before : src + count ≤ dst) (room : Fits w (dst + count))
    (extent : Fits w (payload + layout.extent)) :
    ∃ y, ExecWithin w code (initialAt src dst count payload mem) y (8 * count + 2) ∧
      y.regs total = payload + layout.extent ∧
      (∀ i : Fin count, y.mem (dst + i.val) = payload + (layout.numberedSlice i).start) ∧
      ∀ a, a < dst ∨ dst + count ≤ a → y.mem a = mem a := by
  let x := initialAt src dst count payload mem
  let raw (i : ℕ) := mem (src + i)
  let C (z : Data 8) := ∀ k : Fin 8, 1 ≤ k.val ∧ k.val ≤ 4 → z.regs k = x.regs k
  let I (j : ℕ) (z : Data 8) : Prop := C z ∧ z.regs total = payload + prefixWidth raw j ∧
    (∀ i < j, z.mem (dst + i) = payload + prefixWidth raw i) ∧
    ∀ a, ¬(dst ≤ a ∧ a < dst + j) → z.mem a = mem a
  have all : prefixWidth raw count = layout.extent := by
    unfold prefixWidth FieldTape.extent
    exact Finset.sum_congr rfl (fun i _ => widthAt i)
  have zero : x.regs total = payload + prefixWidth raw (x.regs cursor) := by
    change payload = payload + prefixWidth raw 0
    simp [prefixWidth]
  have start : I (x.regs cursor) x := ⟨fun _ _ => rfl, zero,
    fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  have advance (z : Data 8) (ok : I (z.regs cursor) z) (go : z.regs cursor < count) :
      ∃ y, ExecWithin w visit z y 6 ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨stable, priorSum, prior, frame⟩ := ok
    let i := z.regs cursor
    have arg (k : Fin 8) (hk : 1 ≤ k.val ∧ k.val ≤ 4 := by decide) := stable k hk
    have atSrc : z.regs widths = src := arg widths
    have atDst : z.regs offsets = dst := arg offsets
    have atOne : z.regs one = 1 := arg one
    have read : z.mem (src + i) = raw i := frame _ (by omega)
    have fit (k : ℕ) (hk : k ≤ dst + count) : Fits w k := room.of_le hk
    have nextSum : payload + prefixWidth raw i + raw i =
        payload + prefixWidth raw (i + 1) := by
      rw [prefixWidth_succ, Nat.add_assoc]
    have fitSum : Fits w (payload + prefixWidth raw i + raw i) := by
      rw [nextSum]
      exact extent.of_le (Nat.add_le_add_left
        ((prefixWidth_mono raw (show i + 1 ≤ count from go)).trans_eq all) _)
    let written := Function.update z.mem (dst + i) (payload + prefixWidth raw i)
    obtain ⟨y, run, yRow, ySum, yMem⟩ : ∃ y, ExecWithin w visit z y 6 ∧
        y.regs cursor = i + 1 ∧ y.regs total = payload + prefixWidth raw (i + 1) ∧
        y.mem = written := by
      wram_exec [visit, show z.regs cursor = i from rfl, atSrc, atDst, atOne, priorSum,
        read, fit, fitSum]
      exact ⟨rfl, nextSum, rfl⟩
    refine ⟨y, run, ⟨?_, ySum, prefix_write_step prior frame yMem⟩, yRow⟩
    intro k hk
    exact (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 1 ≤ k.val ∧ k.val ≤ 4) (by decide) k hk)).trans (stable k hk)
  obtain ⟨y, run, ⟨_, sumEq, cells, frame⟩, _⟩ :=
    ExecWithin.loop_count (N := count) (index := cursor) (limit := stop) (x := x) I
      (fun _ hz => hz.1 stop (by decide)) advance (Nat.zero_le _) start
  rw [all] at sumEq
  refine ⟨y, ?_, sumEq, ?_, fun a ha => frame a (by omega)⟩
  · change ExecWithin w (.loop (.lt cursor stop) visit) x y _
    simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm count] using run
  · intro i
    rw [cells _ i.isLt]
    congr 1
    change (∑ j : Fin i.val, raw j.val) = Packing.offset layout.lengths id i
    rw [Packing.offset_id_eq_sum]
    exact Finset.sum_congr rfl fun j _ => widthAt ⟨j.val, j.isLt.trans i.isLt⟩

/-- Compute the exact physical offsets of the given numbered width tape. -/
theorem exec {A : Type} {w count : ℕ} (layout : FieldTape A count) (src dst : ℕ)
    (mem : ℕ → ℕ) (widthAt : ∀ i : Fin count, mem (src + i.val) = layout.lengths i)
    (before : src + count ≤ dst) (room : Fits w (dst + count)) (extent : Fits w layout.extent) :
    ∃ y, ExecWithin w code (initial src dst count mem) y (8 * count + 2) ∧
      y.regs total = layout.extent ∧
      (∀ i : Fin count, y.mem (dst + i.val) = (layout.numberedSlice i).start) ∧
      ∀ a, a < dst ∨ dst + count ≤ a → y.mem a = mem a := by
  have zero : initialAt src dst count 0 mem = initial src dst count mem := by
    exact Data.set_eq_self _ total
  simpa only [zero, Nat.zero_add] using
    execAt layout src dst 0 mem widthAt before room (by simpa only [Nat.zero_add] using extent)

end Cslib.Circuits.Frontier.ShrinkPacking.NativePreparedOffsets

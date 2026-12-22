/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketCompare
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry

/-!
# Native arguments for a physical Batcher row comparison

The verifier derives the live-stage flag, direction and partner offset
from the rectangular stage index and absolute current row. These arguments
depend on scalar geometry and can be computed without a port or row table.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorArguments

open Layers BitonicSort

private abbrev layer : Fin 16 := 0
private abbrev depth : Fin 16 := 1
private abbrev low : Fin 16 := 2
private abbrev row : Fin 16 := 3
private abbrev offset : Fin 16 := 4
private abbrev one : Fin 16 := 5
private abbrev zero : Fin 16 := 6
private abbrev stage : Fin 16 := 7
private abbrev sub : Fin 16 := 8
private abbrev exponent : Fin 16 := 9
/-- Whether the rectangular slot holds a live comparison. -/
abbrev active : Fin 16 := 10
/-- Whether the current word is the upper member of its pair. -/
abbrev upper : Fin 16 := 11
/-- The direction of the scheduled comparison. -/
abbrev ascending : Fin 16 := 12
/-- Offset of the actual incoming partner within its bucket. -/
abbrev partner : Fin 16 := 13
private abbrev tmp : Fin 16 := 14

private def phase : Code .exact 16 :=
  .seq (.op (.exactBin .div stage layer depth)) <|
  .seq (.op (.exactBin .mod sub layer depth)) <|
  .branch (.lt stage sub)
    (.seq (.op (.const exponent 0)) (.op (.const active 0)))
    (.seq (.op (.exactBin .sub exponent stage sub)) (.op (.const active 1)))

private def testBits : Code .exact 16 :=
  .seq (.op (.exactBin .shiftRight upper row exponent)) <|
  .seq (.op (.exactBin .and upper upper one)) <|
  .seq (.op (.exactBin .add tmp stage one)) <|
  .seq (.op (.exactBin .shiftRight ascending row tmp)) <|
  .seq (.op (.exactBin .and ascending ascending one))
    (.op (.exactBin .sub ascending one ascending))

private def localPartner : Code .exact 16 :=
  .branch (.eq active zero) (.op (.copy partner offset)) <|
    .branch (.lt exponent low)
      (.seq (.op (.exactBin .shiftLeft tmp one exponent))
        (.op (.exactBin .xor partner offset tmp)))
      (.op (.copy partner offset))

/-- The fixed scalar argument preparation, with no memory access. -/
def code : Code .exact 16 := .seq phase (.seq testBits localPartner)

/-- Fixed and runtime geometry for one local comparison. -/
@[expose] def initial (d l i t o : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  ⟨![t, d, l, i, o, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- The actual direction depends on the next stage bit of the absolute row.
Clearing the switching bit cannot affect this higher bit. -/
theorem ascending_eq {d s e i : ℕ} (he : e ≤ s) (hi : i < 2 ^ d) :
    dirFn d true (s + 1) (BitonicSort.low e i) = !(i.testBit (s + 1)) := by
  by_cases hd : d ≤ s + 1
  · rw [dirFn, ite_eq_left hd,
      Nat.testBit_lt_two_pow (hi.trans_le (Nat.pow_le_pow_right (by decide) hd))]
    rfl
  · rw [dirFn, ite_eq_right hd, BitonicSort.low]
    split_ifs with hb
    · rw [Nat.testBit_sub_two_pow hb]
      simp [show s + 1 ≠ e by omega]
    · rfl

/-- A local partner only flips the low switching bit when that bit is in the bucket. -/
theorem partner_eq {h l : ℕ} (t : Fin ((h + l) * (h + l))) (o : Offset l) :
    let d := h + l
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    (Batcher.offsetAt o (Batcher.displacement d t.val).val).val =
      if j ≤ s ∧ e < l then o.val ^^^ (1 <<< e) else o.val := by
  intro d s j e
  have hp : 0 < d := Nat.pos_of_ne_zero fun hz => by have := t.isLt; simp [d, hz] at this
  have hs : s < d := (Nat.div_lt_iff_lt_mul hp).mpr t.isLt
  unfold Batcher.offsetAt Batcher.displacement
  by_cases ha : j ≤ s
  · rw [dite_eq_left ⟨ha, hs⟩]
    change o.val ^^^ (2 ^ e % 2 ^ l) = _
    by_cases hl : e < l
    · rw [ite_eq_left ⟨ha, hl⟩, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hl)]
    · rw [ite_eq_right (fun h => hl h.2),
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (Nat.le_of_not_gt hl)), Nat.xor_zero]
  · rw [dite_eq_right (fun ht => ha ht.1), ite_eq_right (fun ht => ha ht.1)]
    simp only [Nat.zero_mod, Nat.xor_zero]

/-- Live initial arguments. All scratch registers may be dirty. -/
def Args (d l i t o : ℕ) (x : Data 16) : Prop :=
  ∀ j : Fin 16, j.val ≤ 6 → x.regs j = (initial d l i t o x.mem).regs j

/-- Checked native Batcher metadata, from only the actual stage, row, and offset. -/
theorem exec_from {m d l : ℕ} (t : Fin (d * d)) (i : Fin (2 ^ d)) (o : Offset l)
    (hl : l ≤ d) (x : Data 16) (args : Args d l i.val t.val o.val x)
    (hTime : Fits m (2 ^ d)) (hStage : Fits m (d * d)) :
    let s := t.val / d
    let j := t.val % d
    let e := s - j
    ∃ y, ExecWithin m code x y 20 ∧ y.mem = x.mem ∧
      y.regs active = (decide (j ≤ s ∧ s < d)).toNat ∧
      y.regs upper = (i.val.testBit e).toNat ∧
      y.regs ascending = (dirFn d true (s + 1) (BitonicSort.low e i.val)).toNat ∧
      y.regs partner = if j ≤ s ∧ e < l then o.val ^^^ (1 <<< e) else o.val := by
  dsimp only
  unfold Args at args
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by have := t.isLt; simp [h] at this
  have hOne : Fits m 1 := hTime.of_le (Nat.two_pow_pos d)
  have hs : t.val / d < d := (Nat.div_lt_iff_lt_mul hd).mpr t.isLt
  have fs := hStage.of_le ((Nat.div_le_self t.val d).trans t.isLt.le)
  have fj := hStage.of_le ((Nat.mod_le t.val d).trans t.isLt.le)
  have fe := fs.of_le (Nat.sub_le _ (t.val % d))
  have fStage : Fits m (t.val / d + 1) := hStage.of_le (hs.trans_le (Nat.le_mul_of_pos_left d hd))
  have hf (n : ℕ) : Fits m (i.val >>> n) := (hTime.of_le i.isLt.le).of_le (Nat.shiftRight_le ..)
  have hBit (n : ℕ) : (i.val >>> n) &&& 1 = (i.val.testBit n).toNat := by
    rw [Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  have hLe (n : ℕ) : (i.val >>> n) &&& 1 ≤ 1 := hBit n ▸ Bool.toNat_le _
  have hCap (n : ℕ) : Fits m ((i.val >>> n) &&& 1) := hOne.of_le (hLe n)
  have hSub : Fits m (1 - ((i.val >>> (t.val / d + 1)) &&& 1)) := hOne.of_le (Nat.sub_le ..)
  have hShift (n : ℕ) (h : n < l) : (1 : ℕ) <<< n < 2 ^ l := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using Nat.pow_lt_pow_right (by decide) h
  have hFit := hTime.of_le (Nat.pow_le_pow_right (by decide) hl)
  have hS (n : ℕ) (h : n < l) : Fits m (1 <<< n) := hFit.of_le (hShift n h).le
  have hX (n : ℕ) (h : n < l) : Fits m (o.val ^^^ 1 <<< n) :=
    hFit.of_le (Nat.xor_lt_two_pow o.isLt (hShift n h)).le
  wram_exec [code, phase, testBits, localPartner, args, initial, Matrix.cons_val, layer, depth,
    low, row, offset, one, zero, hd, fs, fj, fe, hOne, fits_zero m, hf, fStage, hCap, hLe, hSub,
    hS, hX]
  all_goals
    wram_simp [hBit, ascending_eq (Nat.sub_le _ _) i.isLt, hs]
    cases i.val.testBit (t.val / d + 1) <;>
      simp_all [Nat.sub_eq_zero_of_le, Nat.le_of_lt, Nat.not_le_of_gt]

namespace Address

/-- The outgoing side for any ordinary row depends only on its layer. -/
def side (d low cursor layer : ℕ) : Bool :=
  decide (layer / d < d ∧ layer / d = layer % d + (cursor + low))

/-- Scalar address of an ordinary layer word in the two selected buffers. -/
def word (d low cursor layer off width : ℕ) (base : Bool → ℕ) : ℕ :=
  base (side d low cursor layer) + (layer * 2 ^ low + off) * width

/-- The scalar side agrees with the physical Batcher mask, including the last layer. -/
theorem side_eq {h low width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (k : Fin h) (t : Fin ((h + low) * (h + low) + 1)) :
    side (h + low) low k.val t.val =
      ((Batcher.schedule key h low).mask t).val.testBit k.val := by
  have lane (x : Fin (2 ^ (h + low))) :
      ((Batcher.coordinates h low x).1).val = x.val / 2 ^ low := rfl
  simp only [side, Batcher.schedule, lane, Nat.testBit_div_two_pow, Batcher.displacement]
  split_ifs with ha
  · rw [Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp only [Nat.zero_testBit, decide_eq_false_iff_not]
    omega

/-- Scalar address arithmetic matches the actual occupied word address. -/
theorem word_eq {h low sideWidth width : ℕ} {κ : Type*} [LinearOrder κ]
    (key : BitString width → κ) (k : Fin h) (base : Bool → ℕ)
    (t : Fin ((h + low) * (h + low) + 1)) (o : Offset low) :
    word (h + low) low k.val t.val o.val (sideWidth + width) base =
      BucketCompare.wordBase (Stationary.schedule sideWidth (Batcher.schedule key h low))
        k base t o := by
  simp only [word, BucketCompare.wordBase, Stationary.schedule, side_eq key k t]

private abbrev dreg : Fin 16 := 0
private abbrev size : Fin 16 := 1
private abbrev cursorShift : Fin 16 := 2
private abbrev atLayer : Fin 16 := 3
private abbrev atOffset : Fin 16 := 4
private abbrev wordWidth : Fin 16 := 5
private abbrev stay : Fin 16 := 6
private abbrev flip : Fin 16 := 7
private abbrev s : Fin 16 := 8
private abbrev j : Fin 16 := 9
private abbrev p : Fin 16 := 10
/-- The computed selected word base. -/
abbrev result : Fin 16 := 11

private def choose : Code .exact 16 :=
  .branch (.lt s dreg)
    (.seq (.op (.exactBin .add j j cursorShift)) (.branch (.eq s j)
      (.op (.copy result flip)) (.op (.copy result stay))))
    (.op (.copy result stay))

/-- One native address computation for an ordinary word. -/
def code : Code .exact 16 :=
  .seq (.op (.exactBin .div s atLayer dreg)) <|
  .seq (.op (.exactBin .mod j atLayer dreg)) <|
  .seq choose <| ram_exact[p ← atLayer * size; p ← p + atOffset;
    p ← p * wordWidth; result ← result + p]

/-- Only these geometry and runtime arguments are read by the address calculation. -/
@[expose] def initial (d low cursor layer off width : ℕ) (base : Bool → ℕ)
    (mem : ℕ → ℕ) : Data 16 :=
  ⟨![d, 2 ^ low, cursor + low, layer, off, width, base false, base true, 0, 0, 0, 0, 0, 0, 0, 0],
    mem⟩

/-- Dirty scratch is allowed for the address calculation. -/
def Args (d low cursor layer off width : ℕ) (base : Bool → ℕ) (x : Data 16) : Prop :=
  ∀ j : Fin 16, j.val ≤ 7 → x.regs j = (initial d low cursor layer off width base x.mem).regs j

/-- Checked address selection from its scalar geometry. -/
theorem exec_from {m d low cursor layer off width : ℕ} (base : Bool → ℕ) (x : Data 16)
    (args : Args d low cursor layer off width base x) (hd : 0 < d) (hw : 0 < width)
    (hLayer : Fits m layer) (hoff : Fits m (d + (cursor + low)))
    (room : ∀ b, Fits m (base b + (layer * 2 ^ low + off) * width)) :
    ∃ y, ExecWithin m code x y 14 ∧ y.mem = x.mem ∧
      y.regs result = word d low cursor layer off width base := by
  unfold Args at args
  have fs := hLayer.of_le (Nat.div_le_self layer d)
  have fj := hLayer.of_le (Nat.mod_le layer d)
  have fsum : Fits m (layer % d + (cursor + low)) :=
    hoff.of_le (Nat.add_le_add_right (Nat.mod_lt layer hd).le _)
  have fbody := (room false).of_le (Nat.le_add_left .. :
    (layer * 2 ^ low + off) * width ≤ base false + (layer * 2 ^ low + off) * width)
  have fsum' := fbody.of_le (Nat.le_mul_of_pos_right _ hw)
  have fprod : Fits m (layer * 2 ^ low) := fsum'.of_le (Nat.le_add_right ..)
  wram_exec [code, choose, args, initial, Matrix.cons_val, dreg, size, cursorShift,
    atLayer, atOffset, wordWidth, stay, flip, fs, fj, fsum, fprod, fsum', fbody, room true,
    room false] <;> wram_simp <;>
    simp_all only [word, side, true_and, false_and, decide_true, decide_false]

end Address

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.ComparatorArguments

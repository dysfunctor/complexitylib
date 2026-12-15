/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobPacketArguments
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native request header serialization

The fixed routines write width and timeout words, wrap existing bit spans, and
serialize the word-list and cut fields of the compact descriptor.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.RequestHeaderTape

open WordEmitter Turing.MultiTapeTM

/-- Install a bit tape in native memory with one word per bit. -/
@[expose] def writeBits (mem : ℕ → ℕ) (dst : ℕ) (bits : List Bool) : ℕ → ℕ :=
  writeWords mem dst (fun j : Fin bits.length => bits[j.val].toNat)

private theorem writeBits_cons (mem : ℕ → ℕ) (dst : ℕ) (b : Bool) (bs : List Bool) :
    writeBits (Function.update mem dst b.toNat) (dst + 1) bs = writeBits mem dst (b :: bs) := by
  exact writeWords_cons mem dst (fun j : Fin (bs.length + 1) => (b :: bs)[j.val].toNat)

theorem writeBits_append (mem : ℕ → ℕ) (dst : ℕ) (xs ys : List Bool) :
    writeBits (writeBits mem dst xs) (dst + xs.length) ys = writeBits mem dst (xs ++ ys) := by
  induction xs generalizing mem dst with
  | nil => rfl
  | cons b xs ih =>
    rw [← writeBits_cons, List.length_cons,
      show dst + (xs.length + 1) = dst + 1 + xs.length by omega, List.cons_append, ← writeBits_cons]
    exact ih ..

/-- The exclusive endpoint of the emitted header. -/
abbrev endReg : Fin 8 := 0

private abbrev dst : Fin 8 := endReg
private abbrev remaining : Fin 8 := 1
private abbrev digit : Fin 8 := 2
private abbrev timeout : Fin 8 := 3
private abbrev source : Fin 8 := 4
private abbrev zero : Fin 8 := 5
private abbrev one : Fin 8 := 6
private abbrev extent : Fin 8 := 7

private def pair : Code .exact 8 :=
  .seq (.op (.store dst one)) <|
  .seq (.op (.exactBin .add dst dst one)) <|
  .seq (.op (.store dst digit)) (.op (.exactBin .add dst dst one))

private def pairData (x : Data 8) (b : Bool) : Data 8 :=
  ⟨Function.update x.regs dst (x.regs dst + 2), writeBits x.mem (x.regs dst) [true, b]⟩

private theorem pair_exec {w : ℕ} (x : Data 8) (b : Bool)
    (hx : x.regs one = 1) (hb : x.regs digit = b.toNat)
    (hend : Fits w (x.regs dst + 2)) : Exec w pair x (pairData x b) 4 := by
  have hnext : Fits w (x.regs dst + 1) := hend.of_le (by omega)
  wram_exec [pair, hx, hb, hnext, hend]
  apply Data.ext
  · funext j
    by_cases hj : j = dst
    · subst j
      simp only [pairData, Data.set_regs, Data.write_regs, Function.update_self, Nat.add_assoc]
    · simp only [pairData, Data.set_regs, Data.write_regs, Function.update_of_ne hj]
  · rfl

private def plainDigit : Code .exact 8 :=
  .seq (.op (.store dst digit)) (.op (.exactBin .add dst dst one))

private def digitData (tag : Bool) (x : Data 8) (b : Bool) : Data 8 :=
  let bits := WordEmitter.stream tag [b]
  ⟨Function.update x.regs dst (x.regs dst + bits.length), writeBits x.mem (x.regs dst) bits⟩

private theorem digit_exec {w : ℕ} (tag : Bool) (x : Data 8) (b : Bool)
    (hx : x.regs one = 1) (hb : x.regs digit = b.toNat)
    (hend : Fits w (x.regs dst + (WordEmitter.stream tag [b]).length)) :
    Exec w (if tag then pair else plainDigit) x (digitData tag x b) (if tag then 4 else 2) := by
  cases tag
  · change Fits w (x.regs dst + 1) at hend
    change Exec w plainDigit x ((x.write (x.regs dst) b.toNat).set dst (x.regs dst + 1)) 2
    wram_exec [plainDigit, hx, hb, hend]
  · exact pair_exec x b hx hb hend

private def more : Cond 8 := .lt zero remaining

private def unaryStep : Code .exact 8 :=
  .seq (.op (.copy digit one)) (.op (.exactBin .sub remaining remaining one))

private def binaryStep : Code .exact 8 :=
  .seq (.op (.exactBin .and digit remaining one))
    (.op (.exactBin .shiftRight remaining remaining one))

private def closeField : Code .exact 8 :=
  .seq (.op (.store dst zero)) (.op (.exactBin .add dst dst one))

private def field (step : Code .exact 8) : Code .exact 8 :=
  .seq (.loop more (.seq step pair)) closeField

private theorem closeField_exec {w : ℕ} (x : Data 8) (ho : x.regs one = 1)
    (hz : x.regs zero = 0) (hend : Fits w (x.regs dst + 1)) :
    Exec w closeField x ⟨Function.update x.regs dst (x.regs dst + 1),
      writeBits x.mem (x.regs dst) [false]⟩ 2 := by
  wram_exec [closeField, ho, hz, hend]
  rfl

private theorem unaryStep_exec {w n : ℕ} (x : Data 8) (hR : x.regs remaining = n + 1)
    (hOne : x.regs one = 1) (hn : Fits w (n + 1)) :
    Exec w unaryStep x ((x.set digit 1).set remaining n) 2 := by
  have hn' := hn.of_le (Nat.le_succ _)
  wram_exec [unaryStep, hR, hOne, hn']

private theorem binaryStep_exec {w n : ℕ} (x : Data 8) (hR : x.regs remaining = n)
    (ho : x.regs one = 1) (hOne : Fits w 1) (hn : Fits w n) :
    Exec w binaryStep x ((x.set digit n.bodd.toNat).set remaining n.div2) 2 := by
  have hb := hOne.of_le (Bool.toNat_le n.bodd)
  have hHalf := hn.of_le (Nat.div_le_self n 2)
  have he : n &&& 1 = n.bodd.toNat := by
    simp only [Nat.and_one_is_mod, Nat.bodd, Nat.toNat_testBit, pow_zero, Nat.div_one]
  have hh : n >>> 1 = n.div2 := by simp only [Nat.shiftRight_eq_div_pow, Nat.div2_val, pow_one]
  wram_exec [binaryStep, hR, ho, he, hh, hb, hHalf]

private theorem tagBits_length (bits : List Bool) : (tagBits bits).length = 2 * bits.length := by
  simp [tagBits, Nat.mul_comm]

private theorem tagBits_cons (b : Bool) (bits : List Bool) :
    tagBits (b :: bits) = [true, b] ++ tagBits bits := by
  simp only [tagBits, List.flatMap_cons]

private theorem stream_cons (tag : Bool) (b : Bool) (bits : List Bool) :
    WordEmitter.stream tag (b :: bits) =
      WordEmitter.stream tag [b] ++ WordEmitter.stream tag bits :=
  WordEmitter.stream_append tag [b] bits

private theorem fieldLoop_exec (tag : Bool) {w : ℕ} (read : Code .exact 8)
    (observe : ℕ → List Bool) (step : ℕ → ℕ) (low : ℕ → Bool)
    (hObserveZero : observe 0 = []) (hStep : ∀ {n}, 0 < n → step n < n)
    (hObserve : ∀ {n}, 0 < n → observe n = low n :: observe (step n))
    (hRead : ∀ {n} (x : Data 8), 0 < n → x.regs remaining = n →
      x.regs one = 1 → Fits w 1 → Fits w n →
      Exec w read x ((x.set digit (low n).toNat).set remaining (step n)) 2)
    (n : ℕ) (x : Data 8) (hR : x.regs remaining = n) (hOne : x.regs one = 1)
    (hZero : x.regs zero = 0) (hn : Fits w n)
    (hEnd : Fits w (x.regs dst + (WordEmitter.stream tag (observe n)).length)) :
    ∃ y, Exec w (.loop more (.seq read (if tag then pair else plainDigit))) x y
        ((if tag then 8 else 6) * (observe n).length + 2) ∧
      y.mem = writeBits x.mem (x.regs dst) (WordEmitter.stream tag (observe n)) ∧
      y.regs dst = x.regs dst + (WordEmitter.stream tag (observe n)).length ∧ y.regs remaining = 0 ∧
      ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = x.regs j := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn0 : n = 0
    · rw [hn0] at hR ⊢
      have hStop : ¬more.Holds x := by simp [more, Cond.Holds, hZero, hR]
      rw [hObserveZero]
      cases tag <;> exact ⟨x, .loop_exit hStop, rfl, rfl, hR, fun _ _ _ _ => rfl⟩
    · have hnpos := Nat.pos_of_ne_zero hn0
      have hO := hObserve hnpos
      rw [hO, stream_cons, List.length_append] at hEnd
      have hKeep : more.Holds x := by simp [more, Cond.Holds, hZero, hR, hnpos]
      let a := (x.set digit (low n).toNat).set remaining (step n)
      let b := digitData tag a (low n)
      have hA : Exec w read x a 2 := hRead x hnpos hR hOne (hn.of_le hnpos) hn
      have hB : Exec w (if tag then pair else plainDigit) a b (if tag then 4 else 2) :=
        digit_exec tag a (low n) hOne rfl (hEnd.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _))
      have hbDst : b.regs dst = x.regs dst + (WordEmitter.stream tag [low n]).length := rfl
      have hbFrame (j : Fin 8) (hd : j ≠ dst) (hr : j ≠ remaining) (ht : j ≠ digit) :
          b.regs j = x.regs j := by
        simp only [b, digitData, a, Data.set_regs, Function.update_of_ne hd,
          Function.update_of_ne hr, Function.update_of_ne ht]
      obtain ⟨y, hy, hm, hDst, hyR, hyFrame⟩ :=
        ih _ (hStep hnpos) b rfl hOne hZero (hn.of_le (hStep hnpos).le)
          (by rw [hbDst, Nat.add_assoc]; exact hEnd)
      refine ⟨y, ?_, ?_, ?_, hyR, fun j hd hr ht => (hyFrame j hd hr ht).trans (hbFrame j hd hr ht)⟩
      · have run := Exec.loop_iter hKeep (hA.seq hB) hy
        rw [hO, List.length_cons, Nat.mul_add, Nat.mul_one]
        convert run using 1
        split <;> omega
      · rw [hO, stream_cons, hm, hbDst]
        exact writeBits_append x.mem (x.regs dst) _ _
      · rw [hO, stream_cons, hDst, hbDst, List.length_append, Nat.add_assoc]

private theorem finishField_exec {w : ℕ} (read : Code .exact 8) (x y : Data 8)
    (bits : List Bool)
    (hExec : Exec w (.loop more (.seq read pair)) x y (8 * bits.length + 2))
    (hMem : y.mem = writeBits x.mem (x.regs dst) (tagBits bits))
    (hDst : y.regs dst = x.regs dst + (tagBits bits).length)
    (hFrame : ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = x.regs j)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hEnd : Fits w (x.regs dst + (Cslib.Encoding.delimit bits).length)) :
    ∃ z, Exec w (field read) x z (8 * bits.length + 4) ∧
      z.mem = writeBits x.mem (x.regs dst) (Cslib.Encoding.delimit bits) ∧
      z.regs dst = x.regs dst + (Cslib.Encoding.delimit bits).length ∧
      ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → z.regs j = x.regs j := by
  have he : (Cslib.Encoding.delimit bits).length = 2 * bits.length + 1 := length_delimit _
  have hf : Fits w (y.regs dst + 1) := by rwa [hDst, tagBits_length, Nat.add_assoc, ← he]
  have h1 := (hFrame one (by decide) (by decide) (by decide)).trans hOne
  have h0 := (hFrame zero (by decide) (by decide) (by decide)).trans hZero
  let z : Data 8 := ⟨Function.update y.regs dst (y.regs dst + 1),
    writeBits y.mem (y.regs dst) [false]⟩
  refine ⟨z, hExec.seq (closeField_exec y h1 h0 hf), ?_, ?_, ?_⟩
  · change writeBits y.mem (y.regs dst) [false] = _
    rw [hMem, hDst, writeBits_append, delimit_eq_tagBits]
  · change Function.update y.regs dst (y.regs dst + 1) dst = _
    simp only [Function.update_self, hDst, tagBits_length, he, Nat.add_assoc]
  · intro j hj hr hd
    exact (Function.update_of_ne hj ..).trans (hFrame j hj hr hd)

private theorem unaryField_exec {w : ℕ} (x : Data 8) (n : ℕ)
    (hR : x.regs remaining = n) (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hn : Fits w n) (hEnd : Fits w (x.regs dst + (Cslib.Encoding.delimit (encUnary n)).length)) :
    ∃ y, Exec w (field unaryStep) x y (8 * n + 4) ∧
      y.mem = writeBits x.mem (x.regs dst) (Cslib.Encoding.delimit (encUnary n)) ∧
      y.regs dst = x.regs dst + (Cslib.Encoding.delimit (encUnary n)).length ∧
      ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = x.regs j := by
  let obs := fun n => List.replicate n true
  have he {m : ℕ} (hm : 0 < m) : obs m = true :: obs (m - 1) := by
    cases m
    · omega
    · rfl
  have hRead {m : ℕ} (s : Data 8) (hm : 0 < m) (hRm : s.regs remaining = m)
      (hOne : s.regs one = 1) (_ : Fits w 1) (hFit : Fits w m) :
      Exec w unaryStep s ((s.set digit true.toNat).set remaining (m - 1)) 2 := by
    cases m
    · omega
    · exact unaryStep_exec s hRm hOne hFit
  have hf : Fits w (x.regs dst + (tagBits (obs n)).length) := hEnd.of_le (by
    simp only [obs, tagBits_length, List.length_replicate, length_delimit, encUnary_apply]
    omega)
  obtain ⟨y, hy, hm, hp, _, hr⟩ := fieldLoop_exec true unaryStep obs (· - 1) (fun _ => true)
    rfl (fun hm => by omega) he hRead n x hR hOne hZero hn hf
  have h := finishField_exec unaryStep x y (obs n) hy hm hp hr hOne hZero hEnd
  simpa only [obs, encUnary_apply, List.length_replicate] using h

private theorem bits_nonzero {n : ℕ} (hn : 0 < n) :
    n.bits = n.bodd :: n.div2.bits := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n h => rw [Nat.bits_append_bit _ _ h, Nat.bodd_bit, Nat.div2_bit]

private theorem binaryField_exec {w : ℕ} (x : Data 8) (n : ℕ)
    (hR : x.regs remaining = n) (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hn : Fits w n) (hEnd : Fits w (x.regs dst + (Cslib.Encoding.delimit (encNat n)).length)) :
    ∃ y, Exec w (field binaryStep) x y (8 * n.bits.length + 4) ∧
      y.mem = writeBits x.mem (x.regs dst) (Cslib.Encoding.delimit (encNat n)) ∧
      y.regs dst = x.regs dst + (Cslib.Encoding.delimit (encNat n)).length ∧
      ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = x.regs j := by
  have hf : Fits w (x.regs dst + (tagBits n.bits).length) := hEnd.of_le (by
    simp only [tagBits_length, length_delimit, encNat_apply]
    omega)
  obtain ⟨y, hy, hm, hp, _, hr⟩ := fieldLoop_exec true binaryStep Nat.bits Nat.div2 Nat.bodd
    Nat.zero_bits (fun h => Nat.binaryRec_decreasing (Nat.ne_of_gt h))
    bits_nonzero (fun x _ hR hOne => binaryStep_exec x hR hOne)
    n x hR hOne hZero hn hf
  exact finishField_exec binaryStep x y n.bits hy hm hp hr hOne hZero hEnd

/-- Serialize one numeric field with its delimiter. -/
def binaryFieldCode : Code .exact 8 := field binaryStep

/-- Serialize canonical binary digits with no list delimiter. -/
def binaryDigitsCode : Code .exact 8 := .loop more (.seq binaryStep plainDigit)

private theorem binaryDigits_exec {w : ℕ} (n : ℕ) (x : Data 8)
    (hR : x.regs remaining = n) (hOne : x.regs one = 1)
    (hZero : x.regs zero = 0) (hFit : Fits w n) (hEnd : Fits w (x.regs dst + n.bits.length)) :
    ∃ y, Exec w binaryDigitsCode x y (6 * n.bits.length + 2) ∧
      y.mem = writeBits x.mem (x.regs dst) n.bits ∧
      y.regs dst = x.regs dst + n.bits.length ∧
      ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hp, _, hr⟩ := fieldLoop_exec false binaryStep Nat.bits Nat.div2 Nat.bodd
    Nat.zero_bits (fun h => Nat.binaryRec_decreasing (Nat.ne_of_gt h))
    bits_nonzero (fun x _ hR hOne => binaryStep_exec x hR hOne)
    n x hR hOne hZero hFit hEnd
  exact ⟨y, hy, hm, hp, hr⟩

/-- Initial registers for constructing the entire header. The last two inputs name
the existing descriptor body, to be framed after the native width and timeout. -/
@[expose] def initial (mem : ℕ → ℕ) (target width ticks body words : ℕ) : Data 8 :=
  ⟨![target, width, 0, ticks, body, 0, 1, words], mem⟩

/-- A numeric field starts with the value and destination in their native registers. -/
@[expose] def numericFieldInput (mem : ℕ → ℕ) (target value : ℕ) : Data 8 :=
  initial mem target value 0 0 0

/-- The exact numeric-field writer produces the delimited binary representation. -/
theorem binaryFieldCode_exec {w : ℕ} (mem : ℕ → ℕ) (target value : ℕ)
    (hValue : Fits w value)
    (hEnd : Fits w (target + (Cslib.Encoding.delimit (encNat value)).length)) :
    ∃ y, Exec w binaryFieldCode (numericFieldInput mem target value) y
        (8 * value.bits.length + 4) ∧
      y.mem = writeBits mem target (Cslib.Encoding.delimit (encNat value)) ∧
      y.regs endReg = target + (Cslib.Encoding.delimit (encNat value)).length := by
  obtain ⟨y, hy, hm, hp, _⟩ := binaryField_exec (numericFieldInput mem target value)
    value rfl rfl rfl hValue hEnd
  exact ⟨y, hy, hm, hp⟩

/-- The final field of a nested raw cut omits the delimiter. This native encoder
writes exactly its canonical little-endian binary tape. -/
theorem binaryDigitsCode_exec {w : ℕ} (mem : ℕ → ℕ) (target value : ℕ)
    (hValue : Fits w value) (hEnd : Fits w (target + value.bits.length)) :
    ∃ y, Exec w binaryDigitsCode (numericFieldInput mem target value) y
        (6 * value.bits.length + 2) ∧
      y.mem = writeBits mem target value.bits ∧ y.regs endReg = target + value.bits.length := by
  obtain ⟨y, hy, hm, hp, _⟩ :=
    binaryDigits_exec value (numericFieldInput mem target value) rfl rfl rfl hValue hEnd
  exact ⟨y, hy, hm, hp⟩

/-- The unary width and canonical binary timeout, with their own terminators. -/
@[expose] def numericHeader (width ticks : ℕ) : List Bool :=
  Cslib.Encoding.delimit (encUnary width) ++ Cslib.Encoding.delimit (encNat ticks)

/-- Native width and timeout fields from the request registers. -/
def prefixCode : Code .exact 8 :=
  .seq (field unaryStep) (.seq (.op (.copy remaining timeout)) (field binaryStep))

/-- The native program writes both numeric fields in their true request format.
Its cost is linear in the output unary width and the timeout's binary length. -/
private theorem prefix_exec {w : ℕ} (mem : ℕ → ℕ) (target width ticks body words : ℕ)
    (hWidth : Fits w width) (hTicks : Fits w ticks)
    (hEnd : Fits w (target + (numericHeader width ticks).length)) :
    ∃ y, Exec w prefixCode (initial mem target width ticks body words) y
      (8 * (width + ticks.bits.length) + 9) ∧
      y.mem = writeBits mem target (numericHeader width ticks) ∧
      y.regs dst = target + (numericHeader width ticks).length ∧ y.regs source = body ∧
      y.regs extent = words ∧ y.regs zero = 0 ∧ y.regs one = 1 := by
  let x := initial mem target width ticks body words
  let first := Cslib.Encoding.delimit (encUnary width)
  let second := Cslib.Encoding.delimit (encNat ticks)
  have hFirst : Fits w (target + first.length) := hEnd.of_le (by
    simp only [first, numericHeader, List.length_append]
    omega)
  obtain ⟨y, hY, hm, hDst, hr⟩ := unaryField_exec x width rfl rfl rfl hWidth hFirst
  have hTime : y.regs timeout = ticks := hr timeout (by decide) (by decide) (by decide)
  let z := y.set remaining ticks
  have hZ : Exec w (.op (.copy remaining timeout) : Code .exact 8) y z 1 := by
    apply Exec.op
    simp only [Op.eval, hTime, z]
  have hzFrame (j : Fin 8) (hj : j ≠ remaining) : z.regs j = y.regs j := by
    simp only [z, Data.set_regs, Function.update_of_ne hj]
  have hz0 : z.regs zero = 0 := by
    exact (hzFrame zero (by decide)).trans
      (hr zero (by decide) (by decide) (by decide))
  have hz1 : z.regs one = 1 := by
    exact (hzFrame one (by decide)).trans
      (hr one (by decide) (by decide) (by decide))
  have hzDst : z.regs dst = target + first.length :=
    (hzFrame dst (by decide)).trans hDst
  have hSecond : Fits w (z.regs dst + second.length) := by
    rw [hzDst, Nat.add_assoc]
    simpa only [numericHeader, List.length_append] using hEnd
  have hRemain : z.regs remaining = ticks := by simp only [z, Data.set_regs, Function.update_self]
  obtain ⟨b, hb, hbm, hbd, hbr⟩ := binaryField_exec z ticks hRemain
    hz1 hz0 hTicks hSecond
  have hRun := hY.seq (hZ.seq hb)
  have hbAt : ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → b.regs j = x.regs j := by
    intro j hd hr' ht
    exact (hbr j hd hr' ht).trans ((hzFrame j hr').trans (hr j hd hr' ht))
  refine ⟨b, ?_, ?_, ?_, hbAt source (by decide) (by decide) (by decide),
    hbAt extent (by decide) (by decide) (by decide),
    hbAt zero (by decide) (by decide) (by decide),
    hbAt one (by decide) (by decide) (by decide)⟩
  · rw [show 8 * (width + ticks.bits.length) + 9 =
      (8 * width + 4) + (1 + (8 * ticks.bits.length + 4)) by omega]
    exact hRun
  · have hzMem : z.mem = y.mem := rfl
    have hxMem : x.mem = mem := rfl
    have hxDst : x.regs dst = target := rfl
    rw [hbm, hzMem, hm, hxMem, hxDst, hzDst]
    exact writeBits_append mem target first second
  · rw [hbd, hzDst, numericHeader, List.length_append, Nat.add_assoc]

/-- Reading a written header cell returns its actual Boolean symbol. -/
theorem writeBits_read (mem : ℕ → ℕ) (dst : ℕ) (bits : List Bool) (i : Fin bits.length) :
    writeBits mem dst bits (dst + i.val) = bits[i.val].toNat :=
  writeWords_add_fin mem dst _ i

/-- Installing the header preserves memory below the header address. -/
theorem writeBits_before (mem : ℕ → ℕ) (dst : ℕ) (bits : List Bool) {j : ℕ} (hj : j < dst) :
    writeBits mem dst bits j = mem j :=
  writeWords_of_not_owns (fun h => (Nat.not_le_of_gt hj) h.1)

private def bodyStep : Code .exact 8 :=
  .seq (.op (.load digit source)) <|
  .seq (.op (.exactBin .add source source one)) (.op (.exactBin .sub remaining remaining one))

private theorem transferLoop_exec (tag : Bool) {w src : ℕ} (bits : List Bool) (x : Data 8)
    (hs : x.regs source = src) (hr : x.regs remaining = bits.length)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hInput : ∀ j : Fin bits.length, x.mem (src + j.val) = bits[j.val].toNat)
    (hSep : src + bits.length ≤ x.regs dst)
    (hEnd : Fits w (x.regs dst + (WordEmitter.stream tag bits).length)) :
    ∃ y, Exec w (.loop more (.seq bodyStep (if tag then pair else plainDigit))) x y
        ((if tag then 9 else 7) * bits.length + 2) ∧
      y.mem = writeBits x.mem (x.regs dst) (WordEmitter.stream tag bits) ∧
      y.regs dst = x.regs dst + (WordEmitter.stream tag bits).length ∧
      y.regs zero = 0 ∧ y.regs one = 1 := by
  induction bits generalizing src x with
  | nil =>
    have hStop : ¬more.Holds x := by simp [more, Cond.Holds, hz, hr]
    cases tag <;> exact ⟨x, .loop_exit hStop, rfl, rfl, hz, ho⟩
  | cons b bs ih =>
    have hMore : more.Holds x := by simp [more, Cond.Holds, hz, hr]
    let a := ((x.set digit b.toNat).set source (src + 1)).set remaining bs.length
    have hBit : x.mem src = b.toNat := by simpa using hInput ⟨0, by simp⟩
    rw [stream_cons, List.length_append] at hEnd
    simp only [List.length_cons] at hSep
    have hSrcFit : Fits w (src + 1) := hEnd.of_le (by omega)
    have hLenFit : Fits w bs.length := hEnd.of_le (by omega)
    have ha : Exec w bodyStep x a 3 := by
      wram_exec [bodyStep, hs, hr, ho, hBit, hSrcFit, hLenFit, List.length_cons]
    let c := digitData tag a b
    have hc : Exec w (if tag then pair else plainDigit) a c (if tag then 4 else 2) :=
      digit_exec tag a b ho rfl (hEnd.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _))
    have hSrc : c.regs source = src + 1 := rfl
    have hRem : c.regs remaining = bs.length := rfl
    have hZero : c.regs zero = 0 := hz
    have hOne : c.regs one = 1 := ho
    have hDst : c.regs dst = x.regs dst + (WordEmitter.stream tag [b]).length := rfl
    have hMem : c.mem = writeBits x.mem (x.regs dst) (WordEmitter.stream tag [b]) := rfl
    have hTail (j : Fin bs.length) : c.mem (src + 1 + j.val) = bs[j.val].toNat := by
      have hj := j.isLt
      have hBelow : src + 1 + j.val < x.regs dst := by omega
      rw [hMem, writeBits_before _ _ _ hBelow]
      simpa [Nat.add_assoc, Nat.add_comm 1 j.val] using hInput ⟨j.val + 1, by simp⟩
    have hEnd' : Fits w (c.regs dst + (WordEmitter.stream tag bs).length) := by
      rw [hDst, Nat.add_assoc]
      exact hEnd
    obtain ⟨y, hy, hm, hyDst, hyZero, hyOne⟩ :=
      ih c hSrc hRem hZero hOne hTail (by rw [hDst]; omega) hEnd'
    refine ⟨y, ?_, ?_, ?_, hyZero, hyOne⟩
    · have run := Exec.loop_iter hMore (ha.seq hc) hy
      rw [List.length_cons, Nat.mul_add, Nat.mul_one]
      convert run using 1
      split <;> omega
    · rw [stream_cons, hm, hMem, hDst]
      exact writeBits_append x.mem (x.regs dst) _ _
    · rw [stream_cons, hyDst, hDst, List.length_append, Nat.add_assoc]

private theorem bodyLoop_exec {w src : ℕ} (bits : List Bool) (x : Data 8)
    (hs : x.regs source = src) (hr : x.regs remaining = bits.length)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hInput : ∀ j : Fin bits.length, x.mem (src + j.val) = bits[j.val].toNat)
    (hSep : src + bits.length ≤ x.regs dst)
    (hEnd : Fits w (x.regs dst + 2 * bits.length)) :
    ∃ y, Exec w (.loop more (.seq bodyStep pair)) x y (9 * bits.length + 2) ∧
      y.mem = writeBits x.mem (x.regs dst) (tagBits bits) ∧
      y.regs dst = x.regs dst + 2 * bits.length ∧ y.regs zero = 0 ∧ y.regs one = 1 := by
  simpa only [WordEmitter.stream, ite_true, tagBits_length] using
    transferLoop_exec true bits x hs hr hz ho hInput hSep
      (by simpa only [WordEmitter.stream, ite_true, tagBits_length] using hEnd)

/-- Copy a physical bit segment without framing it and return the exclusive endpoint. -/
def copyBitsCode : Code .exact 8 := .loop more (.seq bodyStep plainDigit)

/-- The existing bit tape stays below its copy in the same memory. -/
theorem copyBitsCode_exec {w : ℕ} (mem : ℕ → ℕ) (target base : ℕ) (bits : List Bool)
    (hRead : ∀ j : Fin bits.length, mem (base + j.val) = bits[j.val].toNat)
    (hSep : base + bits.length ≤ target) (hEnd : Fits w (target + bits.length)) :
    ∃ y, Exec w copyBitsCode (initial mem target bits.length 0 base 0) y
        (7 * bits.length + 2) ∧
      y.mem = writeBits mem target bits ∧ y.regs endReg = target + bits.length := by
  obtain ⟨y, hy, hm, hp, _, _⟩ :=
    transferLoop_exec false bits (initial mem target bits.length 0 base 0)
      rfl rfl rfl rfl hRead hSep hEnd
  exact ⟨y, hy, hm, hp⟩

/-- Native header components are joined in the same physical bit tape. -/
def code : Code .exact 8 :=
  .seq prefixCode (.seq (.op (.copy remaining extent)) (.loop more (.seq bodyStep pair)))

/-- The unclosed outer frame is followed by the cropped literals in the actual job issuer. -/
@[expose] def header (width ticks : ℕ) (body : List Bool) : List Bool :=
  numericHeader width ticks ++ tagBits body

/-- Consume the encoded descriptor body from its physical input range and write the
full request header. The width and timeout need only be supplied as native words. -/
theorem code_exec {w : ℕ} (mem : ℕ → ℕ) (target width ticks base : ℕ) (body : List Bool)
    (hWidth : Fits w width) (hTicks : Fits w ticks)
    (hInput : ∀ j : Fin body.length, mem (base + j.val) = body[j.val].toNat)
    (hSep : base + body.length ≤ target)
    (hEnd : Fits w (target + (header width ticks body).length)) :
    ∃ y, Exec w code (initial mem target width ticks base body.length) y
        (8 * (width + ticks.bits.length) + 9 * body.length + 12) ∧
      y.mem = writeBits mem target (header width ticks body) ∧
      y.regs endReg = target + (header width ticks body).length := by
  have hFirst : Fits w (target + (numericHeader width ticks).length) := hEnd.of_le (by
    simp only [header, List.length_append]
    omega)
  obtain ⟨a, ha, hm, haddr, hs, hn, h0, h1⟩ :=
    prefix_exec mem target width ticks base body.length hWidth hTicks hFirst
  let x := a.set remaining body.length
  have hx : Exec w (.op (.copy remaining extent) : Code .exact 8) a x 1 := by
    apply Exec.op
    simp only [Op.eval, hn, x]
  have xFrame (j : Fin 8) (hj : j ≠ remaining) : x.regs j = a.regs j := by
    simp only [x, Data.set_regs, Function.update_of_ne hj]
  have xsrc : x.regs source = base := (xFrame source (by decide)).trans hs
  have xDst : x.regs dst = target + (numericHeader width ticks).length :=
    (xFrame dst (by decide)).trans haddr
  have xInput (j : Fin body.length) : x.mem (base + j.val) = body[j.val].toNat := by
    have hj := j.isLt
    change a.mem (base + j.val) = _
    rw [hm, writeBits_before _ _ _ (by omega : base + j.val < target)]
    exact hInput j
  have xFit : Fits w (x.regs dst + 2 * body.length) := by
    rw [xDst, Nat.add_assoc]
    simpa only [header, List.length_append, tagBits_length] using hEnd
  have xRemain : x.regs remaining = body.length := by
    simp only [x, Data.set_regs, Function.update_self]
  obtain ⟨y, hy, hym, hyDst, _, _⟩ := bodyLoop_exec body x xsrc xRemain
    ((xFrame zero (by decide)).trans h0) ((xFrame one (by decide)).trans h1)
    xInput (by rw [xDst]; omega) xFit
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show 8 * (width + ticks.bits.length) + 9 * body.length + 12 =
      (8 * (width + ticks.bits.length) + 9) + (1 + (9 * body.length + 2)) by omega]
    exact ha.seq (hx.seq hy)
  · have xm : x.mem = a.mem := rfl
    rw [hym, xm, hm, xDst, writeBits_append]
    rfl
  · rw [hyDst, xDst, header, List.length_append, tagBits_length, Nat.add_assoc]

private def moreWords : Cond 8 := .lt zero extent

private def readWord : Code .exact 8 :=
  .seq (.op (.load remaining source)) <|
  .seq (.op (.exactBin .add source source one)) (.op (.exactBin .sub extent extent one))

/-- Write the canonical list of natural numbers from a consecutive native source array. -/
def wordListCode : Code .exact 8 := .loop moreWords (.seq readWord (field binaryStep))

/-- The two cursors name the source words and the destination bits. -/
@[expose] def wordListInput (mem : ℕ → ℕ) (target base count : ℕ) : Data 8 :=
  initial mem target 0 0 base count

/-- Exact native charge to load each source word and emit its delimited binary digits. -/
@[expose] def wordListTicks (words : List ℕ) : ℕ :=
  8 * (words.map (fun n => n.bits.length)).sum + 9 * words.length + 2

private theorem wordList_cons_exec {w base : ℕ} (words : List ℕ) (x : Data 8)
    (hs : x.regs source = base) (hr : x.regs extent = words.length)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hRead : ∀ j : Fin words.length, x.mem (base + j.val) = words[j.val])
    (hFit : ∀ j : Fin words.length, Fits w words[j.val])
    (hSep : base + words.length ≤ x.regs dst)
    (hEnd : Fits w (x.regs dst + (Cslib.Encoding.encList encNat words).length)) :
    ∃ y, Exec w wordListCode x y (wordListTicks words) ∧
      y.mem = writeBits x.mem (x.regs dst) (Cslib.Encoding.encList encNat words) ∧
      y.regs endReg = x.regs dst + (Cslib.Encoding.encList encNat words).length := by
  induction words generalizing base x with
  | nil =>
    have hStop : ¬moreWords.Holds x := by simp [moreWords, Cond.Holds, hz, hr]
    exact ⟨x, .loop_exit hStop, rfl, rfl⟩
  | cons n ns ih =>
    let bits := Cslib.Encoding.delimit (encNat n)
    let tail := Cslib.Encoding.encList encNat ns
    have hEnc : Cslib.Encoding.encList encNat (n :: ns) = bits ++ tail := rfl
    have hMore : moreWords.Holds x := by simp [moreWords, Cond.Holds, hz, hr]
    let a := ((x.set remaining n).set source (base + 1)).set extent ns.length
    have hWord : x.mem base = n := by simpa using hRead ⟨0, by simp⟩
    have hn : Fits w n := hFit ⟨0, by simp⟩
    have hSource : Fits w (base + 1) := hEnd.of_le (by
      simp only [List.length_cons] at hSep
      omega)
    have hLen : Fits w ns.length := hEnd.of_le (by
      simp only [List.length_cons] at hSep
      omega)
    have ha : Exec w readWord x a 3 := by
      wram_exec [readWord, hs, hr, ho, hWord, hn, hSource, hLen, List.length_cons]
    have hDst : a.regs dst = x.regs dst := by simp [a, dst, endReg, remaining, source, extent]
    have haEnd : Fits w (a.regs dst + bits.length) := hEnd.of_le (by
      simp only [hEnc, hDst, List.length_append]
      omega)
    obtain ⟨b, hb, hm, hp, hf⟩ := binaryField_exec a n
      (by simp [a, remaining, source, extent]) (by simp [a, one, remaining, source, extent, ho])
      (by simp [a, zero, remaining, source, extent, hz]) hn haEnd
    change b.mem = writeBits a.mem (a.regs dst) bits at hm
    change b.regs dst = a.regs dst + bits.length at hp
    rw [hDst] at hm hp
    have hfSource : b.regs source = base + 1 := by
      rw [hf source (by decide) (by decide) (by decide)]
      simp [a, source, extent]
    have hfExtent : b.regs extent = ns.length := by
      rw [hf extent (by decide) (by decide) (by decide)]
      simp [a]
    have hfZero : b.regs zero = 0 := by
      rw [hf zero (by decide) (by decide) (by decide)]
      simp [a, zero, remaining, source, extent, hz]
    have hfOne : b.regs one = 1 := by
      rw [hf one (by decide) (by decide) (by decide)]
      simp [a, one, remaining, source, extent, ho]
    have hRead' (j : Fin ns.length) : b.mem (base + 1 + j.val) = ns[j.val] := by
      have hj := j.isLt
      rw [hm, writeBits_before _ _ _ (by simp only [List.length_cons] at hSep; omega)]
      exact (congrArg x.mem (by simp only [Fin.val_succ]; omega :
        base + 1 + j.val = base + j.succ.val)).trans (hRead j.succ)
    have hFit' (j : Fin ns.length) : Fits w ns[j.val] := hFit j.succ
    have hSep' : base + 1 + ns.length ≤ b.regs dst := by
      rw [hp]
      simp only [List.length_cons] at hSep
      omega
    have hEnd' : Fits w (b.regs dst + tail.length) := by
      rw [hEnc, List.length_append] at hEnd
      rwa [hp, Nat.add_assoc]
    obtain ⟨y, hy, hym, hyp⟩ := ih b hfSource hfExtent hfZero hfOne hRead' hFit' hSep' hEnd'
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [show wordListTicks (n :: ns) = (3 + (8 * n.bits.length + 4)) +
          wordListTicks ns + 2 by
        simp only [wordListTicks, List.length_cons, List.map_cons, List.sum_cons]
        omega]
      exact Exec.loop_iter hMore (ha.seq hb) hy
    · rw [hym, hm, hp, writeBits_append]
      rfl
    · rw [hyp, hp, hEnc, List.length_append, Nat.add_assoc]

/-- The exact native list encoder preserves the source and writes the bit span
expected by the nested RawFrame fields. -/
theorem wordListCode_exec {w : ℕ} (mem : ℕ → ℕ) (target base : ℕ) (words : List ℕ)
    (hRead : ∀ j : Fin words.length, mem (base + j.val) = words[j.val])
    (hFit : ∀ j : Fin words.length, Fits w words[j.val])
    (hSep : base + words.length ≤ target)
    (hEnd : Fits w (target + (Cslib.Encoding.encList encNat words).length)) :
    ∃ y, Exec w wordListCode (wordListInput mem target base words.length) y (wordListTicks words) ∧
      y.mem = writeBits mem target (Cslib.Encoding.encList encNat words) ∧
      y.regs endReg = target + (Cslib.Encoding.encList encNat words).length :=
  wordList_cons_exec words _ rfl rfl rfl rfl hRead hFit hSep hEnd

/-- Add the canonical delimiter around a bit tape in a separate span. -/
def wrapCode : Code .exact 8 :=
  .seq (.loop more (.seq bodyStep pair)) closeField

/-- A native read of the source bit tape followed by its delimited representation. -/
theorem wrapCode_exec {w : ℕ} (mem : ℕ → ℕ) (target base : ℕ) (bits : List Bool)
    (hRead : ∀ j : Fin bits.length, mem (base + j.val) = bits[j.val].toNat)
    (hSep : base + bits.length ≤ target)
    (hEnd : Fits w (target + (Cslib.Encoding.delimit bits).length)) :
    ∃ y, Exec w wrapCode (initial mem target bits.length 0 base 0) y (9 * bits.length + 4) ∧
      y.mem = writeBits mem target (Cslib.Encoding.delimit bits) ∧
      y.regs endReg = target + (Cslib.Encoding.delimit bits).length := by
  let x := initial mem target bits.length 0 base 0
  have hTarget : x.regs dst = target := rfl
  have hf : Fits w (x.regs dst + 2 * bits.length) :=
    hEnd.of_le (by simp only [hTarget, length_delimit]; omega)
  obtain ⟨y, hy, hm, hp, hZero, hOne⟩ := bodyLoop_exec bits x rfl rfl rfl rfl hRead hSep hf
  rw [hTarget] at hm hp
  have hLast : Fits w (y.regs dst + 1) := by
    rw [hp, Nat.add_assoc, ← length_delimit]
    exact hEnd
  let z : Data 8 := ⟨Function.update y.regs dst (y.regs dst + 1), writeBits y.mem (y.regs dst)
    [false]⟩
  refine ⟨z, hy.seq (closeField_exec y hOne hZero hLast), ?_, ?_⟩
  · change writeBits y.mem (y.regs dst) [false] = _
    rw [hm, hp, ← tagBits_length, writeBits_append, delimit_eq_tagBits]
    rfl
  · change Function.update y.regs dst (y.regs dst + 1) dst = _
    simp only [Function.update_self, hp, length_delimit, Nat.add_assoc]

/-- Run a native bit producer and wrap its output, obtaining the length from its end register. -/
def wrapWrittenAtCode {r m : ℕ} (writer : Code .exact m) (writerEnd : Fin m)
    (items : Fin m ↪ Fin r) (wrap : Fin 8 ↪ Fin r) : Code .exact r :=
  .seq (writer.rename items) <|
  .seq (.op (.exactBin .sub (wrap remaining) (items writerEnd) (wrap source)))
    (wrapCode.rename wrap)

/-- The bit span written by a native producer supplies the actual source for the wrapping
pass. The producer may also use a disjoint temporary span. -/
theorem wrapWrittenAtCode_exec {w r m ticks : ℕ} (writer : Code .exact m) (writerEnd : Fin m)
    (items : Fin m ↪ Fin r) (wrap : Fin 8 ↪ Fin r) (disjoint : ∀ i j, items i ≠ wrap j)
    (x : Data r) (a : Data m) (scratch target spare : ℕ) (bits : List Bool)
    (hSep : scratch + bits.length ≤ target)
    (hEnd : Fits w (target + (Cslib.Encoding.delimit bits).length))
    (hWrap : x.comap wrap = initial x.mem target spare 0 scratch 0)
    (ha : Exec w writer (x.comap items) a ticks)
    (hReadBits : ∀ j : Fin bits.length, a.mem (scratch + j.val) = bits[j.val].toNat)
    (hp : a.regs writerEnd = scratch + bits.length) :
    ∃ y, Exec w (wrapWrittenAtCode writer writerEnd items wrap) x y
        (ticks + 1 + (9 * bits.length + 4)) ∧
      y.mem = writeBits a.mem target (Cslib.Encoding.delimit bits) ∧
      y.regs (wrap endReg) = target + (Cslib.Encoding.delimit bits).length ∧
      ∀ j, (∀ i, items i ≠ j) → (∀ i, wrap i ≠ j) → y.regs j = x.regs j := by
  have hScratch : Fits w (scratch + bits.length) := hEnd.of_le (by omega)
  let b := a.extend items x
  let c := b.set (wrap remaining) bits.length
  have hA := ha.rename items.injective
  have hPtr : b.regs (items writerEnd) = scratch + bits.length :=
    (Data.extend_regs_of_eq items.injective a x _ _ rfl).trans hp
  have hFrame (j : Fin 8) : b.regs (wrap j) = x.regs (wrap j) :=
    Data.extend_regs_of_forall_ne a x _ (fun i => disjoint i j)
  have hBase : b.regs (wrap source) = scratch :=
    (hFrame source).trans (congrArg (fun st : Data 8 => st.regs source) hWrap)
  have hB :
      Exec w (.op (.exactBin .sub (wrap remaining) (items writerEnd) (wrap source))) b c 1 := by
    apply ExactLog.exec_exactBin _ (hScratch.of_le (Nat.le_add_left ..))
    rw [hPtr, hBase]
    simp only [BinOp.evalExact, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have hC : c.comap wrap = initial a.mem target bits.length 0 scratch 0 := by
    rw [show c = b.set (wrap remaining) bits.length from rfl, Data.comap_set wrap.injective]
    apply Data.ext
    · funext j
      change Function.update (fun i => b.regs (wrap i)) remaining bits.length j = _
      have hRegs : (fun i => b.regs (wrap i)) = (initial x.mem target spare 0 scratch 0).regs :=
        funext (fun i => (hFrame i).trans (congrArg (fun st : Data 8 => st.regs i) hWrap))
      rw [hRegs]
      fin_cases j <;> rfl
    · rfl
  obtain ⟨z, hz, hZMem, hZEnd⟩ := wrapCode_exec a.mem target scratch bits hReadBits hSep hEnd
  refine ⟨z.extend wrap c, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact hA.seq (hB.seq ((hC.symm ▸ hz).rename wrap.injective))
  · exact hZMem
  · exact (Data.extend_regs_of_eq wrap.injective z c _ _ rfl).trans hZEnd
  · intro j hItem hOther
    have hc : c.regs j = b.regs j := Function.update_of_ne (Ne.symm (hOther remaining)) ..
    exact (Data.extend_regs_of_forall_ne z c j hOther).trans
      (hc.trans (Data.extend_regs_of_forall_ne a x j hItem))

/-- Wrap a producer using the ordinary eight-register cursor convention. -/
def wrapWrittenCode {r : ℕ} (writer : Code .exact 8)
    (items wrap : Fin 8 ↪ Fin r) : Code .exact r :=
  wrapWrittenAtCode writer endReg items wrap

/-- Wrap a writer's actual output span in the same native execution. Its endpoint
supplies the length of the wrapping pass. -/
theorem wrapWrittenCode_exec {w r ticks : ℕ} (writer : Code .exact 8)
    (items wrap : Fin 8 ↪ Fin r) (disjoint : ∀ i j, items i ≠ wrap j)
    (x : Data r) (scratch target spare : ℕ) (bits : List Bool)
    (hSep : scratch + bits.length ≤ target)
    (hEnd : Fits w (target + (Cslib.Encoding.delimit bits).length))
    (hWrap : x.comap wrap = initial x.mem target spare 0 scratch 0)
    (hWriter : ∃ a, Exec w writer (x.comap items) a ticks ∧
      a.mem = writeBits x.mem scratch bits ∧ a.regs endReg = scratch + bits.length) :
    ∃ y, Exec w (wrapWrittenCode writer items wrap) x y (ticks + 1 + (9 * bits.length + 4)) ∧
      y.mem = writeBits (writeBits x.mem scratch bits) target (Cslib.Encoding.delimit bits) ∧
      y.regs (wrap endReg) = target + (Cslib.Encoding.delimit bits).length ∧
      ∀ j, (∀ i, items i ≠ j) → (∀ i, wrap i ≠ j) → y.regs j = x.regs j := by
  obtain ⟨a, ha, hm, hp⟩ := hWriter
  have hReadBits (j : Fin bits.length) : a.mem (scratch + j.val) = bits[j.val].toNat := by
    rw [hm]
    exact writeBits_read x.mem scratch bits j
  obtain ⟨y, hy, hMemory, hPtr, hFrame⟩ :=
    wrapWrittenAtCode_exec writer endReg items wrap disjoint x a scratch target spare bits
      hSep hEnd hWrap ha hReadBits hp
  exact ⟨y, hy, hm ▸ hMemory, hPtr, hFrame⟩

/-- Encode native words and wrap their consecutive bit span as one product field. -/
def wrappedWordListCode {r : ℕ} (items wrap : Fin 8 ↪ Fin r) : Code .exact r :=
  wrapWrittenCode wordListCode items wrap

/-- The fixed two-pass writer builds a delimited natural-list field from the original
native words and preserves registers outside its two banks. -/
theorem wrappedWordListCode_exec {w r : ℕ} (items wrap : Fin 8 ↪ Fin r)
    (disjoint : ∀ i j, items i ≠ wrap j) (x : Data r) (base scratch target spare : ℕ)
    (words : List ℕ) (hRead : ∀ j : Fin words.length, x.mem (base + j.val) = words[j.val])
    (hFit : ∀ j : Fin words.length, Fits w words[j.val])
    (hSource : base + words.length ≤ scratch) :
    let bits := Cslib.Encoding.encList encNat words
    let field := Cslib.Encoding.delimit bits
    scratch + bits.length ≤ target → Fits w (target + field.length) →
    x.comap items = wordListInput x.mem scratch base words.length →
    x.comap wrap = initial x.mem target spare 0 scratch 0 →
    ∃ y, Exec w (wrappedWordListCode items wrap) x y
        (wordListTicks words + 1 + (9 * bits.length + 4)) ∧
      y.mem = writeBits (writeBits x.mem scratch bits) target field ∧
      y.regs (wrap endReg) = target + field.length ∧
      ∀ j, (∀ i, items i ≠ j) → (∀ i, wrap i ≠ j) → y.regs j = x.regs j := by
  intro bits field hSep hEnd hItems hWrap
  have hScratch : Fits w (scratch + bits.length) := hEnd.of_le (by omega)
  obtain ⟨a, ha, hm, hp⟩ :=
    wordListCode_exec x.mem scratch base words hRead hFit hSource hScratch
  exact wrapWrittenCode_exec wordListCode items wrap disjoint x scratch target spare bits
    hSep hEnd hWrap ⟨a, hItems.symm ▸ ha, hm, hp⟩

/-- The nested natural-list field costs at most linear time in the number of native
input words times their machine word width. -/
theorem wrappedWordListTicks_le {w : ℕ} (words : List ℕ)
    (hFit : ∀ j : Fin words.length, Fits w words[j.val]) :
    wordListTicks words + 1 + (9 * (Cslib.Encoding.encList encNat words).length + 4) ≤
      (26 * w + 18) * words.length + 7 := by
  induction words with
  | nil => rfl
  | cons n ns ih =>
    have hn := length_encNat_le_of_lt_two_pow (hFit ⟨0, by simp⟩)
    change n.bits.length ≤ w at hn
    have ht := ih (fun j => hFit j.succ)
    simp only [wordListTicks, List.map_cons, List.sum_cons, List.length_cons,
      Cslib.Encoding.encList_cons, List.length_append, length_delimit, encNat_apply,
      Nat.mul_add, Nat.mul_one] at ht ⊢
    omega

private def readCell (into : Fin 8) : Code .exact 8 :=
  .seq (.op (.load into source)) (.op (.exactBin .add source source one))

private def readFlag : Code .exact 8 := .seq (readCell digit) (.seq pair closeField)

private def readNumber (delimited : Bool) : Code .exact 8 :=
  .seq (readCell remaining) (if delimited then binaryFieldCode else binaryDigitsCode)

private structure CellImage (x y : Data 8) (bits : List Bool) : Prop where
  memory : y.mem = writeBits x.mem (x.regs dst) bits
  target : y.regs dst = x.regs dst + bits.length
  next : y.regs source = x.regs source + 1
  zeroWord : y.regs zero = 0
  oneWord : y.regs one = 1

private theorem CellImage.readBefore {x y : Data 8} {bits : List Bool}
    (out : CellImage x y bits) {address : ℕ} (h : address < x.regs dst) :
    y.mem address = x.mem address := by
  rw [out.memory, writeBits_before _ _ _ h]

private theorem readCell_exec {w val : ℕ} (reg : Fin 8) (x : Data 8)
    (hSrc : source ≠ reg) (hNe : one ≠ reg)
    (hOne : x.regs one = 1) (hWord : x.mem (x.regs source) = val)
    (_hFit : Fits w val) (hNext : Fits w (x.regs source + 1)) :
    Exec w (readCell reg) x ((x.set reg val).set source (x.regs source + 1)) 2 := by
  wram_exec [readCell, hSrc, hNe, hOne, hWord, _hFit, hNext]

private theorem readFlag_exec {w : ℕ} (x : Data 8) (b : Bool)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hWord : x.mem (x.regs source) = b.toNat)
    (hNext : Fits w (x.regs source + 1)) (hEnd : Fits w (x.regs dst + 3)) :
    ∃ y, Exec w readFlag x y 8 ∧ CellImage x y (Cslib.Encoding.delimit [b]) := by
  let a := (x.set digit b.toNat).set source (x.regs source + 1)
  let c := pairData a b
  let z : Data 8 := ⟨Function.update c.regs dst (c.regs dst + 1), writeBits c.mem (c.regs dst)
    [false]⟩
  have hFit := (hEnd.of_le (by omega : 1 ≤ x.regs dst + 3)).of_le (Bool.toNat_le b)
  have ha : Exec w (readCell digit) x a 2 :=
    readCell_exec _ x (by decide) (by decide) hOne hWord hFit hNext
  have haDst : a.regs dst = x.regs dst := by simp [a, dst, endReg, digit, source]
  have ha1 : a.regs one = 1 := by simp [a, one, digit, source, hOne]
  have haBit : a.regs digit = b.toNat := by simp [a, digit, source]
  have hc := pair_exec a b ha1 haBit (hEnd.of_le (by rw [haDst]; omega))
  have hcDst : c.regs dst = x.regs dst + 2 := by
    simp only [c, pairData, Function.update_self, haDst]
  have hc1 : c.regs one = 1 := by simp [c, pairData, one, dst, endReg, ha1]
  have hc0 : c.regs zero = 0 := by simp [c, pairData, a, zero, dst, endReg, digit, source, hZero]
  have hz := closeField_exec c hc1 hc0 (by rwa [hcDst, Nat.add_assoc])
  refine ⟨z, ha.seq (hc.seq hz), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change writeBits c.mem (c.regs dst) [false] = _
    have hm : c.mem = writeBits x.mem (x.regs dst) [true, b] := by
      change writeBits a.mem (a.regs dst) _ = _
      rw [haDst]
      rfl
    rw [hm, hcDst]
    exact writeBits_append x.mem (x.regs dst) [true, b] [false]
  · simp [z, hcDst, Nat.add_assoc]
  · simp [z, c, pairData, a, source, dst, endReg]
  · simp [z, zero, dst, endReg, hc0]
  · simp [z, one, dst, endReg, hc1]

private def numberCellBits (delimited : Bool) (n : ℕ) : List Bool :=
  if delimited then Cslib.Encoding.delimit (encNat n) else encNat n

private def numberCellTicks (delimited : Bool) (n : ℕ) : ℕ :=
  if delimited then 8 * n.bits.length + 6 else 6 * n.bits.length + 4

private theorem readNumber_exec {w : ℕ} (x : Data 8) (delimited : Bool) (n : ℕ)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0) (hWord : x.mem (x.regs source) = n)
    (hFit : Fits w n) (hNext : Fits w (x.regs source + 1))
    (hEnd : Fits w (x.regs dst + (numberCellBits delimited n).length)) :
    ∃ y, Exec w (readNumber delimited) x y (numberCellTicks delimited n) ∧
      CellImage x y (numberCellBits delimited n) := by
  let a := (x.set remaining n).set source (x.regs source + 1)
  have ha : Exec w (readCell remaining) x a 2 :=
    readCell_exec _ x (by decide) (by decide) hOne hWord hFit hNext
  have haDst : a.regs dst = x.regs dst := by simp [a, dst, endReg, remaining, source]
  have ha1 : a.regs one = 1 := by simp [a, one, remaining, source, hOne]
  have ha0 : a.regs zero = 0 := by simp [a, zero, remaining, source, hZero]
  have haValue : a.regs remaining = n := by simp [a, remaining, source]
  have haSource : a.regs source = x.regs source + 1 := Data.set_regs_self ..
  rw [← haDst] at hEnd
  have image (y : Data 8) (bits : List Bool) (hm : y.mem = writeBits a.mem (a.regs dst) bits)
      (hp : y.regs dst = a.regs dst + bits.length)
      (hf : ∀ j, j ≠ dst → j ≠ remaining → j ≠ digit → y.regs j = a.regs j) :
      CellImage x y bits := by
    refine ⟨?_, haDst ▸ hp, ?_, ?_, ?_⟩
    · rw [hm, haDst]
      rfl
    · exact (hf source (by decide) (by decide) (by decide)).trans haSource
    · exact (hf zero (by decide) (by decide) (by decide)).trans ha0
    · exact (hf one (by decide) (by decide) (by decide)).trans ha1
  cases delimited
  · obtain ⟨y, hy, hm, hp, hf⟩ := binaryDigits_exec n a haValue ha1 ha0 hFit hEnd
    exact ⟨y, by simpa only [readNumber, Bool.false_eq_true, ↓reduceIte, numberCellTicks,
      Nat.add_left_comm 2, Nat.add_assoc] using ha.seq hy, image y _ hm hp hf⟩
  · obtain ⟨y, hy, hm, hp, hf⟩ := binaryField_exec a n haValue ha1 ha0 hFit hEnd
    exact ⟨y, by simpa only [readNumber, ↓reduceIte, numberCellTicks, binaryFieldCode,
      Nat.add_left_comm 2, Nat.add_assoc] using ha.seq hy, image y _ hm hp hf⟩

/-- Serialize the four consecutive scalar words of one native cut record. -/
def cutRecordCode : Code .exact 8 :=
  .seq readFlag (.seq (readNumber true) (.seq (readNumber true) (readNumber false)))

/-- The cut starts at the original four-word metadata record. -/
@[expose] def cutRecordInput (mem : ℕ → ℕ) (target base : ℕ) : Data 8 :=
  initial mem target 0 0 base 0

/-- The exact compact binary format of a cut's selector, start, extent and zero padding. -/
@[expose] def cutRecordBits (hidden : Bool) (start size pad : ℕ) : List Bool :=
  Cslib.Encoding.delimit [hidden] ++ Cslib.Encoding.delimit (encNat start) ++
    Cslib.Encoding.delimit (encNat size) ++ encNat pad

/-- Read the actual four cells and write exactly their nested product encoding. -/
theorem cutRecordCode_exec {w : ℕ} (mem : ℕ → ℕ) (target base : ℕ) (hidden : Bool)
    (start size pad : ℕ) (hFlag : mem base = hidden.toNat) (hStart : mem (base + 1) = start)
    (hSize : mem (base + 2) = size) (hPad : mem (base + 3) = pad)
    (hS : Fits w start) (hL : Fits w size) (hP : Fits w pad) (hSep : base + 4 ≤ target)
    (hEnd : Fits w (target + (cutRecordBits hidden start size pad).length)) :
    ∃ y, Exec w cutRecordCode (cutRecordInput mem target base) y
        (8 * (start.bits.length + size.bits.length) + 6 * pad.bits.length + 24) ∧
      y.mem = writeBits mem target (cutRecordBits hidden start size pad) ∧
      y.regs endReg = target + (cutRecordBits hidden start size pad).length := by
  let x := cutRecordInput mem target base
  let f := Cslib.Encoding.delimit [hidden]
  let s := numberCellBits true start
  let l := numberCellBits true size
  let p := numberCellBits false pad
  have hf : f.length = 3 := rfl
  have hxDst : x.regs dst = target := rfl
  have hxSrc : x.regs source = base := rfl
  have ht : Fits w (target + (f ++ s ++ l ++ p).length) := hEnd
  have hFin : Fits w (base + 4) := ht.of_le (by omega)
  have hT₁ : Fits w (x.regs dst + 3) := ht.of_le (by
    rw [hxDst]
    simp only [List.length_append]
    omega)
  obtain ⟨a, ha, hA⟩ := readFlag_exec x hidden rfl rfl hFlag (hFin.of_le (by omega)) hT₁
  have hADst : a.regs dst = target + f.length := hxDst ▸ hA.target
  have hASrc : a.regs source = base + 1 := hxSrc ▸ hA.next
  have hAWord : a.mem (a.regs source) = start := by
    rw [hASrc, hA.readBefore (by rw [hxDst]; omega)]
    exact hStart
  have hT₂ : Fits w (a.regs dst + s.length) := ht.of_le (by
    rw [hADst]
    simp only [List.length_append]
    omega)
  obtain ⟨b, hb, hB⟩ := readNumber_exec a true start hA.oneWord hA.zeroWord hAWord hS
    (hFin.of_le (by rw [hASrc]; omega)) hT₂
  have hBDst : b.regs dst = target + (f ++ s).length := by
    rw [hB.target, hADst, List.length_append, Nat.add_assoc]
  have hBSrc : b.regs source = base + 2 := by rw [hB.next, hASrc, Nat.add_assoc]
  have hBWord : b.mem (b.regs source) = size := by
    rw [hBSrc, hB.readBefore (by rw [hADst]; omega), hA.readBefore (by rw [hxDst]; omega)]
    exact hSize
  have hT₃ : Fits w (b.regs dst + l.length) := ht.of_le (by
    rw [hBDst]
    simp only [List.length_append]
    omega)
  obtain ⟨c, hc, hC⟩ := readNumber_exec b true size hB.oneWord hB.zeroWord hBWord hL
    (hFin.of_le (by rw [hBSrc]; omega)) hT₃
  have hCDst : c.regs dst = target + (f ++ s ++ l).length := by
    simp only [hC.target, hBDst, l, List.length_append, Nat.add_assoc]
  have hCSrc : c.regs source = base + 3 := by rw [hC.next, hBSrc, Nat.add_assoc]
  have hCWord : c.mem (c.regs source) = pad := by
    rw [hCSrc, hC.readBefore (by rw [hBDst]; omega), hB.readBefore (by rw [hADst]; omega),
      hA.readBefore (by rw [hxDst]; omega)]
    exact hPad
  have hT₄ : Fits w (c.regs dst + p.length) := by rwa [hCDst, Nat.add_assoc, ← List.length_append]
  obtain ⟨y, hy, hY⟩ := readNumber_exec c false pad hC.oneWord hC.zeroWord hCWord hP
    (hFin.of_le (by rw [hCSrc, Nat.add_assoc])) hT₄
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [show 8 * (start.bits.length + size.bits.length) + 6 * pad.bits.length + 24 =
      8 + (numberCellTicks true start + (numberCellTicks true size + numberCellTicks false pad)) by
      simp only [numberCellTicks, Bool.false_eq_true, ↓reduceIte]
      omega]
    exact ha.seq (hb.seq (hc.seq hy))
  · rw [hY.memory, hC.memory, hB.memory, hA.memory, hCDst, hBDst, hADst, hxDst,
      writeBits_append, writeBits_append, writeBits_append]
    rfl
  · rw [hY.target, hCDst, Nat.add_assoc, ← List.length_append]
    rfl

/-- A single cut costs at most linear time in the physical word width. -/
theorem cutRecordTicks_le {w start size pad : ℕ}
    (hStart : Fits w start) (hSize : Fits w size) (hPad : Fits w pad) :
    8 * (start.bits.length + size.bits.length) + 6 * pad.bits.length + 24 ≤ 22 * w + 24 := by
  have hs : start.bits.length ≤ w := length_encNat_le_of_lt_two_pow hStart
  have hl : size.bits.length ≤ w := length_encNat_le_of_lt_two_pow hSize
  have hp : pad.bits.length ≤ w := length_encNat_le_of_lt_two_pow hPad
  omega

end Cslib.WordRAM.RegisterTrace.Jobs.RequestHeaderTape

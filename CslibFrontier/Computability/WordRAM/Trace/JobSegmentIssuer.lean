/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobRawArrayEmitter
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance

/-!
# Native public issue of jobs assembled from stored segments

A fixed loop issues one job for every twelve-cell record. A record names three stored bit
spans, two stored word arrays and one stored bit span that is sent with a tag before each
bit. Every word is sent least significant digit first, each digit after seven one bits, and
closed by three one bits and a zero bit. The program reads memory and never writes it.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

open WordEmitter

/-- Register 0 holds the address of the next bit, register 1 holds one and register 2 holds
the address after the last bit. The block ends at its last label plus one. -/
def rawCode (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 6)),
   .native (.op (.load 3 0)), .appendBit 3, .native (.op (.exactBin .add 0 0 1)),
   .native (.jump pc)]

/-- The stored bits are sent in order. -/
theorem raw_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (rawCode pc)) (bits : List Bool) (src : ℕ)
    (x : Data 9) (hs : x.regs 0 = src) (ho : x.regs 1 = 1) (he : x.regs 2 = src + bits.length)
    (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 6, y⟩ (5 * bits.length + 2) (bits.map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → y.regs i = x.regs i := by
  obtain ⟨y, run, hm, _, hr⟩ := RawArray.emit_span (extra := 5) false
    (RawArray.installed_of_contains placed) bits src x hs ho he fit hmem
  exact ⟨y, run, hm, hr⟩

/-- The tagged form of a bit span. -/
def tagged (bits : List Bool) : List Bool := bits.flatMap fun b => [true, b]

/-- The same loop sends a one bit before every stored bit. -/
def taggedCode (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 7)),
   .native (.op (.load 3 0)), .appendBit 1, .appendBit 3,
   .native (.op (.exactBin .add 0 0 1)), .native (.jump pc)]

/-- The stored bits are sent in order, each after a one bit. -/
theorem tagged_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (taggedCode pc)) (bits : List Bool) (src : ℕ)
    (x : Data 9) (hs : x.regs 0 = src) (ho : x.regs 1 = 1) (he : x.regs 2 = src + bits.length)
    (fit : Fits w (src + bits.length))
    (hmem : ∀ i : Fin bits.length, x.mem (src + i.val) = bits[i.val].toNat) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 7, y⟩ (6 * bits.length + 2)
        ((tagged bits).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → y.regs i = x.regs i := by
  obtain ⟨y, run, hm, _, hr⟩ := RawArray.emit_span (extra := 5) true
    (RawArray.installed_of_contains placed) bits src x hs ho he fit hmem
  exact ⟨y, run, hm, hr⟩

/-- The digits of a word, least significant first, each after seven one bits. -/
def digitBits (n : ℕ) : List Bool := n.bits.flatMap fun b => List.replicate 7 true ++ [b]

/-- A word with its closing mark. -/
def numberBits (n : ℕ) : List Bool := digitBits n ++ [true, true, true, false]

/-- The words of an array in order. -/
def numbersBits (xs : List ℕ) : List Bool := xs.flatMap numberBits

/-- Register 0 holds the address of the next word, register 2 the address after the last
word and register `s` the distance between consecutive words. Registers 1 and 4 hold one
and zero. The block ends at its last label plus one. -/
def numbersCode (s : Fin 9) (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 0 2) (pc + 2)), .native (.jump (pc + 22)),
   .native (.op (.load 5 0)),
   .native (.branch (.lt 4 5) (pc + 5)), .native (.jump (pc + 16)),
   .native (.op (.exactBin .and 3 5 1)),
   .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 1,
   .appendBit 1, .appendBit 3,
   .native (.op (.exactBin .shiftRight 5 5 1)), .native (.jump (pc + 3)),
   .appendBit 1, .appendBit 1, .appendBit 1, .appendBit 4,
   .native (.op (.exactBin .add 0 0 s)), .native (.jump pc)]

private theorem bits_pos {n : ℕ} (hn : 0 < n) : n.bits = n.bodd :: n.div2.bits := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit b n h => rw [Nat.bits_append_bit _ _ h, Nat.bodd_bit, Nat.div2_bit]

private theorem digits_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (atCode : Installed p pc (numbersCode s pc)) (n : ℕ) (x : Data 9)
    (hv : x.regs 5 = n) (ho : x.regs 1 = 1) (hz : x.regs 4 = 0)
    (fit : Fits w n) (one : Fits w 1) :
    ∃ y, Emission w p ⟨pc + 3, x⟩ ⟨pc + 16, y⟩ (12 * n.bits.length + 2)
        ((digitBits n).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 3 → i ≠ 5 → y.regs i = x.regs i := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hb := Emission.branch (w := w) x (.lt 4 5) (atCode ⟨3, by simp [numbersCode]⟩)
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · have halt := Emission.jump (w := w) x (atCode ⟨4, by simp [numbersCode]⟩)
      have run : Emission w p ⟨pc + 3, x⟩ ⟨pc + 4, x⟩ 1 [] := by simpa [hz, hv] using hb
      exact ⟨x, by simpa [digitBits] using run.seq halt, rfl, fun _ _ _ => rfl⟩
    · let a := x.set 3 n.bodd.toNat
      let c := a.set 5 n.div2
      have low : n &&& 1 = n.bodd.toNat := by
        simp only [Nat.and_one_is_mod, Nat.bodd, Nat.toNat_testBit, pow_zero, Nat.div_one]
      have high : n >>> 1 = n.div2 := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div2_val, pow_one]
      have ent : Emission w p ⟨pc + 3, x⟩ ⟨pc + 5, x⟩ 1 [] := by simpa [hz, hv, pos] using hb
      have mask : Emission w p ⟨pc + 5, x⟩ ⟨pc + 6, a⟩ 1 [] := by
        apply Emission.op (atCode ⟨5, by simp [numbersCode]⟩)
        simp [a, hv, ho, low, Data.put_of_fits (one.of_le (Bool.toNat_le n.bodd))]
      have a1 : a.regs 1 = true.toNat := by simp [a, ho]
      have t0 := Emission.bit (w := w) a 1 true (atCode ⟨6, by simp [numbersCode]⟩) a1
      have t1 := Emission.bit (w := w) a 1 true (atCode ⟨7, by simp [numbersCode]⟩) a1
      have t2 := Emission.bit (w := w) a 1 true (atCode ⟨8, by simp [numbersCode]⟩) a1
      have t3 := Emission.bit (w := w) a 1 true (atCode ⟨9, by simp [numbersCode]⟩) a1
      have t4 := Emission.bit (w := w) a 1 true (atCode ⟨10, by simp [numbersCode]⟩) a1
      have t5 := Emission.bit (w := w) a 1 true (atCode ⟨11, by simp [numbersCode]⟩) a1
      have t6 := Emission.bit (w := w) a 1 true (atCode ⟨12, by simp [numbersCode]⟩) a1
      have push := Emission.bit (w := w) a 3 n.bodd (atCode ⟨13, by simp [numbersCode]⟩)
        (by simp [a])
      have half : Emission w p ⟨pc + 14, a⟩ ⟨pc + 15, c⟩ 1 [] := by
        apply Emission.op (atCode ⟨14, by simp [numbersCode]⟩)
        simp [c, a, hv, ho, high, Data.put_of_fits (fit.of_le (Nat.div2_val n ▸
          Nat.div_le_self n 2))]
      have jump := Emission.jump (w := w) c (atCode ⟨15, by simp [numbersCode]⟩)
      obtain ⟨y, tail, hm, hr⟩ := ih n.div2 (Nat.binaryRec_decreasing (Nat.ne_of_gt pos)) c
        (by simp [c]) (by simp [c, a, ho]) (by simp [c, a, hz])
        (fit.of_le (Nat.div2_val n ▸ Nat.div_le_self n 2))
      have frame (i : Fin 9) (h3 : i ≠ 3) (h5 : i ≠ 5) : c.regs i = x.regs i := by
        simp [c, a, Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h5]
      have run := ent.seq (mask.seq (t0.seq (t1.seq (t2.seq (t3.seq (t4.seq (t5.seq (t6.seq
        (push.seq (half.seq (jump.seq tail)))))))))))
      refine ⟨y, ?_, hm, fun i h3 h5 => (hr i h3 h5).trans (frame i h3 h5)⟩
      rw [bits_pos pos, show 12 * (n.bodd :: n.div2.bits).length + 2 =
        1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
          (12 * n.div2.bits.length + 2)))))))))))) by simp only [List.length_cons]; omega]
      simpa [digitBits, bits_pos pos] using run

/-- Exact clock of the word loop. -/
def numbersTicks (xs : List ℕ) : ℕ := (xs.map fun n => 12 * n.bits.length + 10).sum + 2

/-- The stored words are sent in order. -/
theorem numbers_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (numbersCode s pc))
    (hs0 : s ≠ 0) (hs3 : s ≠ 3) (hs5 : s ≠ 5) (xs : List ℕ) (src stride : ℕ) (x : Data 9)
    (pos : 0 < stride) (hs : x.regs 0 = src) (ho : x.regs 1 = 1) (hz : x.regs 4 = 0)
    (hst : x.regs s = stride) (he : x.regs 2 = src + xs.length * stride)
    (fit : Fits w (src + xs.length * stride)) (one : Fits w 1)
    (hmem : ∀ i : Fin xs.length, x.mem (src + i.val * stride) = xs[i.val])
    (hfit : ∀ i : Fin xs.length, Fits w xs[i.val]) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 22, y⟩ (numbersTicks xs)
        ((numbersBits xs).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → i ≠ 5 → y.regs i = x.regs i := by
  have atCode := RawArray.installed_of_contains placed
  induction xs generalizing x src with
  | nil =>
    have hb := Emission.branch (w := w) x (.lt 0 2) (atCode ⟨0, by simp [numbersCode]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by simp [numbersCode]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by simpa [hs, he] using hb
    exact ⟨x, by simpa [numbersTicks, numbersBits] using run.seq halt, rfl,
      fun _ _ _ _ => rfl⟩
  | cons n ns ih =>
    let a := x.set 5 n
    have here : x.mem src = n := by simpa using hmem ⟨0, by simp⟩
    have nfit : Fits w n := by simpa using hfit ⟨0, by simp⟩
    have go : (Cond.lt 0 2).Holds x := by
      change x.regs 0 < x.regs 2
      rw [hs, he, List.length_cons, Nat.succ_mul]
      omega
    have hb := Emission.branch (w := w) x (.lt 0 2) (atCode ⟨0, by simp [numbersCode]⟩)
    rw [ite_eq_left go] at hb
    have load : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by simp [numbersCode]⟩)
      simp [Op.eval, a, hs, here]
    obtain ⟨b, digits, bm, br⟩ := digits_emit (w := w) atCode n a (by simp [a])
      (by simp [a, ho]) (by simp [a, hz]) nfit one
    have keep (i : Fin 9) (h3 : i ≠ 3) (h5 : i ≠ 5) : b.regs i = x.regs i := by
      rw [br i h3 h5]
      simp [a, Data.set_regs, Function.update_of_ne h5]
    have b1 : b.regs 1 = true.toNat := by rw [keep 1 (by decide) (by decide)]; exact ho
    have b4 : b.regs 4 = false.toNat := by rw [keep 4 (by decide) (by decide)]; exact hz
    have c0 := Emission.bit (w := w) b 1 true (atCode ⟨16, by simp [numbersCode]⟩) b1
    have c1 := Emission.bit (w := w) b 1 true (atCode ⟨17, by simp [numbersCode]⟩) b1
    have c2 := Emission.bit (w := w) b 1 true (atCode ⟨18, by simp [numbersCode]⟩) b1
    have c3 := Emission.bit (w := w) b 4 false (atCode ⟨19, by simp [numbersCode]⟩) b4
    let c := b.set 0 (src + stride)
    have next : Fits w (src + stride) := fit.of_le (by
      rw [List.length_cons, Nat.succ_mul]
      omega)
    have add : Emission w p ⟨pc + 20, b⟩ ⟨pc + 21, c⟩ 1 [] := by
      apply Emission.op (atCode ⟨20, by simp [numbersCode]⟩)
      simp [c, keep 0 (by decide) (by decide), keep s hs3 hs5, hs, hst, Data.put_of_fits next]
    have jump := Emission.jump (w := w) c (atCode ⟨21, by simp [numbersCode]⟩)
    have frame (i : Fin 9) (h0 : i ≠ 0) (h3 : i ≠ 3) (h5 : i ≠ 5) : c.regs i = x.regs i := by
      rw [← keep i h3 h5]
      simp [c, Data.set_regs, Function.update_of_ne h0]
    obtain ⟨y, tail, hm, hr⟩ := ih (src + stride) c (by simp [c])
      (by rw [frame 1 (by decide) (by decide) (by decide)]; exact ho)
      (by rw [frame 4 (by decide) (by decide) (by decide)]; exact hz)
      (by rw [frame s hs0 hs3 hs5]; exact hst)
      (by
        rw [frame 2 (by decide) (by decide) (by decide), he, List.length_cons, Nat.succ_mul]
        omega)
      (fit.of_le (by rw [List.length_cons, Nat.succ_mul]; omega))
      (fun i => by
        have at_ := hmem ⟨i.val + 1, by simp⟩
        have cm : c.mem = x.mem := bm
        rw [cm, show src + stride + i.val * stride = src + (i.val + 1) * stride by
          rw [Nat.succ_mul]; omega]
        simpa using at_)
      (fun i => by simpa using hfit ⟨i.val + 1, by simp⟩)
    have cm : c.mem = x.mem := bm
    have run := hb.seq (load.seq (digits.seq (c0.seq (c1.seq (c2.seq (c3.seq (add.seq
      (jump.seq tail))))))))
    refine ⟨y, ?_, hm.trans cm, fun i h0 h3 h5 => (hr i h0 h3 h5).trans (frame i h0 h3 h5)⟩
    rw [show numbersTicks (n :: ns) = 1 + (1 + (12 * n.bits.length + 2 + (1 + (1 + (1 +
      (1 + (1 + (1 + numbersTicks ns)))))))) by
      simp only [numbersTicks, List.map_cons, List.sum_cons]; omega]
    simpa [numbersBits, numberBits] using run

/-- Running facts of the record loop: the constant registers, the record cursor, the address
after the last record and the unchanged memory. -/
structure Inv (mem : ℕ → ℕ) (stride last : ℕ) (x : Data 9) (cursor : ℕ) : Prop where
  /-- Register 1 holds one. -/
  one : x.regs 1 = 1
  /-- Register 4 holds zero. -/
  zero : x.regs 4 = 0
  /-- Register 6 holds the distance between the words of the first array. -/
  stride : x.regs 6 = stride
  /-- Register 7 holds the address of the next record cell. -/
  cursor : x.regs 7 = cursor
  /-- Register 8 holds the address after the last record. -/
  last : x.regs 8 = last
  /-- Memory is the original memory. -/
  mem : x.mem = mem

/-- Two record cells name a stored bit span. -/
def BitsAt (w : ℕ) (mem : ℕ → ℕ) (cell : ℕ) (bits : List Bool) : Prop :=
  mem (cell + 1) = mem cell + bits.length ∧ Fits w (mem cell + bits.length) ∧
    ∀ i : Fin bits.length, mem (mem cell + i.val) = bits[i.val].toNat

/-- Two record cells name a stored word array with the given distance between words. -/
def WordsAt (w : ℕ) (mem : ℕ → ℕ) (cell stride : ℕ) (xs : List ℕ) : Prop :=
  mem (cell + 1) = mem cell + xs.length * stride ∧ Fits w (mem cell + xs.length * stride) ∧
    (∀ i : Fin xs.length, mem (mem cell + i.val * stride) = xs[i.val]) ∧
    ∀ i : Fin xs.length, Fits w xs[i.val]

/-- Load the two cells of a record entry into registers 0 and 2. -/
def fetch : List (Instruction .exact 9) :=
  [.native (.op (.load 0 7)), .native (.op (.exactBin .add 7 7 1)),
   .native (.op (.load 2 7)), .native (.op (.exactBin .add 7 7 1))]

private theorem fetch_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc fetch) {mem : ℕ → ℕ} {stride last cell : ℕ}
    (x : Data 9) (inv : Inv mem stride last x cell) (fit : Fits w (cell + 2)) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 4, y⟩ 4 [] ∧ Inv mem stride last y (cell + 2) ∧
      y.regs 0 = mem cell ∧ y.regs 2 = mem (cell + 1) := by
  have atCode := RawArray.installed_of_contains placed
  obtain ⟨h1, h4, h6, h7, h8, hm⟩ := inv
  let a := x.set 0 (mem cell)
  let b := a.set 7 (cell + 1)
  let c := b.set 2 (mem (cell + 1))
  let d := c.set 7 (cell + 2)
  have one : Fits w (cell + 1) := fit.of_le (by omega)
  have load₁ : Emission w p ⟨pc, x⟩ ⟨pc + 1, a⟩ 1 [] := by
    apply Emission.op (atCode ⟨0, by simp [fetch]⟩)
    simp [Op.eval, a, h7, hm]
  have add₁ : Emission w p ⟨pc + 1, a⟩ ⟨pc + 2, b⟩ 1 [] := by
    apply Emission.op (atCode ⟨1, by simp [fetch]⟩)
    simp [b, a, h7, h1, Data.put_of_fits one]
  have load₂ : Emission w p ⟨pc + 2, b⟩ ⟨pc + 3, c⟩ 1 [] := by
    apply Emission.op (atCode ⟨2, by simp [fetch]⟩)
    simp [Op.eval, c, b, a, hm]
  have add₂ : Emission w p ⟨pc + 3, c⟩ ⟨pc + 4, d⟩ 1 [] := by
    apply Emission.op (atCode ⟨3, by simp [fetch]⟩)
    simp [d, c, b, a, h1, Data.put_of_fits fit]
  refine ⟨d, load₁.seq (add₁.seq (load₂.seq add₂)), ⟨?_, ?_, ?_, ?_, ?_, hm⟩, ?_, ?_⟩ <;>
    simp [d, c, b, a, h1, h4, h6, h8]

private theorem Inv.of_frame {mem : ℕ → ℕ} {stride last cell : ℕ} {x y : Data 9}
    (inv : Inv mem stride last x cell) (hm : y.mem = x.mem)
    (hr : ∀ i : Fin 9, i ≠ 0 → i ≠ 3 → i ≠ 5 → y.regs i = x.regs i) :
    Inv mem stride last y cell :=
  ⟨(hr 1 (by decide) (by decide) (by decide)).trans inv.one,
    (hr 4 (by decide) (by decide) (by decide)).trans inv.zero,
    (hr 6 (by decide) (by decide) (by decide)).trans inv.stride,
    (hr 7 (by decide) (by decide) (by decide)).trans inv.cursor,
    (hr 8 (by decide) (by decide) (by decide)).trans inv.last, hm.trans inv.mem⟩

private theorem bitSeg_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (tag : Bool) (placed : Cslib.Program.Contains p pc (fetch ++ RawArray.spanCode 5 tag (pc + 4)))
    {mem : ℕ → ℕ} {stride last cell : ℕ} (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 2)) (bits : List Bool) (stored : BitsAt w mem cell bits) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 10 + tag.toNat, y⟩ ((5 + tag.toNat) * bits.length + 6)
        ((WordEmitter.stream tag bits).map Command.bit) ∧
      Inv mem stride last y (cell + 2) := by
  obtain ⟨a, first, ia, a0, a2⟩ := fetch_emit placed.append_left x inv fit
  obtain ⟨y, run, hm, _, hr⟩ := RawArray.emit_span tag
    (RawArray.installed_of_contains placed.append_right) bits (mem cell) a a0
    ia.one (a2.trans stored.1) stored.2.1 (fun i => by rw [ia.mem]; exact stored.2.2 i)
  refine ⟨y, ?_, ia.of_frame hm (fun i h0 h3 _ => hr i h0 h3)⟩
  rw [show (5 + tag.toNat) * bits.length + 6 = 4 + ((5 + tag.toNat) * bits.length + 2) by omega]
  exact first.seq run

private theorem numbersSeg_emit {w pc : ℕ} {s : Fin 9} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (fetch ++ numbersCode s (pc + 4)))
    (hs0 : s ≠ 0) (hs3 : s ≠ 3) (hs5 : s ≠ 5)
    {mem : ℕ → ℕ} {stride last cell : ℕ} (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 2)) (one : Fits w 1) (xs : List ℕ) (gap : ℕ) (pos : 0 < gap)
    (hs : ∀ y, Inv mem stride last y (cell + 2) → y.regs s = gap)
    (stored : WordsAt w mem cell gap xs) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 26, y⟩ (numbersTicks xs + 4)
        ((numbersBits xs).map Command.bit) ∧
      Inv mem stride last y (cell + 2) := by
  obtain ⟨a, first, ia, a0, a2⟩ := fetch_emit placed.append_left x inv fit
  have body : Cslib.Program.Contains p (pc + 4) (numbersCode s (pc + 4)) := placed.append_right
  have as : a.regs s = gap := hs a ia
  obtain ⟨y, run, hm, hr⟩ := numbers_emit (w := w) body hs0 hs3 hs5 xs (mem cell) gap a pos a0
    ia.one ia.zero as (a2.trans stored.1) stored.2.1 one
    (fun i => by rw [ia.mem]; exact stored.2.2.1 i) stored.2.2.2
  refine ⟨y, ?_, ia.of_frame hm hr⟩
  rw [show numbersTicks xs + 4 = 4 + numbersTicks xs by omega]
  simpa using first.seq run

/-- The six stored parts of one job. -/
structure Segments where
  /-- Bits before the first word array. -/
  pre : List Bool
  /-- The first word array. -/
  claims : List ℕ
  /-- Bits between the word arrays. -/
  mid : List Bool
  /-- The second word array. -/
  adm : List ℕ
  /-- Bits after the second word array. -/
  post : List Bool
  /-- Bits sent with a tag. -/
  recv : List Bool

/-- The job issued for a record. -/
def Segments.bits (s : Segments) : List Bool :=
  s.pre ++ (numbersBits s.claims ++ (s.mid ++ (numbersBits s.adm ++ (s.post ++
    (tagged s.recv ++ [false])))))

/-- Exact clock of one job, including its return jump. -/
def Segments.ticks (s : Segments) : ℕ :=
  5 * s.pre.length + numbersTicks s.claims + 5 * s.mid.length + numbersTicks s.adm +
    5 * s.post.length + 6 * s.recv.length + 36

private theorem digitBits_length (n : ℕ) : (digitBits n).length = 8 * n.bits.length := by
  unfold digitBits
  induction n.bits with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate,
      List.length_nil, ih]
    omega

private theorem tagged_length (bits : List Bool) : (tagged bits).length = 2 * bits.length := by
  unfold tagged
  induction bits with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Sending an array of words takes at most three steps per sent bit. -/
theorem numbersTicks_le (xs : List ℕ) : numbersTicks xs ≤ 3 * (numbersBits xs).length + 2 := by
  have sum : (xs.map fun n => 12 * n.bits.length + 10).sum ≤
      3 * (xs.flatMap numberBits).length := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
        numberBits, digitBits_length, List.length_cons, List.length_nil] at ih ⊢
      omega
  unfold numbersTicks numbersBits
  omega

/-- A job is sent in at most five steps per bit. -/
theorem Segments.ticks_le (s : Segments) : s.ticks ≤ 5 * s.bits.length + 40 := by
  have claims := numbersTicks_le s.claims
  have adm := numbersTicks_le s.adm
  simp only [Segments.ticks, Segments.bits, List.length_append, tagged_length,
    List.length_cons, List.length_nil]
  omega

/-- A twelve-cell record names the six parts of a job. -/
structure Stored (w : ℕ) (mem : ℕ → ℕ) (stride cell : ℕ) (s : Segments) : Prop where
  /-- Cells 0 and 1. -/
  pre : BitsAt w mem cell s.pre
  /-- Cells 2 and 3. -/
  claims : WordsAt w mem (cell + 2) stride s.claims
  /-- Cells 4 and 5. -/
  mid : BitsAt w mem (cell + 4) s.mid
  /-- Cells 6 and 7. -/
  adm : WordsAt w mem (cell + 6) 1 s.adm
  /-- Cells 8 and 9. -/
  post : BitsAt w mem (cell + 8) s.post
  /-- Cells 10 and 11. -/
  recv : BitsAt w mem (cell + 10) s.recv

/-- Registers 7 and 8 hold the address of the next record and the address after the last
record, register 6 the distance between the words of the first array, registers 1 and 4 one
and zero. The block ends at its last label plus one. -/
def code (pc : ℕ) : List (Instruction .exact 9) :=
  [.native (.branch (.lt 7 8) (pc + 2)), .native (.jump (pc + 99)), .beginJob] ++
  ((fetch ++ rawCode (pc + 7)) ++ ((fetch ++ numbersCode 6 (pc + 17)) ++
  ((fetch ++ rawCode (pc + 43)) ++ ((fetch ++ numbersCode 1 (pc + 53)) ++
  ((fetch ++ rawCode (pc + 79)) ++ ((fetch ++ taggedCode (pc + 89)) ++
  [.appendBit 4, .endJob, .native (.jump pc)]))))))

/-- The record loop has ninety-nine instructions. -/
theorem length_code (pc : ℕ) : (code pc).length = 99 := by
  simp [code, fetch, rawCode, numbersCode, taggedCode]

private theorem job_emit {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (code pc)) {mem : ℕ → ℕ} {stride last cell : ℕ}
    (pos : 0 < stride) (x : Data 9) (inv : Inv mem stride last x cell)
    (fit : Fits w (cell + 12)) (one : Fits w 1) (s : Segments)
    (stored : Stored w mem stride cell s) :
    ∃ y, Emission w p ⟨pc + 2, x⟩ ⟨pc, y⟩ s.ticks (encode [s.bits]) ∧
      Inv mem stride last y (cell + 12) := by
  have atCode := RawArray.installed_of_contains placed
  have rest := placed.append_right
  have p₁ : Cslib.Program.Contains p (pc + 3) (fetch ++ rawCode (pc + 3 + 4)) :=
    rest.append_left
  have p₂ : Cslib.Program.Contains p (pc + 13) (fetch ++ numbersCode 6 (pc + 13 + 4)) :=
    rest.append_right.append_left
  have p₃ : Cslib.Program.Contains p (pc + 39) (fetch ++ rawCode (pc + 39 + 4)) :=
    rest.append_right.append_right.append_left
  have p₄ : Cslib.Program.Contains p (pc + 49) (fetch ++ numbersCode 1 (pc + 49 + 4)) :=
    rest.append_right.append_right.append_right.append_left
  have p₅ : Cslib.Program.Contains p (pc + 75) (fetch ++ rawCode (pc + 75 + 4)) :=
    rest.append_right.append_right.append_right.append_right.append_left
  have p₆ : Cslib.Program.Contains p (pc + 85) (fetch ++ taggedCode (pc + 85 + 4)) :=
    rest.append_right.append_right.append_right.append_right.append_right.append_left
  have open_ : p[pc + 2]? = some .beginJob := by
    simpa [code] using atCode ⟨2, by simp [code]⟩
  have close : p[pc + 97]? = some .endJob := by
    simpa [code, fetch, rawCode, numbersCode, taggedCode] using
      atCode ⟨97, by simp [code, fetch, rawCode, numbersCode, taggedCode]⟩
  have first : Emission w p ⟨pc + 2, x⟩ ⟨pc + 3, x⟩ 1 [.beginJob] := by
    apply Emission.tick
    · simp only [emit, open_]
    · apply stepRand_jump
      simp only [getElem?_erase, open_, Option.map_some, Instruction.erase]
  obtain ⟨a, r₁, ia⟩ := bitSeg_emit false p₁ x inv (fit.of_le (by omega)) s.pre stored.pre
  obtain ⟨b, r₂, ib⟩ := numbersSeg_emit p₂ (by decide) (by decide) (by decide) a ia
    (fit.of_le (by omega)) one s.claims stride pos (fun _ h => h.stride) stored.claims
  obtain ⟨c, r₃, ic⟩ := bitSeg_emit false p₃ b ib (fit.of_le (by omega)) s.mid stored.mid
  obtain ⟨d, r₄, id⟩ := numbersSeg_emit p₄ (by decide) (by decide) (by decide) c ic
    (fit.of_le (by omega)) one s.adm 1 Nat.one_pos (fun _ h => h.one) stored.adm
  obtain ⟨e, r₅, ie⟩ := bitSeg_emit false p₅ d id (fit.of_le (by omega)) s.post stored.post
  obtain ⟨y, r₆, iy⟩ := bitSeg_emit true p₆ e ie (fit.of_le (by omega)) s.recv stored.recv
  have stop := Emission.bit (w := w) y 4 false
    (atCode ⟨96, by simp [code, fetch, rawCode, numbersCode, taggedCode]⟩) iy.zero
  have last : Emission w p ⟨pc + 97, y⟩ ⟨pc + 98, y⟩ 1 [.endJob] := by
    apply Emission.tick
    · simp only [emit, close]
    · apply stepRand_jump
      simp only [getElem?_erase, close, Option.map_some, Instruction.erase]
  have back := Emission.jump (w := w) y
    (atCode ⟨98, by simp [code, fetch, rawCode, numbersCode, taggedCode]⟩)
  refine ⟨y, ?_, iy⟩
  have run := first.seq (r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (stop.seq
    (last.seq back))))))))
  rw [show s.ticks = 1 + (5 * s.pre.length + 6 + (numbersTicks s.claims + 4 +
    (5 * s.mid.length + 6 + (numbersTicks s.adm + 4 + (5 * s.post.length + 6 +
      (6 * s.recv.length + 6 + (1 + (1 + 1)))))))) by simp only [Segments.ticks]; omega]
  simpa [encode, Segments.bits, WordEmitter.stream, tagBits, tagged] using run

/-- The record loop issues one job for every stored record and keeps memory. -/
theorem emit_jobs {w pc : ℕ} {p : List (Instruction .exact 9)}
    (placed : Cslib.Program.Contains p pc (code pc)) (jobs : List Segments)
    {mem : ℕ → ℕ} {stride cell : ℕ} (pos : 0 < stride) (x : Data 9)
    (inv : Inv mem stride (cell + 12 * jobs.length) x cell)
    (fit : Fits w (cell + 12 * jobs.length)) (one : Fits w 1)
    (stored : ∀ i : Fin jobs.length, Stored w mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨pc + 99, y⟩ ((jobs.map fun s => s.ticks + 1).sum + 2)
        (encode (jobs.map Segments.bits)) ∧ y.mem = mem := by
  have atCode := RawArray.installed_of_contains placed
  induction jobs generalizing cell x with
  | nil =>
    have hb := Emission.branch (w := w) x (.lt 7 8) (atCode ⟨0, by simp [code]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by simp [code]⟩)
    have run : Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [] := by
      simpa [inv.cursor, inv.last] using hb
    exact ⟨x, by simpa [encode] using run.seq halt, inv.mem⟩
  | cons s ss ih =>
    have hb := Emission.branch (w := w) x (.lt 7 8) (atCode ⟨0, by simp [code]⟩)
    have ent : Emission w p ⟨pc, x⟩ ⟨pc + 2, x⟩ 1 [] := by
      simpa [inv.cursor, inv.last] using hb
    have room : cell + 12 + 12 * ss.length = cell + 12 * (s :: ss).length := by
      simp only [List.length_cons]; omega
    obtain ⟨a, job, ia⟩ := job_emit placed pos x inv (fit.of_le (by omega)) one s
      (by simpa using stored ⟨0, by simp⟩)
    obtain ⟨y, tail, hm⟩ := ih (cell := cell + 12) a (room ▸ ia) (room ▸ fit) (fun i => by
      have at_ := stored ⟨i.val + 1, by simp⟩
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm 12] using at_)
    refine ⟨y, ?_, hm⟩
    have run := ent.seq (job.seq tail)
    rw [show (((s :: ss).map fun s => s.ticks + 1).sum + 2) =
      1 + (s.ticks + ((ss.map fun s => s.ticks + 1).sum + 2)) by
      simp only [List.map_cons, List.sum_cons]; omega]
    simpa [encode] using run

/-- The record loop in any injected register bank of a larger program. -/
theorem emit_jobs_at {w pc r : ℕ} (bank : Fin 9 ↪ Fin r) {q : List (Instruction .exact r)}
    (placed : Cslib.Program.Contains q pc ((code pc).map (Instruction.rename bank)))
    (jobs : List Segments) {mem : ℕ → ℕ} {stride cell : ℕ} (pos : 0 < stride) (x : Data r)
    (inv : Inv mem stride (cell + 12 * jobs.length) (x.comap bank) cell)
    (fit : Fits w (cell + 12 * jobs.length)) (one : Fits w 1)
    (stored : ∀ i : Fin jobs.length, Stored w mem stride (cell + 12 * i.val) jobs[i.val]) :
    ∃ y, Emission w q ⟨pc, x⟩ ⟨pc + 99, y⟩ ((jobs.map fun s => s.ticks + 1).sum + 2)
        (encode (jobs.map Segments.bits)) ∧ y.mem = mem ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  let pad : List (Instruction .exact 9) := List.replicate pc (.native (.halt 0))
  have atCode : Cslib.Program.Contains (pad ++ code pc) pc (code pc) :=
    ⟨pad, [], by simp, by simp [pad]⟩
  obtain ⟨y, run, hm⟩ := emit_jobs (w := w) atCode jobs pos (x.comap bank) inv fit one stored
  have moved := Emission.rename_at 0 run bank.injective placed x rfl
  exact ⟨y.extend bank x, moved, hm, fun i hi => Data.extend_regs_of_forall_ne _ _ _ hi⟩

end Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer

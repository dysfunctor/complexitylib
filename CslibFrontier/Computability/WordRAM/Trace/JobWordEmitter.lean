/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobEmission
public import CslibFrontier.Computability.WordRAM.Trace.RecordGeneration

/-!
# Native public issue of a packed word

A fixed loop sends the high bit first through actual append-bit instructions.
It can be placed inside a larger public program and returns to the supplied
continuation without reading or writing private-job memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

open Circuits Circuits.Boolean BitonicSort

/-- A block's instruction lookup in an enclosing public program. -/
def Installed {r : ℕ} (p : List (Instruction .exact r)) (pc : ℕ)
    (block : List (Instruction .exact r)) : Prop :=
  ∀ j : Fin block.length, p[pc + j.val]? = block[j.val]?

/-- Literal concatenation installs the block at the end of the prefix. -/
theorem installed_append {r : ℕ} (pre block post : List (Instruction .exact r)) :
    Installed (pre ++ block ++ post) pre.length block := by
  intro j
  rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by omega)]
  simp

/-- Add the delimiter's one-bit tag before every bit of the payload. The caller
emits the single false terminator after all constituent fields have been sent. -/
def tagBits (bits : List Bool) : List Bool := bits.flatMap fun b => [true, b]

/-- The stream before the final terminator, with optional one-bit tags. -/
def stream (tagged : Bool) (bits : List Bool) : List Bool :=
  if tagged then tagBits bits else bits

theorem stream_append (tagged : Bool) (xs ys : List Bool) :
    stream tagged (xs ++ ys) = stream tagged xs ++ stream tagged ys := by
  cases tagged <;> simp [stream, tagBits]

/-- Registers 0 and 1 hold zero and one. Registers 5 and 6 hold the packed value
and number of remaining bits. Only registers 6 and 7 are modified. -/
def wordLoop (tagged : Bool) (pc ret : ℕ) : List (Instruction .exact 8) :=
  [.native (.branch (.lt 0 6) (pc + 2)), .native (.jump ret),
   .native (.op (.exactBin .sub 6 6 1)), .native (.op (.exactBin .shiftRight 7 5 6)),
   .native (.op (.exactBin .and 7 7 1))] ++
  (if tagged then [.appendBit 1] else []) ++ [.appendBit 7, .native (.jump pc)]

/-- The original word emitter appends only the payload bits. -/
def code (pc ret : ℕ) : List (Instruction .exact 8) := wordLoop false pc ret

/-- Bits in native issue order, also for a partial word. -/
def digits (value bits : ℕ) : List Bool := List.ofFn fun j : Fin bits => value.testBit j.rev

private theorem digits_succ (v n : ℕ) : digits v (n + 1) = v.testBit n :: digits v n := by
  simp only [digits, List.ofFn_succ, Fin.rev_zero, Fin.val_last]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg (v.testBit ·)
  simp [Fin.rev]

/-- A complete word's stream has precisely the physical big-endian memory format. -/
theorem digits_highBits {v w : ℕ} (hv : Fits w v) :
    digits v w = List.ofFn (BitString.highBits w v) := by
  unfold digits
  congr 1
  funext j
  exact (BitString.highBits_apply_testBit hv j).symm

/-- The native word loop's exact output, execution time and register/memory frame. -/
theorem emit_wordLoop (tagged : Bool) {w pc ret : ℕ} {p : List (Instruction .exact 8)}
    (atCode : Installed p pc (wordLoop tagged pc ret)) (n : ℕ) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hn : x.regs 6 = n)
    (hf : Fits w n) (hv : Fits w (x.regs 5)) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨ret, y⟩ ((6 + tagged.toNat) * n + 2)
        ((stream tagged (digits (x.regs 5) n)).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 8, i ≠ 6 → i ≠ 7 → y.regs i = x.regs i := by
  induction n generalizing x with
  | zero =>
    have hb := Emission.branch (w := w) x (.lt 0 6)
      (atCode ⟨0, by cases tagged <;> simp [wordLoop]⟩)
    have halt := Emission.jump (w := w) x (atCode ⟨1, by cases tagged <;> simp [wordLoop]⟩)
    have run : Emission w p ⟨pc,x⟩ ⟨pc+1,x⟩ 1 [] := by simpa [hz, hn] using hb
    cases tagged <;> exact ⟨x, run.seq halt, rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    let value := x.regs 5
    let a := x.set 6 n
    let b := a.set 7 (value >>> n)
    let c := b.set 7 (value.testBit n).toNat
    have fit := hf.of_le (Nat.le_succ n)
    have hshift : Fits w (value >>> n) := hv.of_le (by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..)
    have hdigit : Fits w (value.testBit n).toNat := hf.of_le (by
      have := Bool.toNat_le (value.testBit n); omega)
    have hb := Emission.branch (w := w) x (.lt 0 6)
      (atCode ⟨0, by cases tagged <;> simp [wordLoop]⟩)
    have ent : Emission w p ⟨pc,x⟩ ⟨pc+2,x⟩ 1 [] := by simpa [hz, hn] using hb
    have dec : Emission w p ⟨pc+2,x⟩ ⟨pc+3,a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by cases tagged <;> simp [wordLoop]⟩)
      simp [a, hn, ho, Data.put_of_fits fit]
    have sh : Emission w p ⟨pc+3,a⟩ ⟨pc+4,b⟩ 1 [] := by
      apply Emission.op (atCode ⟨3, by cases tagged <;> simp [wordLoop]⟩)
      simpa [b, a, value] using Data.put_of_fits (x := a) (i := 7) hshift
    have dig : Emission w p ⟨pc+4,b⟩ ⟨pc+5,c⟩ 1 [] := by
      apply Emission.op (atCode ⟨4, by cases tagged <;> simp [wordLoop]⟩)
      simpa [c, b, a, value, ho, Nat.toNat_testBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        using Data.put_of_fits (x := b) (i := 7) hdigit
    have send : Emission w p ⟨pc + 5, c⟩ ⟨pc, c⟩ (2 + tagged.toNat)
        ((stream tagged [value.testBit n]).map Command.bit) := by
      cases tagged with
      | false =>
        have push := Emission.bit (w := w) c 7 (value.testBit n)
          (atCode ⟨5, by simp [wordLoop]⟩) (by simp [c])
        exact push.seq (Emission.jump c (atCode ⟨6, by simp [wordLoop]⟩))
      | true =>
        have tag := Emission.bit (w := w) c 1 true (atCode ⟨5, by simp [wordLoop]⟩)
          (by simp [c, b, a, ho])
        have push := Emission.bit (w := w) c 7 (value.testBit n)
          (atCode ⟨6, by simp [wordLoop]⟩) (by simp [c])
        exact tag.seq (push.seq (Emission.jump c (atCode ⟨7, by simp [wordLoop]⟩)))
    obtain ⟨y, tail, hm, hr⟩ := ih c (by simp [c, b, a, hz]) (by simp [c, b, a, ho])
      (by simp [c, b, a]) fit (by simpa [c, b, a] using hv)
    have frame (i : Fin 8) (h6 : i ≠ 6) (h7 : i ≠ 7) : c.regs i = x.regs i := by
      simp [c, b, a, Data.set_regs, Function.update_of_ne h6, Function.update_of_ne h7]
    have run := ent.seq (dec.seq (sh.seq (dig.seq (send.seq tail))))
    refine ⟨y, ?_, hm, fun i h6 h7 => (hr i h6 h7).trans (frame i h6 h7)⟩
    rw [show (6 + tagged.toNat) * (n + 1) + 2 =
      1 + (1 + (1 + (1 + (2 + tagged.toNat + ((6 + tagged.toNat) * n + 2))))) by ring]
    rw [digits_succ, ← List.singleton_append, stream_append]
    simpa [value, frame 5 (by decide) (by decide)] using run

/-- The native word loop's exact output, execution time and register/memory frame. -/
theorem emit_word {w pc ret : ℕ} {p : List (Instruction .exact 8)}
    (atCode : Installed p pc (code pc ret)) (n : ℕ) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hn : x.regs 6 = n)
    (hf : Fits w n) (hv : Fits w (x.regs 5)) :
    ∃ y, Emission w p ⟨pc, x⟩ ⟨ret, y⟩ (6 * n + 2) ((digits (x.regs 5) n).map Command.bit) ∧
      y.mem = x.mem ∧ ∀ i : Fin 8, i ≠ 6 → i ≠ 7 → y.regs i = x.regs i :=
  emit_wordLoop false atCode n x hz ho hn hf hv

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

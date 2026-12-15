/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobWordEmitter

/-!
# Issuing consecutive packed public words

A single flat native program reads a bounded slice of public memory and appends
its bits to the current private job. A zero-length slice emits no command. The
code advances its pointer and preserves its source memory and width register.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

/-- Registers 2, 3 and 4 hold source pointer, remaining word count and payload width. -/
def arrayLoop (tagged : Bool) (pc ret : ℕ) : List (Instruction .exact 8) :=
  [.native (.branch (.lt 0 3) (pc+2)), .native (.jump ret),
   .native (.op (.load 5 2)), .native (.op (.copy 6 4))] ++
  wordLoop tagged (pc + 4) (pc + 11 + tagged.toNat) ++
  [.native (.op (.exactBin .add 2 2 1)), .native (.op (.exactBin .sub 3 3 1)), .native (.jump pc)]

/-- An array loop emitting only the payload bits. -/
def arrayCode (pc ret : ℕ) : List (Instruction .exact 8) := arrayLoop false pc ret

/-- High-bit-first job payload of consecutive packed public words. -/
def payload (mem : ℕ → ℕ) (src width : ℕ) (words : ℕ) : List Bool :=
  (List.ofFn fun i : Fin words => digits (mem (src + i.val)) width).flatten

private theorem payload_succ (mem : ℕ → ℕ) (src width n : ℕ) :
    payload mem src width (n + 1) = digits (mem src) width ++ payload mem (src + 1) width n := by
  simp only [payload, List.ofFn_succ, Fin.val_zero, Nat.add_zero, List.flatten_cons, Fin.val_succ]
  congr 2
  apply congrArg List.ofFn
  funext i
  rw [show src + (i.val + 1) = src + 1 + i.val by omega]

@[simp] theorem length_payload (mem : ℕ → ℕ) (src width words : ℕ) :
    (payload mem src width words).length = words * width := by
  induction words generalizing src with
  | zero => simp [payload]
  | succ n ih => simp [payload_succ, ih, digits, Nat.succ_mul, Nat.add_comm]

private theorem installed_word {pc ret : ℕ} {p : List (Instruction .exact 8)} {tagged : Bool}
    (atCode : Installed p pc (arrayLoop tagged pc ret)) :
    Installed p (pc + 4) (wordLoop tagged (pc + 4) (pc + 11 + tagged.toNat)) := by
  intro j
  have h := atCode ⟨4 + j.val, by
    simp only [arrayLoop, List.length_append, List.length_cons, List.length_nil]
    omega⟩
  rw [Nat.add_assoc]
  refine h.trans ?_
  cases tagged <;> fin_cases j <;> rfl

private theorem installed_advance {pc ret : ℕ} {p : List (Instruction .exact 8)} {tagged : Bool}
    (atCode : Installed p pc (arrayLoop tagged pc ret)) :
    Installed p (pc + 11 + tagged.toNat)
      [.native (.op (.exactBin .add 2 2 1)), .native (.op (.exactBin .sub 3 3 1)),
       .native (.jump pc)] := by
  intro j
  have h := atCode ⟨11 + tagged.toNat + j.val, by
    cases tagged <;> simp [arrayLoop, wordLoop] <;> omega⟩
  rw [Nat.add_assoc pc, Nat.add_assoc pc]
  refine h.trans ?_
  cases tagged <;> fin_cases j <;> rfl

/-- A relocatable public loop with its exact number of native ticks and emitted bits,
including the empty slice. The running state at the exit can execute an arbitrary
continuation of the same public program. -/
theorem emit_arrayLoop (tagged : Bool) {w pc ret : ℕ} {p : List (Instruction .exact 8)}
    (atCode : Installed p pc (arrayLoop tagged pc ret)) (n width src : ℕ) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hs : x.regs 2 = src) (hn : x.regs 3 = n)
    (hw : x.regs 4 = width) (hwidth : Fits w width) (hend : Fits w (src + n))
    (hmem : ∀ j < n, Fits w (x.mem (src + j))) :
    ∃ y, Emission w p ⟨pc,x⟩ ⟨ret,y⟩ (((6 + tagged.toNat) * width + 8) * n + 2)
        ((stream tagged (payload x.mem src width n)).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = src + n ∧
      y.regs 3 = 0 ∧ y.regs 4 = width := by
  induction n generalizing x src with
  | zero =>
    have test := Emission.branch (w := w) x (.lt 0 3)
      (atCode ⟨0, by cases tagged <;> simp [arrayLoop, wordLoop]⟩)
    have next : Emission w p ⟨pc,x⟩ ⟨pc+1,x⟩ 1 [] := by simpa [hz, hn] using test
    have finish := Emission.jump (w := w) x
      (atCode ⟨1, by cases tagged <;> simp [arrayLoop, wordLoop]⟩)
    cases tagged <;> exact ⟨x, next.seq finish, rfl, hz, ho, hs, hn, hw⟩
  | succ n ih =>
    let v := x.mem src
    let a := x.set 5 v
    let b := a.set 6 width
    have test := Emission.branch (w := w) x (.lt 0 3)
      (atCode ⟨0, by cases tagged <;> simp [arrayLoop, wordLoop]⟩)
    have next : Emission w p ⟨pc,x⟩ ⟨pc+2,x⟩ 1 [] := by simpa [hz, hn] using test
    have load : Emission w p ⟨pc+2,x⟩ ⟨pc+3,a⟩ 1 [] := by
      apply Emission.op (atCode ⟨2, by cases tagged <;> simp [arrayLoop, wordLoop]⟩)
      simp [a, v, hs]
    have setWidth : Emission w p ⟨pc+3,a⟩ ⟨pc+4,b⟩ 1 [] := by
      apply Emission.op (atCode ⟨3, by cases tagged <;> simp [arrayLoop, wordLoop]⟩)
      simp [a, b, hw]
    have fit : Fits w v := by simpa [v] using hmem 0 (Nat.zero_lt_succ n)
    obtain ⟨c, sent, cm, cf⟩ := emit_wordLoop tagged (installed_word atCode) width b
      (by simp [b, a, hz]) (by simp [b, a, ho]) (by simp [b]) hwidth (by simpa [b, a] using fit)
    have cframe (i : Fin 8) (h5 : i ≠ 5) (h6 : i ≠ 6) (h7 : i ≠ 7) : c.regs i = x.regs i := by
      rw [cf i h6 h7]
      simp [b, a, Data.set_regs, Function.update_of_ne h5, Function.update_of_ne h6]
    have c1 := (cframe 1 (by decide) (by decide) (by decide)).trans ho
    have c2 := (cframe 2 (by decide) (by decide) (by decide)).trans hs
    have c3 := (cframe 3 (by decide) (by decide) (by decide)).trans hn
    let d := c.set 2 (src + 1)
    let e := d.set 3 n
    have hptr := hend.of_le (show src + 1 ≤ src + (n + 1) by omega)
    have hcnt := hend.of_le (show n ≤ src + (n + 1) by omega)
    have advance := installed_advance atCode
    let nextPC := pc + 11 + tagged.toNat
    have inc : Emission w p ⟨nextPC,c⟩ ⟨nextPC+1,d⟩ 1 [] := by
      apply Emission.op (advance ⟨0, by simp⟩)
      simp [c2, c1, d, Data.put_of_fits hptr]
    have dec : Emission w p ⟨nextPC+1,d⟩ ⟨nextPC+2,e⟩ 1 [] := by
      apply Emission.op (advance ⟨1, by simp⟩)
      simp [e, d, c3, c1, Data.put_of_fits hcnt]
    have back := Emission.jump (w := w) e (advance ⟨2, by simp⟩)
    have dm : e.mem = x.mem := by change c.mem = x.mem; exact cm
    obtain ⟨y, tail, ym, y0, y1, y2, y3, y4⟩ := ih (src+1) e
      (by simpa [e,d] using (cframe 0 (by decide) (by decide) (by decide)).trans hz)
      (by simpa [e,d] using c1) (by simp [e,d]) (by simp [e])
      (by simpa [e,d] using (cframe 4 (by decide) (by decide) (by decide)).trans hw)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hend) (fun j hj => by
        rw [dm, Nat.add_assoc, Nat.add_comm 1 j]
        exact hmem (j+1) (by omega))
    refine ⟨y, ?_, ym.trans dm, y0, y1, by omega, y3, y4⟩
    have run := next.seq (load.seq (setWidth.seq (sent.seq (inc.seq (dec.seq (back.seq tail))))))
    let ticks := (6 + tagged.toNat) * width
    rw [show (ticks + 8) * (n + 1) + 2 =
      1 + (1 + (1 + ((ticks + 2) + (1 + (1 + (1 + ((ticks + 8) * n + 2))))))) by ring]
    simpa [payload_succ, stream_append, b, a, v, dm, ticks] using run

/-- A relocatable public loop with its exact number of native ticks and emitted bits,
including the empty slice. The running state at the exit can execute an arbitrary
continuation of the same public program. -/
theorem emit_array {w pc ret : ℕ} {p : List (Instruction .exact 8)}
    (atCode : Installed p pc (arrayCode pc ret)) (n width src : ℕ) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hs : x.regs 2 = src) (hn : x.regs 3 = n)
    (hw : x.regs 4 = width) (hwidth : Fits w width) (hend : Fits w (src + n))
    (hmem : ∀ j < n, Fits w (x.mem (src + j))) :
    ∃ y, Emission w p ⟨pc,x⟩ ⟨ret,y⟩ ((6 * width + 8) * n + 2)
        ((payload x.mem src width n).map Command.bit) ∧
      y.mem = x.mem ∧ y.regs 0 = 0 ∧ y.regs 1 = 1 ∧ y.regs 2 = src + n ∧
      y.regs 3 = 0 ∧ y.regs 4 = width :=
  emit_arrayLoop false atCode n width src x hz ho hs hn hw hwidth hend hmem

end Cslib.WordRAM.RegisterTrace.Jobs.WordEmitter

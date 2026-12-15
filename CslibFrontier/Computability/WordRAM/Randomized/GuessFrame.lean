/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Binary choices in a framed public input

A precompiled template contains literal words and positions filled by the
public binary choices. One physical bit word is written for each position,
and the native length word is written at the beginning of the frame.
-/

@[expose] public section

namespace Cslib.WordRAM.GuessFrame

open Cslib.Probability

/-- The frame's length-word address. -/
abbrev base : Fin 4 := 0
/-- Current payload address. -/
abbrev cursor : Fin 4 := 1
/-- The binary request bound and increment. -/
abbrev one : Fin 4 := 2
/-- Current output bit or length word. -/
abbrev value : Fin 4 := 3

/-- Sources for one physical word in the frame. -/
inductive Pin where
  /-- A known bit from the framing or shared advice. -/
  | literal (b : Bool)
  /-- One native binary choice. -/
  | choose
  /-- Copy a word at the caller's given address. -/
  | read (addr : ℕ)
  deriving DecidableEq

/-- Fill a frame word with its literal, choice, or shared caller word. -/
def select : Pin → Code .exact 4
  | .choose => .rand value one
  | .literal b => .op (.const value b.toNat)
  | .read addr => .seq (.op (.const value addr)) (.op (.load value value))

/-- Store the current word and advance the physical address. -/
def storeBit : Code .exact 4 := ram_exact[ *cursor ← value; cursor ← cursor + one ]

/-- The straight-line payload program. -/
def payload : List Pin → Code .exact 4
  | [] => .op (.copy one one)
  | pin :: pins => .seq (.seq (select pin) storeBit) (payload pins)

/-- Write the length followed by the template's literals and choice bits. -/
def program (pins : List Pin) : Code .exact 4 :=
  let len := pins.length
  .seq ram_exact[ one ← #1; value ← #len; *base ← value; cursor ← base + one ] (payload pins)

/-- Number of binary choices in the fixed template. -/
def choiceCount (pins : List Pin) : ℕ := (pins.filter (· == .choose)).length

/-- Number of copied words in the fixed template. -/
def readCount (pins : List Pin) : ℕ :=
  (pins.filter fun p => match p with | .read _ => true | _ => false).length

private theorem size_payload (pins : List Pin) :
    (payload pins).size = 3 * pins.length + readCount pins + 1 := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    cases pin <;> simp [payload, select, storeBit, Code.size, ih, readCount] <;> omega

/-- The native writer charges one additional instruction per copied word. -/
theorem size_program (pins : List Pin) :
    (program pins).size = 3 * pins.length + readCount pins + 5 := by
  change 4 + (payload pins).size = _
  rw [size_payload]
  omega

/-- The exact memory law, with one independent binary choice for each empty pin. -/
noncomputable def memoryLaw :
    List Pin → (ℕ → ℕ) → ℕ → PMF (ℕ → ℕ)
  | [], m, _ => PMF.pure m
  | .literal b :: pins, m, addr => memoryLaw pins (Function.update m addr b.toNat) (addr + 1)
  | .read src :: pins, m, addr => memoryLaw pins (Function.update m addr (m src)) (addr + 1)
  | .choose :: pins, m, addr =>
    (PMF.uniformOfFintype (Fin 2)).bind fun b =>
      memoryLaw pins (Function.update m addr b.val) (addr + 1)

private theorem exec_storeBit {w : ℕ} (x : Data 4) (ho : x.regs one = 1)
    (hf : Fits w (x.regs cursor + 1)) :
    ∃ y, ExecWithin w storeBit x y 2 ∧ y.regs one = 1 ∧
      y.regs cursor = x.regs cursor + 1 ∧
      y.mem = Function.update x.mem (x.regs cursor) (x.regs value) := by
  wram_exec [storeBit, ho, hf]
  wram_simp [ho]

private theorem payload_law {w : ℕ} (pins : List Pin) (x : Data 4)
    (ho : x.regs one = 1) (h1 : Fits w 1) (hf : Fits w (x.regs cursor + pins.length))
    (hfit : ∀ src, Pin.read src ∈ pins → Fits w src) :
    ExecRandLaw w (payload pins) x
      (fun y => y.regs one = 1 ∧ y.regs cursor = x.regs cursor + pins.length)
      (3 * pins.length + readCount pins + 1) (choiceCount pins) (·.mem)
      (memoryLaw pins x.mem (x.regs cursor)) := by
  induction pins generalizing x with
  | nil =>
    simpa [payload, choiceCount, memoryLaw, readCount] using
      (ExecRandLaw.of_execWithin
        (ExecWithin.copy_self (B := .exact) (w := w) (x := x) (d := one)) ⟨ho, rfl⟩ :
        ExecRandLaw w _ x (fun y => y.regs one = 1 ∧ y.regs cursor = x.regs cursor)
          1 0 (·.mem) (PMF.pure x.mem))
  | cons pin pins ih =>
    let addr := x.regs cursor
    have haddr : Fits w (addr + 1) := hf.of_le (by simp [addr])
    have hnext (y : Data 4) (hy : y.regs cursor = addr + 1) :
        Fits w (y.regs cursor + pins.length) := by
      rw [hy]
      simpa [addr, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf
    have hfitTail (src : ℕ) (hs : Pin.read src ∈ pins) : Fits w src :=
      hfit src (List.mem_cons_of_mem _ hs)
    cases pin with
    | literal b =>
      let x' := x.set value b.toNat
      have hx' : ExecWithin (B := .exact) w (.op (.const value b.toNat)) x x' 1 :=
        ExecWithin.const (h1.of_le (Bool.toNat_le b))
      obtain ⟨y, hy, hyOne, hyCursor, hyMem⟩ := exec_storeBit x' ho haddr
      have hleft := hx'.seq hy
      have hr := ExecRandLaw.seq_det hleft (ih y hyOne (hnext y hyCursor) hfitTail)
      have hPost (z : Data 4) (hz : z.regs one = 1 ∧
          z.regs cursor = y.regs cursor + pins.length) :
          z.regs one = 1 ∧ z.regs cursor = x.regs cursor + (.literal b :: pins).length := by
        refine ⟨hz.1, ?_⟩
        calc
          z.regs cursor = y.regs cursor + pins.length := hz.2
          _ = (x.regs cursor + 1) + pins.length := congrArg (· + pins.length) hyCursor
          _ = x.regs cursor + (.literal b :: pins).length := by
            rw [List.length_cons]
            omega
      have hTime : (1 + 2) + (3 * pins.length + readCount pins + 1) ≤
          3 * (.literal b :: pins).length + readCount (.literal b :: pins) + 1 := by
        simp [readCount]
        omega
      have hCount : choiceCount pins ≤ choiceCount (.literal b :: pins) := by simp [choiceCount]
      have hLaw : memoryLaw pins y.mem (y.regs cursor) =
          memoryLaw (.literal b :: pins) x.mem addr := by
        rw [hyCursor, hyMem]
        rfl
      exact (hr.mono hPost hTime hCount).congr_law hLaw
    | read src =>
      let x' := x.set value (x.mem src)
      have hs : Fits w src := hfit src (List.mem_cons_self ..)
      have hx' : ExecWithin w (select (.read src)) x x' 2 := by
        wram_exec [select, x', hs]
        wram_simp [Data.set_set]
        rfl
      obtain ⟨y, hy, hyOne, hyCursor, hyMem⟩ := exec_storeBit x' ho haddr
      have hr := ExecRandLaw.seq_det (hx'.seq hy) (ih y hyOne (hnext y hyCursor) hfitTail)
      have hPost (z : Data 4) (hz : z.regs one = 1 ∧
          z.regs cursor = y.regs cursor + pins.length) :
          z.regs one = 1 ∧ z.regs cursor = x.regs cursor + (.read src :: pins).length := by
        refine ⟨hz.1, ?_⟩
        calc
          z.regs cursor = y.regs cursor + pins.length := hz.2
          _ = (x.regs cursor + 1) + pins.length := congrArg (· + pins.length) hyCursor
          _ = x.regs cursor + (.read src :: pins).length := by rw [List.length_cons]; omega
      have hTime : (2 + 2) + (3 * pins.length + readCount pins + 1) ≤
          3 * (.read src :: pins).length + readCount (.read src :: pins) + 1 := by
        simp [readCount]
        omega
      have hCount : choiceCount pins ≤ choiceCount (.read src :: pins) := by simp [choiceCount]
      have hLaw : memoryLaw pins y.mem (y.regs cursor) =
          memoryLaw (.read src :: pins) x.mem addr := by
        rw [hyCursor, hyMem]
        rfl
      exact (hr.mono hPost hTime hCount).congr_law hLaw
    | choose =>
      have hbound : Fits w (x.regs one) := by simpa [ho] using h1
      let state (j : Fin (x.regs one + 1)) : Data 4 :=
        Data.set ((x.set value j.val).write addr j.val) cursor (addr + 1)
      have hstep (j : Fin (x.regs one + 1)) :
          ExecWithin w storeBit (x.set value j.val) (state j) 2 := by
        wram_exec [storeBit, state, addr, ho, haddr]
      have hpost (j : Fin (x.regs one + 1)) :
          (state j).regs one = 1 ∧ (state j).regs cursor = addr + 1 := by
        simp only [state, Data.set_regs, Data.write_regs, Function.update_self,
          Function.update_of_ne (by decide : one ≠ cursor),
          Function.update_of_ne (by decide : one ≠ value), ho, and_self]
      have hleft := ExecRandLaw.rand_seq
        (P := fun y => y.regs one = 1 ∧ y.regs cursor = addr + 1) hbound hstep hpost
        (f := (·.mem))
      have hright (y : Data 4) (hy : y.regs one = 1 ∧ y.regs cursor = addr + 1) :
          ExecRandLaw w (payload pins) y
            (fun z => z.regs one = 1 ∧ z.regs cursor = addr + (pins.length + 1))
            (3 * pins.length + readCount pins + 1) (choiceCount pins) (·.mem)
            (memoryLaw pins y.mem (addr + 1)) := by
        rw [← hy.2]
        refine (ih y hy.1 (hnext y hy.2) hfitTail).mono ?_ le_rfl le_rfl
        intro z hz
        refine ⟨hz.1, ?_⟩
        rw [hz.2, hy.2]
        omega
      have hrun := ExecRandLaw.seq (κ := fun m => memoryLaw pins m (addr + 1)) hleft hright
      have hTime : (1 + 2) + (3 * pins.length + readCount pins + 1) ≤
          3 * (.choose :: pins).length + readCount (.choose :: pins) + 1 := by
        simp [readCount]
        omega
      have hCount : 1 + choiceCount pins ≤ choiceCount (.choose :: pins) := by
        simp [choiceCount, Nat.add_comm]
      refine (hrun.mono (fun _ h => h) hTime hCount).congr_law ?_
      rw [PMF.bind_map]
      simp only [memoryLaw, Function.comp_def, state, Data.set_mem, Data.write_mem]
      let eqv : Fin (x.regs one + 1) ≃ Fin 2 := finCongr (by omega)
      rw [← PMF.uniformOfFintype_map_equiv eqv, PMF.bind_map]
      rfl

private def frameStart (pins : List Pin) (x : Data 4) : Data 4 :=
  (((x.set one 1).set value pins.length).write (x.regs base) pins.length).set cursor
    (x.regs base + 1)

private theorem exec_frameStart {w : ℕ} (pins : List Pin) (x : Data 4)
    (hf : Fits w (x.regs base + pins.length + 1)) :
    ExecWithin w (ram_exact[
      one ← #1; value ← #pins.length; *base ← value; cursor ← base + one])
      x (frameStart pins x) 4 := by
  have h1 : Fits w 1 := hf.of_le (by omega)
  have hlen : Fits w pins.length := hf.of_le (by omega)
  have haddr : Fits w (x.regs base + 1) := hf.of_le (by omega)
  wram_exec [frameStart, h1, hlen, haddr]
  rfl

private theorem frameStart_one (pins : List Pin) (x : Data 4) :
    (frameStart pins x).regs one = 1 := by
  simp only [frameStart, Data.set_regs, Data.write_regs, Function.update_self,
    Function.update_of_ne (by decide : one ≠ cursor),
    Function.update_of_ne (by decide : one ≠ value)]

private theorem splitSeq {w : ℕ} {c d : Code .exact 4} {x : Data 4}
    {m : ProbComp (Data 4 × ℕ)} (h : ExecRand w (.seq c d) x m) :
    ∃ (head : ProbComp (Data 4 × ℕ)) (tail : Data 4 → ProbComp (Data 4 × ℕ)),
      ExecRand w c x head ∧ (∀ z ∈ head.support, ExecRand w d z.1 (tail z.1)) ∧
      m = (do
        let y ← head
        let z ← tail y.1
        pure (z.1, y.2 + z.2)) := by
  generalize he : c.seq d = code at h
  induction h with
  | seq h₁ h₂ _ _ =>
    simp only [Code.seq, Program.Code.seq.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, h₁, h₂, rfl⟩
  | _ => contradiction

private theorem payload_atDepth {w : ℕ} (pins : List Pin) (x : Data 4)
    {m : ProbComp (Data 4 × ℕ)} (h : ExecRand w (payload pins) x m) (hone : x.regs one = 1) :
    RegisterTrace.BinaryChoice.AtDepth (choiceCount pins) m := by
  induction pins generalizing x m with
  | nil => exact h.atDepth_zero (by decide)
  | cons pin pins ih =>
    change ExecRand w ((Code.seq (select pin) storeBit).seq (payload pins)) x m at h
    obtain ⟨head, tail, hHead, hTail, rfl⟩ := splitSeq h
    have hPres : (Code.seq (select pin) storeBit).Preserves one := by
      cases pin with
      | literal b => cases b <;> decide
      | choose => decide
      | read a => exact ⟨by simp [select, Code.Preserves, Op.dest, one, value], by decide⟩
    have hRun : RegisterTrace.BinaryChoice.AtDepth (choiceCount [pin]) head := by
      obtain ⟨mSelect, mStore, hSelect, hStore, rfl⟩ := splitSeq hHead
      have hSelectDepth : RegisterTrace.BinaryChoice.AtDepth (choiceCount [pin]) mSelect := by
        cases pin with
        | literal b => exact hSelect.atDepth_zero trivial
        | read a => exact hSelect.atDepth_zero ⟨trivial, trivial⟩
        | choose => exact hSelect.atDepth_rand_one hone
      simpa only [Nat.add_zero] using hSelectDepth.bindMap (m := 0)
        (fun z hz => (hStore z hz).atDepth_zero (by decide)) (fun z t => (t.1, z.2 + t.2))
    have hCount : choiceCount [pin] + choiceCount pins = choiceCount (pin :: pins) := by
      cases pin <;> simp [choiceCount, Nat.add_comm]
    rw [← hCount]
    exact hRun.bindMap (fun z hz => ih z.1 (hTail z hz) ((hHead.regs_eq hPres hz).trans hone))
      (fun z t => (t.1, z.2 + t.2))

/-- On every path of the frame writer, each choice pin draws one fair bit. -/
theorem program_atDepth {w : ℕ} (pins : List Pin) (x : Data 4)
    (hf : Fits w (x.regs base + pins.length + 1)) {m : ProbComp (Data 4 × ℕ)}
    (h : ExecRand w (program pins) x m) :
    RegisterTrace.BinaryChoice.AtDepth (choiceCount pins) m := by
  obtain ⟨ticks, _, hInit⟩ := exec_frameStart pins x hf
  obtain ⟨m₁, m₂, h₁, h₂, rfl⟩ := splitSeq h
  have e := h₁.unique hInit.execRand
  subst m₁
  have hRun := h₂ (frameStart pins x, ticks) (by simp)
  have hDepth := payload_atDepth pins (frameStart pins x) hRun (frameStart_one pins x)
  simpa only [pure_bind, ← bind_pure_comp, Function.comp_apply] using
    hDepth.map (fun z => (z.1, ticks + z.2))

/-- The full native frame writer has linear time, preserving the exact law of
the fixed number of public binary choices. -/
theorem program_law {w : ℕ} (pins : List Pin) (x : Data 4)
    (hf : Fits w (x.regs base + pins.length + 1))
    (hfit : ∀ src, Pin.read src ∈ pins → Fits w src) :
    ExecRandLaw w (program pins) x (fun _ => True) (3 * pins.length + readCount pins + 5)
      (choiceCount pins)
      (·.mem)
      (memoryLaw pins (Function.update x.mem (x.regs base) pins.length) (x.regs base + 1)) := by
  have h1 : Fits w 1 := hf.of_le (by omega)
  let z := frameStart pins x
  have hc : z.regs cursor = x.regs base + 1 := by simp [z, frameStart]
  have he := payload_law pins z (frameStart_one pins x) h1
    (by rw [hc]; exact hf.of_le (by omega)) hfit
  have hprefix := exec_frameStart pins x hf
  have hword : z.mem = Function.update x.mem (x.regs base) pins.length := rfl
  have h := ExecRandLaw.seq_det hprefix he
  have hTime : 4 + (3 * pins.length + readCount pins + 1) ≤
      3 * pins.length + readCount pins + 5 := by omega
  simpa only [program, hc, hword] using h.mono (fun _ _ => trivial) hTime le_rfl

end Cslib.WordRAM.GuessFrame

end

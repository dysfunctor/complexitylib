/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.GraphDescription
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import all CslibFrontier.Computability.WordRAM.Trace.GraphDescription
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Native relocation of normalized circuit rows

Circuit continuation substitutes the earlier program's source wires for the local
input wires and moves the local gate namespace to the global gate frontier. The
native descriptor code reads and writes the same fixed-width words as the physical
pair and pin compiler.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean

/-- Transfer a local circuit wire number through a concrete input table and gate frontier. -/
def wire (inputs gateFrontier : ℕ) (source : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < inputs then source j else gateFrontier + (j - inputs)

/-- Native relocation implements the wire-number map of the actual circuit continuation. -/
theorem wire_eq_appendWireCode {n m s : ℕ} (feed : Fin m → Wire n s) (j : ℕ) :
    wire m (n + s) (fun k => if h : k < m then (feed ⟨k, h⟩).toNat else 0) j =
      Program.appendWireCode n m s feed j := by
  by_cases h : j < m <;> simp [wire, Program.appendWireCode, h]

private abbrev rowSource : Fin 17 := 0
private abbrev rowTarget : Fin 17 := 1
private abbrev opSource : Fin 17 := 2
private abbrev opTarget : Fin 17 := 3
private abbrev inputSource : Fin 17 := 4
private abbrev inputs : Fin 17 := 5
private abbrev frontier : Fin 17 := 6
private abbrev remain : Fin 17 := 7
private abbrev zero : Fin 17 := 8
private abbrev one : Fin 17 := 9
private abbrev three : Fin 17 := 10
private abbrev pointer : Fin 17 := 11
private abbrev arity : Fin 17 := 12
private abbrev left : Fin 17 := 13
private abbrev right : Fin 17 := 14
private abbrev opcode : Fin 17 := 15
private abbrev ref : Fin 17 := 16

private theorem source_ne_ref : inputSource ≠ ref := by decide
private theorem inputs_ne_ref : inputs ≠ ref := by decide
private theorem frontier_ne_ref : frontier ≠ ref := by decide

private def translate : Code .exact 17 :=
  .branch (.lt ref inputs)
    (.seq (.op (.exactBin .add pointer inputSource ref)) (.op (.load ref pointer)))
    (.seq (.op (.exactBin .sub ref ref inputs)) (.op (.exactBin .add ref frontier ref)))

private def translateData (x : Data 17) : Data 17 :=
  let j := x.regs ref
  let m := x.regs inputs
  if j < m then
    let a := x.regs inputSource + j
    (x.set pointer a).set ref (x.mem a)
  else x.set ref (x.regs frontier + (j - m))

private theorem translate_exec (w : ℕ) (x : Data 17) (hword : Fits w (x.regs ref))
    (haddr : Fits w (x.regs inputSource + x.regs inputs))
    (hgate : x.regs inputs ≤ x.regs ref →
      Fits w (x.regs frontier + (x.regs ref - x.regs inputs))) :
    ExecWithin w translate x (translateData x) 4 := by
  by_cases h : x.regs ref < x.regs inputs
  · have ha : Fits w (x.regs inputSource + x.regs ref) := haddr.of_le (by omega)
    refine (Exec.within (n := 3) (WP.Exact.exec ?_)).mono (by decide)
    wram_exec [translate, h, ha]
    simp only [translateData, h, ite_true]
  · have hn := Nat.le_of_not_gt h
    have hd : Fits w (x.regs ref - x.regs inputs) := hword.of_le (Nat.sub_le ..)
    refine Exec.within (WP.Exact.exec ?_)
    wram_exec [translate, h, hn, hd, hgate hn]
    simp [translateData, h, Data.set, Function.update_idem]

private theorem translate_fields (x : Data 17) :
    (translateData x).regs ref =
      wire (x.regs inputs) (x.regs frontier) (fun j => x.mem (x.regs inputSource + j))
        (x.regs ref) ∧ (translateData x).mem = x.mem := by
  by_cases h : x.regs ref < x.regs inputs <;> simp [translateData, wire, h]

private def readRow : Code .exact 17 :=
  .seq (.op (.load arity rowSource)) <|
  .seq (.op (.exactBin .add pointer rowSource one)) <|
  .seq (.op (.load left pointer)) <|
  .seq (.op (.exactBin .add pointer pointer one)) <|
  .seq (.op (.load right pointer)) (.op (.load opcode opSource))

private def loadData (x : Data 17) : Data 17 :=
  let a := x.regs rowSource
  (((((x.set arity (x.mem a)).set pointer (a + 1)).set left (x.mem (a + 1))).set
    pointer (a + 2)).set right (x.mem (a + 2))).set opcode (x.mem (x.regs opSource))

private theorem readRow_exec (w : ℕ) (x : Data 17) (hone : x.regs one = 1)
    (haddr : Fits w (x.regs rowSource + 2)) : Exec w readRow x (loadData x) 6 := by
  have hfirst := haddr.of_le (show x.regs rowSource + 1 ≤ _ by omega)
  have hsecond : Fits w (x.regs rowSource + 1 + 1) := haddr
  refine WP.Exact.exec ?_
  wram_exec [readRow, hone, hfirst, hsecond]
  simp only [loadData, Nat.add_assoc]

private def argument (test dst : Fin 17) : Code .exact 17 :=
  .branch (.lt test arity)
    (.seq (.op (.copy ref dst)) (.seq translate (.op (.copy dst ref))))
    (.op (.copy dst zero))

private def argumentData (x : Data 17) (test dst : Fin 17) : Data 17 :=
  if x.regs test < x.regs arity then
    let y := translateData (x.set ref (x.regs dst))
    y.set dst (y.regs ref)
  else x.set dst (x.regs zero)

private theorem argument_exec (w : ℕ) (x : Data 17) (test dst : Fin 17)
    (hword : x.regs test < x.regs arity → Fits w (x.regs dst))
    (haddr : Fits w (x.regs inputSource + x.regs inputs))
    (hgate : x.regs test < x.regs arity → x.regs inputs ≤ x.regs dst →
      Fits w (x.regs frontier + (x.regs dst - x.regs inputs))) :
    ExecWithin w (argument test dst) x (argumentData x test dst) 7 := by
  by_cases h : x.regs test < x.regs arity
  · let y := x.set ref (x.regs dst)
    have ht : ExecWithin w translate y (translateData y) 4 :=
      translate_exec w y (by simpa [y] using hword h)
        (by simpa only [y, Data.set_regs,
          Function.update_of_ne source_ne_ref, Function.update_of_ne inputs_ne_ref] using haddr)
        (by simpa only [y, Data.set_regs, Function.update_self,
          Function.update_of_ne inputs_ne_ref, Function.update_of_ne frontier_ne_ref] using hgate h)
    have h₀ : Exec w (.op (.copy ref dst) : Code .exact 17) x y 1 := Exec.copy
    have h₁ : Exec w (.op (.copy dst ref) : Code .exact 17) (translateData y)
        ((translateData y).set dst ((translateData y).regs ref)) 1 := Exec.copy
    simpa only [argument, argumentData, h, ↓reduceIte] using
      ExecWithin.branch_pos (cond := .lt test arity) (by simpa [Cond.Holds] using h)
        (neg := .op (.copy dst zero)) (h₀.within.seq (ht.seq h₁.within))
  · have hr : Exec w (.op (.copy dst zero) : Code .exact 17) x
        (x.set dst (x.regs zero)) 1 := Exec.copy
    simpa only [argument, argumentData, h, ↓reduceIte] using
      (ExecWithin.branch_neg (cond := .lt test arity) (by simpa [Cond.Holds] using h)
        (pos := .seq (.op (.copy ref dst)) (.seq translate (.op (.copy dst ref)))) hr.within).mono
        (show 1 + 2 ≤ 7 by decide)

private theorem argument_result (x : Data 17) (test dst : Fin 17) :
    (argumentData x test dst).regs dst =
      if x.regs test < x.regs arity then
        wire (x.regs inputs) (x.regs frontier) (fun j => x.mem (x.regs inputSource + j))
          (x.regs dst)
      else x.regs zero := by
  by_cases h : x.regs test < x.regs arity
  · simp only [argumentData, h, ↓reduceIte, Data.set_regs, Function.update_self]
    simpa only [Data.set_regs, Function.update_self, Function.update_of_ne source_ne_ref,
      Function.update_of_ne inputs_ne_ref, Function.update_of_ne frontier_ne_ref,
      Data.set_mem] using
        (translate_fields (x.set ref (x.regs dst))).1
  · simp [argumentData, h]

private theorem argument_frame (x : Data 17) (test dst reg : Fin 17)
    (hreg : reg ≠ dst ∧ reg ≠ ref ∧ reg ≠ pointer) :
    (argumentData x test dst).regs reg = x.regs reg := by
  by_cases h : x.regs test < x.regs arity
  · simp only [argumentData, h, ↓reduceIte, Data.set_regs, Function.update_of_ne hreg.1]
    dsimp only [translateData]
    split <;> simp [hreg.2, Data.set_regs]
  · simp [argumentData, h, hreg.1]

private theorem argument_mem (x : Data 17) (test dst : Fin 17) :
    (argumentData x test dst).mem = x.mem := by
  by_cases h : x.regs test < x.regs arity
  · simp [argumentData, h, (translate_fields (x.set ref (x.regs dst))).2]
  · simp [argumentData, h]

private def writeRow : Code .exact 17 :=
  .seq (.op (.store rowTarget arity)) <|
  .seq (.op (.exactBin .add pointer rowTarget one)) <|
  .seq (.op (.store pointer left)) <|
  .seq (.op (.exactBin .add pointer pointer one)) <|
  .seq (.op (.store pointer right)) (.op (.store opTarget opcode))

private def writeData (x : Data 17) : Data 17 :=
  let a := x.regs rowTarget
  (((x.write a (x.regs arity)).write (a + 1) (x.regs left)).write (a + 2)
    (x.regs right)).write (x.regs opTarget) (x.regs opcode) |>.set pointer (a + 2)

private theorem writeRow_exec (w : ℕ) (x : Data 17) (hone : x.regs one = 1)
    (haddr : Fits w (x.regs rowTarget + 2)) :
    Exec w writeRow x (writeData x) 6 := by
  have hfirst := haddr.of_le (show x.regs rowTarget + 1 ≤ _ by omega)
  have hsecond : Fits w (x.regs rowTarget + 1 + 1) := haddr
  refine WP.Exact.exec ?_
  wram_exec [writeRow, hone, hfirst, hsecond]
  simp only [writeData, Data.set, Data.write, Function.update_idem, Nat.add_assoc]

private def emit : Code .exact 17 :=
  .seq readRow (.seq (argument zero left) (.seq (argument one right) writeRow))

private def FitsArguments (w : ℕ) (x : Data 17) : Prop :=
  ∀ j : Fin 2, j.val < x.mem (x.regs rowSource) →
    let a := x.mem (x.regs rowSource + (j.val + 1))
    Fits w a ∧ (x.regs inputs ≤ a →
      Fits w (x.regs frontier + (a - x.regs inputs)))

private def emitMemory (x : Data 17) : ℕ → ℕ :=
  let a := x.regs rowSource
  let b := x.regs rowTarget
  let ar := x.mem a
  let remap := wire (x.regs inputs) (x.regs frontier) (fun j => x.mem (x.regs inputSource + j))
  Function.update (Function.update (Function.update (Function.update x.mem b ar)
    (b + 1) (if 0 < ar then remap (x.mem (a + 1)) else 0))
    (b + 2) (if 1 < ar then remap (x.mem (a + 2)) else 0))
    (x.regs opTarget) (x.mem (x.regs opSource))

private theorem readFrame (x : Data 17) (i : Fin 17) (hi : i.val < 11) :
    (loadData x).regs i = x.regs i := by
  have h (k : Fin 17) (hk : 11 ≤ k.val) : i ≠ k := fun e => by rw [← e] at hk; omega
  simp only [loadData, Data.set_regs, Function.update_of_ne (h pointer (by decide)),
    Function.update_of_ne (h arity (by decide)), Function.update_of_ne (h left (by decide)),
    Function.update_of_ne (h right (by decide)), Function.update_of_ne (h opcode (by decide))]

private theorem emit_exec (w : ℕ) (x : Data 17) (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (ha : Fits w (x.regs rowSource + 2)) (hb : Fits w (x.regs rowTarget + 2))
    (hm : Fits w (x.regs inputSource + x.regs inputs)) (hfit : FitsArguments w x) :
    ∃ y, ExecWithin w emit x y 26 ∧ y.mem = emitMemory x ∧
      ∀ i : Fin 17, i.val < 11 → y.regs i = x.regs i := by
  let a := loadData x
  let b := argumentData a zero left
  let c := argumentData b one right
  have haFrame (i : Fin 17) (hi : i.val < 11) : a.regs i = x.regs i := readFrame x i hi
  have hba (i : Fin 17) (hi : i.val < 11) : b.regs i = a.regs i := by
    apply argument_frame
    exact ⟨fun e => by rw [e] at hi; contradiction,
      fun e => by rw [e] at hi; contradiction, fun e => by rw [e] at hi; contradiction⟩
  have hcb (i : Fin 17) (hi : i.val < 11) : c.regs i = b.regs i := by
    apply argument_frame
    exact ⟨fun e => by rw [e] at hi; contradiction,
      fun e => by rw [e] at hi; contradiction, fun e => by rw [e] at hi; contradiction⟩
  have hbFrame (i : Fin 17) (hi : i.val < 11) : b.regs i = x.regs i :=
    (hba i hi).trans (haFrame i hi)
  have hcFrame (i : Fin 17) (hi : i.val < 11) : c.regs i = x.regs i :=
    (hcb i hi).trans (hbFrame i hi)
  have ham : a.mem = x.mem := rfl
  have hbm : b.mem = x.mem := (argument_mem a zero left).trans ham
  have hcm : c.mem = x.mem := (argument_mem b one right).trans hbm
  have hArity : a.regs arity = x.mem (x.regs rowSource) := rfl
  have hLeft : a.regs left = x.mem (x.regs rowSource + 1) := rfl
  have hRight : a.regs right = x.mem (x.regs rowSource + 2) := rfl
  have hOp : a.regs opcode = x.mem (x.regs opSource) := rfl
  have hBArity : b.regs arity = x.mem (x.regs rowSource) :=
    (argument_frame a zero left arity (by decide)).trans hArity
  have hBRight : b.regs right = x.mem (x.regs rowSource + 2) :=
    (argument_frame a zero left right (by decide)).trans hRight
  have hAE : Exec w readRow x a 6 := readRow_exec w x hone ha
  have hBE : ExecWithin w (argument zero left) a b 7 := by
    apply argument_exec
    · intro h
      rw [haFrame zero (by decide), hzero, hArity] at h
      exact (hfit 0 h).1
    · rw [haFrame inputSource (by decide), haFrame inputs (by decide)]
      exact hm
    · intro h
      rw [haFrame zero (by decide), hzero, hArity] at h
      rw [haFrame inputs (by decide), haFrame frontier (by decide), hLeft]
      exact (hfit 0 h).2
  have hCE : ExecWithin w (argument one right) b c 7 := by
    apply argument_exec
    · intro h
      rw [hbFrame one (by decide), hone, hBArity] at h
      rw [hBRight]
      exact (hfit 1 h).1
    · rw [hbFrame inputSource (by decide), hbFrame inputs (by decide)]
      exact hm
    · intro h
      rw [hbFrame one (by decide), hone, hBArity] at h
      rw [hbFrame inputs (by decide), hbFrame frontier (by decide), hBRight]
      exact (hfit 1 h).2
  have hDE : Exec w writeRow c (writeData c) 6 :=
    writeRow_exec w c ((hcFrame one (by decide)).trans hone) (by
      rw [hcFrame rowTarget (by decide)]
      exact hb)
  refine ⟨writeData c, hAE.within.seq (hBE.seq (hCE.seq hDE.within)), ?_, ?_⟩
  · have hl := argument_result a zero left
    rw [haFrame zero (by decide), hzero, hArity, haFrame inputs (by decide),
      haFrame frontier (by decide), haFrame inputSource (by decide), ham, hLeft] at hl
    have hr := argument_result b one right
    rw [hbFrame one (by decide), hone, hBArity, hbFrame inputs (by decide),
      hbFrame frontier (by decide), hbFrame inputSource (by decide), hbm, hBRight,
      hbFrame zero (by decide), hzero] at hr
    have hCLeft := (argument_frame b one right left (by decide)).trans hl
    have hCArity := (argument_frame b one right arity (by decide)).trans hBArity
    have hCOp := (argument_frame b one right opcode (by decide)).trans
      ((argument_frame a zero left opcode (by decide)).trans hOp)
    change c.regs left = _ at hCLeft
    change c.regs right = _ at hr
    change c.regs arity = _ at hCArity
    change c.regs opcode = _ at hCOp
    simp only [writeData, Data.set_mem, Data.write_mem, emitMemory, hcm, hCLeft, hCArity, hCOp,
      hr, hcFrame rowTarget (by decide), hcFrame opTarget (by decide)]
  · intro i hi
    have hne : i ≠ pointer := fun he => by rw [he] at hi; contradiction
    simp only [writeData, Data.set_regs, Data.write_regs, Function.update_of_ne hne]
    exact hcFrame i hi

/-- Locations and dimensions of a normalized gate block and its native continuation. -/
structure Layout where
  /-- Base of the immutable three-column row template. -/
  sourceRows : ℕ
  /-- Base of the output three-column gate rows. -/
  targetRows : ℕ
  /-- Base of the immutable operation template. -/
  sourceOps : ℕ
  /-- Base of the output operation words. -/
  targetOps : ℕ
  /-- Base of the local input substitution table. -/
  feed : ℕ
  /-- Number of local inputs. -/
  inputs : ℕ
  /-- The number assigned to this block's first gate. -/
  frontier : ℕ
  /-- Number of gate rows to emit. -/
  gates : ℕ

/-- The source tapes and feed precede both disjoint output tapes. -/
structure Separated (L : Layout) : Prop where
  /-- The input row template ends before any output is written. -/
  rows : L.sourceRows + 3 * L.gates ≤ L.targetRows
  /-- The input opcode template ends before any output is written. -/
  ops : L.sourceOps + L.gates ≤ L.targetRows
  /-- The input substitution table ends before any output is written. -/
  feed : L.feed + L.inputs ≤ L.targetRows
  /-- The row and operation output ranges are disjoint. -/
  targets : L.targetRows + 3 * L.gates ≤ L.targetOps

/-- The relocated normalized gate row uses zero for each unused operand column. -/
def outputRow (L : Layout) (mem : ℕ → ℕ) (i : ℕ) : Fin 3 → ℕ :=
  let a := L.sourceRows + 3 * i
  let ar := mem a
  let remap := wire L.inputs L.frontier (fun j => mem (L.feed + j))
  ![ar, if 0 < ar then remap (mem (a + 1)) else 0,
    if 1 < ar then remap (mem (a + 2)) else 0]

private def advance : Code .exact 17 :=
  .seq (.op (.exactBin .add rowSource rowSource three)) <|
  .seq (.op (.exactBin .add rowTarget rowTarget three)) <|
  .seq (.op (.exactBin .add opSource opSource one)) <|
  .seq (.op (.exactBin .add opTarget opTarget one)) (.op (.exactBin .sub remain remain one))

/-- Native descriptor emission scans each local row once and writes global row and opcode tapes. -/
def code : Code .exact 17 :=
  .loop (.lt zero remain) (.seq emit advance)

private def cursor (L : Layout) (i : ℕ) : Fin 11 → ℕ :=
  ![L.sourceRows + 3 * i, L.targetRows + 3 * i, L.sourceOps + i, L.targetOps + i,
    L.feed, L.inputs, L.frontier, L.gates - i, 0, 1, 3]

private abbrev control : Fin 11 → Fin 17 := Fin.castAdd 6

/-- A block initially points to the starts of the input and output tapes. -/
def initial (L : Layout) (mem : ℕ → ℕ) : Data 17 :=
  ⟨Fin.append (cursor L 0) (fun _ : Fin 6 => 0), mem⟩

private def At (L : Layout) (i : ℕ) (x : Data 17) : Prop := x.regs ∘ control = cursor L i

private theorem cursor_at {L : Layout} {i : ℕ} {x : Data 17} (h : At L i x) (j : Fin 11) :
    x.regs (control j) = cursor L i j := congrFun h j

private theorem advance_exec (w : ℕ) (L : Layout) (i : ℕ) (x : Data 17) (hx : At L i x)
    (hi : i < L.gates) (hsep : Separated L) (hfit : Fits w (L.targetOps + L.gates)) :
    ∃ y, Exec w advance x y 5 ∧ At L (i + 1) y ∧ y.mem = x.mem := by
  have hr : x.regs rowSource = L.sourceRows + 3 * i := cursor_at hx 0
  have ht : x.regs rowTarget = L.targetRows + 3 * i := cursor_at hx 1
  have ho : x.regs opSource = L.sourceOps + i := cursor_at hx 2
  have hp : x.regs opTarget = L.targetOps + i := cursor_at hx 3
  have hc : x.regs remain = L.gates - i := cursor_at hx 7
  have h1 : x.regs one = 1 := cursor_at hx 9
  have h3 : x.regs three = 3 := cursor_at hx 10
  have hrows := hsep.rows
  have hops := hsep.ops
  have htargets := hsep.targets
  have hf₀ : Fits w (L.sourceRows + 3 * i + 3) := hfit.of_le (by omega)
  have hf₁ : Fits w (L.targetRows + 3 * i + 3) := hfit.of_le (by omega)
  have hf₂ : Fits w (L.sourceOps + i + 1) := hfit.of_le (by omega)
  have hf₃ : Fits w (L.targetOps + i + 1) := hfit.of_le (by omega)
  have hf₄ : Fits w (L.gates - i - 1) := hfit.of_le (by omega)
  have hpos : 1 ≤ L.gates - i := by omega
  let y := ((((x.set rowSource (L.sourceRows + 3 * i + 3)).set rowTarget
    (L.targetRows + 3 * i + 3)).set opSource (L.sourceOps + i + 1)).set opTarget
      (L.targetOps + i + 1)).set remain (L.gates - i - 1)
  refine ⟨y, WP.Exact.exec ?_, ?_, rfl⟩
  · wram_exec [advance, hr, ht, ho, hp, hc, h1, h3, hf₀, hf₁, hf₂, hf₃, hf₄, hpos]
    rfl
  · funext j
    have h := cursor_at hx j
    fin_cases j <;>
      simp [y, Function.comp_apply, cursor, control, Data.set, Function.update, Fin.ext_iff]
        at h ⊢ <;> omega

private theorem emit_at (w : ℕ) (L : Layout) (i : ℕ) (x : Data 17) (hx : At L i x)
    (hi : i < L.gates) (hsep : Separated L) (hfit : Fits w (L.targetOps + L.gates))
    (hargs : ∀ j : Fin 2, j.val < x.mem (L.sourceRows + 3 * i) →
      let a := x.mem (L.sourceRows + 3 * i + (j.val + 1))
      Fits w a ∧ (L.inputs ≤ a → Fits w (L.frontier + (a - L.inputs)))) :
    ∃ y, ExecWithin w (.seq emit advance) x y 31 ∧ At L (i + 1) y ∧
      (∀ j : Fin 3, y.mem (L.targetRows + 3 * i + j.val) = outputRow L x.mem i j) ∧
      y.mem (L.targetOps + i) = x.mem (L.sourceOps + i) ∧
      ∀ a, (a < L.targetRows + 3 * i ∨ L.targetRows + 3 * i + 3 ≤ a) →
        a ≠ L.targetOps + i → y.mem a = x.mem a := by
  have hr : x.regs rowSource = L.sourceRows + 3 * i := cursor_at hx 0
  have ht : x.regs rowTarget = L.targetRows + 3 * i := cursor_at hx 1
  have ho : x.regs opSource = L.sourceOps + i := cursor_at hx 2
  have hp : x.regs opTarget = L.targetOps + i := cursor_at hx 3
  have hfeed : x.regs inputSource = L.feed := cursor_at hx 4
  have hinput : x.regs inputs = L.inputs := cursor_at hx 5
  have hfrontier : x.regs frontier = L.frontier := cursor_at hx 6
  have hrows := hsep.rows
  have htargets := hsep.targets
  have he (a : ℕ) (ha : a ≤ L.targetOps + L.gates) := hfit.of_le ha
  obtain ⟨z, hz, hzmem, hzreg⟩ := emit_exec w x (cursor_at hx 8) (cursor_at hx 9)
    (by rw [hr]; apply he; omega) (by rw [ht]; apply he; omega)
    (by rw [hfeed, hinput]; apply he; have := hsep.feed; omega)
    (by simpa only [FitsArguments, hr, hinput, hfrontier] using hargs)
  have hzAt : At L i z := by
    funext j
    exact (hzreg (control j) j.isLt).trans (cursor_at hx j)
  obtain ⟨y, hrun, hyAt, hmem⟩ := advance_exec w L i z hzAt hi hsep hfit
  refine ⟨y, hz.seq hrun.within, hyAt, ?_, ?_, ?_⟩
  · intro j
    have heq : L.targetRows + 3 * i + j.val ≠ L.targetOps + i := by
      have := j.isLt
      omega
    rw [hmem, hzmem]
    simp only [emitMemory, hp, Function.update_of_ne heq, hr, ht, hfeed, hinput, hfrontier]
    fin_cases j <;> simp [Function.update, outputRow]
  · rw [hmem, hzmem]
    simp only [emitMemory, hp, ho, Function.update_self]
  · intro a ha hb
    have h₀ : a ≠ L.targetRows + 3 * i := by omega
    have h₁ : a ≠ L.targetRows + 3 * i + 1 := by omega
    have h₂ : a ≠ L.targetRows + 3 * i + 2 := by omega
    rw [hmem, hzmem]
    simp only [emitMemory, ht, hp, Function.update_of_ne h₀, Function.update_of_ne h₁,
      Function.update_of_ne h₂, Function.update_of_ne hb]

/-- Every used local operand and its possible relocated gate number fit the native word. -/
def ArgumentsFit (w : ℕ) (L : Layout) (mem : ℕ → ℕ) : Prop :=
  ∀ i < L.gates, ∀ j : Fin 2, j.val < mem (L.sourceRows + 3 * i) →
    let a := mem (L.sourceRows + 3 * i + (j.val + 1))
    Fits w a ∧ (L.inputs ≤ a → Fits w (L.frontier + (a - L.inputs)))

private theorem outputRow_frame (L : Layout) (x m : ℕ → ℕ) (i : ℕ) (hi : i < L.gates)
    (hs : Separated L) (h : ∀ a < L.targetRows, x a = m a) :
    outputRow L x i = outputRow L m i := by
  have hr := hs.rows
  have hf := hs.feed
  have h₀ := h (L.sourceRows + 3 * i) (by omega)
  have h₁ := h (L.sourceRows + 3 * i + 1) (by omega)
  have h₂ := h (L.sourceRows + 3 * i + 2) (by omega)
  have he (a : ℕ) :
      wire L.inputs L.frontier (fun j => x (L.feed + j)) a =
        wire L.inputs L.frontier (fun j => m (L.feed + j)) a := by
    by_cases ha : a < L.inputs
    · simpa only [wire, ite_eq_left ha] using h (L.feed + a) (by omega)
    · simp only [wire, ite_eq_right ha]
  simp only [outputRow, h₀, h₁, h₂, he]

/-- The fixed native block instantiator emits both normalized gate tapes in one pass.
The feed is read only and all cells outside the stated output ranges are preserved. -/
theorem code_exec (w : ℕ) (L : Layout) (mem : ℕ → ℕ)
    (hs : Separated L) (hf : Fits w (L.targetOps + L.gates))
    (hg : ArgumentsFit w L mem) :
    ∃ y, ExecWithin w code (initial L mem) y (33 * L.gates + 2) ∧
      (∀ i < L.gates, ∀ j : Fin 3,
        y.mem (L.targetRows + 3 * i + j.val) = outputRow L mem i j) ∧
      (∀ i < L.gates, y.mem (L.targetOps + i) = mem (L.sourceOps + i)) ∧
      ∀ a, (a < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ a) →
        (a < L.targetOps ∨ L.targetOps + L.gates ≤ a) → y.mem a = mem a := by
  have hr := hs.rows
  have ho := hs.ops
  have hd := hs.targets
  have loop (k i : ℕ) (x : Data 17) (hcount : i + k = L.gates) (hx : At L i x)
      (hm : ∀ a < L.targetRows, x.mem a = mem a) :
      ∃ y, ExecWithin w code x y (33 * k + 2) ∧
        (∀ j < L.gates, i ≤ j → ∀ f : Fin 3,
          y.mem (L.targetRows + 3 * j + f.val) = outputRow L mem j f) ∧
        (∀ j < L.gates, i ≤ j → y.mem (L.targetOps + j) = mem (L.sourceOps + j)) ∧
        ∀ a, (a < L.targetRows + 3 * i ∨ L.targetRows + 3 * L.gates ≤ a) →
          (a < L.targetOps + i ∨ L.targetOps + L.gates ≤ a) → y.mem a = x.mem a := by
    induction k generalizing i x with
    | zero =>
      have hz : x.regs zero = 0 := cursor_at hx 8
      have hrem : x.regs remain = 0 := by
        have h := cursor_at hx 7
        change x.regs remain = L.gates - i at h
        omega
      refine ⟨x, ?_, fun _ h₁ h₂ _ => by omega, fun _ h₁ h₂ => by omega,
        fun _ _ _ => rfl⟩
      exact (Exec.loop_exit (c := .lt zero remain) (by simp [Cond.Holds, hz, hrem])).within
    | succ k ih =>
      have hi : i < L.gates := by omega
      obtain ⟨a, ha, hAt, hrows, hops, hframe⟩ := emit_at w L i x hx hi hs hf (by
        intro j hj
        have hpos := j.isLt
        rw [hm (L.sourceRows + 3 * i) (by omega)] at hj
        simpa only [hm (L.sourceRows + 3 * i + (j.val + 1)) (by omega)] using hg i hi j hj)
      have hm' (q : ℕ) (hq : q < L.targetRows) : a.mem q = mem q :=
        (hframe q (Or.inl (by omega)) (by omega)).trans (hm q hq)
      obtain ⟨y, hy, hyrows, hyops, hyframe⟩ := ih (i + 1) a (by omega) hAt hm'
      have hz : x.regs zero = 0 := cursor_at hx 8
      have hremain : x.regs remain = L.gates - i := cursor_at hx 7
      have hguard : (Cond.lt zero remain).Holds x := by
        simp only [Cond.Holds, hz, hremain]
        omega
      refine ⟨y, ?_, ?_, ?_, ?_⟩
      · exact (ExecWithin.loop_iter hguard ha hy).mono (by omega)
      · intro j hj hji f
        obtain rfl | hlt := eq_or_lt_of_le hji
        · have hf' := f.isLt
          rw [hyframe _ (Or.inl (by omega)) (Or.inl (by omega)), hrows,
            outputRow_frame L x.mem mem i hi hs hm]
        · exact hyrows j hj hlt f
      · intro j hj hji
        obtain rfl | hlt := eq_or_lt_of_le hji
        · rw [hyframe _ (Or.inr (by omega)) (Or.inl (by omega)), hops]
          exact hm _ (by omega)
        · exact hyops j hj hlt
      · intro q hrow hop
        rw [hyframe q (hrow.imp_left (by omega)) (hop.imp_left (by omega))]
        exact hframe q (hrow.imp_right (by omega)) (by rcases hop with h | h <;> omega)
  have hinit : At L 0 (initial L mem) := by
    funext j
    change Fin.append (cursor L 0) (fun _ : Fin 6 => 0) (Fin.castAdd 6 j) = _
    exact Fin.append_left _ _ _
  have hmem : (initial L mem).mem = mem := rfl
  obtain ⟨y, hy, hrow, hop, hm⟩ :=
    loop L.gates 0 (initial L mem) (by omega) hinit (fun _ _ => rfl)
  exact ⟨y, hy, fun i hi => hrow i hi (Nat.zero_le _), fun i hi => hop i hi (Nat.zero_le _),
    by simpa only [hmem, Nat.mul_zero, Nat.add_zero] using hm⟩

private theorem gate_column {n o : ℕ} (c : Circuit signature n o) (i : Fin c.size)
    (j : Fin 3) :
    (graphDescription c.code).1[3 * i.val + j.val]? =
      (paddedGate (c.program.lines i).code)[j.val]? := by
  have h := description_row c (Fin.castAdd o i) j.val j.isLt
  simpa only [Fin.val_castAdd, typedRow, Fin.addCases_left] using h

private theorem gate_data {n o : ℕ} (c : Circuit signature n o)
    (i : ℕ) (hi : i < c.size) : c.code.1[i]? = some (c.program.lines ⟨i, hi⟩).code := by
  simp only [Circuit.code, Program.code_eq_ofFn_lines, List.getElem?_ofFn, hi, dite_true]

private theorem gate_source {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (mem : ℕ → ℕ) (h : DescriptionImage c L.sourceRows L.sourceOps mem)
    (i : Fin c.size) (j : Fin 3) :
    mem (L.sourceRows + 3 * i.val + j.val) =
      (paddedGate (c.program.lines i).code)[j.val]?.getD 0 := by
  rw [Nat.add_assoc, h.rows _ (by
    rw [(graphDescription_lengths c).1]
    have := i.isLt
    have := j.isLt
    omega), gate_column c i j]

private theorem getD_mem {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_mem]

private theorem argument_source_fit {n o : ℕ} (c : Circuit signature n o) (w : ℕ)
    (L : Layout) (mem : ℕ → ℕ) (h : DescriptionImage c L.sourceRows L.sourceOps mem)
    (hn : L.inputs = n) (hs : L.gates = c.size) (hlocal : Fits w (n + c.size))
    (hglobal : Fits w (L.frontier + c.size)) : ArgumentsFit w L mem := by
  intro i hi j hj
  let k : Fin c.size := ⟨i, by rwa [hs] at hi⟩
  let line := c.program.lines k
  let arg := line.code.2
  let p : Fin 3 := ⟨j.val + 1, by have := j.isLt; omega⟩
  have ha : mem (L.sourceRows + 3 * i) = arg.length := gate_source c L mem h k 0
  have hj' : j.val < arg.length := by simpa only [ha] using hj
  have hp : mem (L.sourceRows + 3 * i + (j.val + 1)) = arg.getD j.val 0 := by
    have he := gate_source c L mem h k p
    fin_cases j <;> exact he
  have hlt : arg.getD j.val 0 < n + c.size := by
    have he : ∀ a ∈ line.code.2, a < n + c.size := by
      intro a ha
      rw [Line.code, List.mem_ofFn] at ha
      obtain ⟨b, rfl⟩ := ha
      exact Wire.toNat_lt _
    exact he _ (getD_mem hj')
  rw [hp]
  exact ⟨hlocal.of_le (by omega), fun h => hglobal.of_le (by omega)⟩

private theorem outputRow_renamed {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (mem : ℕ → ℕ) (h : DescriptionImage c L.sourceRows L.sourceOps mem)
    (i : Fin c.size) (ren : ℕ → ℕ)
    (hwire : wire L.inputs L.frontier (fun j => mem (L.feed + j)) = ren) (j : Fin 3) :
    let g := (c.program.lines i).code
    outputRow L mem i.val j = (paddedGate (g.1, g.2.map ren))[j.val]?.getD 0 := by
  intro g
  have h₀ := gate_source c L mem h i 0
  have h₁ := gate_source c L mem h i 1
  have h₂ := gate_source c L mem h i 2
  change mem (L.sourceRows + 3 * i.val) = g.2.length at h₀
  change mem (L.sourceRows + 3 * i.val + 1) = g.2.getD 0 0 at h₁
  change mem (L.sourceRows + 3 * i.val + 2) = g.2.getD 1 0 at h₂
  dsimp only [outputRow]
  rw [h₀, h₁, h₂, hwire]
  generalize g.2 = args
  rcases args with _ | ⟨a, _ | ⟨b, args⟩⟩ <;> fin_cases j <;> simp [paddedGate]

/-- Emit the exact additional normalized gate rows of the actual circuit composition.
The feed holds the preceding circuit's output indices. Gates from the preceding
circuit and the designated output rows can be placed outside this block's two tapes. -/
theorem code_exec_comp_suffix {n m o : ℕ} (w : ℕ)
    (before : Circuit signature n m) (block : Circuit signature m o)
    (L : Layout) (mem : ℕ → ℕ)
    (himage : DescriptionImage block L.sourceRows L.sourceOps mem)
    (hn : L.inputs = m) (hg : L.gates = block.size) (hfront : L.frontier = n + before.size)
    (hfeed : ∀ j : Fin m, mem (L.feed + j.val) = (before.outputs j).toNat)
    (hsep : Separated L) (haddr : Fits w (L.targetOps + L.gates))
    (hlocal : Fits w (m + block.size)) (hresult : Fits w (n + before.size + block.size)) :
    ∃ y, ExecWithin w code (initial L mem) y (33 * block.size + 2) ∧
      (∀ (i : Fin block.size) (j : Fin 3),
        y.mem (L.targetRows + 3 * i.val + j.val) =
          (graphDescription (block.comp before).code).1[
            3 * (before.size + i.val) + j.val]?.getD 0) ∧
      (∀ i : Fin block.size, y.mem (L.targetOps + i.val) =
        (graphDescription (block.comp before).code).2[before.size + i.val]?.getD 0) ∧
      ∀ a, (a < L.targetRows ∨ L.targetRows + 3 * L.gates ≤ a) →
        (a < L.targetOps ∨ L.targetOps + L.gates ≤ a) → y.mem a = mem a := by
  have hwire : wire L.inputs L.frontier (fun j => mem (L.feed + j)) =
      Circuit.compCodeWire n before.code := by
    funext j
    rw [hn, hfront, Circuit.compCodeWire_code]
    by_cases hi : j < m
    · rw [wire, ite_eq_left hi, Program.appendWireCode, dite_eq_left hi]
      exact hfeed ⟨j, hi⟩
    · simp [wire, Program.appendWireCode, hi]
  have hc : ∀ i : Fin block.size,
      let t : Fin (block.comp before).size := ⟨before.size + i.val, by
        rw [Circuit.size_comp]; omega⟩
      let g := (block.program.lines i).code
      ((block.comp before).program.lines t).code =
        (g.1, g.2.map (Circuit.compCodeWire n before.code)) := by
    intro i t g
    have hi := i.isLt
    have hl : before.code.1.length = before.size := Program.length_code before.program
    have hr : block.code.1[i.val]? = some g := gate_data block _ hi
    have hh := gate_data (block.comp before) t.val t.isLt
    rw [Circuit.code_comp, Circuit.compCode] at hh
    change (before.code.1 ++ block.code.1.map _)[before.size + i.val]? = _ at hh
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
      List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hh
    exact hh.symm
  obtain ⟨y, hrun, hrow, hop, hmem⟩ := code_exec w L mem hsep haddr
    (argument_source_fit block w L mem himage hn hg hlocal (by simpa only [hfront] using hresult))
  refine ⟨y, by simpa only [hg] using hrun, ?_, ?_, hmem⟩
  · intro i j
    let t : Fin (block.comp before).size := ⟨before.size + i.val, by
      rw [Circuit.size_comp]
      have := i.isLt
      omega⟩
    rw [hrow _ (by rw [hg]; exact i.isLt) j]
    have h := gate_column (block.comp before) t j
    have hci := hc i
    dsimp only at hci
    rw [hci] at h
    rw [show t.val = before.size + i.val from rfl] at h
    rw [h]
    exact outputRow_renamed block L mem himage i _ hwire j
  · intro i
    let t : Fin (block.comp before).size := ⟨before.size + i.val, by
      rw [Circuit.size_comp]
      have := i.isLt
      omega⟩
    rw [hop _ (by rw [hg]; exact i.isLt), himage.opcodes _ i.isLt]
    have h := graphDescription_opcode (block.comp before) t
    rw [show t.val = before.size + i.val from rfl] at h
    rw [h, graphDescription_opcode block i]
    have he := congrArg Prod.fst (hc i)
    simpa only [Line.code_fst, Option.getD_some] using
      congrArg (fun op => (Jobs.CheckerPins.Kind.gate op).tag) he.symm

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalAction
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native writeback arithmetic

The private verifier computes the word and overflow flag of the public arithmetic
datapath. It runs the exact instruction on wider verifier words, guarding undefined
operations and capping the left shift to preserve the public fault test. These
register-only operations leave the predecessor and terminal bit buffers unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic

open PublicControl Circuits Circuits.Boolean

private abbrev tag : Fin 24 := 0
private abbrev literal : Fin 24 := 1
private abbrev left : Fin 24 := 2
private abbrev right : Fin 24 := 3
private abbrev width : Fin 24 := 4
private abbrev top : Fin 24 := 5
private abbrev zero : Fin 24 := 6
private abbrev one : Fin 24 := 7
private abbrev two : Fin 24 := 8
private abbrev three : Fin 24 := 9
private abbrev four : Fin 24 := 10
private abbrev five : Fin 24 := 11
private abbrev six : Fin 24 := 12
private abbrev seven : Fin 24 := 13
private abbrev eight : Fin 24 := 14
private abbrev nine : Fin 24 := 15
private abbrev ten : Fin 24 := 16
private abbrev eleven : Fin 24 := 17
private abbrev twelve : Fin 24 := 18
private abbrev thirteen : Fin 24 := 19
private abbrev shift : Fin 24 := 20
private abbrev raw : Fin 24 := 21

/-- Low public word bits of the arithmetic output. -/
abbrev value : Fin 24 := 22

/-- Whether the raw arithmetic result overflows the public width. -/
abbrev fault : Fin 24 := 23

private def poison : Code .exact 24 := .op (.copy raw top)
private def alu (o : BinOp) : Code .exact 24 := .op (.exactBin o raw left right)
private def shifted : Code .exact 24 :=
  .seq (.branch (.lt right width) (.op (.copy shift right)) (.op (.copy shift width)))
    (.op (.exactBin .shiftLeft raw left shift))

private def high : Code .exact 24 :=
  .branch (.eq tag nine) (alu .and) <|
  .branch (.eq tag ten) (alu .or) <|
  .branch (.eq tag eleven) (alu .xor) <|
  .branch (.eq tag twelve) shifted <|
  .branch (.eq tag thirteen) (alu .shiftRight) poison

private def low : Code .exact 24 :=
  .branch (.eq tag one) (.op (.copy raw literal)) <|
  .branch (.eq tag two) (.op (.copy raw left)) <|
  .branch (.eq tag three) (.op (.copy raw width)) <|
  .branch (.eq tag four) (alu .add) <|
  .branch (.eq tag five) (.branch (.lt left right) poison (alu .sub)) <|
  .branch (.eq tag six) (alu .mul) <|
  .branch (.eq tag seven) (.branch (.eq right zero) poison (alu .div)) <|
  .branch (.eq tag eight) (.branch (.eq right zero) poison (alu .mod)) poison

private def evaluate : Code .exact 24 := .branch (.lt tag nine) low high

private def reduce : Code .exact 24 :=
  .seq (.branch (.lt raw top) (.op (.const fault 0)) (.op (.const fault 1)))
    (.op (.exactBin .mod value raw top))

/-- A fixed native arithmetic datapath, including the separate overflow output. -/
def code : Code .exact 24 := .seq evaluate reduce

/-- Geometry for the simulated word and the two selected, truncated register values. -/
@[expose] def initial (w : ℕ) (opcode : ℕ) (imm a b : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨![opcode, imm, a, b, w, 2 ^ w, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0],
    mem⟩

/-- Output registers and shift scratch can have any previous values. -/
@[expose] def Ready (w : ℕ) (opcode : ℕ) (imm a b : ℕ) (x : Data 24) : Prop :=
  ∀ j : Fin 24, j.val < 20 → x.regs j = (initial w opcode imm a b x.mem).regs j

/-- The verifier has room for two public words and the width and opcode constants. -/
@[expose] def budget (w : ℕ) : ℕ := (2 ^ w) * (2 ^ w) + 2 * (2 ^ w) + w + 32

private theorem low_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (hTag : opcode < 9)
    (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m low x y 20 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  unfold Ready at H
  change a < 2 ^ w at ha
  change b < 2 ^ w at hb
  have hm (n : ℕ) (h : n ≤ 2 ^ w) : Fits m n := wide.of_le (by unfold budget; omega)
  have hAdd : Fits m (a + b) := wide.of_le (by unfold budget; omega)
  have hMul : Fits m (a * b) := wide.of_le
    ((Nat.mul_le_mul ha.le hb.le).trans (by unfold budget; omega))
  have hSub : Fits m (a - b) := hm _ ((Nat.sub_le ..).trans ha.le)
  have hDiv : Fits m (a / b) := hm _ ((Nat.div_le_self ..).trans ha.le)
  have hMod : Fits m (a % b) := hm _ ((Nat.mod_le ..).trans ha.le)
  have nt (n : ℕ) (hn : 9 ≤ n) : opcode ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [low, alu, poison, H, initial,
    Matrix.cons_val, hAdd, hMul, hSub, hDiv, hMod, tag, literal, left, right, width, top,
    zero, one, two, three, four, five, six, seven, eight]
  all_goals
    wram_simp
    clear H hm
    simp_all [ExactArithmetic.result]

private theorem high_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (hTag : 9 ≤ opcode)
    (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m high x y 15 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  unfold Ready at H
  change a < 2 ^ w at ha
  change b < 2 ^ w at hb
  have hm (n : ℕ) (h : n ≤ 2 ^ w) : Fits m n := wide.of_le (by unfold budget; omega)
  have hAnd := hm _ (Nat.and_lt_two_pow a hb).le
  have hOr := hm _ (Nat.or_lt_two_pow ha hb).le
  have hXor := hm _ (Nat.xor_lt_two_pow ha hb).le
  have hRight : Fits m (a >>> b) := hm _ (by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self ..).trans ha.le)
  have hLeft (i : ℕ) (hi : i ≤ w) : Fits m (a <<< i) := wide.of_le (by
    rw [Nat.shiftLeft_eq]
    refine (Nat.mul_le_mul ha.le (Nat.pow_le_pow_right (by decide) hi)).trans ?_
    unfold budget
    omega)
  have nt (n : ℕ) (hn : n < 9) : opcode ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [high, alu, poison, shifted, H, initial,
    Matrix.cons_val, hAnd, hOr, hXor, hRight, hLeft, tag, left, right, width, top, nine, ten,
    eleven, twelve, thirteen]
  all_goals
    wram_simp
    clear H hm
    simp_all [ExactArithmetic.result, Nat.shiftLeft_eq, Nat.min_def]

private theorem eval_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m evaluate x y 22 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  have rt : x.regs tag = opcode := H tag (by decide)
  have r9 : x.regs nine = 9 := H nine (by decide)
  by_cases ht : opcode < 9
  · obtain ⟨y, hy, hm, hv⟩ := low_exec opcode x H ht ha hb wide
    have ht' : (Cond.lt tag nine).Holds x := by simpa only [Cond.Holds, rt, r9] using ht
    have run : ExecWithin m evaluate x y 21 := ExecWithin.branch_pos ht' hy
    exact ⟨y, run.mono (by decide), hm, hv⟩
  · obtain ⟨y, hy, hm, hv⟩ := high_exec opcode x H (Nat.le_of_not_gt ht) ha hb wide
    have ht' : ¬ (Cond.lt tag nine).Holds x := by simpa only [Cond.Holds, rt, r9] using ht
    have run : ExecWithin m evaluate x y 17 := ExecWithin.branch_neg ht' hy
    exact ⟨y, run.mono (by decide), hm, hv⟩

/-- The native writeback returns the same low bits and overflow test used in the
public arithmetic circuit, including an undefined operation's canonical fault. -/
theorem exec_from {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    let n := ExactArithmetic.result w opcode imm a b
    ∃ y, ExecWithin m code x y 26 ∧ y.mem = x.mem ∧
      y.regs value = n % 2 ^ w ∧ y.regs fault = (decide (2 ^ w ≤ n)).toNat := by
  intro n
  obtain ⟨t, ht, htm, hraw⟩ := eval_exec opcode x H ha hb wide
  change t.regs raw = n at hraw
  have hTop : t.regs top = 2 ^ w := (ht.regs_eq (by decide)).trans (H top (by decide))
  have hp := Nat.two_pow_pos w
  have wf : Fits m (n % 2 ^ w) := wide.of_le (by
    have := Nat.mod_lt n hp
    unfold budget
    omega)
  have w1 : Fits m 1 := wide.of_le (by unfold budget; omega)
  have run : ∃ y, ExecWithin m reduce t y 4 ∧ y.mem = t.mem ∧
      y.regs value = n % 2 ^ w ∧ y.regs fault = (decide (2 ^ w ≤ n)).toNat := by
    apply WP.exists_execWithin
    by_cases h : n < 2 ^ w
    · have hn : ¬ 2 ^ w ≤ n := by omega
      wram_exec [reduce, hTop, hraw, h, wf, hp, fits_zero m]
      wram_simp [hn, decide_false, Bool.toNat_false]
    · have hn : 2 ^ w ≤ n := by omega
      wram_exec [reduce, hTop, hraw, h, wf, hp, w1]
      wram_simp [hn, decide_true, Bool.toNat_true]
  obtain ⟨y, hy, hym, hv, hf⟩ := run
  exact ⟨y, ht.seq hy, hym.trans htm, hv, hf⟩

/-- Each running arithmetic column either keeps its old truncated word or reads
the native writeback, and the shared fault wire is its overflow comparison. -/
theorem signal_writeback {r w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (s : Registers r) (x : BinaryChoice.Slot w) :
    let f := Action.boundedFields w (fields p[s.pc]?)
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let n := ExactArithmetic.result w f.opcode f.second (register pred f.second)
      (register pred f.third)
    let z := RowAdjacency.signals control alu w p s x
    z.fault = decide (2 ^ w ≤ n) ∧
      ∀ i, z.arithmetic i = if i.val = f.first then n % 2 ^ w else pred.regs i := by
  intro f pred n z
  let rbits := stateBus w s
  obtain ⟨left, mid, right⟩ := Action.boundedFields_fits w (fields p[s.pc]?)
  have hm : regWords rbits = pred.regs := PublicControl.stateBus_value w s
  have hn (i : ℕ) : ExactArithmetic.readReg r w i (List.ofFn rbits) = register pred i := by
    rw [PublicControl.readReg_total s.pc rbits i, hm]
  have hw := ExactArithmetic.writeback (alu.correct r w) rbits f left mid right
  simp only [z, RowAdjacency.signals, RowAdjacency.tap,
    Action.decoded_bounded w (fields p[s.pc]?), eval_joint, Fin.append_right]
  simpa only [hn, hm] using hw

namespace Clocked

private abbrev bank : Fin 24 → Fin 25 := Fin.castAdd 1
private abbrev status : Fin 25 := 24

/-- The native low word, cleared during terminal padding. -/
abbrev value : Fin 25 := Fin.castAdd 1 Arithmetic.value

/-- Arithmetic fault flag, cleared during terminal padding. -/
abbrev fault : Fin 25 := Fin.castAdd 1 Arithmetic.fault

private def clear : Code .exact 25 := .seq (.op (.const value 0)) (.op (.const fault 0))

/-- Run writeback only when the predecessor has the running flag. -/
def code : Code .exact 25 := .branch (.eq status (bank zero)) (Arithmetic.code.rename bank) clear

/-- Insert the predecessor flag next to the arithmetic argument bank. -/
@[expose] def initial (w state : ℕ) (opcode : ℕ) (imm a b : ℕ) (mem : ℕ → ℕ) : Data 25 :=
  BucketLaunch.pair (Arithmetic.initial w opcode imm a b mem) (⟨fun _ : Fin 1 => state, mem⟩)

/-- The arithmetic bank starts over the caller's original memory. -/
@[simp] theorem initial_mem (w state : ℕ) (opcode : ℕ) (imm a b : ℕ) (mem : ℕ → ℕ) :
    (initial w state opcode imm a b mem).mem = mem := by
  rw [initial]
  rfl

private theorem idleSignals {r w k : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (row : RowAdjacency.Row r k) (x : BinaryChoice.Slot w)
    (hs : (row .status).val ≠ 0) :
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) x
    z.fault = false ∧ z.current = ⟨0, fun _ => 0⟩ ∧ (∀ i, z.arithmetic i = 0) := by
  dsimp only
  by_cases h1 : (row .status).val = 1
  · rw [RowAdjacency.readRow, h1]
    simp only [RowAdjacency.clockSignals]
    split <;> simp [RowAdjacency.paddingSignals]
  · by_cases h2 : (row .status).val = 2
    · rw [RowAdjacency.readRow, h2]
      simp only [RowAdjacency.clockSignals]
      split <;> simp [RowAdjacency.paddingSignals]
    · have he : (row .status).val = (row .status).val - 3 + 3 := by omega
      have hnone : RowAdjacency.readRow row = none := by
        rw [RowAdjacency.readRow, he]
        rfl
      simp [hnone, RowAdjacency.clockSignals, RowAdjacency.paddingSignals]

/-- The fixed native writeback gives exactly the clock's selected arithmetic
word and overflow, including all canonical terminal signals. -/
theorem exec_tick {m r k w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (mem : ℕ → ℕ) (wide : Fits m (budget w)) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val⟩
    let pred : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    let f := Action.boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    let z := RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot
    ∃ y, ExecWithin m code (initial w (row .status).val f.opcode f.second
          (register pred f.second) (register pred f.third) mem) y 27 ∧
      y.mem = mem ∧ y.regs fault = z.fault.toNat ∧
      (z.current = if (row .status).val = 0 then s else ⟨0, fun _ => 0⟩) ∧
      (∀ i, z.arithmetic i = if (row .status).val = 0 then
        (if i.val = f.first then y.regs value else pred.regs i) else 0) := by
  intro row s pred f slot z
  let x := initial w (row .status).val f.opcode f.second (register pred f.second)
    (register pred f.third) mem
  have hStatus : x.regs status = (row .status).val := rfl
  have hZero : x.regs (bank zero) = 0 := rfl
  by_cases h : (row .status).val = 0
  · have hr := fits_register (w := w) pred (fun _ => Nat.mod_lt _ (Nat.two_pow_pos w))
    let arg := Arithmetic.initial w f.opcode f.second (register pred f.second)
      (register pred f.third) mem
    have hi : bank.Injective := Fin.castAdd_injective _ _
    have hView : x.comap bank = arg := by
      apply Data.ext
      · funext j
        simp only [arg, x, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
      · rfl
    obtain ⟨a, ha, ham, hv, hf⟩ := exec_from f.opcode arg (fun _ _ => rfl)
      (hr f.second) (hr f.third) wide
    let y := a.extend bank x
    have run : ExecWithin m (Arithmetic.code.rename bank) x y 26 := (hView.symm ▸ ha).rename hi
    have hold : (Cond.eq status (bank zero)).Holds x := by
      simpa only [Cond.Holds, hStatus, hZero] using h
    have hrow : RowAdjacency.readRow row = some (.next s) := by
      simp only [RowAdjacency.readRow, h, s]
    have hfault := (Data.extend_regs_of_eq hi a x _ _ rfl).trans hf
    have hvalue := (Data.extend_regs_of_eq hi a x _ _ rfl).trans hv
    have hs : z = RowAdjacency.signals control alu w p s slot := by
      simp only [z, hrow, RowAdjacency.clockSignals]
    have hwrite := signal_writeback control alu p s slot
    refine ⟨y, ExecWithin.branch_pos hold run, ham, ?_, ?_, ?_⟩
    · rw [hs, hwrite.1]
      exact hfault
    · rw [hs, RowAdjacency.signals_current, ite_eq_left h]
    · intro j
      rw [hs, hwrite.2, ite_eq_left h, hvalue]
  · have hold : ¬ (Cond.eq status (bank zero)).Holds x := by
      simpa only [Cond.Holds, hStatus, hZero] using h
    let y := (x.set value 0).set fault 0
    have run : ExecWithin m clear x y 2 :=
      (ExecWithin.const (fits_zero m)).seq (ExecWithin.const (fits_zero m))
    obtain ⟨hf, hc, har⟩ := idleSignals control alu p row slot h
    refine ⟨y, (ExecWithin.branch_neg hold run).mono (by decide), rfl, ?_, ?_, ?_⟩
    · rw [hf]
      wram_simp [y, Bool.toNat_false]
    · rw [ite_eq_right h]
      exact hc
    · intro j
      rw [ite_eq_right h]
      exact har j

end Clocked

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic

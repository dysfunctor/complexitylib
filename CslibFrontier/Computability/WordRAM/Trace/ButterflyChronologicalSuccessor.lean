/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalArithmetic
import all CslibFrontier.Computability.WordRAM.Trace.RowAdjacency
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Exact native successor-column comparison

A fixed private word-RAM bank checks one status, value, or register position
against the chronological datapath. It covers running steps, control and memory
instructions and canonical terminal rows. Comparison uses the same truncated
input words as the public Boolean circuit on every guessed row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Successor

open RowAdjacency Circuits Circuits.Boolean

private abbrev mode : Fin 22 := 0
private abbrev first : Fin 22 := 1
private abbrev second : Fin 22 := 2
private abbrev third : Fin 22 := 3
private abbrev lane : Fin 22 := 4
private abbrev pc : Fin 22 := 5
private abbrev old : Fin 22 := 6
private abbrev alu : Fin 22 := 7
private abbrev fault : Fin 22 := 8
private abbrev guess : Fin 22 := 9
private abbrev arity : Fin 22 := 10
private abbrev zero : Fin 22 := 11
private abbrev one : Fin 22 := 12
private abbrev two : Fin 22 := 13
private abbrev three : Fin 22 := 14
private abbrev four : Fin 22 := 15
private abbrev five : Fin 22 := 16
private abbrev six : Fin 22 := 17
private abbrev seven : Fin 22 := 18
private abbrev thirteen : Fin 22 := 19

/-- One when the selected successor column agrees. -/
abbrev verdict : Fin 22 := 20

private abbrev tmp : Fin 22 := 21

private def select (status : ℕ) (p r : Fin 22) : Code .exact 22 :=
  .branch (.eq lane zero) (.op (.const verdict status))
    (.branch (.eq lane one) (.op (.copy verdict p)) (.op (.copy verdict r)))

private def advance (r : Fin 22) : Code .exact 22 :=
  .seq (.op (.exactBin .add tmp pc one)) (select 0 tmp r)

private def setReg (r : Fin 22) : Code .exact 22 :=
  .branch (.lt first arity)
    (.seq (.op (.exactBin .add tmp first two)) (.branch (.eq lane tmp) (advance r) (advance old)))
    (select 3 zero zero)

private def low : Code .exact 22 :=
  .branch (.eq mode one) (.branch (.eq fault one) (select 2 zero zero) (advance alu)) <|
  .branch (.eq mode two) (select 2 zero zero) <|
  .branch (.eq mode three) (advance old) <|
  .branch (.eq mode four) (select 1 first zero) <|
  .branch (.eq mode five) (select 0 first old) (select 3 zero zero)

private def high : Code .exact 22 :=
  .branch (.eq mode six) (setReg third) <|
  .branch (.eq mode seven) (setReg second) <|
  .branch (.lt mode thirteen) (advance old) (select 3 zero zero)

private def propose : Code .exact 22 := .branch (.lt mode six) low high

private def compare : Code .exact 22 :=
  .branch (.eq verdict guess) (.op (.const verdict 1)) (.op (.const verdict 0))

/-- The program computes the expected word and replaces it by the comparison bit. -/
def code : Code .exact 22 := .seq propose compare

/-- The canonical ten comparison inputs plus immutable control constants. -/
@[expose] def initial (r : ℕ) (v : Fin 10 → ℕ) (mem : ℕ → ℕ) : Data 22 :=
  ⟨fun j => Fin.addCases v ![r, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0] j, mem⟩

/-- All comparison work registers may be dirty; only the inputs and constants are live. -/
@[expose] def Ready (r : ℕ) (v : Fin 10 → ℕ) (x : Data 22) : Prop :=
  ∀ j : Fin 22, j.val < 20 → x.regs j = (initial r v x.mem).regs j

/-- The scalar successor word on the input buses of the comparator. -/
@[expose] def expected (r : ℕ) (v : Fin 10 → ℕ) : ℕ :=
  cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)

private theorem Ready.regs {r : ℕ} {v : Fin 10 → ℕ} {x : Data 22} (h : Ready r v x)
    (j : Fin 22) (hj : j.val < 20) :
    x.regs j = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9,
      r, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0] j := by
  rw [h j hj]
  fin_cases j <;> rfl

private theorem low_exec {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22)
    (H : Ready r v x) (hlt : v 0 < 6) (hp : Fits m (v 5 + 1)) (wide : Fits m 13) :
    ∃ y, ExecWithin m low x y 17 ∧ y.mem = x.mem ∧ y.regs verdict = expected r v := by
  have hf (n : ℕ) (h : n ≤ 13) : Fits m n := wide.of_le h
  have beyond (n : ℕ) (h : 6 ≤ n) : v 0 ≠ n := by omega
  have lowRange : ¬ (8 ≤ v 0 ∧ v 0 ≤ 12) := by omega
  wram_exec (disch := first | decide | fits | omega) [low, advance, select, H.regs,
    Matrix.cons_val, hp, hf, mode, first, lane, pc, old, alu, fault, zero, one, two, three,
    four, five]
  all_goals
    wram_simp
    clear H hf
    simp_all [expected, RowAdjacency.cell, RowAdjacency.pick]

private theorem high_exec {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22)
    (H : Ready r v x) (hle : 6 ≤ v 0) (hp : Fits m (v 5 + 1))
    (room : Fits m (r + 2)) (wide : Fits m 13) :
    ∃ y, ExecWithin m high x y 19 ∧ y.mem = x.mem ∧ y.regs verdict = expected r v := by
  have hf (n : ℕ) (h : n ≤ 13) : Fits m n := wide.of_le h
  have hAdd (ha : v 1 < r) : Fits m (v 1 + 2) := room.of_le (by omega)
  have below (n : ℕ) (h : n < 6) : v 0 ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [high, setReg, advance, select, H.regs,
    Matrix.cons_val, hp, hf, hAdd, mode, first, second, third, lane, pc, old, arity,
    zero, one, two, six, seven, thirteen]
  all_goals
    wram_simp
    clear H hf hAdd
    simp_all [expected, RowAdjacency.cell, RowAdjacency.pick]
  all_goals omega

/-- The native verdict is exactly the scalar successor comparison. -/
theorem exec_from {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22) (H : Ready r v x)
    (hp : Fits m (v 5 + 1)) (room : Fits m (r + 2)) (wide : Fits m 13) :
    ∃ y, ExecWithin m code x y 24 ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ expected r v = v 9) := by
  have hm : x.regs mode = v 0 := H mode (by decide)
  have h6 : x.regs six = 6 := H six (by decide)
  have choose : ∃ y, ExecWithin m propose x y 21 ∧ y.mem = x.mem ∧
      y.regs verdict = expected r v := by
    by_cases h : v 0 < 6
    · obtain ⟨y, hy, hmem, hw⟩ := low_exec v x H h hp wide
      have hx : (Cond.lt mode six).Holds x := by simpa only [Cond.Holds, hm, h6] using h
      have run : ExecWithin m propose x y 18 := ExecWithin.branch_pos hx hy
      exact ⟨y, run.mono (by decide), hmem, hw⟩
    · obtain ⟨y, hy, hmem, hw⟩ := high_exec v x H (Nat.le_of_not_gt h) hp room wide
      have hx : ¬ (Cond.lt mode six).Holds x := by simpa only [Cond.Holds, hm, h6] using h
      exact ⟨y, ExecWithin.branch_neg hx hy, hmem, hw⟩
  obtain ⟨a, ha, ham, hav⟩ := choose
  have hg : a.regs guess = v 9 := (ha.regs_eq (by decide)).trans (H guess (by decide))
  let good := decide (expected r v = v 9)
  let y := a.set verdict good.toNat
  have hOne := wide.of_le (by decide : 1 ≤ 13)
  have run : ExecWithin m compare a y 3 := by
    apply WP.execWithin
    by_cases h : expected r v = v 9
    · wram_exec [compare, hg, hav, h, hOne]
      wram_simp [y, good, h, decide_true, Bool.toNat_true]
    · wram_exec [compare, hg, hav, h, fits_zero m]
      wram_simp [y, good, h, decide_false, Bool.toNat_false]
  refine ⟨y, ha.seq run, ham, Bool.toNat_le _, ?_⟩
  simp only [y, Data.set_regs, Function.update_self, good, Bool.toNat_eq_one, decide_eq_true_eq]

/-- On the same truncated ten words as the Boolean comparator, the native
verdict equals the comparator output on any guessed column. -/
theorem exec_column {m r k : ℕ} (f : RowAdjacency.Family) (z : Signals r)
    (c : Column r) (claimed : Fin (2 ^ k)) (mem : ℕ → ℕ)
    (hk : Fits m (2 ^ k)) (room : Fits m (r + 2)) (wide : Fits m 13) :
    let row := input z.action z.current z.arithmetic z.fault c claimed.val
    let v := fun i => row i % 2 ^ k
    ∃ y, ExecWithin m code (initial r v mem) y 24 ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation (encode k row) 0 = true) := by
  intro row v
  have fit (i : Fin 10) : Fits k (v i) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have same : encode k row = encode k v := by
    unfold encode
    congr 1
    funext i
    simp only [word, v]
    congr 1
    apply Fin.ext
    simp only [Fin.val_ofNat, Nat.mod_mod]
  have hp : Fits m (v 5 + 1) := hk.of_le (fit 5)
  obtain ⟨y, hy, hyMem, hyBit, hyVal⟩ :=
    exec_from v (initial r v mem) (fun _ _ => rfl) hp room wide
  refine ⟨y, hy, hyMem, hyBit, hyVal.trans ?_⟩
  rw [same, f.check_iff r k v fit]
  rfl

namespace FromRow

open Layers Clock

private abbrev reader : Fin 8 → Fin 30 := Fin.castAdd 22
private abbrev validate : Fin 22 → Fin 30 := Fin.natAdd 8

private def move : Code .exact 30 :=
  .op (.copy (validate guess) (reader PackedFieldScan.value))

/-- Read the actual claimed word and check it against the successor datapath. -/
def code : Code .exact 30 := .seq (PackedFieldScan.code.rename reader) <|
  .seq move (Successor.code.rename validate)

/-- The input buses except the comparison word are available before the read. -/
def initial (r k atWord : ℕ) (v : Fin 10 → ℕ) (mem : ℕ → ℕ) : Data 30 :=
  BucketLaunch.pair (PackedFieldScan.initial atWord k mem) (Successor.initial r v mem)

/-- Initializing the verifier registers leaves the physical memory intact. -/
@[simp] theorem initial_mem (r k atWord : ℕ) (v : Fin 10 → ℕ) (mem : ℕ → ℕ) :
    (initial r k atWord v mem).mem = mem := by
  rw [initial]
  rfl

/-- The resulting comparison finishes in one word-read and a constant number of ticks. -/
abbrev verdict : Fin 30 := Fin.natAdd 8 Successor.verdict

private theorem update_guess (r : ℕ) (v : Fin 10 → ℕ) (value : ℕ) (mem : ℕ → ℕ) :
    (Successor.initial r v mem).set guess value =
      Successor.initial r (Function.update v 9 value) mem := by
  apply Data.ext
  · funext j
    refine Fin.addCases (m := 10) (n := 12) (fun i => ?_) (fun i => ?_) j
    · have inj : (Fin.castAdd 12 : Fin 10 → Fin 22).Injective := Fin.castAdd_injective _ _
      by_cases hi : i = 9
      · subst i
        simp only [Data.set_regs, Successor.initial, Fin.addCases_left, Function.update_self]
        rfl
      · have hn : Fin.castAdd 12 i ≠ guess := inj.ne hi
        simp only [Data.set_regs, Function.update_of_ne hn, Successor.initial,
          Function.update_of_ne hi, Fin.addCases_left]
    · have hi : Fin.natAdd 10 i ≠ guess := by
        intro he
        have hh := congrArg Fin.val he
        change 10 + i.val = 9 at hh
        omega
      simp only [Data.set_regs, Function.update_of_ne hi, Successor.initial, Fin.addCases_right]
  · rfl

private theorem update_input {r k : ℕ} (z : Signals r) (column : Column r) (n : ℕ) :
    Function.update (fun i => input z.action z.current z.arithmetic z.fault column 0 i % 2 ^ k)
      9 (n % 2 ^ k) =
        (fun i => input z.action z.current z.arithmetic z.fault column n i % 2 ^ k) := by
  funext j
  fin_cases j <;> simp [input]

/-- The native word read supplies exactly the last input bus of the column comparator. -/
theorem exec {m r k : ℕ} (f : RowAdjacency.Family) (z : Signals r) (column : Column r)
    (atWord : ℕ) (mem : ℕ → ℕ) (field : BitString k) (hk : Fits m (2 ^ k))
    (room : Fits m (r + 2)) (wide : Fits m 13) (address : Fits m (atWord + k))
    (width : k ≤ m) (image : ∀ i : Fin k, mem (atWord + i.val) = (field i).toNat) :
    let v := fun i => input z.action z.current z.arithmetic z.fault column 0 i % 2 ^ k
    let claim := BitString.equivFin k field
    ∃ y, ExecWithin m code (initial r k atWord v mem) y (11 * k + 27) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation
          (encode k (input z.action z.current z.arithmetic z.fault column claim.val)) 0 =
            true) := by
  intro v claim
  let x := initial r k atWord v mem
  have hi : reader.Injective := Fin.castAdd_injective _ _
  have hj : validate.Injective := Fin.natAdd_injective _ _
  have sep (i : Fin 8) (j : Fin 22) : reader i ≠ validate j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 8 + j.val at he
    have := i.isLt
    omega
  have hx : x.comap reader = PackedFieldScan.initial atWord k mem := by
    apply Data.ext
    · funext j
      simp only [x, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, ha, ham, hv, _⟩ := PackedFieldScan.exec_encoded atWord mem field address width image
  let b := a.extend reader x
  have runB : ExecWithin m (PackedFieldScan.code.rename reader) x b (11 * k + 2) :=
    (hx.symm ▸ ha).rename hi
  have hVal : b.regs (reader PackedFieldScan.value) = claim.val :=
    (Data.extend_regs_of_eq hi _ _ _ _ rfl).trans hv
  let c := b.set (validate guess) claim.val
  have runC : ExecWithin m move b c 1 := by
    apply WP.execWithin
    wram_exec [move, hVal]
    rfl
  have hBank : b.comap validate = Successor.initial r v mem := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i => sep i j)]
      simp only [x, initial, BucketLaunch.pair, Fin.addCases_right]
    · exact ham
  let buses := fun i => input z.action z.current z.arithmetic z.fault column claim.val i % 2 ^ k
  have hUpdate : Function.update v (9 : Fin 10) claim.val = buses := by
    simpa only [v, buses, Nat.mod_eq_of_lt claim.isLt] using
      (update_input (k := k) z column claim.val)
  have hRead : c.comap validate = Successor.initial r buses mem := by
    dsimp only [c]
    rw [Data.comap_set hj, hBank, update_guess, hUpdate]
  obtain ⟨d, hd, hdm, hdb, hdv⟩ := exec_column f z column claim mem hk room wide
  let y := d.extend validate c
  have runY : ExecWithin m (Successor.code.rename validate) c y 24 := (hRead.symm ▸ hd).rename hj
  have he : y.regs verdict = d.regs Successor.verdict :=
    Data.extend_regs_of_eq hj d c _ _ rfl
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm, ?_, ?_⟩
  · exact he ▸ hdb
  · exact he ▸ hdv

/-- The claimed word comes from the actual terminal row, including its status,
PC or return value, and all register columns. -/
theorem physical_exec {h low r k w base m : ℕ} (f : RowAdjacency.Family) (z : Signals r)
    (column : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atWord := L.current o.val + column.index * k
    let tick := terminalTick v out o
    let buses := fun i => input z.action z.current z.arithmetic z.fault column 0 i % 2 ^ k
    Fits m (2 ^ k) → Fits m (r + 2) → Fits m 13 → Fits m (atWord + k) → k ≤ m →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    ∃ y, ExecWithin m code (initial r k atWord buses mem) y (11 * k + 27) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation
          (encode k (input z.action z.current z.arithmetic z.fault column
            (rowPart tick column).val)) 0 = true) := by
  intro L P atWord tick buses hk room wide address width ho
  let j : Fin (r + 2) := match column with
    | .status => 0
    | .value => (0 : Fin (r + 1)).succ
    | .reg i => i.succ.succ
  let bits := tick ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)
  let field := BitString.block bits j
  have hj : j.val = column.index := by cases column <;> rfl
  have hField : BitString.equivFin k field = rowPart tick column := by cases column <;> rfl
  have read (i : Fin k) : mem (atWord + i.val) = (field i).toNat := by
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w)
      (Fin.castAdd (EventOutput.outputWidth w) (Fin.castAdd (w + 1) (finProdFinEquiv (j, i))))
    have hr := current_read (base := base) v fixedAt pre ticks mem out ho o b
    change mem (L.current o.val + column.index * k + i.val) = _
    rw [← hj]
    simpa only [L, tick, terminalTick, field, b, bits, BitString.block_apply, Fin.val_castAdd,
      Function.comp_apply, finProdFinEquiv_apply_val, Nat.mul_comm k j.val,
      Nat.add_comm i.val (j.val * k), Nat.add_assoc] using hr
  obtain ⟨y, hy, hm, hb, hv⟩ := exec f z column atWord mem field hk room wide address width read
  exact ⟨y, hy, hm, hb, by simpa only [hField] using hv⟩

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Successor

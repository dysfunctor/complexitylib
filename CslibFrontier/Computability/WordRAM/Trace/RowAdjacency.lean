/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Physical row consistency for the public RAM

The action packet and arithmetic writeback determine a unique next row. Each comparison
checks a status, PC/return value, or register word. Halt and fault have canonical zero
registers, so unused terminal words do not introduce extra choices into a path count.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl
open Turing.MultiTapeTM ComputableInPolyTime

/-- Columns of a public configuration, including all registers even at a terminal tick. -/
inductive Column (r : ℕ)
  | status
  | value
  | reg (i : Fin r)
  deriving DecidableEq, Fintype

/-- Physical lane number of a column. -/
@[expose] def Column.index {r : ℕ} : Column r → ℕ
  | .status => 0
  | .value => 1
  | .reg i => i.val + 2

/-- The selected register input of an arithmetic or state row. -/
@[expose] def Column.readReg {r : ℕ} (regs : Fin r → ℕ) : Column r → ℕ
  | .reg i => regs i
  | _ => 0

/-- The canonical word in a row, including distinct flags for fault and slot rejection. -/
@[expose] def Column.observe {r : ℕ} : Column r → Option (Result r) → ℕ
  | .status, some (.next _) => 0
  | .status, some (.halt _) => 1
  | .status, some .fault => 2
  | .status, none => 3
  | .value, some (.next s) => s.pc
  | .value, some (.halt v) => v
  | .reg i, some (.next s) => s.regs i
  | _, _ => 0

private def pick (lane flag value reg : ℕ) : ℕ :=
  if lane = 0 then flag else if lane = 1 then value else reg

/-- Compute one canonical word of the successor, from the actual action and arithmetic wires. -/
def cell (r mode a b c lane pc old alu fault : ℕ) : ℕ :=
  let next := fun pc' reg => pick lane 0 pc' reg
  let bad := pick lane 3 0 0
  if mode = 1 then
    if fault = 1 then pick lane 2 0 0 else next (pc + 1) alu
  else if mode = 2 then pick lane 2 0 0
  else if mode = 4 then pick lane 1 a 0
  else if mode = 5 then next a old
  else if mode = 6 ∨ mode = 7 then
    if a < r then next (pc + 1) (if lane = a + 2 then (if mode = 6 then c else b) else old)
    else bad
  else if mode = 3 ∨ (8 ≤ mode ∧ mode ≤ 12) then next (pc + 1) old
  else bad

/-- Each physical register update, PC increment/jump and terminal flag computes the
corresponding projection of the public packet semantics. -/
theorem cell_correct {r : ℕ} (e : Packet) (col : Column r) (s : Registers r)
    (alu : Fin r → ℕ) (fault : Bool) :
    cell r e.mode e.a e.b e.c col.index s.pc (col.readReg s.regs) (col.readReg alu) fault.toNat =
      col.observe ((e.event s (if fault then .fault else .next ⟨s.pc + 1,alu⟩)).map
        Event.next) := by
  rcases e with ⟨m,a,b,c⟩
  by_cases hm : m ≤ 12
  · interval_cases m <;> cases col <;> cases fault <;>
      simp [cell, pick, Packet.event, Column.index, Column.readReg, Column.observe,
        apply_dite (Option.map _)]
    all_goals split <;> simp_all [Function.update_apply, Fin.ext_iff]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 13 := ⟨m - 13, by omega⟩
    cases col <;> simp [cell, pick, Packet.event, Column.observe, Column.index]

private def readBus (k : ℕ) (u : List Bool) (i : Fin 10) : ℕ :=
  ofBits (BitString.listBlock k u i.val)

private def onBus (r : ℕ) (v : Fin 10 → ℕ) : Bool :=
  decide (cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) = v 9)

/-- Physical Boolean output on the ten adjacent-row input buses. -/
def cellTape (r k : ℕ) (u : List Bool) : List Bool := [onBus r (readBus k u)]

private theorem run_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => cellTape p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have par := fst (encProd encUnary encUnary) encBits
  have hr := unary_to_binary.comp ((fst encUnary encUnary).comp par)
  have hk := (snd encUnary encUnary).comp par
  have hu := snd (encProd encUnary encUnary) encBits
  have hread (i : Fin 10) : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => readBus p.1.2 p.2 i)
      (encProd (encProd encUnary encUnary) encBits) encNat :=
    bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hu (unary_mul' (const i.val) hk)) hk)
  have hcell : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
      let v := readBus p.1.2 p.2
      cell p.1.1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
      (encProd (encProd encUnary encUnary) encBits) encNat := by
    dsimp only
    unfold cell pick
    dsimp only
    have hh0 := hread 0
    have hh1 := hread 1
    have hh2 := hread 2
    have hh3 := hread 3
    have hh4 := hread 4
    have hh5 := hread 5
    have hh6 := hread 6
    have hh7 := hread 7
    have hh8 := hread 8
    fun_prop
  unfold cellTape onBus
  apply bitsCons _ (const [])
  have hh9 := hread 9
  dsimp only at hcell
  fun_prop

/-- A word comparator with native polynomial-time gate-code generation. -/
structure Family where
  /-- Ten input words, one Boolean comparison output. -/
  circuitry : (r k : ℕ) → Circuit signature (10 * k) 1
  /-- Native gate-list generation. -/
  uniform : ComputableInPolyTime (fun q : ℕ × ℕ => (circuitry q.1 q.2).code)
    (encProd encUnary encUnary) encCode
  /-- One polynomial bounds the generated gates. -/
  bound : Polynomial ℕ
  /-- Gate count against the unary parameters. -/
  size_le : ∀ r k, (circuitry r k).size ≤ bound.eval (2 * r + 1 + k)
  /-- The single gate output compares the physical buses. -/
  correct : ∀ r k x, List.ofFn ((circuitry r k).eval interpretation x) = cellTape r k (List.ofFn x)

/-- Compile the physical comparison, including the PC carry and indexed register updates. -/
theorem exists_family : Nonempty Family := by
  let n := fun q : ℕ × ℕ => 10 * q.2
  have hn : ComputableInPolyTime n (encProd encUnary encUnary) encUnary := by unfold n; fun_prop
  obtain ⟨cs,P,hc,hs,ho⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn (const (encOut := encUnary) 1) run_poly (fun _ _ _ => rfl)
  refine ⟨⟨fun r k => cs (r,k), hc, P, ?_, ?_⟩⟩
  · intro r k
    simpa [length_encProd, encUnary_apply] using hs (r,k)
  · intro r k x
    simpa only [Complexity.evalCircuitOutputs_code] using ho (r,k) (List.ofFn x) (by simp [n])

/-- Lay out ten equal-width input buses in the order read by the circuit. -/
@[expose] def encode (k : ℕ) (v : Fin 10 → ℕ) : BitString (10 * k) :=
  BitString.blocksEquiv.symm (fun i => word k (v i))

private theorem readBus_encode (k : ℕ) (v : Fin 10 → ℕ) (i : Fin 10) (hf : Fits k (v i)) :
    readBus k (List.ofFn (encode k v)) i = v i := by
  have h := congrFun (BitString.blocksEquiv.apply_symm_apply (fun j => word k (v j))) i
  change BitString.block (encode k v) i = _ at h
  simp only [readBus, BitString.listBlock_ofFn, h, ofBits_ofFn, word, Equiv.apply_symm_apply,
    Fin.val_ofNat, Nat.mod_eq_of_lt hf]

/-- The fixed-width physical comparison is exact on all representable bus inputs. -/
theorem Family.check_iff (f : Family) (r k : ℕ) (v : Fin 10 → ℕ) (hv : ∀ i, Fits k (v i)) :
    (f.circuitry r k).eval interpretation (encode k v) 0 = true ↔
      cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) = v 9 := by
  have h := f.correct r k (encode k v)
  simp only [cellTape, onBus, readBus_encode k v _ (hv _)] at h
  have hbit := congrArg List.head? h
  simpa [List.ofFn_succ] using congrArg (fun x => x = some true) hbit |> Iff.of_eq

/-- Inputs for one word of a guessed successor row. The data lanes select the same
register of the current and arithmetic register buses. -/
@[expose] def input {r : ℕ} (e : Packet) (s : Registers r) (alu : Fin r → ℕ) (fault : Bool)
    (c : Column r) (guess : ℕ) : Fin 10 → ℕ :=
  ![e.mode,e.a,e.b,e.c,c.index,s.pc,c.readReg s.regs,c.readReg alu,fault.toNat,guess]

/-- The compare gate accepts exactly the matching word of the packet's successor. -/
theorem Family.check_word (f : Family) {r : ℕ} (k : ℕ) (e : Packet) (s : Registers r)
    (alu : Fin r → ℕ) (fault : Bool) (c : Column r) (guess : ℕ)
    (hfit : ∀ i, Fits k (input e s alu fault c guess i)) :
    (f.circuitry r k).eval interpretation (encode k (input e s alu fault c guess)) 0 = true ↔
      c.observe ((e.event s (if fault then .fault else .next ⟨s.pc + 1,alu⟩)).map Event.next) =
        guess := by
  rw [f.check_iff r k _ hfit]
  simpa [input] using congrArg (fun x => x = guess) (cell_correct e c s alu fault) |> Iff.of_eq

/-- All comparison coordinates determine the entire result uniquely, including halt values. -/
theorem observe_injective {r : ℕ} :
    Function.Injective (fun o : Option (Result r) => fun c : Column r => c.observe o) := by
  intro a b h
  have ht := congrFun h .status
  have hp := congrFun h .value
  cases a with
  | none => cases b with
    | none => rfl
    | some v => cases v <;> simp [Column.observe] at ht
  | some a =>
    cases b with
    | none => cases a <;> simp [Column.observe] at ht
    | some b =>
      cases a <;> cases b <;> simp [Column.observe] at ht
      · rename_i a b
        obtain ⟨pc,regs⟩ := a
        obtain ⟨pc',regs'⟩ := b
        have he : regs = regs' := funext fun i => congrFun h (.reg i)
        change pc = pc' at hp
        cases he; cases hp; rfl
      · exact congrArg (fun v => some (Result.halt v)) hp
      · rfl

/-- The exact inputs selected from the two physical datapath outputs and the running row. -/
structure Signals (r : ℕ) where
  /-- Action and its operand wires. -/
  action : Packet
  /-- Input PC and registers. -/
  current : Registers r
  /-- Arithmetic register output words. -/
  arithmetic : Fin r → ℕ
  /-- Arithmetic fault bit. -/
  fault : Bool

/-- The decoded successor determined by these signals. -/
def Signals.successor {r : ℕ} (z : Signals r) : Option (Result r) :=
  (z.action.event z.current (if z.fault then .fault else
    .next ⟨z.current.pc + 1,z.arithmetic⟩)).map Event.next

/-- Read the exact physical partition of the combined packet and arithmetic output wires. -/
@[expose] def tap {r w : ℕ} (s : Registers r)
    (out : BitString ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) : Signals r :=
  let e := unpack w (List.ofFn (fun i => out (Fin.castAdd _ i)))
  let ar := fun i => out (Fin.natAdd _ i)
  ⟨e,s,regWords (Fin.init ar),ar (Fin.last (r * w))⟩

/-- Tap the physical combined instruction circuit at the current state and public slot. -/
@[expose] def signals (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) : Signals r :=
  let row := encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
    ((BitString.equivFin w).symm x.2)
  tap s ((joint family alu r w).eval interpretation row)

/-- The combined gates preserve the input register state for the adjacency comparator. -/
theorem signals_current (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    (signals family alu w p s x).current = s := by rfl

/-- The one-past-end PC represents every missing instruction in the shared fetch table. -/
def fetchAddresses {r t : ℕ} (length : ℕ) (states : Fin t → Registers r) :
    BitString (t * pcBits length) :=
  BitString.blocksEquiv.symm (fun j => word (pcBits length) (min (states j).pc length))

private theorem fetchAddress_decode {r t : ℕ} (L : ℕ) (states : Fin t → Registers r) (j : Fin t) :
    (BitString.equivFin _ (BitString.block (fetchAddresses L states) j)).val =
      min (states j).pc L := by
  have h := congrFun (BitString.blocksEquiv.apply_symm_apply (fun i =>
    word (pcBits L) (min (states i).pc L))) j
  change BitString.block (fetchAddresses L states) j = _ at h
  simp only [h, word, Equiv.apply_symm_apply, Fin.val_ofNat,
    Nat.mod_eq_of_lt ((min_le_right _ _).trans_lt (pc_table_bounds L).1)]

/-- A single shared ROM supplies every running comparison's packet and arithmetic wires.
All missing PCs select the faulting one-past-end row, including large jump destinations. -/
theorem tap_batch (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w t : ℕ}
    (p : List (Instruction .exact r)) (states : Fin t → Registers r) (xs : Fin t → Slot w)
    (j : Fin t) :
    let pcs := fetchAddresses p.length states
    let aux := slotsBus (fun i => stateBus w (states i)) xs
    let batch := batchRows t p (joint family alu r w)
    tap (states j) (BitString.block (batch.eval interpretation (Fin.append pcs aux)) j) =
      signals family alu w p (states j) (xs j) := by
  dsimp only
  rw [block_batchRows, block_slotsBus, fetchAddress_decode]
  have hh : p[min (states j).pc p.length]? = p[(states j).pc]? := by
    by_cases h : (states j).pc < p.length
    · rw [min_eq_left h.le]
    · rw [min_eq_right (by omega), List.getElem?_eq_none (by omega : p.length ≤ (states j).pc)]
      simp
  rw [hh]
  rfl

/-- The tapped packet and arithmetic outputs recover the complete compiled tick event. -/
theorem signals_event (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    let z := signals family alu w p s x
    z.action.event z.current (if z.fault then .fault else
      .next ⟨z.current.pc + 1, z.arithmetic⟩) = compiledEvent family alu w p s x := by
  have hw (ar : BitString (r * w + 1)) :
      forget (writeOutcome ar s.pc (fun _ => x.2.val)) =
        (if ar (Fin.last (r * w)) then .fault else
          .next ⟨s.pc + 1,regWords (Fin.init ar)⟩) := by
    unfold writeOutcome
    split <;> rfl
  simp only [signals, tap, compiledEvent, outputEvent, hw]
  rfl


/-- The decoded successor of the tapped signals is the successor of the compiled event. -/
theorem signals_successor (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    (signals family alu w p s x).successor = (compiledEvent family alu w p s x).map Event.next :=
  congrArg (Option.map Event.next) (signals_event family alu w p s x)

/-- A complete physical word row, including the canonical words of a terminal configuration. -/
abbrev Row (r k : ℕ) := Column r → Fin (2 ^ k)

/-- Check a guessed state one column at a time using the action and arithmetic wires. -/
@[expose] def Checks (f : Family) {r : ℕ} (k : ℕ) (z : Signals r) (y : Row r k) : Prop :=
  ∀ c, (f.circuitry r k).eval interpretation
    (encode k (input z.action z.current z.arithmetic z.fault c (y c).val)) 0 = true

/-- Tapped control, index, PC and data lanes, and the required successor values, fit the bus.
The final comparison input is itself a word of the same width. -/
def Signals.FitsBus {r : ℕ} (z : Signals r) (k : ℕ) : Prop :=
  (∀ c i, Fits k (input z.action z.current z.arithmetic z.fault c 0 i)) ∧
    ∀ c : Column r, Fits k (c.observe z.successor)

/-- A canonical encoding of the computed successor at the chosen width. -/
def Signals.row {r : ℕ} (z : Signals r) (k : ℕ) : Row r k :=
  fun c => Fin.ofNat _ (c.observe z.successor)

/-- The physical constraints accept exactly one claimed row. This includes all untouched
registers and all zero padding on faults, halts and rejected choices. -/
theorem checks_iff (f : Family) {r : ℕ} (k : ℕ) (z : Signals r) (h : z.FitsBus k) (y : Row r k) :
    Checks f k z y ↔ y = z.row k := by
  have hword (c : Column r) :
      (f.circuitry r k).eval interpretation
        (encode k (input z.action z.current z.arithmetic z.fault c (y c).val)) 0 = true ↔
      c.observe z.successor = (y c).val := by
    apply f.check_word
    intro i
    by_cases hi : i = 9
    · subst i; exact (y c).isLt
    · have he : input z.action z.current z.arithmetic z.fault c (y c).val i =
          input z.action z.current z.arithmetic z.fault c 0 i := by
        fin_cases i <;> simp_all [input]
      rw [he]; exact h.1 c i
  constructor
  · intro hg
    funext c
    apply Fin.ext
    simpa [Signals.row, Nat.mod_eq_of_lt (h.2 c)] using ((hword c).mp (hg c)).symm
  · rintro rfl c
    apply (hword c).mpr
    simp [Signals.row, Nat.mod_eq_of_lt (h.2 c)]

/-- Interpret guessed words as the predecessor of the following physical comparison. -/
@[expose] def readRow {r k : ℕ} (y : Row r k) : Option (Result r) :=
  match (y .status).val with
  | 0 => some (.next ⟨(y .value).val, fun i => (y (.reg i)).val⟩)
  | 1 => some (.halt (y .value).val)
  | 2 => some .fault
  | _ => none

/-- Reading the canonical physical successor row recovers the successor decoded from its signals. -/
theorem read_computed {r k : ℕ} (z : Signals r) (h : z.FitsBus k) :
    readRow (z.row k) = z.successor := by
  have hv (c : Column r) : (z.row k c).val = c.observe z.successor := by
    simp [Signals.row, Nat.mod_eq_of_lt (h.2 c)]
  unfold readRow
  simp only [hv]
  cases z.successor with
  | none => rfl
  | some u => cases u <;> rfl

/-- Actual signals along a path, computed from the preceding semantic successor. -/
def trajectory {r w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) → Fin t → Signals r
  | 0, _, _ => Fin.elim0
  | t + 1, xs, start =>
    let z := step start (xs 0)
    Fin.cons z (trajectory step t (Fin.tail xs) z.successor)

/-- Check each tick using the *guessed* preceding row as input to the next transition. -/
@[expose] def ChecksPath (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) → (Fin t → Row r k) → Prop
  | 0, _, _, _ => True
  | t + 1, xs, start, ys =>
    Checks f k (step start (xs 0)) (ys 0) ∧
      ChecksPath f step t (Fin.tail xs) (readRow (ys 0)) (Fin.tail ys)

/-- A clock-length sequence of physical comparisons leaves exactly the computed row
sequence. Equality is checked on every column of every guessed predecessor. -/
theorem checksPath_iff (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (start : Option (Result r)) (ys : Fin t → Row r k)
    (hf : ∀ j, (trajectory step t xs start j).FitsBus k) :
    ChecksPath f step t xs start ys ↔ ys = fun j => (trajectory step t xs start j).row k := by
  induction t generalizing start with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  | succ t ih =>
    let z := step start (xs 0)
    have h0 : z.FitsBus k := hf 0
    have ht (j : Fin t) : (trajectory step t (Fin.tail xs) z.successor j).FitsBus k := by
      simpa only [trajectory, Fin.cons_succ] using hf j.succ
    constructor
    · rintro ⟨hfirst,hrest⟩
      have he := (checks_iff f k z h0 (ys 0)).mp hfirst
      rw [he, read_computed z h0] at hrest
      have htail := (ih (Fin.tail xs) z.successor (Fin.tail ys) ht).mp hrest
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact he
      · simpa only [trajectory, Fin.cons_succ, Fin.tail, z] using congrFun htail i
    · rintro rfl
      refine ⟨(checks_iff f k z h0 _).mpr rfl, ?_⟩
      change ChecksPath f step t (Fin.tail xs) (readRow (z.row k)) _
      rw [read_computed z h0]
      apply (ih (Fin.tail xs) z.successor _ ht).mpr
      funext i
      simp [trajectory, Fin.tail, z]

/-- An inactive row uses a constant action and zero register and arithmetic lanes. -/
@[expose] def paddingSignals {r : ℕ} (mode value : ℕ) : Signals r :=
  ⟨⟨mode,value,0,0⟩,⟨0,fun _ => 0⟩,fun _ => 0,false⟩

/-- Select the combined instruction outputs on running rows and canonical padding on terminal
rows. A nonzero terminal slot or an earlier rejection propagates the rejection flag. -/
@[expose] def clockSignals (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) : Option (Result r) → Slot w → Signals r
  | some (.next s), x => signals family alu w p s x
  | some (.halt v), x => if x = (false,0) then paddingSignals 4 v else paddingSignals 0 0
  | some .fault, x => if x = (false,0) then paddingSignals 2 0 else paddingSignals 0 0
  | none, _ => paddingSignals 0 0

/-- Each physical signal record supplies the native successor, including forced terminal
padding and the absorbing rejection flag. -/
theorem clockSignals_successor (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (cur : Option (Result r)) (x : Slot w) :
    (clockSignals family alu w p cur x).successor = cur.bind (fun u => match u with
      | .next s => (compiledEvent family alu w p s x).map Event.next
      | t => if x = (false,0) then some t else none) := by
  cases cur with
  | none => rfl
  | some u =>
    cases u with
    | next s => exact signals_successor family alu w p s x
    | halt v | fault =>
      by_cases hx : x = (false,0) <;>
        simp [clockSignals, hx, paddingSignals, Signals.successor, Packet.event]

private def Within {r : ℕ} (cur : Option (Result r)) (B : ℕ) : Prop :=
  ∀ c : Column r, c.observe cur ≤ B

private def Small {r : ℕ} (z : Signals r) (B : ℕ) : Prop :=
  z.action.mode ≤ B ∧ z.action.a ≤ B ∧ z.action.b ≤ B ∧ z.action.c ≤ B ∧ z.current.pc ≤ B ∧
    (∀ i, z.current.regs i ≤ B) ∧ ∀ i, z.arithmetic i ≤ B

private theorem cell_le (r mode a b c lane pc old alu fault B : ℕ) (hB : 3 ≤ B)
    (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hp : pc ≤ B) (ho : old ≤ B) (hv : alu ≤ B) :
    cell r mode a b c lane pc old alu fault ≤ B + 1 := by
  unfold cell pick
  dsimp only
  have hh (p : Prop) [Decidable p] {x y : ℕ} (hx : x ≤ B + 1) (hy : y ≤ B + 1) :
      (if p then x else y) ≤ B + 1 := by split <;> assumption
  repeat' first | apply hh | omega

private theorem small_succ {r B : ℕ} (z : Signals r) (hb : 3 ≤ B) (hz : Small z B) :
    Within z.successor (B + 1) := by
  intro c
  rw [show c.observe z.successor = _ from
    (cell_correct z.action c z.current z.arithmetic z.fault).symm]
  rcases hz with ⟨_,ha,hb',hc,hp,ho,hv⟩
  apply cell_le _ _ _ _ _ _ _ _ _ _ B hb ha hb' hc hp
  · cases c <;> simp [Column.readReg, ho]
  · cases c <;> simp [Column.readReg, hv]

private theorem small_inputs {r B : ℕ} (z : Signals r) (hB : 3 ≤ B) (hr : r + 1 ≤ B)
    (hz : Small z B) (c : Column r) (i : Fin 10) :
    input z.action z.current z.arithmetic z.fault c 0 i ≤ B := by
  rcases hz with ⟨hm,ha,hb,hc,hp,ho,hv⟩
  have hl : c.index ≤ B := by
    cases c with
    | status => exact Nat.zero_le _
    | value => change 1 ≤ B; omega
    | reg i => simp only [Column.index]; omega
  have hro : c.readReg z.current.regs ≤ B := by cases c <;> simp [Column.readReg, ho]
  have hrv : c.readReg z.arithmetic ≤ B := by cases c <;> simp [Column.readReg, hv]
  have hf : z.fault.toNat ≤ B := by cases z.fault <;> simp; omega
  fin_cases i <;> simp_all [input]

private theorem small_clock (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (x : Slot w)
    (cur : Option (Result r)) (B : ℕ) (hn : 16 + 2 ^ (w + 1) ≤ B) (h : Within cur B) :
    Small (clockSignals family alu w p cur x) B := by
  have hpos := Nat.two_pow_pos w
  cases cur with
  | none => simp [clockSignals, paddingSignals, Small]
  | some u =>
    cases u with
    | halt v =>
      have hv : v ≤ B := h .value
      by_cases hx : x = (false,0) <;> simp [clockSignals, hx, paddingSignals, Small, hv]; omega
    | fault =>
      by_cases hx : x = (false,0) <;> simp [clockSignals, hx, paddingSignals, Small]; omega
    | next s =>
      let z := signals family alu w p s x
      have he : z.action.mode < 16 ∧ Fits (w + 1) z.action.a ∧
          Fits (w + 1) z.action.b ∧ Fits (w + 1) z.action.c := unpack_bounds w _
      have ha (i : Fin r) : Fits w (z.arithmetic i) := (BitString.equivFin w _).isLt
      change Small z B
      rcases he with ⟨hm,ha',hb',hc'⟩
      unfold Fits at ha' hb' hc'
      refine ⟨by omega, by omega, by omega, by omega, h .value, fun i => h (.reg i), ?_⟩
      intro i
      have hv := ha i
      unfold Fits at hv
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
      omega

private theorem trajectory_fits (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t B k : ℕ) (xs : Fin t → Slot w)
    (cur : Option (Result r)) (hn : 16 + 2 ^ (w + 1) + r + 1 ≤ B) (h : Within cur B)
    (hcap : B + t < 2 ^ k) :
    ∀ j, (trajectory (clockSignals family alu w p) t xs cur j).FitsBus k := by
  have hpos := Nat.two_pow_pos w
  induction t generalizing cur B with
  | zero => intro j; exact Fin.elim0 j
  | succ t ih =>
    let z := clockSignals family alu w p cur (xs 0)
    have hz : Small z B := small_clock family alu w p _ _ B (by omega) h
    have hc := small_succ z (by omega : 3 ≤ B) hz
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change z.FitsBus k
      exact ⟨fun c i => (small_inputs z (by omega) (by omega) hz c i).trans_lt (by omega),
        fun c => (hc c).trans_lt (by omega)⟩
    · simpa only [trajectory, Fin.cons_succ, z] using
        ih (B + 1) (Fin.tail xs) z.successor (by omega) hc (by omega) i

/-- One comparison width for all public choices. Its logarithmic dependence on the clock
covers every PC increment even when a branch jumps to the largest encoded program address. -/
@[expose] def busWidth (r w pc t : ℕ) : ℕ := (16 + 2 ^ (w + 1) + r + 1 + pc + t).log2 + 1

/-- The explicit comparison width works for every tick and all public slot assignments. -/
theorem clock_fits (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r) (xs : Fin t → Slot w)
    (hs : ∀ i, Fits w (s.regs i)) :
    ∀ j, (trajectory (clockSignals family alu w p) t xs (some (.next s)) j).FitsBus
      (busWidth r w s.pc t) := by
  let B := 16 + 2 ^ (w + 1) + r + 1 + s.pc
  apply trajectory_fits family alu w p t B _ xs _ (by dsimp [B]; omega) _
    (show B + t < 2 ^ (busWidth r w s.pc t) from Nat.lt_log2_self)
  intro c
  cases c with
  | status => exact Nat.zero_le _
  | value => exact Nat.le_add_left _ _
  | reg i =>
    have h := hs i
    unfold Fits at h
    change s.regs i ≤ B
    dsimp [B]
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
    omega

/-- A parallel gate bank for the supplied word comparisons. Connect a block of ten
input words for each status, PC/return value, or register coordinate to be checked. -/
def bank (f : Family) (r k copies : ℕ) :
    Circuit signature (copies * (10 * k)) (copies * 1) :=
  (f.circuitry r k).replicate copies

/-- The gate code of the full bank is generated in polynomial time in unary parameters. -/
theorem bank_uniform (f : Family) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (bank f q.1.1 q.1.2 q.2).code)
      (encProd (encProd encUnary encUnary) encUnary) encCode := by
  have hp := fst (encProd encUnary encUnary) encUnary
  have hw := (snd encUnary encUnary).comp hp
  apply Circuit.computableInPolyTime_code_replicate
    (unary_to_binary.comp (unary_mul' (const 10) hw)) (snd _ _) (f.uniform.comp hp)

/-- A batch pays once for each checked column. -/
theorem size_bank (f : Family) (r k copies : ℕ) :
    (bank f r k copies).size ≤ copies * f.bound.eval (2 * r + 1 + k) := by
  simpa [bank] using Nat.mul_le_mul_left copies (f.size_le r k)

/-- The output indexed by a copy is the physical wire tested by the path constraints. -/
theorem eval_bank (f : Family) (r k copies : ℕ) (v : Fin copies → Fin 10 → ℕ) (j : Fin copies) :
    BitString.block ((bank f r k copies).eval interpretation
      (BitString.blocksEquiv.symm (fun i => encode k (v i)))) j =
      (f.circuitry r k).eval interpretation (encode k (v j)) := by
  simp only [bank, Circuit.eval_replicate, block_blockMap]
  exact congrArg ((f.circuitry r k).eval interpretation)
    (congrFun (BitString.blocksEquiv.apply_symm_apply (fun i => encode k (v i))) j)

/-- Physical order of the status, value and register word columns. -/
@[expose] def columnAt {r : ℕ} : Fin (r + 2) → Column r :=
  Fin.cases .status (Fin.cases .value Column.reg)

private def columnEquiv (r : ℕ) : Fin (r + 2) ≃ Column r where
  toFun := columnAt
  invFun
    | .status => 0
    | .value => (0 : Fin (r + 1)).succ
    | .reg i => i.succ.succ
  left_inv i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i <;>
      simp only [columnAt, Fin.cases_succ, Fin.cases_zero]
  right_inv c := by
    cases c <;> simp only [columnAt, Fin.cases_succ, Fin.cases_zero]

/-- All guessed chronological configurations as one Boolean witness, with status, value
and register words stored in order. The encoding is bijective at every width. -/
def rowBits (r k t : ℕ) : BitString (t * ((r + 2) * k)) ≃ (Fin t → Row r k) :=
  BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.blocksEquiv.trans
    (Equiv.arrowCongr (columnEquiv r) (BitString.equivFin k)))

/-- A single row packed in status, value and register order. -/
def packedRow {r k : ℕ} (y : Row r k) : BitString ((r + 2) * k) :=
  BitString.blocksEquiv.symm (fun i => (BitString.equivFin k).symm (y (columnAt i)))

/-- Cutting the Boolean row witness yields exactly these packed configuration blocks. -/
theorem block_rowBits_symm {r k t : ℕ} (ys : Fin t → Row r k) (j : Fin t) :
    BitString.block ((rowBits r k t).symm ys) j = packedRow (ys j) := by
  simp [rowBits, packedRow, columnEquiv, Equiv.arrowCongr, Function.comp_def]

/-- Each packed word selects the corresponding canonical configuration column. -/
theorem block_packedRow {r k : ℕ} (y : Row r k) (i : Fin (r + 2)) :
    BitString.block (packedRow y) i = (BitString.equivFin k).symm (y (columnAt i)) :=
  congrFun (BitString.blocksEquiv.apply_symm_apply (fun j =>
    (BitString.equivFin k).symm (y (columnAt j)))) i

private def guessedSignals {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) → (Fin t → Row r k) → Fin t → Signals r
  | 0, _, _, _ => Fin.elim0
  | t + 1, xs, start, ys => Fin.cons (step start (xs 0))
    (guessedSignals step t (Fin.tail xs) (readRow (ys 0)) (Fin.tail ys))

private theorem checksPath_all (f : Family) {r k w : ℕ}
    (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Row r k) :
    ChecksPath f step t xs cur ys ↔ ∀ j, Checks f k (guessedSignals step t xs cur ys j) (ys j) := by
  induction t generalizing cur with
  | zero => simp [ChecksPath]
  | succ t ih => simp [ChecksPath, guessedSignals, Fin.forall_fin_succ, ih, Fin.tail]

/-- Input blocks of all comparisons in clock order, with one block per status, value and
register column. Later rows read their guessed predecessor. -/
def bankInputs {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) (t : ℕ)
    (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Row r k) :
    Fin (t * (r + 2)) → Fin 10 → ℕ := fun i =>
  let pair := finProdFinEquiv.symm i
  let c := columnAt pair.2
  let z := guessedSignals step t xs cur ys pair.1
  input z.action z.current z.arithmetic z.fault c (ys pair.1 c).val

/-- Assert every actual output bit of the single parallel adjacency circuit. -/
def BankAccepts (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Row r k) : Prop :=
  let c := bank f r k (t * (r + 2))
  let v := bankInputs step t xs cur ys
  let bits := BitString.blocksEquiv.symm (fun i => encode k (v i))
  ∀ i, BitString.block (c.eval interpretation bits) i 0 = true

/-- The physical gate bank checks exactly the chained row constraints. -/
theorem bankAccepts_iff (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (cur : Option (Result r)) (ys : Fin t → Row r k) :
    BankAccepts f step t xs cur ys ↔ ChecksPath f step t xs cur ys := by
  rw [checksPath_all]
  simp only [BankAccepts, eval_bank]
  constructor
  · intro h j c
    obtain ⟨i, rfl⟩ := (columnEquiv r).surjective c
    simpa only [bankInputs, Equiv.symm_apply_apply, columnEquiv, Equiv.coe_fn_mk] using
      h (finProdFinEquiv (j,i))
  · intro h i
    exact h (finProdFinEquiv.symm i).1 (columnAt (finProdFinEquiv.symm i).2)

/-- Generate probes and job commands from the guessed chronological register states.
The following tick reads the decoded guess, including the final claimed result. -/
@[expose] def generateRows (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r k : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) :
    (t : ℕ) → (Fin t → Slot w) → Result r → (Fin t → Row r k) → Option (Generated r)
  | 0, _, u, _ => some ⟨⟨u,[]⟩,[]⟩
  | t + 1, xs, .next s, ys => do
    let e ← compiledEvent family alu w p s (xs 0)
    let next ← readRow (ys 0)
    (generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys)).map (consLog e.commands e.log)
  | t + 1, xs, _, ys => if xs 0 = (false,0) then (readRow (ys 0)).bind
      (fun next => generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys)) else none

/-- The terminal row is the last guess, or the original row at clock zero. -/
def terminalRow {r k t : ℕ} (start : Row r k) (ys : Fin t → Row r k) : Row r k :=
  Fin.cons (α := fun _ => Row r k) start ys (Fin.last t)

private theorem terminalRow_succ {r k t : ℕ} (start : Row r k) (ys : Fin (t + 1) → Row r k) :
    terminalRow start ys = terminalRow (ys 0) (Fin.tail ys) := by
  unfold terminalRow
  rw [Fin.cons_self_tail]
  rfl

/-- For checked chronological rows, the last physical row decodes to the generated path result.
If a tick rejects, the rejection persists through the terminal row. -/
theorem generateRows_terminal (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (t : ℕ) (xs : Fin t → Slot w) (start : Row r k) (ys : Fin t → Row r k)
    (hf : ∀ i, (trajectory (clockSignals family alu w p) t xs (readRow start) i).FitsBus k)
    (hc : ChecksPath cmp (clockSignals family alu w p) t xs (readRow start) ys) :
    ((readRow start).bind (fun cur => generateRows family alu w p t xs cur ys)).map
      (fun z => z.result) = readRow (terminalRow start ys) := by
  induction t generalizing start with
  | zero => cases h : readRow start <;> simp [generateRows, terminalRow, h]
  | succ t ih =>
    let z := clockSignals family alu w p (readRow start) (xs 0)
    have he := (checks_iff cmp k z (hf 0) (ys 0)).1 hc.1
    have hn : readRow (ys 0) = z.successor := he ▸ read_computed z (hf 0)
    have ht : ∀ i, (trajectory (clockSignals family alu w p) t (Fin.tail xs)
        (readRow (ys 0)) i).FitsBus k := by
      intro i
      simpa only [trajectory, Fin.cons_succ, hn, z] using hf i.succ
    rw [terminalRow_succ, ← ih (Fin.tail xs) (ys 0) (Fin.tail ys) ht hc.2]
    change readRow (ys 0) = (clockSignals family alu w p (readRow start) (xs 0)).successor at hn
    rw [clockSignals_successor] at hn
    cases hs : readRow start with
    | none => simp [hs] at hn; simp [hn]
    | some cur =>
      cases cur with
      | next s =>
        cases e : compiledEvent family alu w p s (xs 0) <;>
          simp [hs, e] at hn <;>
          simp [generateRows, e, hn, consLog, Option.map_map, Function.comp_def]
      | halt v | fault =>
        by_cases h : xs 0 = (false,0) <;>
          simp [hs, h] at hn <;> simp [generateRows, h, hn]

private theorem generateRows_eq (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (xs : Fin t → Slot w) (cur : Result r) (ys : Fin t → Row r k)
    (hf : ∀ i, (trajectory (clockSignals family alu w p) t xs (some cur) i).FitsBus k)
    (hy : ChecksPath cmp (clockSignals family alu w p) t xs (some cur) ys) :
    generateRows family alu w p t xs cur ys =
      generateWith w (compiledEvent family alu w p) t xs cur := by
  induction t generalizing cur with
  | zero => rfl
  | succ t ih =>
    let z := clockSignals family alu w p (some cur) (xs 0)
    obtain ⟨hc,ht⟩ := hy
    have he := (checks_iff cmp k z (hf 0) _).mp hc
    have hnext : readRow (ys 0) = z.successor := he ▸ read_computed z (hf 0)
    have htail {u : Result r} (hu : z.successor = some u) :
        generateRows family alu w p t (Fin.tail xs) u (Fin.tail ys) =
        generateWith w (compiledEvent family alu w p) t (Fin.tail xs) u := by
      apply ih
      · intro j
        have hh := hf j.succ
        change (trajectory _ t (Fin.tail xs) z.successor j).FitsBus k at hh
        simpa only [hu] using hh
      · simpa only [hnext,hu] using ht
    have hback := hnext.symm
    rw [show z.successor = _ from clockSignals_successor family alu w p (some cur) (xs 0)] at hnext
    cases cur with
    | next s =>
      cases he : compiledEvent family alu w p s (xs 0) with
      | none => simp [generateRows, generateWith, he]
      | some e =>
        have hq : readRow (ys 0) = some e.next := by simpa [he] using hnext
        have hz : z.successor = some e.next := by
          simp [z, clockSignals, signals_successor, he]
        simp [generateRows, generateWith, he, hq, htail hz]
    | halt v | fault =>
      by_cases hx : xs 0 = (false,0)
      · simp only [Option.bind_some, hx, ite_true] at hnext
        simp [generateRows, generateWith, hx, hnext, htail (hback.trans hnext)]
      · simp [generateRows, generateWith, hx]

/-- A generated log from accepted physical rows has at most one bounded access per tick. -/
theorem generateRows_log_bound (cmp : Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (xs : Fin t → Slot w) (s : Registers r)
    (ys : Fin t → Row r (busWidth r w s.pc t)) (hs : ∀ i, Fits w (s.regs i))
    (hc : ChecksPath cmp (clockSignals family alu w p) t xs (some (.next s)) ys)
    {z : Generated r} (hz : generateRows family alu w p t xs (.next s) ys = some z) :
    z.log.length ≤ t ∧ ∀ q ∈ z.log, Fits w q.address ∧ Fits w q.value := by
  have hfit := clock_fits family alu w p t s xs hs
  rw [generateRows_eq cmp family alu w p t xs (.next s) ys hfit hc,
    generateWith_eq w p _ (fun st x h => compiledEvent_eq family alu w p st x h
      (hp st.pc).1 (hp st.pc).2.1 (hp st.pc).2.2) t xs s hs] at hz
  exact generate_log_bound w p t xs s hs hz

/-- Run the common memory sorter on the probes actually read from the guessed rows. -/
@[expose] def verifyRows (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r k : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (xs : Fin t → Slot w)
    (s : Registers r) (m : ℕ → ℕ) (ys : Fin t → Row r k) : Option (JobPath r) :=
  sortGenerated w t m (generateRows family alu w p t xs (.next s) ys)

/-- At a common finite bus width, summing over every guessed intermediate row and every
public slot gives exactly the native job-weighted path sum. Each guess supplies the input
state of the next tick. This includes early termination, rejection and zero-length clocks. -/
theorem sum_checked {M : Type*} [AddCommMonoid M] (cmp : Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ)
    (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    let step := clockSignals family alu w p
    let k := busWidth r w s.pc t
    ∀ g : JobPath r → M,
      (∑ xs : Fin t → Slot w, ∑ ys : Fin t → Row r k,
        @ite M (BankAccepts cmp step t xs (some (.next s)) ys) (Classical.propDecidable _)
          ((verifyRows family alu w p t xs s m ys).elim 0 g) 0) =
        ((OracleComp.interpret (spec := unifSpec) answers
          (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 g)).sum := by
  classical
  intro step k g
  rw [← sum_verifyCompiled family alu w p hp t s m hs g]
  apply Finset.sum_congr rfl
  intro xs _
  have h := clock_fits family alu w p t s xs hs.1
  let canonical := fun j => (trajectory step t xs (some (.next s)) j).row k
  have hy : ChecksPath cmp step t xs (some (.next s)) canonical :=
    (checksPath_iff cmp step t xs _ canonical h).mpr rfl
  have he : verifyRows family alu w p t xs s m canonical = verifyCompiled family alu w p t xs s m :=
    congrArg (sortGenerated w t m)
      (generateRows_eq cmp family alu w p t xs (.next s) canonical h hy)
  simp only [bankAccepts_iff, checksPath_iff cmp step t xs (some (.next s)) _ h, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact congrArg (fun o => o.elim 0 g) he

/-- Summation over ordinary Boolean witness strings preserves the native public path and
issued-job weights. The witness has exactly `t * (r + 2) * k` bits at the explicit width. -/
theorem sum_checkedBits {M : Type*} [AddCommMonoid M] (cmp : Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ)
    (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    let k := busWidth r w s.pc t
    let step := clockSignals family alu w p
    ∀ g : JobPath r → M,
      (∑ xs : Fin t → Slot w, ∑ y : BitString (t * ((r + 2) * k)),
        @ite M (BankAccepts cmp step t xs (some (.next s)) (rowBits r k t y))
          (Classical.propDecidable _)
          ((verifyRows family alu w p t xs s m (rowBits r k t y)).elim 0 g) 0) =
        ((OracleComp.interpret (spec := unifSpec) answers
          (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 g)).sum := by
  classical
  intro k step g
  rw [← sum_checked cmp family alu w p hp t s m hs g]
  apply Finset.sum_congr rfl
  intro xs _
  exact (rowBits r k t).sum_comp (fun ys => if BankAccepts cmp step t xs (some (.next s)) ys then
    (verifyRows family alu w p t xs s m ys).elim 0 g else (0 : M))

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

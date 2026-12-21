/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowSignals
public import CslibFrontier.Computability.WordRAM.Trace.PublicWiring
public import CslibFrontier.Computability.WordRAM.Trace.RowPacking
import all CslibFrontier.Computability.WordRAM.Trace.RowPacking

/-!
# Chronological checking of physical rows

Connect the clock signals and packed comparison bank to the native job sum.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl PublicWiring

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
  unfold cell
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
  rcases hz with ⟨hm, ha, hb, hc, hp, ho, hv⟩
  have hl : c.index ≤ B := by cases c <;> simp only [Column.index] <;> omega
  have hro : c.readReg z.current.regs ≤ B := by cases c <;> simp [Column.readReg, ho]
  have hrv : c.readReg z.arithmetic ≤ B := by cases c <;> simp [Column.readReg, hv]
  have hf : z.fault.toNat ≤ B := (Bool.toNat_le _).trans (by omega)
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
      by_cases hx : x = (false, 0) <;> simp [clockSignals, hx, paddingSignals, Small, hv]; omega
    | fault =>
      by_cases hx : x = (false, 0) <;> simp [clockSignals, hx, paddingSignals, Small]; omega
    | next s =>
      dsimp only [clockSignals, signals, tap, Small]
      obtain ⟨hm, ha', hb', hc'⟩ := unpack_bounds w (fun i => (joint family alu r w).eval
        interpretation (encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
          ((BitString.equivFin w).symm x.2)) (Fin.castAdd (r * w + 1) i))
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
      refine ⟨by omega, by exact ha'.le.trans (by omega), by exact hb'.le.trans (by omega),
        by exact hc'.le.trans (by omega), h .value, fun i => h (.reg i), fun i =>
          ((BitString.equivFin w _).isLt.le.trans hw).trans (by omega)⟩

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
    have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
    exact ((hs i).le.trans hw).trans (by dsimp [B]; omega)

/-- A parallel gate bank for the supplied word comparisons. Connect a block of ten
input words for each status, PC/return value, or register coordinate to be checked. -/
def bank (f : Family) (r k copies : ℕ) :
    Circuit signature (copies * (10 * k)) (copies * 1) :=
  (f.circuitry r k).replicate copies

/-- The output indexed by a copy is the physical wire tested by the path constraints. -/
theorem eval_bank (f : Family) (r k copies : ℕ) (v : Fin copies → Fin 10 → ℕ) (j : Fin copies) :
    BitString.block ((bank f r k copies).eval interpretation
      (BitString.blocksEquiv.symm (fun i => encode k (v i)))) j =
      (f.circuitry r k).eval interpretation (encode k (v j)) := by
  simp only [bank, Circuit.eval_replicate, block_blockMap]
  exact congrArg ((f.circuitry r k).eval interpretation)
    (congrFun (BitString.blocksEquiv.apply_symm_apply (fun i => encode k (v i))) j)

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
    have hn : readRow (ys 0) = z.successor := he ▸ read_computed z (hf 0).2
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
    have hnext : readRow (ys 0) = z.successor :=
      (checks_iff cmp k z (hf 0) _).mp hy.1 ▸ read_computed z (hf 0).2
    have htail {u : Result r} (hu : z.successor = some u) :
        generateRows family alu w p t (Fin.tail xs) u (Fin.tail ys) =
        generateWith w (compiledEvent family alu w p) t (Fin.tail xs) u :=
      ih (Fin.tail xs) u (Fin.tail ys)
        (fun j => by simpa only [trajectory, Fin.cons_succ, z, hu] using hf j.succ)
        (by simpa only [hnext, hu] using hy.2)
    have hsucc : z.successor = _ := clockSignals_successor family alu w p (some cur) (xs 0)
    cases cur with
    | next s =>
      cases he : compiledEvent family alu w p s (xs 0) with
      | none => simp [generateRows, generateWith, he]
      | some e =>
        have hz : z.successor = some e.next := by simp [hsucc, he]
        simp [generateRows, generateWith, he, hnext.trans hz, htail hz]
    | halt v =>
      by_cases hx : xs 0 = (false, 0)
      · have hz : z.successor = some (.halt v) := by simp [hsucc, hx]
        simp [generateRows, generateWith, hx, hnext.trans hz, htail hz]
      · simp [generateRows, generateWith, hx]
    | fault =>
      by_cases hx : xs 0 = (false, 0)
      · have hz : z.successor = some .fault := by simp [hsucc, hx]
        simp [generateRows, generateWith, hx, hnext.trans hz, htail hz]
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

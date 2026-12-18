/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.OutputBuses

/-!
# A shared instruction clock for the guessed state constraints

One chronological witness supplies the guessed PC, statuses and registers. One shared
instruction lookup supplies every action bus. Terminal selection and adjacency compare the
result against each successor column across the whole clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicClock

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring PublicBuses OutputBuses

/-- Join two bus streams in chronological order using pure wiring after both producers. -/
def join {n t a b : ℕ} (l : Circuit signature n (t * a)) (r : Circuit signature n (t * b)) :
    Circuit signature n (t * (a+b)) :=
  (Circuit.wiring signature (rowPins a b t)).comp (l.append r)

/-- Each joined block consists of its two source blocks in order. -/
theorem block_join {n t a b : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (x : BitString n) (j : Fin t) :
    BitString.block ((join l r).eval interpretation x) j =
      Fin.append (BitString.block (l.eval interpretation x) j)
        (BitString.block (r.eval interpretation x) j) := by
  funext i
  refine Fin.addCases (fun lo => ?_) (fun hi => ?_) i <;>
    simp only [join, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      BitString.block_apply, Function.comp_apply, rowPins, Equiv.symm_apply_apply,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- The primary inputs are the initial state, the guessed rows and the public slots. -/
abbrev clockWidth (D S t : ℕ) := (D + t*D) + t*S

/-- Separate prior row, next row and public slot for each tick. -/
def rowAux (D S t : ℕ) : Circuit signature (clockWidth D S t) (t * (D + (D + S))) :=
  let prior := (Circuit.wiring signature (Fin.castAdd (t*S))).comp (shiftRows D S t)
  let next := (Circuit.wiring signature (Fin.natAdd D)).comp
    (Circuit.wiring signature (Fin.castAdd (t*S)))
  let slots := Circuit.wiring signature (Fin.natAdd (D + t*D))
  join prior (join next slots)

private theorem take_left {a b : ℕ} (x : BitString a) (y : BitString b) :
    Fin.append x y ∘ Fin.castAdd _ = x := by funext i; simp

private theorem take_right {a b : ℕ} (x : BitString a) (y : BitString b) :
    Fin.append x y ∘ Fin.natAdd _ = y := by funext i; simp

/-- Each auxiliary row consists entirely of projections of the one chronological witness. -/
theorem block_rowAux {r k w t : ℕ} (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → Slot w) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    BitString.block ((rowAux (rowWidth r k) (w + 1) t).eval interpretation bits) j =
      Fin.append (packedRow (previous start ys j)) (Fin.append (packedRow (ys j))
        (Fin.append ((BitString.equivFin w).symm (xs j).2) (fun _ => (xs j).1))) := by
  dsimp only
  simp only [rowAux, block_join, Circuit.eval_comp, Circuit.eval_wiring, take_left, take_right]
  rw [eval_shiftRows start ys xs, take_left, block_rowBits_symm, block_rowBits_symm]
  simp only [slotBits, BitString.block_blocksEquiv_symm]

/-- Wire a clock-sized stream of actions to every comparison on the primary witness. -/
@[expose] def bindActions (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k t : ℕ)
    (run : Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * actionWidth r w)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * ((r + 2) * 1)) :=
  ((comparisonBank sel cmp r w k).replicate t).comp (join run (rowAux (rowWidth r k) (w + 1) t))

/-- Shared instruction lookup, action dispatch, terminal selection and state checks. -/
@[expose] def circuitry (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * ((r + 2) * 1)) :=
  bindActions sel cmp r w k t (actionClock addr family alu w k t h p)

/-- With one guessed witness and one shared program lookup, every output wire is the
exact comparison required for the semantic predecessor action and guessed successor. -/
theorem block_circuitry (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w pc t : ℕ}
    (p : List (Instruction .exact r)) (start : Row r (busWidth r w pc t))
    (ys : Fin t → Row r (busWidth r w pc t)) (xs : Fin t → Slot w) (j : Fin t)
    (i : Fin (r + 2)) :
    let k := busWidth r w pc t
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
    let z := clockSignals family alu w p (readRow (previous start ys j)) (xs j)
    let c := columnAt i
    BitString.block (BitString.block (clk.eval interpretation bits) j) i =
      (cmp.circuitry r k).eval interpretation
        (encode k (input z.action z.current z.arithmetic z.fault c (ys j c).val)) := by
  intro k bits clk z c
  let run := actionClock addr family alu w k t (word_le_busWidth _ _ _ _) p
  let pred := previous start ys j
  let out := BitString.block (run.eval interpretation bits) j
  have h : (pred .status).val = 0 → tap (candidate pred) out =
      signals family alu w p (candidate pred) (xs j) := fun h =>
    (actionClock_signals addr family alu (word_le_busWidth _ _ _ _) p xs start ys j).trans
      (actionSignals_running addr family alu p _ xs j h)
  simp only [clk, circuitry, bindActions, Circuit.eval_comp, Circuit.eval_replicate, block_blockMap,
    block_join, bits, block_rowAux]
  exact comparisonBank_correct sel cmp family alu p out pred (ys j) (xs j) i h

/-- Shifting the clock by one tick reads the first guessed row as its new initial row. -/
theorem previous_tail {r k t : ℕ} (a : Row r k) (ys : Fin (t + 1) → Row r k) (j : Fin t) :
    previous a ys j.succ = previous (ys 0) (Fin.tail ys) j := by
  by_cases h : j.val = 0
  · simp only [previous, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      h, ite_true]
    congr
  · simp only [previous, Fin.val_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, h,
      Fin.tail]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private theorem checksPath_iff {r k w : ℕ} (cmp : RowAdjacency.Family)
    (step : Option (Result r) → Slot w → Signals r) (t : ℕ) (xs : Fin t → Slot w)
    (start : Row r k) (ys : Fin t → Row r k) :
    ChecksPath cmp step t xs (readRow start) ys ↔
      ∀ j, Checks cmp k (step (readRow (previous start ys j)) (xs j)) (ys j) := by
  induction t generalizing start with
  | zero => simp [ChecksPath]
  | succ t ih =>
    rw [ChecksPath, Fin.forall_fin_succ, ih]
    simp only [previous_tail, Fin.tail]
    rfl

private theorem column_surjective {r : ℕ} (c : Column r) : ∃ i : Fin (r+2), columnAt i = c := by
  cases c with
  | status => exact ⟨0,rfl⟩
  | value => exact ⟨(0 : Fin (r+1)).succ,rfl⟩
  | reg i => exact ⟨i.succ.succ,rfl⟩

/-- All physical wires of the shared public clock agree with the chronological path predicate. -/
theorem all_circuitry_iff (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w pc t : ℕ}
    (p : List (Instruction .exact r)) (start : Row r (busWidth r w pc t))
    (ys : Fin t → Row r (busWidth r w pc t)) (xs : Fin t → Slot w) :
    let k := busWidth r w pc t
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
    (∀ j i, BitString.block (BitString.block (clk.eval interpretation bits) j) i 0 = true) ↔
      BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys := by
  dsimp only
  rw [bankAccepts_iff, checksPath_iff]
  simp only [block_circuitry, Checks]
  constructor
  · intro h j c
    obtain ⟨i,rfl⟩ := column_surjective c
    exact h j i
  · intro h j i
    exact h j (columnAt i)

/-- Acceptance of the actual shared lookup, opcode, terminal and adjacency gate outputs,
with one raw Boolean row witness and one input slot per tick. -/
@[expose] def Accepts (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : Prop :=
  let k := busWidth r w s.pc t
  let bits := Fin.append (Fin.append (packedRow (initialRow k s)) y) (slotBits xs)
  let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  ∀ j i, BitString.block (BitString.block (clk.eval interpretation bits) j) i 0 = true

/-- The real public clock yields exactly the native job-weighted path sum when the common sorter
checks memory records from the verified witness. This includes zero clocks and padded halts. -/
theorem sum_circuitry {M : Type*} [AddCommMonoid M] (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w) :
    let k := busWidth r w s.pc t
    ∀ g : JobPath r → M,
      (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r k),
        @ite M (Accepts addr sel cmp family alu w p t s xs y) (Classical.propDecidable _)
          ((verifyRows family alu w p t xs s m (rowBits r k t y)).elim 0 g) 0) =
        ((OracleComp.interpret (spec := unifSpec) answers
          (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 g)).sum := by
  classical
  intro k g
  rw [← sum_checkedBits cmp family alu w p hp t s m hs g]
  apply Finset.sum_congr rfl
  intro xs _
  apply Finset.sum_congr rfl
  intro y _
  have h := all_circuitry_iff addr sel cmp family alu p (initialRow k s) (rowBits r k t y) xs
  dsimp only at h
  rw [read_initialRow w t s hs.1, (rowBits r k t).symm_apply_apply y] at h
  exact if_congr h rfl rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PublicClock

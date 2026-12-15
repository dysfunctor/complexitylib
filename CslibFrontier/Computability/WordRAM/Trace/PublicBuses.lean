/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicWiring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Physical buses for the shared-fetch public circuit

The chronological Boolean row witness supplies the status, PC and register words
for the generated address and instruction circuits. The connections discard the high
register bits when the physical row is wider than a RAM word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicBuses

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring
open Turing.MultiTapeTM ComputableInPolyTime

private def headerPins (r k : ℕ) : Fin (2 * k) → Fin ((r + 2) * k) :=
  Fin.castLE (Nat.mul_le_mul_right k (by omega))

private def regPins (r w k : ℕ) (h : w ≤ k) : Fin (r * w) → Fin ((r + 2) * k) := fun u =>
  let pair := finProdFinEquiv.symm u
  finProdFinEquiv (pair.1.succ.succ,Fin.castLE h pair.2)

private theorem headerPins_eval {r k : ℕ} (y : Row r k) :
    packedRow y ∘ headerPins r k = header y := by
  funext u
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective u
  have he : headerPins r k (finProdFinEquiv (j,i)) =
      finProdFinEquiv ((Fin.castLE (by omega) j : Fin (r + 2)),i) := by
    apply Fin.ext
    simp [headerPins, finProdFinEquiv_apply_val]
  simp only [Function.comp_apply, he]
  change BitString.block (packedRow y) _ i = BitString.block (header y) j i
  rw [block_packedRow]
  simp only [header, buses, BitString.block_blocksEquiv_symm]
  fin_cases j
  · simp [columnAt, word, BitString.equivFin_symm_apply]
  · simp only [Fin.mk_one, Fin.isValue, BitString.equivFin_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (Fin.castLE (by omega) (1 : Fin 2) : Fin (r + 2)) = (0 : Fin (r + 1)).succ by rfl]
    simp only [columnAt, Fin.cases_succ, Fin.cases_zero]
    simp [word]

private theorem regPins_eval {r w k : ℕ} (h : w ≤ k) (y : Row r k) :
    packedRow y ∘ regPins r w k h = PublicControl.stateBus w (candidate y) := by
  funext u
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp only [Function.comp_apply, regPins, Equiv.symm_apply_apply]
  change BitString.block (packedRow y) j.succ.succ (Fin.castLE h i) =
    BitString.block (PublicControl.stateBus w (candidate y)) j i
  rw [block_packedRow,PublicControl.block_stateBus]
  simp [columnAt, candidate, word, BitString.equivFin_symm_apply,
    Nat.testBit_mod_two_pow, i.isLt]

/-- Project both physical headers and low register words from the same chronological row bits. -/
def prepare (r w k t : ℕ) (h : w ≤ k) :
    Circuit signature (t * ((r + 2) * k) + t * (w + 1)) (t * (2 * k) + t * (r * w + (w + 1))) :=
  let rows := Circuit.wiring signature (Fin.castAdd (t * (w + 1)))
  let slots := Circuit.wiring signature (Fin.natAdd (t * ((r + 2) * k)))
  let hs := ((Circuit.wiring signature (headerPins r k)).replicate t).comp rows
  let rs := ((Circuit.wiring signature (regPins r w k h)).replicate t).comp rows
  hs.append ((Circuit.wiring signature (rowPins (r * w) (w + 1) t)).comp (rs.append slots))

/-- Preparing all headers, registers and slots uses wires only. -/
theorem size_prepare (r w k t : ℕ) (h : w ≤ k) : (prepare r w k t h).size = 0 := by
  simp [prepare]

/-- Input claim and nondeterminism bits in chronological order. -/
@[expose] def slotBits {w t : ℕ} (xs : Fin t → Slot w) : BitString (t * (w + 1)) :=
  BitString.blocksEquiv.symm (fun j => Fin.append ((BitString.equivFin w).symm (xs j).2)
    (fun _ => (xs j).1))

private theorem rowPins_block {q n t : ℕ} (a : BitString (t * q)) (b : BitString (t * n))
    (j : Fin t) :
    BitString.block ((Fin.append a b) ∘ rowPins q n t) j =
      Fin.append (BitString.block a j) (BitString.block b j) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun h => ?_) i <;>
    simp only [BitString.block_apply, Function.comp_apply, rowPins, Equiv.symm_apply_apply,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- Every physical input of the shared fetch and running datapath comes from the indicated
raw guessed predecessor and its actual public choice/claim slot. -/
theorem eval_prepare {r w k t : ℕ} (h : w ≤ k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) :
    (prepare r w k t h).eval interpretation (Fin.append ((rowBits r k t).symm ys) (slotBits xs)) =
      Fin.append (BitString.blocksEquiv.symm (fun i => header (ys i)))
        (PublicControl.slotsBus (fun i => PublicControl.stateBus w (candidate (ys i))) xs) := by
  let rows := (rowBits r k t).symm ys
  have hr : Fin.append rows (slotBits xs) ∘ Fin.castAdd _ = rows := by funext i; simp
  have hs : Fin.append rows (slotBits xs) ∘ Fin.natAdd _ = slotBits xs := by funext i; simp
  dsimp only [rows] at hr hs
  simp only [prepare, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_replicate,
    Circuit.eval_wiring, hr, hs]
  congr 1
  · apply BitString.blocksEquiv.injective
    funext j
    simp only [BitString.blocksEquiv_apply, block_blockMap, BitString.block_blocksEquiv_symm]
    simp only [Circuit.eval_wiring, block_rowBits_symm, headerPins_eval]
  · apply BitString.blocksEquiv.injective
    funext j
    simp only [BitString.blocksEquiv_apply, rowPins_block, block_blockMap,
      PublicControl.block_slotsBus]
    simp only [Circuit.eval_wiring, block_rowBits_symm, regPins_eval, slotBits,
      BitString.block_blocksEquiv_symm]

private theorem regPins_val (r w k : ℕ) (h : w ≤ k) (i : Fin (r * w)) :
    (regPins r w k h i).val = i.val % w + k * (i.val / w + 2) := rfl

private theorem header_uniform {α : Type} {enc : α ↪ List Bool} {r k : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => (Circuit.wiring signature (headerPins (r a) (k a))).code)
      enc encCode := by
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' (const 2) hk)
  exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))

private theorem regs_uniform {α : Type} {enc : α ↪ List Bool} {r w k : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (h : ∀ a, w a ≤ k a) :
    ComputableInPolyTime (fun a => (Circuit.wiring signature
      (regPins (r a) (w a) (k a) (h a))).code) enc encCode := by
  apply Circuit.computableInPolyTime_code_wiring (unary_mul' hr hw)
  let ei := Circuit.encWithFinUnary enc (fun a => r a * w a)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have hv := hw.comp hp
  have hk' := hk.comp hp
  simp only [regPins_val]
  exact unary_to_binary.comp (unary_add' (unary_mod' hi hv)
    (unary_mul' hk' (unary_add' (unary_div' hi hv) (const 2))))

/-- Native uniform gate-code generation for projection and alignment of every public input
row, including the complete address and low-register buses. -/
theorem prepare_uniform {α : Type} {enc : α ↪ List Bool} {r w k t : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (h : ∀ a, w a ≤ k a) :
    ComputableInPolyTime (fun a => (prepare (r a) (w a) (k a) (t a) (h a)).code) enc encCode := by
  let n := fun a => (r a + 2) * k a
  have hn : ComputableInPolyTime n enc encUnary := unary_mul' (unary_add' hr (const 2)) hk
  have htn := unary_mul' ht hn
  have htw := unary_mul' ht (unary_add' hw (const 1))
  have htotal := unary_to_binary.comp (unary_add' htn htw)
  have left : ComputableInPolyTime (fun a => (Circuit.wiring signature
      (Fin.castAdd (t a * (w a + 1)) : Fin (t a * n a) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring htn
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  have right : ComputableInPolyTime (fun a => (Circuit.wiring signature
      (Fin.natAdd (t a * n a) : Fin (t a * (w a + 1)) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring htw
    let ei := Circuit.encWithFinUnary enc (fun a => t a * (w a + 1))
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    exact unary_to_binary.comp (unary_add' (htn.comp hp) hi)
  have he := Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hn) ht
    (header_uniform (r := r) hk)
  have hv := Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hn) ht
    (regs_uniform hr hw hk h)
  unfold prepare
  exact Circuit.computableInPolyTime_code_append htotal
    (Circuit.computableInPolyTime_code_comp htotal he left)
    (Circuit.computableInPolyTime_code_comp htotal
      (rowPins_uniform (unary_mul' hr hw) (unary_add' hw (const 1)) ht)
      (Circuit.computableInPolyTime_code_append htotal
        (Circuit.computableInPolyTime_code_comp htotal hv left) right))

/-- The shared frontend now consumes ordinary packed predecessor words and raw public slots. -/
@[expose] def fromRows (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family)
    {r : ℕ} (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (t * ((r + 2) * k) + t * (w + 1))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  (fetchActions addr family alu w k t p).comp (prepare r w k t h)

/-- Packing the native row data adds no gates to the shared instruction frontend. -/
theorem size_fromRows (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (h : w ≤ k)
    (p : List (Instruction .exact r)) :
    (fromRows addr family alu w k t h p).size = (fetchActions addr family alu w k t p).size := by
  simp [fromRows, size_prepare]

/-- Signals used by the checked public path come from the physical raw-input circuit. -/
theorem fromRows_signals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (xs : Fin t → Slot w) (ys : Fin t → Row r k) (j : Fin t) :
    let bits := Fin.append ((rowBits r k t).symm ys) (slotBits xs)
    let out := (fromRows addr family alu w k t h p).eval interpretation bits
    tap (candidate (ys j)) (BitString.block out j) = actionSignals addr family alu p ys xs j := by
  dsimp only
  rw [fromRows, Circuit.eval_comp, eval_prepare]
  rfl

/-- The initial row precedes slot zero; later slots read the previous guessed successor. -/
@[expose] def previous {r k t : ℕ} (start : Row r k) (ys : Fin t → Row r k) (j : Fin t) : Row r k :=
  if j.val = 0 then start else ys ⟨j.val - 1, by omega⟩

private def prefixPins (D t : ℕ) : Fin (t * D) → Fin (D + t * D) :=
  Fin.castLE (Nat.le_add_left _ _)

private theorem prefix_eval {r k t : ℕ} (start : Row r k) (ys : Fin t → Row r k) :
    Fin.append (packedRow start) ((rowBits r k t).symm ys) ∘ prefixPins ((r + 2) * k) t =
      (rowBits r k t).symm (previous start ys) := by
  funext u
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective u
  change _ = BitString.block ((rowBits r k t).symm (previous start ys)) j b
  rw [block_rowBits_symm]
  by_cases hj : j.val = 0
  · have he : prefixPins ((r + 2) * k) t (finProdFinEquiv (j,b)) =
        Fin.castAdd (t * ((r + 2) * k)) b := by
      apply Fin.ext; simp [prefixPins, finProdFinEquiv_apply_val, hj]
    simp [Function.comp_apply, he, previous, hj]
  · let i : Fin t := ⟨j.val - 1, by omega⟩
    have hu : j.val = i.val + 1 := by dsimp [i]; omega
    have he : prefixPins ((r + 2) * k) t (finProdFinEquiv (j,b)) =
        Fin.natAdd ((r + 2) * k) (finProdFinEquiv (i,b)) := by
      apply Fin.ext
      simp only [prefixPins, Fin.val_castLE, finProdFinEquiv_apply_val, Fin.val_natAdd, hu]
      ring
    simp only [Function.comp_apply, he, Fin.append_right, previous, hj, ite_false]
    exact congrFun (block_rowBits_symm ys i) b

/-- Shift the fixed initial and guessed rows into the shared frontend while retaining all
public slot bits. The last guessed row is consumed by the final comparison. -/
def shiftRows (D S t : ℕ) :
    Circuit signature ((D + t * D) + t * S) (t * D + t * S) :=
  ((Circuit.wiring signature (prefixPins D t)).comp
    (Circuit.wiring signature (Fin.castAdd (t * S)))).append
      (Circuit.wiring signature (Fin.natAdd (D + t * D)))

/-- Shifting the chronological witness is pure wiring. -/
theorem size_shiftRows (D S t : ℕ) : (shiftRows D S t).size = 0 := by simp [shiftRows]

/-- The predecessor wiring exactly implements the one-tick shift of guessed rows. -/
theorem eval_shiftRows {r k w t : ℕ} (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → Slot w) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    (shiftRows ((r + 2) * k) (w + 1) t).eval interpretation bits =
      Fin.append ((rowBits r k t).symm (previous start ys)) (slotBits xs) := by
  dsimp only
  have hf {a b : ℕ} (v : BitString a) (x : BitString b) :
      Fin.append v x ∘ Fin.castAdd _ = v := by funext i; simp
  have hr {a b : ℕ} (v : BitString a) (x : BitString b) :
      Fin.append v x ∘ Fin.natAdd _ = x := by funext i; simp
  simp only [shiftRows, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_wiring, hf, hr,
    prefix_eval]

/-- Generate every wire index in the chronological predecessor shift. -/
theorem shiftRows_uniform {α : Type} {enc : α ↪ List Bool} {D S t : α → ℕ}
    (hd : ComputableInPolyTime D enc encUnary) (hs : ComputableInPolyTime S enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => (shiftRows (D a) (S a) (t a)).code) enc encCode := by
  have htd := unary_mul' ht hd
  have hall := unary_add' hd htd
  have hts := unary_mul' ht hs
  have hin := unary_to_binary.comp (unary_add' hall hts)
  have hp : ComputableInPolyTime
      (fun a => (Circuit.wiring signature (prefixPins (D a) (t a))).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring htd
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  have left : ComputableInPolyTime (fun a => (Circuit.wiring signature
      (Fin.castAdd (t a * S a) : Fin (D a + t a * D a) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring hall
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  have right : ComputableInPolyTime (fun a => (Circuit.wiring signature
      (Fin.natAdd (D a + t a * D a) : Fin (t a * S a) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring hts
    let ei := Circuit.encWithFinUnary enc (fun a => t a * S a)
    have ha := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    exact unary_to_binary.comp (unary_add' (hall.comp ha) hi)
  exact Circuit.computableInPolyTime_code_append hin
    (Circuit.computableInPolyTime_code_comp hin hp left) right

/-- The full action computation starts from one initial state, one guessed successor row
per clock tick, and the public slots; predecessor rows are never supplied twice. -/
@[expose] def actionClock (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (h : w ≤ k)
    (p : List (Instruction .exact r)) :
    Circuit signature (((r + 2) * k + t * ((r + 2) * k)) + t * (w + 1))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  (fromRows addr family alu w k t h p).comp (shiftRows ((r + 2) * k) (w + 1) t)

/-- The circuit uses the correct preceding guess at every clock position. -/
theorem actionClock_signals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (xs : Fin t → Slot w) (start : Row r k) (ys : Fin t → Row r k) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let out := (actionClock addr family alu w k t h p).eval interpretation bits
    tap (candidate (previous start ys j)) (BitString.block out j) =
      actionSignals addr family alu p (previous start ys) xs j := by
  dsimp only
  rw [actionClock, Circuit.eval_comp, eval_shiftRows, fromRows_signals]

/-- The clock's explicit bus width has room for every native register word. -/
theorem word_le_busWidth (r w pc t : ℕ) : w ≤ busWidth r w pc t := by
  unfold busWidth
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hw : 2 ^ w ≤ 16 + 2 ^ (w + 1) + r + 1 + pc + t := by omega
  exact ((Nat.le_log2 (by omega)).mpr hw).trans (Nat.le_succ _)

/-- The initial status, PC and registers, encoded in the public witness's row format. -/
def initialRow {r : ℕ} (k : ℕ) (s : Registers r) : Row r k :=
  fun c => Fin.ofNat _ (c.observe (some (.next s)))

/-- Decoding the encoded initial state at the explicit clock width restores all native words. -/
theorem read_initialRow {r : ℕ} (w t : ℕ) (s : Registers r)
    (hs : ∀ i, Fits w (s.regs i)) :
    readRow (initialRow (busWidth r w s.pc t) s) = some (.next s) := by
  let k := busWidth r w s.pc t
  have hpc : s.pc < 2 ^ k := (Nat.le_add_right_of_le (Nat.le_add_left _ _)).trans_lt
    (show 16 + 2 ^ (w + 1) + r + 1 + s.pc + t < 2 ^ k from Nat.lt_log2_self)
  have hv (c : Column r) : (initialRow k s c).val = c.observe (some (.next s)) := by
    apply Nat.mod_eq_of_lt
    cases c with
    | status => exact Nat.two_pow_pos _
    | value => exact hpc
    | reg i => exact (hs i).trans_le (Nat.pow_le_pow_right (by decide) (word_le_busWidth _ _ _ _))
  change readRow (initialRow k s) = _
  simp only [readRow, hv, Column.observe]

/-- The compiled action outputs from a single raw Boolean witness coincide with the
native running step at every row whose physical status is active. -/
theorem actionClock_running (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r w t : ℕ} (p : List (Instruction .exact r)) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * ((r + 2) * busWidth r w s.pc t))) (j : Fin t) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    let prior := previous start (rowBits r k t y) j
    let bits := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
    let clk := actionClock addr family alu w k t (word_le_busWidth _ _ _ _) p
    (prior .status).val = 0 →
      tap (candidate prior) (BitString.block (clk.eval interpretation bits) j) =
        signals family alu w p (candidate prior) (xs j) := by
  intro k start prior bits clk h
  have he := actionClock_signals addr family alu (word_le_busWidth r w s.pc t) p xs start
    (rowBits r k t y) j
  rw [Equiv.symm_apply_apply] at he
  exact he.trans (actionSignals_running addr family alu p _ xs j h)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicBuses

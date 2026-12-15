/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowAdjacency
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Uniform public RAM row wiring

A generated circuit turns each guessed status and PC into a request to the single shared
instruction table. Terminal and rejected rows request its one-past-end sentinel. A second
generated circuit selects the running datapath or canonical terminal action before the
physical checks on each guessed successor word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev params := encProd encNat encUnary

/-- Uniform gates for a tape transformation with a binary parameter and unary width. -/
structure BusFamily (n m : ℕ × ℕ → ℕ) (tape : ℕ × ℕ → List Bool → List Bool) where
  /-- Physical multi-output circuit. -/
  circuitry : (p : ℕ × ℕ) → Circuit signature (n p) (m p)
  /-- Native polynomial-time generation of all gates and outputs. -/
  uniform : ComputableInPolyTime (fun p => (circuitry p).code) (encProd encNat encUnary) encCode
  /-- Uniform polynomial gate bound. -/
  bound : Polynomial ℕ
  /-- Size on the complete parameter encoding. -/
  size_le : ∀ p, (circuitry p).size ≤ bound.eval (2 * (encNat p.1).length + 1 + p.2)
  /-- Correctness at every input, including invalid guesses. -/
  correct : ∀ p x, List.ofFn ((circuitry p).eval interpretation x) = tape p (List.ofFn x)

private theorem compile {n m : ℕ × ℕ → ℕ} {tape : ℕ × ℕ → List Bool → List Bool}
    (hn : ComputableInPolyTime n params encUnary) (hm : ComputableInPolyTime m params encUnary)
    (ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => tape p.1 p.2)
      (encProd params encBits) encBits) (hlen : ∀ p u, (tape p u).length = m p) :
    Nonempty (BusFamily n m tape) := by
  obtain ⟨cs,P,hc,hs,ho⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm ht (fun p u _ => hlen p u)
  refine ⟨⟨cs,hc,P,?_,?_⟩⟩
  · intro p; simpa [params, length_encProd, encUnary_apply] using hs p
  · intro p x
    simpa only [Complexity.evalCircuitOutputs_code] using ho p (List.ofFn x) (by simp)

/-- Parallel array of equal-width word buses. -/
@[expose] def buses {N : ℕ} (k : ℕ) (v : Fin N → ℕ) : BitString (N * k) :=
  BitString.blocksEquiv.symm (fun i => word k (v i))

private def getWord (k : ℕ) (u : List Bool) (i : ℕ) : ℕ :=
  ofBits (BitString.listBlock k u i)

private theorem getWord_buses {N k : ℕ} (v : Fin N → ℕ) (i : Fin N) (hi : Fits k (v i)) :
    getWord k (List.ofFn (buses k v)) i.val = v i := by
  have hh := congrFun (BitString.blocksEquiv.apply_symm_apply (fun j => word k (v j))) i
  change BitString.block (buses k v) i = _ at hh
  simp only [getWord, BitString.listBlock_ofFn, hh, ofBits_ofFn, word, Equiv.apply_symm_apply,
    Fin.val_ofNat, Nat.mod_eq_of_lt hi]

private theorem getWord_poly {α : Type} {enc : α ↪ List Bool} {k : α → ℕ} {u : α → List Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hu : ComputableInPolyTime u enc encBits) (i : ℕ) :
    ComputableInPolyTime (fun p => getWord (k p) (u p) i) enc encNat :=
  bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hu (unary_mul' (const i) hk)) hk)

/-- Compute the capped address of a running row, or the reserved address of an inactive row. -/
def addressTape (p : ℕ × ℕ) (u : List Bool) : List Bool :=
  BitString.lowBits (pcBits p.1) (if getWord p.2 u 0 = 0 then min (getWord p.2 u 1) p.1 else p.1)

/-- Generated address-request circuit, with fields for the guessed status and PC. -/
abbrev AddressFamily := BusFamily (fun p => 2 * p.2) (fun p => pcBits p.1) addressTape

/-- Compile real address-request gates from binary ROM length and unary physical row width. -/
theorem exists_address : Nonempty AddressFamily := by
  have hl := fst encNat encUnary
  have hk := snd encNat encUnary
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => pcBits p.1) params encUnary := by
    unfold pcBits; exact binary_clog_two.comp (binary_add' hl (const 1))
  apply compile (unary_mul' (const 2) hk) hbits _ (by simp [addressTape])
  let par := fst params encBits
  have hlen := hl.comp par
  have hx := snd params encBits
  have h0 := getWord_poly (hk.comp par) hx 0
  have h1 := getWord_poly (hk.comp par) hx 1
  unfold addressTape
  apply bitsLow (hbits.comp par)
  exact ite_decide (by fun_prop) (binary_min' h1 hlen) hlen

/-- Read the two certified header fields in physical bit order. -/
@[expose] def header {r k : ℕ} (y : Row r k) : BitString (2 * k) :=
  buses k ![(y .status).val,(y .value).val]

private theorem lowBits_word (n x : ℕ) (h : Fits n x) :
    BitString.lowBits n x = List.ofFn (word n x) := by
  have e : (Fin.ofNat (2 ^ n) x) = (⟨x,h⟩ : Fin (2 ^ n)) := Fin.ext (Nat.mod_eq_of_lt h)
  unfold word
  rw [e]
  exact BitString.lowBits_eq_ofFn_equivFin_symm n (⟨x,h⟩ : Fin (2 ^ n))

/-- The computed address is exact, including the out-of-bounds and terminal cases. -/
theorem address_correct (f : AddressFamily) {r k : ℕ} (L : ℕ) (y : Row r k) :
    (f.circuitry (L,k)).eval interpretation (header y) =
      word (pcBits L) (if (y .status).val = 0 then min (y .value).val L else L) := by
  apply List.ofFn_inj.mp
  rw [f.correct]
  have h0 := getWord_buses (k := k) ![(y .status).val,(y .value).val] 0 (y .status).isLt
  have h1 := getWord_buses (k := k) ![(y .status).val,(y .value).val] 1 (y .value).isLt
  simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  unfold header
  simp only [addressTape, h0, h1]
  apply lowBits_word
  split <;> exact (by first | exact (min_le_right _ _).trans_lt (pc_table_bounds L).1
                            | exact (pc_table_bounds L).1)

/-- Prepare an entire clock of ROM requests, one generated address block per slot. -/
def addresses (f : AddressFamily) (L k t : ℕ) : Circuit signature (t * (2 * k)) (t * pcBits L) :=
  (f.circuitry (L,k)).replicate t

/-- Gate-code generation for the whole address bank. -/
theorem addresses_uniform (f : AddressFamily) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (addresses f p.1.1 p.1.2 p.2).code)
      (encProd (encProd encNat encUnary) encUnary) encCode := by
  have hp := fst params encUnary
  have hk := (snd encNat encUnary).comp hp
  exact Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp (unary_mul' (const 2) hk))
    (snd params encUnary) (f.uniform.comp hp)

/-- Attach the generated address bank to one shared ROM and all of its request outputs. -/
@[expose] def fetchRows (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (t * (2 * k)) (t * aluWidth w) :=
  (fetch w t p).comp (addresses f p.length k t)

/-- The complete address preparation has additive per-row cost and keeps the single ROM. -/
theorem size_fetchRows (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    (fetchRows f w k t p).size ≤ (fetch w t p).size +
      t * f.bound.eval (2 * (encNat p.length).length + 1 + k) := by
  simp only [fetchRows, addresses, Circuit.size_comp, Circuit.size_replicate]
  have h := Nat.mul_le_mul_left t (f.size_le (p.length,k))
  dsimp only at h
  omega

/-- The shared instruction fetch on raw row headers returns the requested native instruction.
A terminal row always selects the faulting sentinel, even when its value aliases a valid PC. -/
theorem fetchRows_correct (f : AddressFamily) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (j : Fin t) :
    let bits := BitString.blocksEquiv.symm (fun i => header (ys i))
    BitString.block ((fetchRows f w k t p).eval interpretation bits) j =
      decoded w (fields (if ((ys j) .status).val = 0 then p[((ys j) .value).val]? else none)) := by
  dsimp only
  rw [fetchRows, Circuit.eval_comp, eval_fetch, addresses, Circuit.eval_replicate, block_blockMap]
  simp only [BitString.block_blocksEquiv_symm, address_correct]
  have cap : Fits (pcBits p.length)
      (if ((ys j) .status).val = 0 then min ((ys j) .value).val p.length else p.length) := by
    split
    · exact (min_le_right _ _).trans_lt (pc_table_bounds _).1
    · exact (pc_table_bounds _).1
  simp only [word, Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt cap]
  split
  · by_cases hs : ((ys j) .value).val < p.length
    · rw [min_eq_left hs.le]
    · rw [min_eq_right (by omega),
        List.getElem?_eq_none (by omega : p.length ≤ ((ys j) .value).val)]
      simp
  · simp

private def words (k : ℕ) (v : Fin 10 → ℕ) : List Bool :=
  (List.finRange 10).flatMap (fun i => BitString.lowBits k (v i))

private theorem words_poly {α : Type} {enc : α ↪ List Bool} {k : α → ℕ}
    (v : α → Fin 10 → ℕ) (hk : ComputableInPolyTime k enc encUnary)
    (hv : ∀ i, ComputableInPolyTime (fun x => v x i) enc encNat) :
    ComputableInPolyTime (fun x => words (k x) (v x)) enc encBits := by
  suffices ∀ is : List (Fin 10), ComputableInPolyTime
      (fun x => is.flatMap (fun i => BitString.lowBits (k x) (v x i))) enc encBits from
    this (List.finRange 10)
  intro is
  induction is with
  | nil => exact const []
  | cons i is ih => exact bitsAppend (bitsLow hk (hv i)) ih

private theorem words_eq {k : ℕ} (v : Fin 10 → ℕ) (h : ∀ i, Fits k (v i)) :
    words k v = List.ofFn (buses k v) := by
  rw [buses, BitString.ofFn_blocksEquiv_symm]
  simp only [words, List.flatMap_def, List.ofFn_eq_map, lowBits_word k _ (h _)]

/-- Terminal selection on thirteen physical words. The first ten words are an unchanged
running comparison. The final three are the prior status, load claim, and binary choice. -/
@[expose] def normalize (v : Fin 13 → ℕ) (i : Fin 10) : ℕ :=
  if v 10 = 0 then v (Fin.castLE (by decide) i)
  else
    let ok := v 11 = 0 ∧ v 12 = 0
    let mode := if ok then (if v 10 = 1 then 4 else if v 10 = 2 then 2 else 0) else 0
    let a := if ok ∧ v 10 = 1 then v 5 else 0
    if i = 0 then mode else if i = 1 then a else if i = 4 then v 4 else if i = 9 then v 9 else 0

/-- Tape evaluator selecting the complete inputs of one successor-word comparator. -/
def selectTape (p : ℕ × ℕ) (u : List Bool) : List Bool :=
  words p.2 (normalize (fun i => getWord p.2 u i.val))

/-- The row width controls both the terminal selector and its physical output buses. -/
abbrev SelectFamily := BusFamily (fun p => 13 * p.2) (fun p => 10 * p.2) selectTape

/-- Generate the terminal/active choice gates, including both canonical padding tests. -/
theorem exists_select : Nonempty SelectFamily := by
  have hk := snd encNat encUnary
  apply compile (unary_mul' (const 13) hk) (unary_mul' (const 10) hk) _ ?_
  · let par := fst params encBits
    have hw := hk.comp par
    have hu := snd params encBits
    apply words_poly _ hw
    intro i
    have hv (j : Fin 13) := getWord_poly hw hu j.val
    have hcmp := hv (Fin.castLE (by decide) i)
    have h4 := hv 4
    have h5 := hv 5
    have h9 := hv 9
    have h10 := hv 10
    have h11 := hv 11
    have h12 := hv 12
    unfold normalize
    dsimp only
    apply ite_decide (by fun_prop) hcmp
    split_ifs <;> fun_prop
  · intro p u
    unfold selectTape words
    simp [List.length_flatMap]
    omega

/-- On representable input and output words the generated selector implements the numerical
selection on physical wires. -/
theorem select_correct (f : SelectFamily) (k : ℕ) (v : Fin 13 → ℕ)
    (hi : ∀ i, Fits k (v i)) (ho : ∀ i, Fits k (normalize v i)) :
    (f.circuitry (0,k)).eval interpretation (buses k v) = buses k (normalize v) := by
  apply List.ofFn_inj.mp
  rw [f.correct, selectTape]
  have hr : (fun i : Fin 13 => getWord k (List.ofFn (buses k v)) i.val) = v :=
    funext (fun i => getWord_buses v i (hi i))
  dsimp only
  rw [hr]
  exact words_eq _ ho

/-- Interpret the PC and register lanes of a guessed row as running inputs to the datapath. -/
@[expose] def candidate {r k : ℕ} (y : Row r k) : Registers r :=
  ⟨(y .value).val, fun i => (y (.reg i)).val⟩

/-- Wires into the selector. Terminal rows carry a physical return value on the same
header bus that carries the running PC. -/
@[expose] def appendHeader (active : Fin 10 → ℕ) (status claim bit : ℕ) : Fin 13 → ℕ :=
  Fin.append active ![status,claim,bit]

private theorem append_low (v : Fin 10 → ℕ) (s q b : ℕ) (i : Fin 10) :
    appendHeader v s q b (Fin.castLE (by decide) i) = v i := Fin.append_left _ _ _

private theorem append_read {r k w : ℕ} (y : Row r k) (slot : Slot w) (e : PublicControl.Packet)
    (ar : Fin r → ℕ) (fault : Bool) (c : Column r) (g : ℕ) :
    let v := appendHeader (input e (candidate y) ar fault c g) (y .status).val
      slot.2.val slot.1.toNat
    v 10 = (y .status).val ∧ v 11 = slot.2.val ∧ v 12 = slot.1.toNat ∧
      v 5 = (y .value).val ∧ v 4 = c.index ∧ v 9 = g := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Physical running, terminal and rejected inputs before selecting the action. -/
@[expose] def selectorInputs {r k w : ℕ} (y : Row r k) (slot : Slot w) (run : Signals r)
    (c : Column r) (g : ℕ) : Fin 13 → ℕ :=
  appendHeader (input run.action (candidate y) run.arithmetic run.fault c g)
    (y .status).val slot.2.val slot.1.toNat

private theorem terminal_input {r : ℕ} (m a : ℕ) (c : Column r) (g : ℕ) (i : Fin 10) :
    let z := paddingSignals (r := r) m a
    input z.action z.current z.arithmetic z.fault c g i =
      (if i = 0 then m else if i = 1 then a else if i = 4 then c.index
       else if i = 9 then g else 0) := by
  fin_cases i <;> cases c <;> simp [input, paddingSignals, Column.readReg]

/-- The generated selector recovers exactly the comparison inputs of the native path.
The running circuit's outputs can be arbitrary on inactive slots. -/
theorem normalize_clock {r k w : ℕ} (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (y : Row r k) (x : Slot w) (ar : Signals r)
    (hr : (y .status).val = 0 → ar = signals family alu w p (candidate y) x)
    (c : Column r) (g : ℕ) :
    let z := clockSignals family alu w p (readRow y) x
    normalize (selectorInputs y x ar c g) =
      input z.action z.current z.arithmetic z.fault c g := by
  dsimp only
  let v := selectorInputs y x ar c g
  obtain ⟨hs,hq,hb,hp,hl,hg⟩ := append_read y x ar.action ar.arithmetic ar.fault c g
  change v 10 = _ at hs
  change v 11 = _ at hq
  change v 12 = _ at hb
  change v 5 = _ at hp
  change v 4 = _ at hl
  change v 9 = _ at hg
  change normalize v = _
  have hslot : x.2 = 0 ∧ x.1 = false ↔ x = (false,0) :=
    ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl,rfl⟩⟩
  funext i
  by_cases hzero : (y .status).val = 0
  · have hcur : readRow y = some (.next (candidate y)) := by simp [readRow,hzero,candidate]
    simp only [normalize, hs, hzero, ite_true, hcur, clockSignals]
    rw [show v (Fin.castLE (by decide) i) =
      input ar.action (candidate y) ar.arithmetic ar.fault c g i from append_low _ _ _ _ _]
    rw [hr hzero, signals_current]
  · have hrest (z : Signals r) (m a : ℕ) (h : z = paddingSignals m a) :
        input z.action z.current z.arithmetic z.fault c g i =
        (if i = 0 then m else if i = 1 then a else if i = 4 then c.index
         else if i = 9 then g else 0) := h ▸ terminal_input m a c g i
    rcases hv : (y .status).val with _ | n
    · contradiction
    cases n with
    | zero =>
      by_cases hx : x = (false,0) <;>
        simp [normalize, hs, hq, hb, hp, hl, hg, hv, hslot, hx, readRow, clockSignals,
          hrest _ _ _ rfl]
    | succ n =>
      cases n with
      | zero =>
        by_cases hx : x = (false,0) <;>
          simp [normalize, hs, hq, hb, hl, hg, hv, hslot, hx, readRow, clockSignals,
            hrest _ _ _ rfl]
      | succ n =>
        by_cases hx : x = (false,0) <;>
          simp [normalize, hs, hq, hb, hl, hg, hv, hslot, hx, readRow, clockSignals,
            hrest _ _ _ rfl]

/-- Select the correct ten-word action and then test the actual successor word. -/
@[expose] def comparison (sel : SelectFamily) (cmp : RowAdjacency.Family) (r k : ℕ) :
    Circuit signature (13 * k) 1 :=
  (cmp.circuitry r k).comp (sel.circuitry (0,k))

/-- Native gate-code generation for terminal selection and the downstream comparator. -/
theorem comparison_uniform (sel : SelectFamily) (cmp : RowAdjacency.Family) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (comparison sel cmp p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  have hk := snd encUnary encUnary
  have hsel : ComputableInPolyTime (fun p : ℕ × ℕ => (sel.circuitry (0,p.2)).code)
      (encProd encUnary encUnary) encCode := sel.uniform.comp ((const (encOut := encNat) 0).prod hk)
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_mul' (const 13) hk))
    cmp.uniform hsel

/-- Action selection and adjacency contribute independent per-column gate costs. -/
theorem size_comparison (sel : SelectFamily) (cmp : RowAdjacency.Family) (r k : ℕ) :
    (comparison sel cmp r k).size ≤ sel.bound.eval (2 * (encNat 0).length + 1 + k) +
      cmp.bound.eval (2 * r + 1 + k) := by
  simpa [comparison] using Nat.add_le_add (sel.size_le (0,k)) (cmp.size_le r k)

private theorem rowPins_val (q n t : ℕ) (i : Fin (t * (q + n))) :
    (rowPins q n t i).val = if i.val % (q + n) < q then
      i.val % (q + n) + q * (i.val / (q + n))
    else t * q + ((i.val % (q + n) - q) + n * (i.val / (q + n))) := by
  have hd : ((finProdFinEquiv.symm i).1 : ℕ) = i.val / (q + n) := rfl
  have hm : ((finProdFinEquiv.symm i).2 : ℕ) = i.val % (q + n) := rfl
  rw [← hd, ← hm]
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [rowPins, Equiv.symm_apply_apply]
  refine Fin.addCases (fun l => ?_) (fun h => ?_) b <;>
    simp [finProdFinEquiv_apply_val]

/-- Native generation of every fetched/auxiliary interleaving wire. -/
theorem rowPins_uniform {α : Type} {enc : α ↪ List Bool} {q n t : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun p => (Circuit.wiring signature (rowPins (q p) (n p) (t p))).code)
      enc encCode := by
  have hm := unary_mul' ht (unary_add' hq hn)
  apply Circuit.computableInPolyTime_code_wiring hm
  let ei := Circuit.encWithFinUnary enc (fun p => t p * (q p + n p))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
  have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
  have ha := hq.comp hp
  have hb := hn.comp hp
  have hc := ht.comp hp
  have hm := unary_mod' hi (unary_add' ha hb)
  have hd := unary_div' hi (unary_add' ha hb)
  simp only [rowPins_val]
  exact unary_to_binary.comp (ite_decide (unary_lt' hm ha) (unary_add' hm (unary_mul' ha hd))
    (unary_add' (unary_mul' hc ha) (unary_add' (unary_sub' hm ha) (unary_mul' hb hd))))

/-- Generate all gates and interleaving wire numbers joining a shared program fetch to the
replicated datapath. Both producer gate codes can be supplied as uniform input functions. -/
theorem afterFetch_uniform {α : Type} {enc : α ↪ List Bool} {a q n m t : α → ℕ}
    {rom : (p : α) → Circuit signature (t p * a p) (t p * q p)}
    {c : (p : α) → Circuit signature (q p + n p) (m p)}
    (ha : ComputableInPolyTime a enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hr : ComputableInPolyTime (fun p => (rom p).code) enc encCode)
    (hc : ComputableInPolyTime (fun p => (c p).code) enc encCode) :
    ComputableInPolyTime (fun p => (afterFetch (t p) (rom p) (c p)).code) enc encCode := by
  have hta := unary_mul' ht ha
  have htn := unary_mul' ht hn
  have htotal := unary_to_binary.comp (unary_add' hta htn)
  have left : ComputableInPolyTime (fun p => (Circuit.wiring signature
      (Fin.castAdd (t p * n p) : Fin (t p * a p) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring hta
    exact Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := _))
  have right : ComputableInPolyTime (fun p => (Circuit.wiring signature
      (Fin.natAdd (t p * a p) : Fin (t p * n p) → _)).code) enc encCode := by
    apply Circuit.computableInPolyTime_code_wiring htn
    let ei := Circuit.encWithFinUnary enc (fun p => t p * n p)
    have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := ei))
    have hi := Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := ei))
    exact unary_to_binary.comp (unary_add' (hta.comp hp) hi)
  unfold afterFetch
  exact Circuit.computableInPolyTime_code_comp htotal
    (Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp (unary_add' hq hn)) ht hc)
    (Circuit.computableInPolyTime_code_comp htotal (rowPins_uniform hq hn ht)
      (Circuit.computableInPolyTime_code_append htotal
        (Circuit.computableInPolyTime_code_comp htotal hr left) right))

/-- Address selection, one shared instruction table, and the complete running datapath. -/
@[expose] def fetchActions (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (t * (2 * k) + t * (r * w + (w + 1)))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  afterFetch t (fetchRows addr w k t p) (PublicControl.joint family alu r w)

/-- The shared frontend pays once for instruction fetch, plus one address and one running
datapath circuit for each clock slot. -/
theorem size_fetchActions (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (p : List (Instruction .exact r)) :
    (fetchActions addr family alu w k t p).size ≤ (fetch w t p).size +
      t * (addr.bound.eval (2 * (encNat p.length).length + 1 + k) +
        (family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w))) := by
  rw [fetchActions, size_afterFetch]
  have h : (PublicControl.joint family alu r w).size ≤
      family.bound.eval (2 * r + 1 + w) + alu.bound.eval (2 * r + 1 + w) := by
    simpa [PublicControl.size_joint, length_encProd, encUnary_apply] using
      Nat.add_le_add (family.size_le r w) (alu.size_le r w)
  exact (Nat.add_le_add (size_fetchRows addr w k t p) (Nat.mul_le_mul_left t h)).trans_eq
    (by ring)

/-- Full physical action outputs across the submitted row headers and input slots. -/
@[expose] def actionSignals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) : Signals r :=
  let headers := BitString.blocksEquiv.symm (fun i => header (ys i))
  let aux := PublicControl.slotsBus (fun i => PublicControl.stateBus w (candidate (ys i))) xs
  let out := (fetchActions addr family alu w k t p).eval interpretation (Fin.append headers aux)
  tap (candidate (ys j)) (BitString.block out j)

/-- A running row's physical outputs are exactly the semantic signals of that instruction. -/
theorem actionSignals_running (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (p : List (Instruction .exact r))
    (ys : Fin t → Row r k) (xs : Fin t → Slot w) (j : Fin t) (h : ((ys j) .status).val = 0) :
    actionSignals addr family alu p ys xs j = signals family alu w p (candidate (ys j)) (xs j) := by
  simp only [actionSignals, fetchActions, block_afterFetch, fetchRows_correct, h, ite_true,
    PublicControl.block_slotsBus, signals, PublicControl.encodeInputs, candidate]

/-- The physical comparison fed by a whole clock's fetch and running datapaths tests the
same adjacency wire as the original path checker, on active and padded rows. -/
theorem comparison_afterFetch (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r k w t : ℕ} (p : List (Instruction .exact r)) (ys : Fin t → Row r k)
    (xs : Fin t → Slot w) (j : Fin t) (c : Column r) (g : ℕ) :
    let run := actionSignals addr family alu p ys xs j
    let v := selectorInputs (ys j) (xs j) run c g
    let z := clockSignals family alu w p (readRow (ys j)) (xs j)
    (∀ i, Fits k (v i)) → (∀ i, Fits k (input z.action z.current z.arithmetic z.fault c g i)) →
      (comparison sel cmp r k).eval interpretation (buses k v) =
        (cmp.circuitry r k).eval interpretation
          (RowAdjacency.encode k (input z.action z.current z.arithmetic z.fault c g)) := by
  intro run v z hi ho
  have he : normalize v = input z.action z.current z.arithmetic z.fault c g :=
    normalize_clock family alu p (ys j) (xs j) run (actionSignals_running addr family alu p ys xs j)
      c g
  rw [comparison, Circuit.eval_comp, select_correct sel k v hi (he ▸ ho), he]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

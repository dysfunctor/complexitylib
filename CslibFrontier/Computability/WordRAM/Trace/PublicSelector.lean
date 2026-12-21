/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowClock
import all CslibFrontier.Computability.WordRAM.Trace.PublicWiring
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Selector wiring for chronological comparisons

Normalize the running inputs and the terminal padding before invoking the comparison bank.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open Turing.MultiTapeTM ComputableInPolyTime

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

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

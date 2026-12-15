/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalIngress
public import CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
public import CslibFrontier.Computability.WordRAM.Trace.InstructionROM
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalIngress
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.CheckerPins
import Mathlib.Data.List.OfFn

/-!
# Literal native graph descriptions from the checked public Boolean circuit

The normalized description consists of two lists of binary natural numbers. The
first list holds three words for each gate and output in circuit order: the arity,
the first wire and the second wire. Missing wire columns are zero. The second
list holds the literal gate operation words in circuit order.

* `graphDescription_uniform`: the standard Boolean circuit code produces the
  normalized description in polynomial multitape time.
* `DescriptionImage.padded` and `DescriptionImage.gates`: a literal word memory
  image of the two lists satisfies both native graph phases' input contracts.
* `publicGraphDescription_uniform`: the checked public trace circuit generates
  the normalized description uniformly.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime Jobs.CheckerPins

/-- The raw literal De Morgan circuit code contains gates and designated outputs. -/
abbrev GateDescription := List (Circuits.Boolean.Op × List ℕ) × List ℕ

private def paddedGate (g : Circuits.Boolean.Op × List ℕ) : List ℕ :=
  [g.2.length, g.2.getD 0 0, g.2.getD 1 0]

private def paddedOutput (w : ℕ) : List ℕ := [1, w, 0]

/-- Exact padded consumer-source words and the native gate-operation words of a Boolean code. -/
def graphDescription (d : GateDescription) : List ℕ × List ℕ :=
  (d.1.flatMap paddedGate ++ d.2.flatMap paddedOutput, d.1.map (fun g => g.1.toNat))

private theorem paddedGate_uniform :
    ComputableInPolyTime paddedGate encGate (encList encNat) := by
  let ga := snd encOp (encList encNat)
  have hl := unary_to_binary.comp ((length_list encNat).comp ga)
  have h₀ := listGetDWithInput ga (const 0) 0
  have h₁ := listGetDWithInput ga (const 1) 0
  unfold paddedGate
  exact (cons encNat).comp (hl.prod ((cons encNat).comp
    (h₀.prod ((cons encNat).comp (h₁.prod (const []))))))

private theorem paddedOutput_uniform :
    ComputableInPolyTime paddedOutput encNat (encList encNat) :=
  (cons encNat).comp ((const 1).prod ((cons encNat).comp
    (id'.prod (const [0]))))

/-- Normalize the actual encoded gate list and designated outputs in polynomial time. -/
theorem graphDescription_uniform :
    ComputableInPolyTime graphDescription encCode (encProd (encList encNat) (encList encNat)) := by
  let gates := fst (encList encGate) (encList encNat)
  let outs := snd (encList encGate) (encList encNat)
  let flat := flatten encNat
  have hg := flat.comp ((map paddedGate_uniform).comp gates)
  have ho := flat.comp ((map paddedOutput_uniform).comp outs)
  have hop : ComputableInPolyTime (fun g : Circuits.Boolean.Op × List ℕ => g.1.toNat)
      encGate encNat :=
    (of_finite (encIn := encOp) (encOut := encNat) Circuits.Boolean.Op.toNat).comp
      (fst encOp (encList encNat))
  exact ((listAppend encNat).comp (hg.prod ho)).prod ((map hop).comp gates)

variable {n o : ℕ} (c : Circuit signature n o)

private def typedRow (i : Fin (c.size + o)) : List ℕ :=
  Fin.addCases (fun g => paddedGate (c.program.lines g).code)
    (fun j => paddedOutput (c.outputs j).toNat) i

private theorem typedRow_length (i : Fin (c.size + o)) : (typedRow c i).length = 3 := by
  refine Fin.addCases (fun g => ?_) (fun j => ?_) i
  · simp [typedRow, paddedGate]
  · simp [typedRow, paddedOutput]

private theorem typedRows (d : GateDescription) (hd : d = c.code) :
    (graphDescription d).1 = (List.ofFn (typedRow c)).flatten := by
  subst d
  have h : typedRow c = Fin.append (fun g => paddedGate (c.program.lines g).code)
      (fun j => paddedOutput (c.outputs j).toNat) := by
    funext i
    refine Fin.addCases (fun g => ?_) (fun j => ?_) i <;> simp [typedRow]
  rw [h, List.ofFn_fin_append, List.flatten_append, graphDescription, Circuit.code,
    Program.code_eq_ofFn_lines]
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def]

private theorem typedRow_columns (i : Fin (c.size + o)) :
    typedRow c i = [(rowConsumers c i).length, ((rowConsumers c i).map (circuitWire c)).getD 0 0,
      ((rowConsumers c i).map (circuitWire c)).getD 1 0] := by
  refine Fin.addCases (fun g => ?_) (fun j => ?_) i
  · simp only [typedRow, Fin.addCases_left, paddedGate, Line.code, rowConsumers,
      gateConsumers, List.length_ofFn, List.map_ofFn, Function.comp_def]
    rfl
  · simp [typedRow, paddedOutput, rowConsumers, circuitWire]

private theorem open_opcode (op : Circuits.Boolean.Op) : op.toNat = (Kind.gate op).tag := by
  cases op with
  | const v => cases v <;> rfl
  | _ => rfl

/-- The normalized gate-operation word is exactly the native literal tag of the actual gate. -/
theorem graphDescription_opcode (g : Fin c.size) :
    (graphDescription c.code).2[g.val]? = some (Kind.gate (c.program.lines g).op).tag := by
  simp only [graphDescription, Circuit.code, Program.code_eq_ofFn_lines, List.map_ofFn,
    Function.comp_def, List.getElem?_ofFn, Line.code_fst, g.isLt, dite_true, open_opcode]

private theorem flatten_column (rows : List (List ℕ)) (h : ∀ r ∈ rows, r.length = 3)
    (i : ℕ) (hi : i < rows.length) (j : ℕ) (hj : j < 3) :
    rows.flatten[3 * i + j]? = rows[i][j]? := by
  induction i generalizing rows with
  | zero =>
    cases rows with
    | nil => simp at hi
    | cons row rows =>
      have he := h row List.mem_cons_self
      simp only [List.flatten_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
      exact List.getElem?_append_left (by omega)
  | succ i ih =>
    cases rows with
    | nil => simp at hi
    | cons row rows =>
      have he := h row List.mem_cons_self
      have ht (r : List ℕ) (hr : r ∈ rows) := h r (List.mem_cons_of_mem _ hr)
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by omega), he,
        show 3 * (i + 1) + j - 3 = 3 * i + j by omega]
      exact ih rows ht (Nat.lt_of_succ_lt_succ hi)

private theorem description_row (i : Fin (c.size + o)) (j : ℕ) (hj : j < 3) :
    (graphDescription c.code).1[3 * i.val + j]? = (typedRow c i)[j]? := by
  rw [typedRows c _ rfl]
  have hf (r : List ℕ) (hr : r ∈ List.ofFn (typedRow c)) : r.length = 3 := by
    obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hr
    exact typedRow_length c g
  rw [flatten_column _ hf i.val (by simp) j hj, List.getElem_ofFn]

/-- The literal padded and opcode tapes have exact linear lengths in the circuit dimensions. -/
theorem graphDescription_lengths :
    (graphDescription c.code).1.length = 3 * (c.size + o) ∧
      (graphDescription c.code).2.length = c.size := by
  constructor
  · have flatten_length (rows : List (List ℕ)) (h : ∀ r ∈ rows, r.length = 3) :
        rows.flatten.length = 3 * rows.length := by
      induction rows with
      | nil => simp
      | cons row rows ih =>
        rw [List.flatten_cons, List.length_append, List.length_cons,
          h row List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
        omega
    rw [typedRows c _ rfl, flatten_length, List.length_ofFn]
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact typedRow_length c i
  · simp [graphDescription, Circuit.code, Program.code_eq_ofFn_lines]

/-- A word memory image holding the two normalized literal description tapes. -/
structure DescriptionImage (rowBase opcodeBase : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Consecutive padded row words. -/
  rows : ∀ j < (graphDescription c.code).1.length,
    m (rowBase + j) = (graphDescription c.code).1[j]?.getD 0
  /-- Consecutive literal gate operation words. -/
  opcodes : ∀ j < c.size, m (opcodeBase + j) = (graphDescription c.code).2[j]?.getD 0

/-- The normalized literal row tape meets the exact native pair-program input contract. -/
theorem DescriptionImage.padded {rowBase opcodeBase : ℕ} {m : ℕ → ℕ}
    (h : DescriptionImage c rowBase opcodeBase m) : PaddedRows c rowBase m := by
  have hread (i : Fin (c.size + o)) (j : ℕ) (hj : j < 3) :
      m (rowBase + (3 * i.val + j)) = [(rowConsumers c i).length,
        ((rowConsumers c i).map (circuitWire c)).getD 0 0,
        ((rowConsumers c i).map (circuitWire c)).getD 1 0][j]?.getD 0 := by
    rw [h.rows _ (by
      rw [(graphDescription_lengths c).1]
      have := i.isLt
      omega), description_row c i j hj, typedRow_columns c i]
  have slotZero (xs : List ℕ) : xs.getD 0 0 = xs[0]?.getD 0 := by
    cases xs <;> rfl
  have slotOne (xs : List ℕ) : xs.getD 1 0 = xs[1]?.getD 0 := by
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩ <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hread i 0 (by decide)
  · intro i
    rw [Nat.add_assoc]
    rw [hread i 1 (by decide)]
    exact slotZero _
  · intro i
    rw [Nat.add_assoc]
    rw [hread i 2 (by decide)]
    exact slotOne _

/-- The normalized gate tape supplies exactly the original operations to the fixed native
public graph pin program. -/
theorem DescriptionImage.gates {rowBase opcodeBase : ℕ} {m : ℕ → ℕ}
    (h : DescriptionImage c rowBase opcodeBase m) (g : Fin c.size) :
    m (opcodeBase + g.val) = (Kind.gate (c.program.lines g).op).tag := by
  rw [h.opcodes _ g.isLt, graphDescription_opcode c g]
  rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.WordRAM.RegisterTrace.Compiler.InstructionROM

open Circuits.Boolean Turing.MultiTapeTM Jobs PublicWiring OutputBuses PublicControl PublicClock
open PairSweep RowAdjacency PublicBuses

/-- The checked public clock and memory gate-code generator produces the two normalized
graph description tapes by a polynomial-time composition. -/
theorem publicGraphDescription_uniform (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w t pc : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hpc : ComputableInPolyTime pc enc encNat)
    {advice : (x : α) → List (Fin (2 ^ (w x + 1)) × Fin (2 ^ w x))}
    (hadvice : ComputableInPolyTime (fun x => (advice x).map fun p => (p.1.val, p.2.val))
      enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => graphDescription ((EventOutput.checkMemory (advice x)
      (EventOutput.circuitry emit addr sel cmp family alu (w x)
        (busWidth r (w x) (pc x) (t x)) (t x) (word_le_busWidth _ _ _ _) (p x))).code))
      enc (encProd (encList encNat) (encList encNat)) :=
  graphDescription_uniform.comp (publicChecked_uniform emit addr sel cmp family alu p hp hw ht
    hpc hadvice)

end Cslib.WordRAM.RegisterTrace.Compiler.InstructionROM

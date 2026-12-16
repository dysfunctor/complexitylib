/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.Broadcast.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-!
# Native public program encoding and compact lookup wiring

A public program is encoded as a framed list of opcode and operand fields. The compiler
computes every source bit, including the invalid opcode on padded addresses, and feeds
it to the one shared value router.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.InstructionROM

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring PublicBuses
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Entry := ℕ × (ℕ × (ℕ × ℕ))
private abbrev entryEnc := encProd encNat (encProd encNat (encProd encNat encNat))

private def entry (f : Uniform.Record) : Entry := (f.opcode, f.first, f.second, f.third)

private theorem entry_injective : Function.Injective entry := by
  intro a b
  cases a; cases b
  simp [entry]

private def records {r : ℕ} (p : List (Instruction .exact r)) : List Entry :=
  p.map (fun i => entry (fields (some i)))

/-- The public program uses binary opcode and operand fields and framed instruction boundaries. -/
def encProgram (r : ℕ) : List (Instruction .exact r) ↪ List Bool :=
  ⟨fun p => encList entryEnc (records p), by
    intro p q he
    apply List.map_injective_iff.mpr _ ((encList entryEnc).injective he)
    intro a b h
    exact Option.some.inj ((decode_fields (some a)).symm.trans
      ((congrArg (decode r) (entry_injective h)).trans (decode_fields (some b))))⟩

private theorem records_poly {r : ℕ} :
    ComputableInPolyTime (@records r) (encProgram r) (encList entryEnc) := of_eq fun _ => rfl

/-- The unary instruction count can be obtained directly from the framed binary program. -/
theorem length_uniform {r : ℕ} :
    ComputableInPolyTime (fun p : List (Instruction .exact r) => p.length) (encProgram r)
      encUnary := by
  simpa only [Function.comp_def, records, List.length_map] using
    (length_list entryEnc).comp (records_poly (r := r))

private theorem table_entry {r : ℕ} (p : List (Instruction .exact r)) (j : ℕ) :
    (records p).getD j (0,0,0,0) = entry (fields p[j]?) := by
  simp only [records, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p[j]? <;> rfl

private theorem table_uniform {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a : (α × ℕ) × ℕ =>
      instructionBit (w a.1.1) (fields (p a.1.1)[a.1.2]?) a.2)
      (encProd (encProd enc encUnary) encUnary) encBool := by
  let outer := fst (encProd enc encUnary) encUnary
  let par := (fst enc encUnary).comp outer
  let addr := (snd enc encUnary).comp outer
  let hi := snd (encProd enc encUnary) encUnary
  let hfield := listGetDWithInput (records_poly.comp (hp.comp par)) addr (0,0,0,0)
  change ComputableInPolyTime (fun a : (α × ℕ) × ℕ =>
    (records (p a.1.1)).getD a.1.2 (0,0,0,0)) _ _ at hfield
  simp only [table_entry] at hfield
  have op := (fst encNat (encProd encNat (encProd encNat encNat))).comp hfield
  have args := (snd encNat (encProd encNat (encProd encNat encNat))).comp hfield
  have a := (fst encNat (encProd encNat encNat)).comp args
  have bc := (snd encNat (encProd encNat encNat)).comp args
  have b := (fst encNat encNat).comp bc
  have c := (snd encNat encNat).comp bc
  have size := hw.comp par
  have u := unary_sub' hi (const 5)
  have v := unary_sub' u size
  unfold instructionBit
  exact ite_decide (unary_lt' hi (const 5)) (binary_testBit op hi)
    (ite_decide (unary_lt' u size) (binary_testBit a u)
      (ite_decide (unary_lt' v size) (binary_testBit b v) (binary_testBit c (unary_sub' v size))))

/-- Generate the compact program table from its framed instructions and unary dimensions. -/
theorem compact_uniform {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w t : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => (compactLookup (w x) (t x) (p x)).code) enc encCode := by
  have hl := length_uniform.comp hp
  have hk : ComputableInPolyTime (fun x => pcBits (p x).length) enc encUnary :=
    binary_clog_two.comp (binary_add' (unary_to_binary.comp hl) (const 1))
  have hs := binary_to_unary_bounded (binary_two_pow.comp hk)
    (unary_mul' (const 2) (unary_add' hl (const 1))) (fun x => (pc_table_bounds (p x).length).2)
  simp only [compactLookup_eq_bits]
  let T := fun (x : α) (j b : ℕ) => instructionBit (w x) (fields (p x)[j]?) b
  have hv := unary_add' (const 5) (unary_add' hw (unary_add' hw hw))
  have hd := binary_clog_two.comp (unary_to_binary.comp (unary_add' ht hs))
  have hn : ComputableInPolyTime
      (fun x => BitonicSort.arity (batchLookupCircuit.depth (t x) (pcBits (p x).length)))
      enc encUnary := by
    simp only [BitonicSort.arity_eq_two_pow]
    exact binary_to_unary_bounded (binary_two_pow.comp hd)
      (unary_mul' (const 2) (unary_add' (unary_add' ht hs) (const 1))) (fun x =>
        BitonicSort.arity_eq_two_pow _ ▸
          batchOrCircuit.arity_depth_le (t x) (2 ^ pcBits (p x).length))
  exact batchLookupCircuit.uniform_of_router T ht hs (table_uniform p hp hw)
    (routeValuesCircuit.uniform hk hv hn)

/-- The explicit row width is computable from the binary PC and the unary machine dimensions. -/
theorem busWidth_uniform {α : Type} {enc : α ↪ List Bool} {r w pc t : α → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hp : ComputableInPolyTime pc enc encNat) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => busWidth (r x) (w x) (pc x) (t x)) enc encUnary := by
  have h := binary_add' (const 16) (binary_two_pow.comp (unary_add' hw (const 1)))
  have cap := binary_add' (binary_add' (binary_add' (binary_add' h (unary_to_binary.comp hr))
    (const 1)) hp) (unary_to_binary.comp ht)
  simp only [busWidth, Nat.log2_eq_size_sub_one]
  exact unary_add' (unary_sub' (binary_size.comp cap) (const 1)) (const 1)

/-- Generate the public state-check circuit from the encoded native program, a binary
starting PC, and the unary clock and word width. -/
theorem public_uniform (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w t pc : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hpc : ComputableInPolyTime pc enc encNat) :
    ComputableInPolyTime (fun x => (PublicClock.circuitry addr sel cmp family alu (w x)
      (busWidth r (w x) (pc x) (t x)) (t x) (word_le_busWidth _ _ _ _) (p x)).code) enc encCode :=
  PublicClock.circuitry_uniform addr sel cmp family alu p (const r) hw
    (busWidth_uniform (const r) hw hpc ht) ht (unary_to_binary.comp (length_uniform.comp hp))
    (fun _ => word_le_busWidth _ _ _ _) (compact_uniform p hp hw ht)

/-- Generate the exact public clock with both its state checks and its physical event outputs. -/
theorem publicEvents_uniform (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w t pc : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hpc : ComputableInPolyTime pc enc encNat) :
    ComputableInPolyTime (fun x => (EventOutput.circuitry emit addr sel cmp family alu (w x)
      (busWidth r (w x) (pc x) (t x)) (t x) (word_le_busWidth _ _ _ _) (p x)).code)
      enc encCode := by
  have hk := busWidth_uniform (const r) hw hpc ht
  have hrun := PublicClock.actionClock_uniform addr family alu p (const r) hw hk ht
    (unary_to_binary.comp (length_uniform.comp hp))
    (fun _ => word_le_busWidth _ _ _ _) (compact_uniform p hp hw ht)
  exact EventOutput.bindEvents_uniform emit sel cmp (const r) hw hk ht hrun

/-- Generate the physical clock, its event outputs and the shared fixed-advice memory verdict. -/
theorem publicChecked_uniform (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {α : Type} {enc : α ↪ List Bool} {r : ℕ} {w t pc : α → ℕ}
    (p : α → List (Instruction .exact r)) (hp : ComputableInPolyTime p enc (encProgram r))
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hpc : ComputableInPolyTime pc enc encNat)
    {advice : (x : α) → List (Fin (2 ^ (w x + 1)) × Fin (2 ^ w x))}
    (hadvice : ComputableInPolyTime (fun x => (advice x).map fun p => (p.1.val, p.2.val))
      enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => (EventOutput.checkMemory (advice x)
      (EventOutput.circuitry emit addr sel cmp family alu (w x)
        (busWidth r (w x) (pc x) (t x)) (t x) (word_le_busWidth _ _ _ _) (p x))).code)
      enc encCode := by
  have hk := busWidth_uniform (const r) hw hpc ht
  have hd := unary_mul' (const (r + 2)) hk
  have hs := unary_add' hw (const 1)
  have hn := unary_add' (unary_add' hd (unary_mul' ht hd)) (unary_mul' ht hs)
  exact EventOutput.checkMemory_uniform (unary_to_binary.comp hn)
    (unary_mul' ht (const ((r + 2) * 1))) ht hw hadvice
    (publicEvents_uniform emit addr sel cmp family alu p hp hw ht hpc)

end Cslib.WordRAM.RegisterTrace.Compiler.InstructionROM

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
public import CslibFrontier.Computability.WordRAM.Trace.CompleteGraphLabels
public import CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.GraphPinTags
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepSemantics

/-!
# Packed signed checkers for the canonical circuit graph

Each native checker receives consecutive records in the same order as the
literal pin generator. Their signed counts multiply to the exact conjunction of
the circuit's local checks. The emitted pairs and literal exterior pins then
impose precisely the complete graph conditions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- Signed checker templates for consecutive batches of the ordered literal records. -/
def checkerWords {α : Type} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) : List (List (Bool ⊕ α)) :=
  (vertexBatches width records).map (checkerSlots program width)

/-- The number of physical checker processors is the ceiling by capacity per word. -/
theorem checkerWords_length {α : Type} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α))) :
    (checkerWords program width records).length = records.length ⌈/⌉ (width / 24) := by
  rw [checkerWords, List.length_map, vertexBatches_length]

/-- The fixed signed checker implements the product of the actual packed input templates. -/
theorem exists_checkerWords_count :
    ∃ program : Desc, Signed.valid program ∧ ∀ {α : Type}
      (width : ℕ) (records : List (Kind × (Fin 3 → α))) (label : α → Bool),
      24 ≤ width → 2 * ((delimit (eDesc program)).length + 1) ≤ width →
      (∀ word ∈ checkerWords program width records, word.length = width) ∧
        ((checkerWords program width records).map
          (fun word => Signed.universalCount (word.map (Sum.elim id label)))).prod =
          if records.all (fun r => r.1.test (label ∘ r.2)) then 1 else 0 := by
  obtain ⟨program, hp, hcount⟩ := exists_checkerSlots_count
  refine ⟨program, hp, fun {_} width records label hwidth hheader => ?_⟩
  have hb batch (hm : batch ∈ vertexBatches width records) := by
    have hlen := vertexBatches_size width records hm
    have hfit : (delimit (eDesc program)).length + 12 * batch.length + 1 ≤ width := by omega
    exact hcount width batch label hfit
  constructor
  · intro word hm
    obtain ⟨batch, hb', rfl⟩ := List.mem_map.mp hm
    exact (hb batch hb').1
  · rw [checkerWords, List.map_map]
    simp only [Function.comp_def]
    exact prod_counts_eq (vertexBatches width records)
      (fun batch =>
        Signed.universalCount ((checkerSlots program width batch).map (Sum.elim id label)))
      (fun r => r.1.test (label ∘ r.2)) (fun batch hm => (hb batch hm).2)
      (vertexBatches_flatten width hwidth records)

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

variable {n o : ℕ} (c : Circuit signature n o)

/-- The native canonical order has one input, gate and output vertex each, followed by
one junction per consumer. Each record refers to its three raw ports. -/
def checkerRecords (gateSource tagBase : ℕ) : List (Kind × (Fin 3 → ℕ)) :=
  List.ofFn fun v : Fin (TagTape.circuitLayout c gateSource tagBase).count =>
    (TagTape.circuitKind c gateSource tagBase v, fun j => 3 * v.val + j.val)

/-- The checker records have exactly the number of vertices in the emitted graph. -/
theorem checkerRecords_length (gateSource tagBase : ℕ) :
    (checkerRecords c gateSource tagBase).length = n + c.size + o + (orderedConsumers c).length :=
  List.length_ofFn

/-- Input pins and ignored fields of the canonical graph. Other exterior fields are
determined by their local checker and remain available as output wires. -/
structure ExteriorPins (x : BitString n) (bits : ℕ → Bool) : Prop where
  /-- The first field of every input vertex carries its exterior bit. -/
  pinned : ∀ i : Fin n, bits (3 * i.val) = x i
  /-- The middle input field is ignored and pinned false. -/
  inputUnused : ∀ i : Fin n, bits (3 * i.val + 1) = false
  /-- An operand field beyond the actual gate arity is pinned false. -/
  gateUnused : ∀ (g : Fin c.size) (j : Fin 2),
    signature.Arity (c.program.lines g).op ≤ j.val → bits (3 * (n + g.val) + j.val) = false
  /-- The third field of an output vertex is ignored and pinned false. -/
  outputUnused : ∀ j : Fin o, bits (3 * (n + c.size + j.val) + 2) = false

private theorem kind_input (gateSource tagBase : ℕ) (i : Fin n) :
    TagTape.circuitKind c gateSource tagBase ⟨i.val, by
      have := i.isLt
      change i.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .copyOutput := by
  simp only [TagTape.circuitKind, i.isLt, dite_true]

private theorem kind_gate (gateSource tagBase : ℕ) (g : Fin c.size) :
    TagTape.circuitKind c gateSource tagBase ⟨n + g.val, by
      have := g.isLt
      change n + g.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = Kind.gate (c.program.lines g).op := by
  have hg := g.isLt
  simp [TagTape.circuitKind, show ¬ n + g.val < n by omega, show n + g.val < n + c.size by omega]

private theorem kind_output (gateSource tagBase : ℕ) (j : Fin o) :
    TagTape.circuitKind c gateSource tagBase ⟨n + c.size + j.val, by
      have := j.isLt
      change n + c.size + j.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .copyBoundary := by
  have hj := j.isLt
  simp only [TagTape.circuitKind, dite_eq_right (by omega : ¬ n + c.size + j.val < n),
    dite_eq_right (by omega : ¬ n + c.size + j.val < n + c.size),
    ite_eq_left (by omega : n + c.size + j.val < n + c.size + o)]

private theorem kind_junction (gateSource tagBase : ℕ) (i : Fin (orderedConsumers c).length) :
    TagTape.circuitKind c gateSource tagBase ⟨n + c.size + o + i.val, by
      have := i.isLt
      change n + c.size + o + i.val < n + c.size + o + (orderedConsumers c).length
      omega⟩ = .junction := by
  simp only [TagTape.circuitKind,
    dite_eq_right (by omega : ¬ n + c.size + o + i.val < n),
    dite_eq_right (by omega : ¬ n + c.size + o + i.val < n + c.size),
    ite_eq_right (by omega : ¬ n + c.size + o + i.val < n + c.size + o)]

/-- Checking the literal packed records and imposing the exact pair equalities and exterior
pins is equivalent to a complete accepting graph labelling. -/
theorem checkerRecords_iff (base gateSource tagBase : ℕ) (rest : ℕ → ℕ)
    (x : BitString n) (bits : ℕ → Bool) :
    let L := consumerLayout c base
    let order := consumerOrder c
    CompleteChecks (L := L) c order rest x bits ↔
      PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧
        (checkerRecords c gateSource tagBase).all (fun r => r.1.test (bits ∘ r.2)) = true := by
  let L := consumerLayout c base
  let order := consumerOrder c
  let N := (TagTape.circuitLayout c gateSource tagBase).count
  let test (v : Fin N) := (TagTape.circuitKind c gateSource tagBase v).test
    (fun j => bits (3 * v.val + j.val))
  have hall : (checkerRecords c gateSource tagBase).all (fun r => r.1.test (bits ∘ r.2)) = true
      ↔ ∀ v, test v = true := by
    rw [List.all_eq_true]
    constructor
    · intro h v
      exact h _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
    · intro h r hr
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
      exact h v
  have hinput (i : Fin n) :
      test ⟨i.val, by have := i.isLt; change i.val < n + c.size + o + L.count; omega⟩ =
        Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) := by
    unfold test
    rw [kind_input]
  have hgate (g : Fin c.size) :
      test ⟨n + g.val, by have := g.isLt; change n + g.val < n + c.size + o + L.count; omega⟩ =
        (Kind.gate (c.program.lines g).op).test (fun j => bits (3 * (n + g.val) + j.val)) := by
    unfold test
    rw [kind_gate]
  have hout (j : Fin o) :
      test ⟨n + c.size + j.val, by
        have := j.isLt
        change n + c.size + j.val < n + c.size + o + L.count
        omega⟩ =
        Kind.copyBoundary.test (fun k => bits (3 * (n + c.size + j.val) + k.val)) := by
    unfold test
    rw [kind_output]
  have hjunc (i : Fin L.count) :
      test ⟨n + c.size + o + i.val, by
        have := i.isLt
        change n + c.size + o + i.val < n + c.size + o + L.count
        omega⟩ =
        Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) := by
    unfold test
    rw [kind_junction c gateSource tagBase (show Fin (orderedConsumers c).length from i)]
    rfl
  change CompleteChecks (L := L) c order rest x bits ↔
    PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧ _
  rw [hall]
  constructor
  · intro h
    refine ⟨h.pairs, ⟨h.pinned, h.inputUnused, h.gateUnused, h.outputUnused⟩, ?_⟩
    intro v
    have hv : v.val < n + c.size + o + L.count := v.isLt
    by_cases hi : v.val < n
    · exact (hinput ⟨v.val, hi⟩).trans (h.inputs ⟨v.val, hi⟩)
    by_cases hg : v.val < n + c.size
    · let g : Fin c.size := ⟨v.val - n, by omega⟩
      have hv' : v.val = n + g.val := by dsimp only [g]; omega
      have heq : v = (⟨n + g.val, by rw [← hv']; exact v.isLt⟩ : Fin N) := Fin.ext hv'
      rw [heq]
      exact (hgate g).trans (h.gates g)
    by_cases ho : v.val < n + c.size + o
    · let j : Fin o := ⟨v.val - (n + c.size), by omega⟩
      have hv' : v.val = n + c.size + j.val := by dsimp only [j]; omega
      have heq : v = (⟨n + c.size + j.val, by rw [← hv']; exact v.isLt⟩ : Fin N) := Fin.ext hv'
      rw [heq]
      exact (hout j).trans (h.outputCopy j)
    · let i : Fin L.count := ⟨v.val - (n + c.size + o), by omega⟩
      have hv' : v.val = n + c.size + o + i.val := by dsimp only [i]; omega
      have hj : Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) =
          true := by
        change ((bits (3 * (L.wireCount + i.val)) ==
          bits (3 * (L.wireCount + i.val) + 1)) &&
          (bits (3 * (L.wireCount + i.val)) ==
            bits (3 * (L.wireCount + i.val) + 2))) = true
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact h.junctions i
      have heq : v = (⟨n + c.size + o + i.val, by rw [← hv']; exact v.isLt⟩ : Fin N) :=
        Fin.ext hv'
      rw [heq]
      exact (hjunc i).trans hj
  · rintro ⟨hp, hpin, hc⟩
    refine ⟨⟨hp, ?_, hpin.pinned, ?_, ?_⟩, hpin.inputUnused, hpin.gateUnused,
      fun j => (hout j).symm.trans (hc _), hpin.outputUnused⟩
    · apply junctions_of_checker L bits
      intro i
      exact (hjunc i).symm.trans (hc _)
    · intro i
      exact (hinput i).symm.trans (hc _)
    · intro g
      exact (hgate g).symm.trans (hc _)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
public import CslibFrontier.Computability.WordRAM.Trace.PublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import all CslibFrontier.Computability.WordRAM.Trace.NativePublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.JobChunks

/-!
# Completed public-path counts from the canonical packed checker graph

The actual public trace outputs determine acceptance and the issued commands.
The packed graph evaluates these outputs exactly. For each accepted path,
the reserved stream is partitioned into the fixed private processor words.
The resulting integer sum is the native completed-path count.

The processor allocation includes the canonical checker batches and all
reserved private chunks, with a bit budget linear in the circuit dimensions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs PublicWiring OutputBuses PublicControl
open PublicClock PublicBuses RowAdjacency EventOutput PairSweep
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Interpret the exact circuit exterior as chronological checks, event words and a memory
verdict, using the witnessed terminal state. -/
def exteriorPath {r : ℕ} (w t : ℕ) (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (exterior : BitString (t * ((r + 2) * 1) + t * outputWidth w + 1)) : Option (JobPath r) :=
  let k := busWidth r w s.pc t
  let retained := exterior ∘ Fin.castSucc
  let checks := retained ∘ Fin.castAdd (t * outputWidth w)
  let events := BitString.block (retained ∘ Fin.natAdd (t * ((r + 2) * 1)))
  if ∀ j i, BitString.block (BitString.block checks j) i 0 = true then
    if exterior (Fin.last _) then
      (readRow (terminalRow (initialRow k s) (rowBits r k t y))).map
        fun result => ⟨result, commands events⟩
    else none
  else none

/-- The physical count's exterior decoder reads exactly the normal public trace outputs. -/
theorem exteriorPath_eq_observed (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ)
    (s : Registers r) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    exteriorPath w t s y
      ((graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
        (graphInput s xs y)) = observed emit addr sel cmp family alu w p t s advice xs y := by
  rfl

/-- Any processor that counts the reserved chunks correctly recovers the private weight
of each accepting path. Both public graph encodings use this same stream identity. -/
theorem sum_observed_chunks (d : Desc) (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) {n : ℕ} (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    (count : List Bool → ℤ) (correct : ∀ bits : List Bool, bits.length = n / 8 →
      count bits = chunkCount n d bits) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      ((observed emit addr sel cmp family alu w p t s advice xs y).bind
        (JobPath.accepted n.sqrt)).elim 0 fun js =>
          ((blocks (n / 8) (processorCount w n t) (List.ofFn (writer w n t js))).map count).prod) =
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map
        (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  let weight (z : JobPath r) := (z.accepted n.sqrt).elim 0 (privateWeight n d)
  refine Eq.trans ?_ ((sum_observed emit addr sel cmp family alu w p hp t s hs advice ha
    weight).trans ?_)
  · refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
    cases ho : observed emit addr sel cmp family alu w p t s advice xs y with
    | none => rfl
    | some z =>
      have hz := observed_commands_le emit addr sel cmp family alu w p t s advice xs y z ho
      simp only [Option.bind_some, Option.elim_some, weight]
      cases hj : z.accepted n.sqrt with
      | none => rfl
      | some js =>
        obtain ⟨hcost, hlen⟩ := JobPath.accepted_cost n.sqrt z js hj
        obtain ⟨hshape, hbits⟩ := reserved_shape_of_cost w n t hn hw js hlen
          (Nat.le_of_add_right_le (hcost.le.trans hz))
        rw [Option.elim_some, Option.elim_some, writer_blocks w n t js hshape hbits]
        have same := List.map_congr_left (l := reservedStream w n t js)
          (fun bits hb => correct bits (hbits bits hb))
        rw [same]
        simpa only [privateWeight] using reserved_count_of_lengths w n t hn js hlen d
  · congr 1
    exact List.map_congr_left fun o _ => by cases o <;> rfl

open scoped Nat in
/-- Number of packed public checker and reserved private chunk words. -/
def packedProcessorCount {inputs outputs : ℕ} (c : Circuit signature inputs outputs)
    (w width t : ℕ) : ℕ :=
  ((inputs + c.size + outputs + (orderedConsumers c).length) ⌈/⌉ (width / 24)) +
    processorCount w width t

/-- The allocated checker and private processor bits are linear in the actual circuit
dimensions, the expanded public clock charge and one processor width. -/
theorem packedProcessorCount_volume {inputs outputs : ℕ}
    (c : Circuit signature inputs outputs) (w width t : ℕ) (hw : 24 ≤ width) :
    packedProcessorCount c w width t * width ≤
      141 * (inputs + c.size + outputs) + 30 * (w + 1) * t + 49 * width := by
  have hl := length_orderedConsumers_le c
  have hcheck := packed_allocation_le (inputs + c.size + outputs + (orderedConsumers c).length)
    width hw
  let cap := width / 8
  let charge := 2 * (w + 1) * t
  have hmul : processorCount w width t * cap ≤ charge + cap :=
    Nat.div_mul_le_self _ _
  have hcap : width ≤ 15 * cap := by
    dsimp [cap]
    omega
  have hcap' : 15 * cap ≤ 2 * width := by
    dsimp [cap]
    omega
  have hprivate : processorCount w width t * width ≤ 30 * (w + 1) * t + 2 * width := by
    calc
      _ ≤ processorCount w width t * (15 * cap) := Nat.mul_le_mul_left _ hcap
      _ = 15 * (processorCount w width t * cap) := by ac_rfl
      _ ≤ 15 * (charge + cap) := Nat.mul_le_mul_left _ hmul
      _ ≤ _ := by
        have he : 15 * charge = 30 * (w + 1) * t := by dsimp only [charge]; ring
        rw [Nat.mul_add, he]
        omega
  unfold packedProcessorCount
  rw [Nat.add_mul]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

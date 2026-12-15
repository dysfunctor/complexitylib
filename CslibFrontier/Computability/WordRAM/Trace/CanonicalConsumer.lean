/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedPairPipeline
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import all CslibFrontier.Computability.WordRAM.Trace.PairSweep

/-!
# A canonical ordered consumer layout for the physical public graph generator

The circuit's argument slots are enumerated in gate and operand order, followed by
the designated outputs. The source, table, raw-pair and packed-pair regions use
consecutive addresses. The order does not depend on circuit evaluations or witnesses.

* `consumerLayout_end_le`: a single linear width bound governs the canonical layout.
* `canonical_pipeline`: the fixed native pair generator applies to the canonical literal rows.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean List
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {n o : ℕ} (c : Circuit signature n o)

private def gateConsumers (g : Fin c.size) : List (CircuitConsumer c) :=
  List.ofFn (fun a : Fin (signature.Arity (c.program.lines g).op) => .inl ⟨g, a⟩)

/-- The real circuit has a deterministic order of consumers, gate by gate with its arguments
in order, followed by its designated outputs. -/
def orderedConsumers : List (CircuitConsumer c) :=
  (List.finRange c.size).flatMap (gateConsumers c) ++ List.ofFn Sum.inr

private theorem gateConsumers_gate {g j : Fin c.size}
    {a : Fin (signature.Arity (c.program.lines g).op)}
    (h : (Sum.inl ⟨g, a⟩ : CircuitConsumer c) ∈ gateConsumers c j) : g = j := by
  rcases List.mem_ofFn.mp h with ⟨k, hk⟩
  exact (congrArg Sigma.fst (Sum.inl.inj hk)).symm

private theorem orderedConsumers_nodup : (orderedConsumers c).Nodup := by
  have hg : ((List.finRange c.size).flatMap (gateConsumers c)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_, (List.nodup_finRange _).imp ?_⟩
    · intro g _
      exact List.nodup_ofFn_ofInjective (fun a b h => by
        have hs := Sum.inl.inj h
        cases hs
        rfl)
    · intro a b hab
      apply List.disjoint_left.mpr
      intro p ha hb
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
      exact hab (gateConsumers_gate c hb)
  apply List.nodup_append'.mpr
  refine ⟨hg, List.nodup_ofFn_ofInjective Sum.inr_injective, ?_⟩
  apply List.disjoint_left.mpr
  intro p ha hb
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hb
  cases hj

private theorem orderedConsumers_complete (e : CircuitConsumer c) : e ∈ orderedConsumers c := by
  rcases e with ⟨g, a⟩ | j
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨g, List.mem_finRange g, List.mem_ofFn.mpr ⟨a, rfl⟩⟩
  · apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- The source consumer index is fixed by the actual order of circuit gates and arguments. -/
def consumerOrder : Fin (orderedConsumers c).length ≃ CircuitConsumer c :=
  List.Nodup.getEquivOfForallMemList _ (orderedConsumers_nodup c) (orderedConsumers_complete c)

/-- The source, upstream table and raw pair tape occupy consecutive disjoint regions. -/
@[expose] def consumerLayout (base : ℕ) : Layout :=
  let count := (orderedConsumers c).length
  let vertices := n + c.size + o
  let table := base + 2 * count
  ⟨base, table, table + vertices, vertices, count⟩

/-- The packed pair output immediately follows the raw pair tape. -/
def packedPairBase (base : ℕ) : ℕ :=
  let L := consumerLayout c base
  L.pairBase + 4 * L.count

/-- The canonical regions do not overlap. -/
theorem consumerLayout_separated (base : ℕ) : (consumerLayout c base).Separated :=
  ⟨le_rfl, le_rfl⟩

/-- The absolute endpoint and memory sizes are both bounded by linear functions of the
circuit's dimensions and the requested base. -/
theorem consumerLayout_end_le (base : ℕ) :
    let L := consumerLayout c base
    max (L.endBound + 2) (packedPairBase c base + 8 * L.count) ≤
      max (base + (n + c.size + o) + 14 * (2 * c.size + o) + 2)
        (3 * (n + c.size + o + (2 * c.size + o)) + 2) := by
  have hc := Fintype.card_congr (consumerOrder c)
  rw [Fintype.card_fin] at hc
  have hcount := card_circuitConsumer_le c
  simp only [packedPairBase, consumerLayout, Layout.endBound]
  apply max_le
  · rw [← max_add_add_right]
    apply max_le_max <;> omega
  · exact le_max_of_le_left (by omega)

/-- One canonical choice of ordering and physical regions supplies the fixed native graph
pair phase for every Boolean circuit. -/
theorem canonical_pipeline_terminal (w base : ℕ) (rest : ℕ → ℕ) (program : Desc)
    (width : ℕ) (hn : 24 ≤ width) (hwidth : Fits w width)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hfit : Fits w (max (base + (n + c.size + o) + 14 * (2 * c.size + o) + 2)
      (3 * (n + c.size + o + (2 * c.size + o)) + 2))) :
    let L := consumerLayout c base
    let e := consumerOrder c
    let m := circuitConsumerMemory c L e rest
    let tab := circuitConsumerMemory_valid c L e rest le_rfl
    let target := packedPairBase c base
    ∃ result : Data 31,
      ExecWithin w PackedPairOutput.pipeline
        (PackedPairOutput.pipelineInitial L width (delimit (eDesc program)).length target m)
        result (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6) ∧
      (∀ a < L.tableBase, result.mem a = m a) ∧
      TerminalTable L m result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L m tab program width hn hhead (i, j)
        result.mem (target + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (target + 8 * i.val + 2 * j.val + 1) = p.2.val :=
  PackedPairOutput.pipeline_circuit_terminal w c (consumerLayout c base) (consumerOrder c) rest
    rfl (consumerLayout_separated c base) program width (packedPairBase c base) hn hwidth hhead
    le_rfl (hfit.of_le (consumerLayout_end_le c base))

/-- Retain the original interface for callers that only use the emitted pairs. -/
theorem canonical_pipeline (w base : ℕ) (rest : ℕ → ℕ) (program : Desc)
    (width : ℕ) (hn : 24 ≤ width) (hwidth : Fits w width)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width)
    (hfit : Fits w (max (base + (n + c.size + o) + 14 * (2 * c.size + o) + 2)
      (3 * (n + c.size + o + (2 * c.size + o)) + 2))) :
    let L := consumerLayout c base
    let e := consumerOrder c
    let m := circuitConsumerMemory c L e rest
    let tab := circuitConsumerMemory_valid c L e rest le_rfl
    let target := packedPairBase c base
    ∃ result : Data 31,
      ExecWithin w PackedPairOutput.pipeline
        (PackedPairOutput.pipelineInitial L width (delimit (eDesc program)).length target m)
        result (6 * (n + c.size + o) + 89 * (2 * c.size + o) + 6) ∧
      (∀ a < L.tableBase, result.mem a = m a) ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L m tab program width hn hhead (i, j)
        result.mem (target + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (target + 8 * i.val + 2 * j.val + 1) = p.2.val := by
  dsimp only
  obtain ⟨r, hr, hframe, _, hpairs⟩ :=
    canonical_pipeline_terminal c w base rest program width hn hwidth hhead hfit
  exact ⟨r, hr, hframe, hpairs⟩


end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

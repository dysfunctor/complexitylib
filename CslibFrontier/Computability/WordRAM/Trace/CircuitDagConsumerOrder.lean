/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit

/-!
# The canonical consumer order of a circuit, read from a `Dag`

The native pair sweep numbers the consumers of a circuit by `consumerOrder`: the arguments of
gate `0`, then of gate `1`, and so on, each gate's in operand order, then the designated outputs.
Consumer `k` of a circuit realized by a `Dag` node is therefore read by `Dag.consumerAt`, which
locates the gate by descent with per-node argument counts. Its receiving port (`circuitOwner`)
and the wire it reads (`circuitWire`) follow.

## Main definitions

* `rawConsumer`: a consumer as data, `.inl (gate, operand)` or `.inr output`.
* `dagConsumerOwner`: the receiving port of a raw consumer, as in `circuitOwner`.
* `Dag.consumerOwner`: the receiving port of consumer `k` of a `Dag` node.

## Main results

* `map_rawConsumer_orderedConsumers`: the consumer order is the argument slots of the code,
  then the outputs.
* `Dag.consumerAt_eq`, `Dag.consumerCount_eq_length`: a node realizing `C` has the consumers of
  `C` in the canonical order.
* `Dag.consumerOwner_eq`, `Dag.consumerWire_eq`: their ports and wires are `circuitOwner` and
  `circuitWire`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Circuits.Circuit

/-- The argument slots of a list of gates given as a function. -/
theorem argSlots_ofFn {α : Type*} {k : ℕ} (f : Fin k → α × List ℕ) :
    argSlots (List.ofFn f) =
      (List.finRange k).flatMap fun g => (List.range (f g).2.length).map (g.val, ·) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, argSlots, ih, List.finRange_succ, List.flatMap_cons,
      List.flatMap_map, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun g _ => ?_
    simp [Function.comp_def]

variable {n m : ℕ} (C : Circuit signature n m)

/-- A consumer as data: `.inl (g, a)` for argument `a` of gate `g`, `.inr o` for output `o`. -/
def rawConsumer : CircuitConsumer C → (ℕ × ℕ) ⊕ ℕ
  | .inl ⟨g, a⟩ => .inl (g.val, a.val)
  | .inr o => .inr o.val

/-- The canonical consumer order lists the argument slots of the code, then the outputs. -/
theorem map_rawConsumer_orderedConsumers :
    (orderedConsumers C).map (rawConsumer C) =
      (argSlots C.code.1).map Sum.inl ++ (List.range m).map Sum.inr := by
  rw [orderedConsumers, List.map_append]
  congr 1
  · rw [Circuit.code, Program.code_eq_ofFn_lines, argSlots_ofFn, List.map_flatMap,
      List.map_flatMap]
    refine List.flatMap_congr fun g _ => ?_
    simp only [gateConsumers, rawConsumer, List.ofFn_eq_map, List.map_map, Function.comp_def,
      Line.length_code_snd]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp
  · simp only [rawConsumer, List.ofFn_eq_map, List.map_map, Function.comp_def]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp

/-- The receiving port of a raw consumer of a circuit with `n` inputs and `s` gates. -/
def dagConsumerOwner (n s : ℕ) : (ℕ × ℕ) ⊕ ℕ → ℕ
  | .inl (g, a) => 3 * (n + g) + a
  | .inr o => 3 * (n + s + o)

/-- `circuitOwner` reads the raw consumer. -/
theorem circuitOwner_eq_dagConsumerOwner (e : CircuitConsumer C) :
    circuitOwner C e = dagConsumerOwner n C.size (rawConsumer C e) := by
  rcases e with ⟨g, a⟩ | o <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.Circuits.Boolean.Dag

open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

variable {W S F : Type} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F]
  {D : Dag W S F} {i n m : ℕ} {C : Circuit signature n m}

/-- The receiving port of consumer `k` of node `i`, for `n` inputs. -/
def consumerOwner (D : Dag W S F) (n i k : ℕ) : Option ℕ :=
  (D.consumerAt i k).map (dagConsumerOwner n (D.cache.size i))

/-- **Consumer decode.** Consumer `k` of a node realizing `C` is consumer `k` of `C` in the
canonical order `consumerOrder`. -/
theorem consumerAt_eq (hD : D.ChildrenEarlier)
    (hC : D.Realizes i C) (k : Fin (orderedConsumers C).length) :
    D.consumerAt i k = some (rawConsumer C (consumerOrder C k)) := by
  rw [consumerAt_eq_slots hD, hC.code,
    show C.code.2.length = m by simp [Circuit.code],
    ← map_rawConsumer_orderedConsumers, List.getElem?_map, List.getElem?_eq_getElem k.isLt]
  rfl

/-- A node realizing `C` has as many consumers as `C`. -/
theorem consumerCount_eq_length (hC : D.Realizes i C) :
    D.consumerCount i = (orderedConsumers C).length := by
  rw [consumerCount_eq D, hC.code, ← List.length_map (f := rawConsumer C),
    map_rawConsumer_orderedConsumers]
  simp [Circuit.code, dagArity, Circuit.length_argSlots]

/-- The receiving port of consumer `k` of a node realizing `C` is `circuitOwner`. -/
theorem consumerOwner_eq (hD : D.ChildrenEarlier) (hC : D.Realizes i C)
    (k : Fin (orderedConsumers C).length) :
    D.consumerOwner n i k = some (circuitOwner C (consumerOrder C k)) := by
  rw [consumerOwner, consumerAt_eq hD hC, Option.map_some, circuitOwner_eq_dagConsumerOwner,
    cache_size, D.size_eq_length, hC.code, Circuit.length_code_fst]

/-- The wire read by consumer `k` of a node realizing `C` is `circuitWire`. -/
theorem consumerWire_eq (hD : D.ChildrenEarlier)
    (hC : D.Realizes i C) (k : Fin (orderedConsumers C).length) :
    D.consumerWire i k = some (circuitWire C (consumerOrder C k)) := by
  rw [consumerWire_eq_slots hD, consumerAt_eq hD hC, Option.bind_some, hC.code]
  rcases consumerOrder C k with ⟨g, a⟩ | o
  · simp [rawConsumer, circuitWire, Circuit.code, Program.code_eq_ofFn_lines, Line.code]
  · simp [rawConsumer, circuitWire, Circuit.code]

end Cslib.Circuits.Boolean.Dag

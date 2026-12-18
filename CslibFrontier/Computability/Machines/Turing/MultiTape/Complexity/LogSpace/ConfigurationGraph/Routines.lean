/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Tactic.Space

/-!
# Native linear-workspace compact-graph routines

All runtime numbers use binary encodings. The table and register indices are fixed, so the
algorithms below use finitely many linear-workspace arithmetic routines. These certificates
charge no copy of the original input word: the edge routine receives only its length, two IDs,
and the single supplied symbol. The time bound is unrestricted.

The routines take the radix as a computed argument, so they serve every radix, such as one stored
by the caller.

## Main results

* `Turing.MultiTapeNTM.ConfigurationGraph.readRegisters_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.valid_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.nextRegisters_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.matchesEntry_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.fitsB_budget`: register-level space-budget routines.
* `Turing.MultiTapeNTM.ConfigurationGraph.queryIndex_budget`: compute the only input query.
* `Turing.MultiTapeNTM.ConfigurationGraph.edgeWithSymbol_budget`: evaluate an edge locally.
* `Turing.MultiTapeNTM.ConfigurationGraph.bad_budget`: recognize an accepting halted vertex.
* `Turing.MultiTapeNTM.ConfigurationGraph.overflow_budget`: recognize a step leaving the radix.
* `Turing.MultiTapeNTM.ConfigurationGraph.radix_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.vertexBound_budget`,
  `Turing.MultiTapeNTM.ConfigurationGraph.startID_budget`: the radix, size and start of the graph.
-/

public section

namespace Turing.MultiTapeNTM.ConfigurationGraph

open MultiTapeTM ComputableInSpaceWithOutput

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

variable {k : ℕ} {State : Type} [Fintype State]
  {B n u v : α → ℕ} {symbol : α → Option Bool}

/-- Reading any fixed register preserves a common space budget. -/
theorem readRegisters_budget (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S) (i : Register k) :
    ComputableInSpaceWithOutput (fun a => readRegisters (B a) (u a) i) enc encNat S :=
  budget_comp_linear (component_inSpace i) (budget_prod hB hu)

/-- Computing the configuration radix for a fixed exponent preserves the space budget
of the binary input length. -/
theorem radix_budget (D : ℕ) (hn : ComputableInSpaceWithOutput n enc encNat S) :
    ComputableInSpaceWithOutput (fun a => radix D (n a)) enc encNat S := by
  space [radix]

/-- The ambient graph size is computable from the radix. -/
theorem vertexBound_budget (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => vertexBound (k := k) (B a)) enc encNat S := by
  space [vertexBound]

/-- Syntactic validity of a packed ID preserves a common space budget. -/
theorem valid_budget (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S) :
    ComputableInSpaceWithOutput (fun a => valid (k := k) (State := State) (B a) (n a) (u a))
      enc encBool S := by
  have hr := readRegisters_budget (k := k) hB hu
  have := hr .inputPos
  have := hr .control
  have := hr .output
  have := vertexBound_budget (k := k) hB
  have hh := budget_listAll (List.ofFn fun i : Fin k => i)
    (fun i => budget_natLt (hr (.head i)) (budget_const 3))
  simp only [List.map_ofFn, Function.comp_def] at hh
  space [valid]

private theorem inputSymbol_budget {p : α → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hp : ComputableInSpaceWithOutput p enc encNat S)
    (hs : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S) :
    ComputableInSpaceWithOutput (fun a => inputSymbol (n a) (p a) (symbol a))
      enc (encSilentOption encBool) S := by
  space [inputSymbol]

/-- Clamped motion of a binary input-head position preserves a common workspace budget. -/
theorem inputMove_budget {p : α → ℕ} (d : SignType)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
      (hp : ComputableInSpaceWithOutput p enc encNat S) :
    ComputableInSpaceWithOutput (fun a => inputMove (n a) (p a) d) enc encNat S := by
  cases d <;> space [inputMove]

/-- Updating the numeric output summary preserves a common workspace budget. -/
theorem outputStep_budget {o : α → ℕ} (sym : Option Bool)
    (ho : ComputableInSpaceWithOutput o enc encNat S) :
    ComputableInSpaceWithOutput (fun a => outputStep (o a) sym) enc encNat S := by
  cases sym <;> space [outputStep]

/-- Updating any fixed register by a fixed native action preserves a common space budget. -/
theorem nextRegisters_budget {r : α → Register k → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hr : ∀ i, ComputableInSpaceWithOutput (fun a => r a i) enc encNat S)
    (act : Action k Bool State) (i : Register k) :
    ComputableInSpaceWithOutput (fun a => nextRegisters (n a) (r a) act i) enc encNat S := by
  cases i with
  | inputPos => exact inputMove_budget act.inputTape hn (hr .inputPos)
  | control => exact budget_const _
  | output => exact outputStep_budget act.output (hr .output)
  | head i | left i | right i =>
    cases hw : (act.workTapes i).1 <;> cases hm : (act.workTapes i).2 <;>
      simp only [nextRegisters, tapeStep, hw, hm, Option.elim] <;> space

/-- Checking whether decoded registers match a fixed table entry preserves a common space budget. -/
theorem matchesEntry_budget {r : α → Register k → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hr : ∀ i, ComputableInSpaceWithOutput (fun a => r a i) enc encNat S)
    (hs : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S)
    (t : Instruction k State) :
    ComputableInSpaceWithOutput (fun a => matchesEntry (n a) (r a) (symbol a) t) enc encBool S := by
  have := inputSymbol_budget hn (hr .inputPos) hs
  have hh := budget_listAll (List.ofFn fun i : Fin k => i)
    (fun i => budget_natEq (hr (.head i)) (budget_const (symbolCode (t.workTapes i))))
  simp only [List.map_ofFn, Function.comp_def] at hh
  space [matchesEntry]

/-- Checking that every register fits below the radix preserves a common space budget. -/
theorem fitsB_budget {r : α → Register k → ℕ}
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hr : ∀ i, ComputableInSpaceWithOutput (fun a => r a i) enc encNat S) :
    ComputableInSpaceWithOutput (fun a => fitsB (B a) (r a)) enc encBool S := by
  simpa only [fitsB, List.all_map, Function.comp_def, id_eq] using
    budget_listAll (Finset.univ.toList : List (Register k)) (fun i => budget_natLt (hr i) hB)

attribute [local fun_prop] readRegisters_budget valid_budget matchesEntry_budget fitsB_budget

/-- Local edge evaluation preserves any budget covering the short arguments. -/
theorem edgeWithSymbol_budget (ntm : MultiTapeNTM k Bool State)
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S)
    (hv : ComputableInSpaceWithOutput v enc encNat S)
    (hs : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S) :
    ComputableInSpaceWithOutput (fun a => edgeWithSymbol ntm (B a) (n a) (u a) (v a) (symbol a))
      enc encBool S := by
  have hr := readRegisters_budget (k := k) hB hu
  refine budget_boolAnd (by space) (budget_boolOr (by space) (budget_listAny _ fun t => by
    have hnxt := nextRegisters_budget hn hr t.action
    have := pack_inSpace hB hnxt
    space))

/-- The overflow test preserves any budget covering the short arguments. -/
theorem overflow_budget (ntm : MultiTapeNTM k Bool State)
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S)
    (hs : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S) :
    ComputableInSpaceWithOutput (fun a => overflow ntm (B a) (n a) (u a) (symbol a))
      enc encBool S := by
  have hr := readRegisters_budget (k := k) hB hu
  refine budget_boolAnd (valid_budget hB hn hu) (budget_listAny _ fun t => by
    have := nextRegisters_budget hn hr t.action
    space)

/-- Compute the only input query in native deterministic linear workspace. -/
theorem queryIndex_budget (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S) :
    ComputableInSpaceWithOutput (fun a => queryIndex (k := k) (B a) (u a)) enc encNat S :=
  budget_natPred (readRegisters_budget hB hu .inputPos)

/-- Recognize the accepting halted vertices in native deterministic linear workspace. -/
theorem bad_budget (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hu : ComputableInSpaceWithOutput u enc encNat S) :
    ComputableInSpaceWithOutput (fun a => bad (State := State) (k := k) (B a) (n a) (u a))
      enc encBool S := by
  space [bad]

/-- Compute the input-independent start ID from the radix. -/
theorem startID_budget (ntm : MultiTapeNTM k Bool State)
    (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => startID ntm (B a)) enc encNat S :=
  pack_inSpace hB (fun _ => budget_const _)

end Turing.MultiTapeNTM.ConfigurationGraph

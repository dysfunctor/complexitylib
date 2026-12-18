/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InductiveCounting.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InductiveCounting.Routines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space

/-!
# Native callbacks for the complete counting query machine

The callbacks receive only the encoded runtime state, current input symbol and choice bit as
needed. Their workspace is linear in these short arguments, including on malformed states. The
radix is stored in binary, so the graph routines receive it as an argument; the next radix is
four times the current one.

## Main results

* `Turing.InductiveCounting.query_inSpace`: the complete runtime input address.
* `Turing.InductiveCounting.next_inSpace`: bootstrap, radix changes and checked controller
  advance.
* `Turing.InductiveCounting.halted_inSpace`: complete runtime halt detection.
* `Turing.InductiveCounting.accept_inSpace`: complete runtime acceptance detection.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.6][Sipser2013]
-/

public section

namespace Turing.InductiveCounting

open MultiTapeTM ComputableInSpaceWithOutput MultiTapeNTM.ConfigurationGraph

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

/-- The runtime as its product of fields. -/
private theorem runtimeData_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput
      (fun a => ((s a).length, (s a).radix, (s a).checked, (s a).counting))
      enc (encProd encNat (encProd encNat (encProd encBool (encSilentOption encState)))) S :=
  hs.of_enc_eq fun _ => rfl

/-- Read the binary input-length field from the runtime encoding. -/
@[local fun_prop]
private theorem runtimeLength_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => (s a).length) enc encNat S :=
  (runtimeData_budget hs).fst'

/-- Read the binary radix field. -/
@[local fun_prop]
private theorem runtimeRadix_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => (s a).radix) enc encNat S :=
  (runtimeData_budget hs).snd'.fst'

/-- Read the mode flag. -/
@[local fun_prop]
private theorem runtimeChecked_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => (s a).checked) enc encBool S :=
  (runtimeData_budget hs).snd'.snd'.fst'

/-- Read the optional counting-state field without retaining a choice history. -/
@[local fun_prop]
private theorem runtimeCounting_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => (s a).counting) enc (encSilentOption encState) S :=
  (runtimeData_budget hs).snd'.snd'.snd'

/-- Construct runtime data from its certified fields. -/
@[local fun_prop]
private theorem runtime_budget {n B : α → ℕ} {chk : α → Bool}
    {c : α → Option Cslib.InductiveCounting.State}
    (hn : ComputableInSpaceWithOutput n enc encNat S)
      (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hchk : ComputableInSpaceWithOutput chk enc encBool S)
    (hc : ComputableInSpaceWithOutput c enc (encSilentOption encState) S) :
    ComputableInSpaceWithOutput (fun a => (⟨n a, B a, chk a, c a⟩ : Runtime)) enc encRuntime S :=
  (budget_prod hn (budget_prod hB (budget_prod hchk hc))).of_enc_eq fun _ => rfl

private theorem controller_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput
      (fun a => (s a).counting.getD Cslib.InductiveCounting.reject) enc encState S :=
  budget_optionGetD Cslib.InductiveCounting.reject (runtimeCounting_budget hs)

/-- Test the finite phase against a fixed one. -/
@[local fun_prop]
private theorem phaseEq_budget {s : α → Cslib.InductiveCounting.State}
    (hs : ComputableInSpaceWithOutput s enc encState S) (p : Cslib.InductiveCounting.Phase) :
    ComputableInSpaceWithOutput (fun a => (s a).phase == p) enc encBool S :=
  phaseCases_budget hs (fun q _ => q == p) (fun _ => budget_const _)

/-- Detect a complete final count check meeting a bad vertex. -/
@[local fun_prop]
private theorem overflowed_budget {s : α → Cslib.InductiveCounting.State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => overflowed (s a)) enc encBool S :=
  (budget_boolAnd (budget_boolAnd (budget_boolAnd (phaseEq_budget hs .done) (finalScan_budget hs))
    (budget_natEq (selected_budget hs) (count_budget hs))) (hit_budget hs)).of_enc_eq
    fun a => by simp only [overflowed, Bool.beq_eq_decide_eq]

variable {k : ℕ} {State : Type} [Fintype State]

/-- The controller's input address on arbitrary states: the position of the first vertex of its
request. -/
private theorem controllerQuery_budget {B : α → ℕ} {s : α → Cslib.InductiveCounting.State}
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => controllerQuery k (B a) (s a)) enc encNat S := by
  have hbranches (p : Cslib.InductiveCounting.Phase) : ComputableInSpaceWithOutput
      (fun a => controllerQuery k (B a) { s a with phase := p }) enc encNat S := by
    cases p <;> dsimp only [controllerQuery, Cslib.InductiveCounting.query] <;>
      try exact budget_const 0
    · exact (queryIndex_budget hB (current_budget hs))
    · exact (queryIndex_budget hB
        (candidate_budget hs)).of_enc_eq fun a => by
        cases (s a).finalScan <;> rfl
  refine (phaseCases_budget hs _ hbranches).of_enc_eq fun a => ?_
  cases s a
  rfl

/-- The local answer uses one supplied symbol and linear workspace on every state. -/
private theorem localAnswer_budget (ntm : MultiTapeNTM k Bool State)
    {B n : α → ℕ} {chk : α → Bool} {s : α → Cslib.InductiveCounting.State}
    {symbol : α → Option Bool}
    (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
    (hchk : ComputableInSpaceWithOutput chk enc encBool S)
    (hs : ComputableInSpaceWithOutput s enc encState S)
    (hsymbol : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S) :
    ComputableInSpaceWithOutput (fun a => localAnswer ntm (B a) (n a) (chk a) (s a) (symbol a))
      enc encBool S := by
  have _ := bad_budget (k := k) (State := State) hB hn (candidate_budget hs)
  have _ := overflow_budget ntm hB hn (candidate_budget hs) hsymbol
  have _ := edgeWithSymbol_budget ntm hB hn (current_budget hs) (guess_budget hs) hsymbol
  have _ := edgeWithSymbol_budget ntm hB hn (candidate_budget hs) (target_budget hs) hsymbol
  have _ := finalScan_budget hs
  have hbranches (p : Cslib.InductiveCounting.Phase) : ComputableInSpaceWithOutput
      (fun a => localAnswer ntm (B a) (n a) (chk a) { s a with phase := p } (symbol a))
      enc encBool S := by
    cases p <;> dsimp only [localAnswer, Cslib.InductiveCounting.query] <;> try space
    refine (show ComputableInSpaceWithOutput (fun a => if (s a).finalScan then
        modeBad ntm (B a) (n a) (chk a) (s a).candidate (symbol a)
        else edgeWithSymbol ntm (B a) (n a) (s a).candidate (s a).target (symbol a))
      enc encBool S by space [modeBad]).of_enc_eq fun a => by cases (s a).finalScan <;> rfl
  refine (phaseCases_budget hs _ hbranches).of_enc_eq fun a => ?_
  cases s a
  rfl

/-- Runtime input lookup preserves any common budget covering the encoded arguments. -/
private theorem runtimeQuery_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => runtimeQuery k (s a)) enc encNat S := by
  exact (budget_ite (budget_optionIsSome (runtimeCounting_budget hs))
    (controllerQuery_budget (k := k) (runtimeRadix_budget hs) (controller_budget hs))
    (runtimeLength_budget hs)).of_enc_eq fun a => by
      cases h : (s a).counting <;> simp [runtimeQuery, h]

/-- Halt detection includes the bootstrap phase and accepts arbitrary runtime data. -/
private theorem runtimeHalted_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => runtimeHalted (s a)) enc encBool S := by
  refine (show ComputableInSpaceWithOutput (fun a => if (s a).counting.isSome then
      ((s a).counting.getD Cslib.InductiveCounting.reject).phase == .reject ||
        ((s a).checked && ((s a).counting.getD Cslib.InductiveCounting.reject).phase == .accept)
      else false) enc encBool S by space).of_enc_eq fun a => by
    cases h : (s a).counting <;> simp [runtimeHalted, h]

/-- Acceptance detection includes the bootstrap phase and accepts arbitrary runtime data. -/
private theorem runtimeAccept_budget {s : α → Runtime}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S) :
    ComputableInSpaceWithOutput (fun a => runtimeAccept (s a)) enc encBool S := by
  refine (show ComputableInSpaceWithOutput (fun a => (s a).checked && if (s a).counting.isSome then
      ((s a).counting.getD Cslib.InductiveCounting.reject).phase == .accept else false)
      enc encBool S by space).of_enc_eq fun a => by
    cases h : (s a).counting <;> simp [runtimeAccept, h]

/-- Installing the controller on a computed radix. -/
@[local fun_prop]
private theorem install_budget (ntm : MultiTapeNTM k Bool State) {B : α → ℕ}
    (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => install ntm (B a)) enc encState S :=
  initial_budget (vertexBound_budget hB)
    (startID_budget ntm hB)

/-- The complete next-state callback, including bootstrap, radix changes, graph evaluation and
checked advance, uses the common budget without assuming that the runtime is reachable or well
formed. -/
private theorem runtimeNext_budget (ntm : MultiTapeNTM k Bool State)
    {s : α → Runtime} {symbol : α → Option Bool} {choice : α → Bool}
    (hs : ComputableInSpaceWithOutput s enc encRuntime S)
    (hsymbol : ComputableInSpaceWithOutput symbol enc (encSilentOption encBool) S)
    (hchoice : ComputableInSpaceWithOutput choice enc encBool S) :
    ComputableInSpaceWithOutput
      (fun a => runtimeNext ntm (s a) (symbol a) (choice a)) enc encRuntime S := by
  have hB := runtimeRadix_budget hs
  have hc := budget_optionGetD Cslib.InductiveCounting.reject (runtimeCounting_budget hs)
  have hN := vertexBound_budget (k := k) hB
  have _ := advance_budget hN (budget_comp_linear natSizeUnary hN) (startID_budget ntm hB) hc
    (localAnswer_budget ntm hB (runtimeLength_budget hs) (runtimeChecked_budget hs) hc hsymbol)
    hchoice
  refine (show ComputableInSpaceWithOutput (fun a =>
      let c := (s a).counting.getD Cslib.InductiveCounting.reject
      if (s a).counting.isSome then
        if !(s a).checked && overflowed c then
          ⟨(s a).length, 4 * (s a).radix, false, some (install ntm (4 * (s a).radix))⟩
        else if !(s a).checked && c.phase == .accept then
          ⟨(s a).length, (s a).radix, true, some (install ntm (s a).radix)⟩
        else ⟨(s a).length, (s a).radix, (s a).checked, some (Cslib.InductiveCounting.advance
          (vertexBound (k := k) (s a).radix) (vertexWidth k (s a).radix) (startID ntm (s a).radix)
          c (localAnswer ntm (s a).radix (s a).length (s a).checked c (symbol a)) (choice a))⟩
      else if (symbol a).isSome then ⟨(s a).length + 1, (s a).radix, (s a).checked, none⟩
      else let r := ((s a).length + 2) * 2 ^ (Fintype.card (Option State) + 2)
        ⟨(s a).length, r, false, some (install ntm r)⟩) enc encRuntime S by space).of_enc_eq
    fun a => by
      cases h : (s a).counting <;> simp [runtimeNext, h, vertexWidth, startRadix]

/-- Native linear workspace for the full runtime input-address callback. -/
theorem query_inSpace :
    ComputableInSpaceWithOutput (runtimeQuery k) encRuntime encNat
      (fun s => (encRuntime s).length) :=
  runtimeQuery_budget (by space)

/-- Native linear workspace for the full next-state callback on its exact input tuple. -/
theorem next_inSpace (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpaceWithOutput
      (fun p : Runtime × Option Bool × Bool => runtimeNext ntm p.1 p.2.1 p.2.2)
      (encProd encRuntime (encProd (encSilentOption encBool) encBool)) encRuntime
      (fun p => (encProd encRuntime (encProd (encSilentOption encBool) encBool) p).length) :=
  runtimeNext_budget ntm (by space) (by space) (by space)

/-- Native linear workspace for full runtime halt detection. -/
theorem halted_inSpace :
    ComputableInSpaceWithOutput runtimeHalted encRuntime encBool
      (fun s => (encRuntime s).length) :=
  runtimeHalted_budget (by space)

/-- Native linear workspace for full runtime acceptance detection. -/
theorem accept_inSpace :
    ComputableInSpaceWithOutput runtimeAccept encRuntime encBool
      (fun s => (encRuntime s).length) :=
  runtimeAccept_budget (by space)

end Turing.InductiveCounting

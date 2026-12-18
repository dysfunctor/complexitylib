/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InductiveCounting.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Tactic.Space

/-!
# Native controller routines for inductive counting

The certificates charge the full encoded arguments and apply to every state, including malformed
register contents. Width is supplied in unary: writing the binary register bound `2 ^ width`
then takes only linear space in that argument.

Unary conversion and fixed-list dispatch use the plain charged-space calculus.

## Main results

* `Turing.InductiveCounting.instruction_budget`: the local controller instruction.
* `Turing.InductiveCounting.advance_budget`: the instruction with storage and rank checks.
* `Turing.InductiveCounting.advance_inSpace`: the complete routine on its encoded input tuple.
* `Turing.InductiveCounting.query_budget`: the explicit edge or bad-vertex request.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.6][Sipser2013]
-/

@[expose] public section

namespace Turing.InductiveCounting

open MultiTapeTM ComputableInSpaceWithOutput Cslib.InductiveCounting

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

/-- Reading the encoded product underlying a controller state. -/
theorem stateData_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => stateData (s a)) enc
      (encProd encNat (encProd (encList encNat) (encProd encBool encBool))) S :=
  hs.of_enc_eq fun _ => rfl

/-- Reading the finite instruction label as its fixed natural code. -/
@[local fun_prop]
theorem phaseCode_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => phaseCode (s a).phase) enc encNat S :=
  (stateData_budget hs).fst'

/-- Reading the ten binary registers. -/
theorem registers_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => registers (s a)) enc (encList encNat) S :=
  (stateData_budget hs).snd'.fst'

/-- Reading the predicate flag. -/
@[local fun_prop]
theorem hit_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).hit) enc encBool S :=
  (stateData_budget hs).snd'.snd'.fst'

/-- Reading the final-scan flag. -/
@[local fun_prop]
theorem finalScan_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).finalScan) enc encBool S :=
  (stateData_budget hs).snd'.snd'.snd'

/-- A fixed register projection preserves the common budget. -/
theorem register_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) (i : ℕ) :
    ComputableInSpaceWithOutput (fun a => ((registers (s a)).drop i).headD 0) enc encNat S := by
  have hdrop : ∀ i, ComputableInSpaceWithOutput
      (fun a => (registers (s a)).drop i) enc (encList encNat) S := by
    intro i
    induction i with
    | zero => exact registers_budget hs
    | succ i ih => simpa only [List.tail_drop] using budget_tail ih
  exact budget_headD 0 (hdrop i)

/-- Case distinction on the finite phase, retaining an arbitrary common budget. -/
theorem phaseCases_budget {β : Type} {encB : β ↪ List Bool} {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) (F : Phase → α → β)
    (hF : ∀ p, ComputableInSpaceWithOutput (F p) enc encB S) :
    ComputableInSpaceWithOutput (fun a => F (s a).phase a) enc encB S := by
  refine (budget_dispatch
    [.round, .target, .candidate, .walk, .guess, .edge, .observe, .done, .accept, .reject]
    .reject F (fun p _ => hF p) (phaseCode_budget hs)).of_enc_eq fun a => ?_
  cases (s a).phase <;> rfl

/-- Constructing a state from its finite label, ten binary registers and two flags. -/
theorem state_budget {s : α → State}
    (hp : ComputableInSpaceWithOutput (fun a => phaseCode (s a).phase) enc encNat S)
    (hround : ComputableInSpaceWithOutput (fun a => (s a).round) enc encNat S)
    (hcount : ComputableInSpaceWithOutput (fun a => (s a).count) enc encNat S)
    (htarget : ComputableInSpaceWithOutput (fun a => (s a).target) enc encNat S)
    (hnext : ComputableInSpaceWithOutput (fun a => (s a).nextCount) enc encNat S)
    (hcandidate : ComputableInSpaceWithOutput (fun a => (s a).candidate) enc encNat S)
    (hselected : ComputableInSpaceWithOutput (fun a => (s a).selected) enc encNat S)
    (hremaining : ComputableInSpaceWithOutput (fun a => (s a).remaining) enc encNat S)
    (hcurrent : ComputableInSpaceWithOutput (fun a => (s a).current) enc encNat S)
    (hguess : ComputableInSpaceWithOutput (fun a => (s a).guess) enc encNat S)
    (hbits : ComputableInSpaceWithOutput (fun a => (s a).bits) enc encNat S)
    (hhit : ComputableInSpaceWithOutput (fun a => (s a).hit) enc encBool S)
    (hfinal : ComputableInSpaceWithOutput (fun a => (s a).finalScan) enc encBool S) :
    ComputableInSpaceWithOutput s enc encState S :=
  (show ComputableInSpaceWithOutput (fun a => stateData (s a)) enc
      (encProd encNat (encProd (encList encNat) (encProd encBool encBool))) S by
    space [stateData, registers]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem mkState_budget {p : Phase}
    {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : α → ℕ} {ht fs : α → Bool}
    (h0 : ComputableInSpaceWithOutput r0 enc encNat S)
      (h1 : ComputableInSpaceWithOutput r1 enc encNat S)
    (h2 : ComputableInSpaceWithOutput r2 enc encNat S)
      (h3 : ComputableInSpaceWithOutput r3 enc encNat S)
    (h4 : ComputableInSpaceWithOutput r4 enc encNat S)
      (h5 : ComputableInSpaceWithOutput r5 enc encNat S)
    (h6 : ComputableInSpaceWithOutput r6 enc encNat S)
      (h7 : ComputableInSpaceWithOutput r7 enc encNat S)
    (h8 : ComputableInSpaceWithOutput r8 enc encNat S)
      (h9 : ComputableInSpaceWithOutput r9 enc encNat S)
    (hht : ComputableInSpaceWithOutput ht enc encBool S)
      (hfs : ComputableInSpaceWithOutput fs enc encBool S) :
    ComputableInSpaceWithOutput (fun a => State.mk p (r0 a) (r1 a) (r2 a) (r3 a) (r4 a) (r5 a)
      (r6 a) (r7 a) (r8 a) (r9 a) (ht a) (fs a)) enc encState S :=
  state_budget (budget_const (phaseCode p)) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hht hfs

/-- Reading the `round` register preserves the common budget. -/
@[local fun_prop]
theorem round_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).round) enc encNat S :=
  (register_budget hs 0).of_enc_eq fun _ => rfl

/-- Reading the `count` register preserves the common budget. -/
@[local fun_prop]
theorem count_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).count) enc encNat S :=
  (register_budget hs 1).of_enc_eq fun _ => rfl

/-- Reading the `target` register preserves the common budget. -/
@[local fun_prop]
theorem target_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).target) enc encNat S :=
  (register_budget hs 2).of_enc_eq fun _ => rfl

/-- Reading the `nextCount` register preserves the common budget. -/
@[local fun_prop]
theorem nextCount_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).nextCount) enc encNat S :=
  (register_budget hs 3).of_enc_eq fun _ => rfl

/-- Reading the `candidate` register preserves the common budget. -/
@[local fun_prop]
theorem candidate_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).candidate) enc encNat S :=
  (register_budget hs 4).of_enc_eq fun _ => rfl

/-- Reading the `selected` register preserves the common budget. -/
@[local fun_prop]
theorem selected_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).selected) enc encNat S :=
  (register_budget hs 5).of_enc_eq fun _ => rfl

/-- Reading the `remaining` register preserves the common budget. -/
@[local fun_prop]
theorem remaining_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).remaining) enc encNat S :=
  (register_budget hs 6).of_enc_eq fun _ => rfl

/-- Reading the `current` register preserves the common budget. -/
@[local fun_prop]
theorem current_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).current) enc encNat S :=
  (register_budget hs 7).of_enc_eq fun _ => rfl

/-- Reading the `guess` register preserves the common budget. -/
@[local fun_prop]
theorem guess_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).guess) enc encNat S :=
  (register_budget hs 8).of_enc_eq fun _ => rfl

/-- Reading the `bits` register preserves the common budget. -/
@[local fun_prop]
theorem bits_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).bits) enc encNat S :=
  (register_budget hs 9).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem natBEq_budget {f g : α → ℕ}
    (hf : ComputableInSpaceWithOutput f enc encNat S)
    (hg : ComputableInSpaceWithOutput g enc encNat S) :
    ComputableInSpaceWithOutput (fun a => f a == g a) enc encBool S :=
  (budget_natEq hf hg).of_enc_eq fun _ => by congr 1

@[local fun_prop]
private theorem toNat_budget {f : α → Bool}
    (hf : ComputableInSpaceWithOutput f enc encBool S) :
    ComputableInSpaceWithOutput (fun a => (f a).toNat) enc encNat S :=
  budget_finite Bool.toNat hf

/-- Halt detection reads only the finite phase. -/
@[local fun_prop]
theorem halted_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => halted (s a)) enc encBool S := by
  refine (phaseCases_budget hs (fun p _ => p == .accept || p == .reject)
    (fun p => budget_const _)).of_enc_eq fun _ => rfl

/-- Acceptance detection reads only the finite phase. -/
theorem accepting_budget {s : α → State}
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => (s a).phase == .accept) enc encBool S :=
  phaseCases_budget hs (fun p _ => p == .accept) (fun _ => budget_const _)

variable {N width source : α → ℕ} {s : α → State} {answer choice : α → Bool}

/-- The complete register bound, with unary width, uses linear space on all inputs. -/
@[local fun_prop]
theorem registerBound_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encUnary S) :
    ComputableInSpaceWithOutput (fun a => registerBound (N a) (width a)) enc encNat S := by
  have _ := twoPowUnary
  have _ := budget_unaryToNat hw
  space [registerBound]

/-- A native certificate for the underlying local instruction, with no validity assumption. -/
@[local fun_prop]
theorem instruction_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encNat S)
    (hsource : ComputableInSpaceWithOutput source enc encNat S)
    (hs : ComputableInSpaceWithOutput s enc encState S)
    (hanswer : ComputableInSpaceWithOutput answer enc encBool S)
    (hchoice : ComputableInSpaceWithOutput choice enc encBool S) :
    ComputableInSpaceWithOutput
      (fun a => instruction (N a) (width a) (source a) (s a) (answer a) (choice a))
      enc encState S := by
  have hbranches (p : Phase) : ComputableInSpaceWithOutput
      (fun a => instruction (N a) (width a) (source a)
        { s a with phase := p } (answer a) (choice a)) enc encState S := by
    cases p
    all_goals
      dsimp only [instruction]
      space
  refine (phaseCases_budget hs _ hbranches).of_enc_eq fun a => ?_
  cases s a
  rfl

/-- The candidate cost is a fixed arithmetic expression in the supplied parameters. -/
@[local fun_prop]
theorem candidateCost_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encNat S) :
    ComputableInSpaceWithOutput (fun a => candidateCost (N a) (width a)) enc encNat S := by
  space [candidateCost]

/-- The target cost uses a fixed number of binary arithmetic operations. -/
@[local fun_prop]
theorem targetCost_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encNat S) :
    ComputableInSpaceWithOutput (fun a => targetCost (N a) (width a)) enc encNat S := by
  space [targetCost]

/-- The round cost uses a fixed number of binary arithmetic operations. -/
@[local fun_prop]
theorem roundCost_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encNat S) :
    ComputableInSpaceWithOutput (fun a => roundCost (N a) (width a)) enc encNat S := by
  space [roundCost]

/-- The full progress measure is computed in the common budget on arbitrary states. -/
@[local fun_prop]
theorem rank_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encNat S)
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => rank (N a) (width a) (s a)) enc encNat S := by
  have hbranches (p : Phase) : ComputableInSpaceWithOutput
      (fun a => rank (N a) (width a) { s a with phase := p }) enc encNat S := by
    cases p
    all_goals space [rank]
  refine (phaseCases_budget hs _ hbranches).of_enc_eq fun a => ?_
  cases s a
  rfl

/-- All ten storage checks are executable within the budget, including on malformed states. -/
@[local fun_prop]
theorem bounded_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encUnary S)
    (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => decide (Bounded (N a) (width a) (s a)))
      enc encBool S := by
  space [Bounded]

/-- One checked controller step: this certificate includes both the complete storage test and
the comparison of the old and new ranks. Width is unary, so the bound remains linear on all
arguments, without any register-validity hypothesis. -/
theorem advance_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hw : ComputableInSpaceWithOutput width enc encUnary S)
    (hsource : ComputableInSpaceWithOutput source enc encNat S)
    (hs : ComputableInSpaceWithOutput s enc encState S)
    (hanswer : ComputableInSpaceWithOutput answer enc encBool S)
    (hchoice : ComputableInSpaceWithOutput choice enc encBool S) :
    ComputableInSpaceWithOutput
      (fun a => advance (N a) (width a) (source a) (s a) (answer a) (choice a))
      enc encState S := by
  have _ := budget_unaryToNat hw
  space [advance]

/-- Initializing the controller includes its source-range check. -/
theorem initial_budget (hN : ComputableInSpaceWithOutput N enc encNat S)
    (hsource : ComputableInSpaceWithOutput source enc encNat S) :
    ComputableInSpaceWithOutput (fun a => initial (N a) (source a)) enc encState S := by
  space [initial]

/-- Tagged binary data for one edge or bad-vertex request. -/
def queryData : Query → Bool × ℕ × ℕ
  | .edge u v => (false, u, v)
  | .bad u => (true, u, 0)

theorem queryData_injective : Function.Injective queryData := by
  intro q r h
  cases q <;> cases r <;> simp_all [queryData]

/-- An oracle request stores its tag and at most two binary vertices. -/
def encQuery : Query ↪ List Bool :=
  ⟨fun q => encProd encBool (encProd encNat encNat) (queryData q),
    fun _ _ h => queryData_injective
      ((encProd encBool (encProd encNat encNat)).injective h)⟩

/-- The explicit request, including the finite-phase and final-scan selection. -/
theorem query_budget (hs : ComputableInSpaceWithOutput s enc encState S) :
    ComputableInSpaceWithOutput (fun a => query (s a)) enc (encSilentOption encQuery) S := by
  have hedge {u v : α → ℕ} (hu : ComputableInSpaceWithOutput u enc encNat S)
      (hv : ComputableInSpaceWithOutput v enc encNat S) :
      ComputableInSpaceWithOutput (fun a => Query.edge (u a) (v a)) enc encQuery S :=
    (show ComputableInSpaceWithOutput (fun a => (false, u a, v a)) enc
        (encProd encBool (encProd encNat encNat)) S by space).of_enc_eq fun _ => rfl
  have hbad : ComputableInSpaceWithOutput (fun a => Query.bad (s a).candidate) enc encQuery S :=
    (show ComputableInSpaceWithOutput (fun a => (true, (s a).candidate, 0)) enc
        (encProd encBool (encProd encNat encNat)) S by space).of_enc_eq fun _ => rfl
  have hbranches (p : Phase) : ComputableInSpaceWithOutput
      (fun a => query { s a with phase := p }) enc (encSilentOption encQuery) S := by
    have _ := hedge (current_budget hs) (guess_budget hs)
    have _ := hedge (candidate_budget hs) (target_budget hs)
    cases p
    all_goals space [query]
  refine (phaseCases_budget hs _ hbranches).of_enc_eq fun a => ?_
  cases s a
  rfl

/-- Full routine inputs: `N`, unary width, source, state, answer and choice. -/
def encAdvanceInput : (ℕ × ℕ × ℕ × State × Bool × Bool) ↪ List Bool :=
  encProd encNat (encProd encUnary (encProd encNat (encProd encState (encProd encBool encBool))))

/-- An unconditional native linear-space certificate for the complete checked routine. -/
theorem advance_inSpace :
    ComputableInSpaceWithOutput
      (fun a : ℕ × ℕ × ℕ × State × Bool × Bool =>
        advance a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
      encAdvanceInput encState fun a => (encAdvanceInput a).length := by
  exact advance_budget (by space) (by space) (by space) (by space) (by space) (by space)

end Turing.InductiveCounting

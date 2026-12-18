/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting.Predecessor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Scalar controller for one double-counting round

The outer cursor requests membership before testing incoming edges. A negative membership
reply starts the predecessor loop for that vertex. The outer cursor advances only after a
positive membership reply or a completed predecessor count. A rejected request terminates
the round, distinct from a completed round that encountered a tie.
-/

public section

namespace Turing.DoubleCounting.SourceRound

open Cslib.DoubleCounting MultiTapeTM ComputableInSpaceWithOutput
open NondeterministicQueryMachine (encReadChoice)

/-- Immutable arguments for a round of membership and adjacency calls. -/
structure Context where
  /-- Number of vertices. -/
  size : ℕ
  /-- Source for membership requests. -/
  source : ℕ
  /-- Radius used for every membership request in this round. -/
  radius : ℕ
  /-- Tally supplied to membership requests throughout this round. -/
  expected : Tally

/-- The current round prefix and any active predecessor loop. -/
structure State where
  /-- Original callback arguments. -/
  context : Context
  /-- Number of completed vertices. -/
  cursor : ℕ
  /-- Updated tally and tie flag for the completed prefix. -/
  update : RoundUpdate
  /-- Present while testing the incoming edges of the current vertex. -/
  predecessor : Option Predecessor.State
  /-- A callback rejected. -/
  rejected : Bool

/-- Binary graph size, source, radius and expected tally. -/
enc_structure encContext : Context where
  size : encNat, source : encNat, radius : encNat, expected : encTally

/-- Binary outer cursor and tally, with the active predecessor loop if present. -/
enc_structure encState : State where
  context : encContext, cursor : encNat, update : encRoundUpdate,
  predecessor : (encSilentOption Predecessor.encState), rejected : encBool

/-- Arguments of the currently requested same-input callback. -/
inductive Request where
  /-- Test the directed edge from one vertex to another. -/
  | edge (source target : ℕ)
  /-- Test membership in the original round for this vertex. -/
  | member (vertex : ℕ)

/-- Every vertex ID in the callback request is within the round's carrier. -/
@[expose] def Request.InRange (req : Request) (size : ℕ) : Prop :=
  match req with
  | .edge u v => u < size ∧ v < size
  | .member v => v < size

/-- Start with the supplied tally and no completed vertices. -/
@[expose] def initial (ctx : Context) : State :=
  ⟨ctx, 0, ⟨ctx.expected, false⟩, none, false⟩

/-- Rejection and completion of the outer cursor stop the controller. -/
@[expose] def halted (q : State) : Bool :=
  q.rejected || decide (q.context.size ≤ q.cursor)

/-- Dispatch the outer membership test or the current predecessor request. -/
@[expose] def request (q : State) : Request :=
  match q.predecessor with
  | none => .member q.cursor
  | some p => if p.memberPhase then .member p.cursor else .edge p.cursor q.cursor

private def predecessorContext (q : State) : Predecessor.Context :=
  ⟨q.context.size, q.context.source, q.cursor, q.context.radius, q.context.expected⟩

/-- Consume one result from the selected callback. The active predecessor loop uses its
landed reply handler, and every finished count contributes through `RoundUpdate.addVertex`. -/
@[expose] def advance (q : State) (reply : Option Bool) : State :=
  let nextVertex (update : RoundUpdate) : State :=
    { q with cursor := q.cursor + 1, update := update, predecessor := none }
  match reply with
  | none => { q with rejected := true }
  | some hit =>
    match q.predecessor with
    | none =>
      if hit then nextVertex q.update
      else
        { q with predecessor := some (Predecessor.initial
            ⟨q.context.size, q.context.source, q.cursor, q.context.radius, q.context.expected⟩) }
    | some p =>
      let next := Predecessor.advance p (some hit)
      if Predecessor.halted next then
        nextVertex (q.update.addVertex q.context.radius next.count)
      else { q with predecessor := some next }

private theorem live_spec {q : State} (hlive : halted q = false) :
    q.rejected = false ∧ q.cursor < q.context.size := by
  simpa only [halted, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] using hlive

/-- The original callback arguments are unchanged by any reply. -/
theorem advance_context (q : State) (reply : Option Bool) :
    (advance q reply).context = q.context := by
  cases reply with
  | none => rfl
  | some hit =>
    cases hp : q.predecessor <;> simp only [advance, hp]
    · cases hit <;> rfl
    · split <;> rfl

/-- The cursor never exceeds the number of vertices, including after a rejected reply. -/
theorem advance_cursor_le {q : State} (hlive : halted q = false) (reply : Option Bool) :
    (advance q reply).cursor ≤ q.context.size := by
  have hlt := (live_spec hlive).2
  cases reply with
  | none => exact hlt.le
  | some hit =>
    cases hp : q.predecessor <;> simp only [advance, hp]
    · cases hit <;> [exact hlt.le; exact hlt]
    · split <;> [exact hlt; exact hlt.le]

/-- A completed round retains its tie flag. A rejected round has no update. -/
@[expose] def result (q : State) : Option RoundUpdate :=
  if q.rejected then none else some q.update

/-- The controller retains its scalar registers while a callback reads the same input. -/
structure MachineState (τ : Type) where
  /-- Active or suspended controller. -/
  controller : State
  /-- Callback state while a request is pending. -/
  callee : Option τ

/-- The framed controller and, during a call, the entire encoded callee state. -/
enc_structure encMachineState (τ : Type) (encT : τ ↪ List Bool) : MachineState τ where
  controller : encState, callee : (encSilentOption encT)

/-- A bound on the entire round machine state, including the suspended caller and live callee. -/
theorem length_encMachineState_le {τ : Type} (encT : τ ↪ List Bool)
    (q : MachineState τ) (C D : ℕ) (hc : (encState q.controller).length ≤ C)
    (ht : ∀ t ∈ q.callee, (encT t).length ≤ D) :
    (encMachineState τ encT q).length ≤ 2 * C + D + 2 := by
  cases hcall : q.callee with
  | none => enc_len [encMachineState_apply, encMachineStateFields, hcall]
  | some t =>
    have hlen := ht t (by simp [hcall])
    enc_len [encMachineState_apply, encMachineStateFields, hcall]

/-- Enter the fixed round transition machine with the supplied radius and tally. -/
@[expose] def entry {τ : Type} (ctx : Context) : MachineState τ :=
  ⟨initial ctx, none⟩

/-- Read the optional update after a completed round. -/
@[expose] def answer {τ : Type} (q : MachineState τ) : Option RoundUpdate :=
  result q.controller

/-- Run calls on the original input. Entering and returning use the false selector.
An active callback receives each choice unchanged until it halts. -/
@[expose] def machine {τ : Type} (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    NondeterministicQueryMachine (MachineState τ) where
  init := entry ctx
  query q := q.callee.elim 0 N.query
  next := fun ⟨q, bit, choice⟩ =>
    let reject := ⟨advance q.controller none, none⟩
    match q.callee with
    | none =>
      if choice then reject else
        ⟨q.controller, some (start q.controller.context (request q.controller))⟩
    | some callee =>
      if N.halted callee then
        if choice then reject else ⟨advance q.controller (finish callee), none⟩
      else ⟨q.controller, some (N.next (callee, bit, choice))⟩
  halted q := halted q.controller
  accept q := !q.controller.rejected

/-- Changing the round context changes only the entry state. -/
theorem machine_withInit {τ : Type} (ctx next : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    (machine ctx N start finish).withInit (entry next) = machine next N start finish :=
  rfl

open scoped Predecessor in
/-- Resume the round using the optional reply, updating only its binary scalar registers. -/
theorem advance_inSpace :
    ComputableInSpaceWithOutput (fun p : State × Option Bool => advance p.1 p.2)
      (encProd encState (encSilentOption encBool)) encState
      (fun p => (encProd encState (encSilentOption encBool) p).length) := by
  have := Predecessor.initial_inSpace
  have := Predecessor.advance_inSpace
  have := Predecessor.halted_inSpace
  have := addVertex_inSpace
  space [advance]

/-- Re-enter a fixed round controller using only the supplied binary context. -/
theorem entry_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (entry (τ := τ)) encContext (encMachineState τ encT)
      (fun ctx => (encContext ctx).length) := by
  space [entry, initial]

/-- Query the original input at the callee's position, or at zero between calls. -/
theorem machine_query_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (hq : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length)) :
    ComputableInSpaceWithOutput (machine ctx N start finish).query (encMachineState τ encT) encNat
      (fun q => (encMachineState τ encT q).length) := by
  space [machine]

/-- The native halt test compares the binary cursor and size and checks the rejection bit. -/
theorem machine_halted_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    ComputableInSpaceWithOutput (machine ctx N start finish).halted (encMachineState τ encT) encBool
      (fun q => (encMachineState τ encT q).length) := by
  have := @budget_natLe
  space [machine, halted]

/-- A completed tied round accepts, while an explicit callback rejection does not. -/
theorem machine_accept_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool) :
    ComputableInSpaceWithOutput (machine ctx N start finish).accept (encMachineState τ encT) encBool
      (fun q => (encMachineState τ encT q).length) := by
  space [machine]

/-- Decode the reply for a caller while preserving the distinction between a tie and rejection. -/
theorem answer_inSpace {τ : Type} (encT : τ ↪ List Bool) :
    ComputableInSpaceWithOutput (answer (τ := τ)) (encMachineState τ encT)
      (encSilentOption encRoundUpdate)
      (fun q => (encMachineState τ encT q).length) := by
  space [answer, result]

/-- Private step-base record `(param, controller, readChoice)` passed alongside the optional
active callee inside `machine_next_withParameter_inSpace`. -/
private structure StepBase (κ : Type) where
  /-- Extra immutable callback parameter (`encK`). -/
  param : κ
  /-- Suspended outer round controller state (`encState`). -/
  controller : State
  /-- Input bit read and nondeterministic branch choice (`encReadChoice`). -/
  readChoice : Option Bool × Bool

/-- Purely private flat right-nested encoding of `StepBase κ`: framed `encK` `param`, framed
`encState` `controller`, then `encReadChoice` `readChoice`. -/
private enc_structure encStepBase (κ : Type) (encK : κ ↪ List Bool) : StepBase κ where
  param : encK,
  controller : encState,
  readChoice : encReadChoice

/-- Step the scalar round with an extra immutable parameter for callback entry. -/
theorem machine_next_withParameter_inSpace {κ τ : Type} (encK : κ ↪ List Bool)
    (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : κ → Context → Request → τ) (finish : τ → Option Bool)
    (hs : ComputableInSpaceWithOutput (fun (k, q) => start k q.context (request q))
      (encProd encK encState) encT (fun p => (encProd encK encState p).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length)) :
    let encStep := encProd (encProd encK (encMachineState τ encT)) encReadChoice
    ComputableInSpaceWithOutput (fun ((k, q), read, choice) => (machine ctx N (start k) finish).next
      (q, read, choice)) encStep (encMachineState τ encT) (fun p => (encStep p).length) := by
  intro encStep
  let encBase := encStepBase κ encK
  refine of_enc_eq (encB := encMachineState τ encT) (budget_comp_linear
    (encB := encProd encBase (encSilentOption encT))
    (f := fun p : (κ × MachineState τ) × Option Bool × Bool =>
      (⟨p.1.1, p.1.2.controller, p.2⟩, p.1.2.callee))
    (optionElimSnd
      (f := fun b : StepBase κ =>
        if b.readChoice.2 then MachineState.mk (advance b.controller none) none
        else MachineState.mk b.controller (some (start b.param b.controller.context
          (request b.controller))))
      (g := fun p : StepBase κ × τ =>
        if N.halted p.2 then
          if p.1.readChoice.2 then MachineState.mk (advance p.1.controller none) none
          else MachineState.mk (advance p.1.controller (finish p.2)) none
        else MachineState.mk p.1.controller (some (N.next (p.2, p.1.readChoice))))
      ?_ ?_) (by space)) ?_
  · have : ComputableInSpaceWithOutput
        (fun b : StepBase κ => start b.param b.controller.context (request b.controller))
        encBase encT (fun b => (encBase b).length) :=
      (budget_comp_linear hs (by space : ComputableInSpaceWithOutput
        (fun b : StepBase κ => (b.param, b.controller))
        encBase (encProd encK encState) fun b => (encBase b).length)).of_enc_eq fun _ => rfl
    have := budget_comp_linear advance_inSpace (by space : ComputableInSpaceWithOutput
      (fun b : StepBase κ => (b.controller, (none : Option Bool)))
      encBase (encProd encState (encSilentOption encBool)) fun b => (encBase b).length)
    space
  · have := budget_comp_linear advance_inSpace (by space : ComputableInSpaceWithOutput
      (fun p : StepBase κ × τ => (p.1.controller, (none : Option Bool)))
      (encProd encBase encT) (encProd encState (encSilentOption encBool))
      fun p => (encProd encBase encT p).length)
    have := budget_comp_linear advance_inSpace (by space : ComputableInSpaceWithOutput
      (fun p : StepBase κ × τ => (p.1.controller, finish p.2))
      (encProd encBase encT) (encProd encState (encSilentOption encBool))
      fun p => (encProd encBase encT p).length)
    space
  · rintro ⟨⟨k, ⟨q, _ | t⟩⟩, read, choice⟩ <;> cases choice <;> simp [machine]

/-- Advance the suspended caller or the active callee in linear space in their joint encoding. -/
theorem machine_next_inSpace {τ : Type} (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (hs : ComputableInSpaceWithOutput (fun q : State => start q.context (request q)) encState encT
      (fun q => (encState q).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length)) :
    ComputableInSpaceWithOutput (machine ctx N start finish).next
      (encProd (encMachineState τ encT) encReadChoice) (encMachineState τ encT)
      (fun p => (encProd (encMachineState τ encT) encReadChoice p).length) :=
  (budget_comp_linear (f := fun p : MachineState τ × Option Bool × Bool => (((), p.1), p.2))
    (machine_next_withParameter_inSpace encUnit encT ctx N (fun _ => start) finish
      (by space) hf hh hn) (by space)).of_enc_eq fun _ => rfl

open NondeterministicQueryMachine in
/-- Compile one round with a supplied input-dependent initializer and native same-input callbacks.
The state budget must cover all selector prefixes, including those on rejecting branches. -/
theorem exists_routines {α τ : Type} (enc : α ↪ List Bool) (encT : τ ↪ List Bool)
    (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (contextOf : α → Context) (S : α → ℕ)
    (hinit : ComputableInSpaceWithOutput contextOf enc encContext S)
    (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hs : ComputableInSpaceWithOutput (fun q : State => start q.context (request q)) encState encT
      (fun q => (encState q).length))
    (hf :
      ComputableInSpaceWithOutput finish encT (encSilentOption encBool) (fun t => (encT t).length))
    (hq : ComputableInSpaceWithOutput N.query encT encNat (fun t => (encT t).length))
    (hh : ComputableInSpaceWithOutput N.halted encT encBool (fun t => (encT t).length))
    (hn : ComputableInSpaceWithOutput N.next (encProd encT encReadChoice) encT
      (fun p => (encProd encT encReadChoice p).length))
    (hstates : ∃ c, ∀ a bits, (encMachineState τ encT
      ((machine (contextOf a) N start finish).run (enc a) bits)).length ≤ c * S a) :
    Nonempty (Routines (machine ctx N start finish) (fun a => entry (contextOf a)) enc S) := by
  obtain ⟨c, hstates⟩ := hstates
  exact (machine ctx N start finish).exists_routines (machine_query_inSpace encT _ _ _ _ hq)
    (machine_next_inSpace encT _ _ _ _ hs hf hh hn) (machine_halted_inSpace encT _ _ _ _)
    (machine_accept_inSpace encT _ _ _ _) _ S hlog (budget_comp_linear (entry_inSpace encT) hinit)
    ⟨c, hstates⟩

private theorem step_active {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (q : State) (hq : halted q = false) (s : τ) (choice : Bool)
    (hs : N.halted s = false) :
    (machine ctx N start finish).step input ⟨q, some s⟩ choice =
      ⟨q, some (N.step input s choice)⟩ := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, machine, hq, hs]

/-- Replay a first-halting callback on the original input. One false selector enters the
call and one returns. The final reply may be negative or may reject. -/
theorem replay_request {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (q : State) (hq : halted q = false) (bits : List Bool)
    (hcall : N.FirstHalting input bits (start q.context (request q))) :
    (machine ctx N start finish).replay input (false :: bits ++ [false]) ⟨q, none⟩ =
      ⟨advance q (finish (N.replay input bits (start q.context (request q)))), none⟩ := by
  rw [List.cons_append, NondeterministicQueryMachine.replay_cons]
  have henter : (machine ctx N start finish).step input ⟨q, none⟩ false =
      ⟨q, some (start q.context (request q))⟩ := by
    simp [NondeterministicQueryMachine.step, machine, hq]
  have hr := (machine ctx N start finish).replay_map_of_live input N (fun s => ⟨q, some s⟩)
    (step_active ctx N start finish input q hq) bits _ hcall.2
  rw [henter, NondeterministicQueryMachine.replay_append, hr]
  simp [NondeterministicQueryMachine.replay_cons, NondeterministicQueryMachine.step, machine,
    hq, hcall.1]

/-- Every completed vertex contributes at most one count and one distance increment,
independently of the callback's replies. -/
private theorem advance_tally_bounds {q : State} (reply : Option Bool)
    (hc : q.update.tally.count ≤ q.context.expected.count + q.cursor)
    (hs : q.update.tally.lengthSum ≤
      q.context.expected.lengthSum + q.cursor * (q.context.radius + 1)) :
    let next := advance q reply
    next.update.tally.count ≤ q.context.expected.count + next.cursor ∧
    next.update.tally.lengthSum ≤
      q.context.expected.lengthSum + next.cursor * (q.context.radius + 1) := by
  cases reply with
  | none => exact ⟨hc, hs⟩
  | some hit =>
    cases hp : q.predecessor <;> simp only [advance, hp]
    · cases hit
      · exact ⟨hc, hs⟩
      · simp only [↓reduceIte, Nat.add_mul]; exact ⟨by omega, by omega⟩
    · split
      · dsimp only [RoundUpdate.addVertex]
        split_ifs <;> simp only [Nat.add_mul] <;> exact ⟨by omega, by omega⟩
      · exact ⟨hc, hs⟩

private def PredecessorBounded (q : State) : Prop :=
  ∀ p ∈ q.predecessor, p.context = predecessorContext q ∧
    Predecessor.Bounded p ∧ Predecessor.halted p = false

private theorem advance_predecessorBounded {q : State} (hlive : halted q = false)
    (hpre : PredecessorBounded q) (reply : Option Bool) :
    PredecessorBounded (advance q reply) := by
  have hsize : 0 < q.context.size := Nat.zero_lt_of_lt (live_spec hlive).2
  cases reply with
  | none => exact hpre
  | some hit =>
    cases hp : q.predecessor with
    | none =>
      cases hit
      · intro p hmem
        obtain rfl := Option.mem_some_iff.mp (by simpa [advance, hp] using hmem)
        exact ⟨by simp [predecessorContext, advance, hp, Predecessor.initial],
          Predecessor.initial_bounded _,
          by simp [Predecessor.halted, Predecessor.initial, Nat.not_le.mpr hsize]⟩
      · simp [PredecessorBounded, advance, hp]
    | some p =>
      obtain ⟨hctx, hbounded, hactive⟩ := hpre p (by simp [hp])
      simp only [PredecessorBounded, advance, hp]
      split
      · simp
      · rename_i hnext
        rintro next hmem
        obtain rfl := Option.mem_some_iff.mp hmem
        exact ⟨(Predecessor.advance_context _ _).trans hctx,
          Predecessor.advance_bounded hbounded hactive _, Bool.eq_false_iff.mpr hnext⟩

private def remaining {m : Type → Type} [Monad m] {n : ℕ}
    (edge : Fin n → Fin n → m Bool) (member : Fin n → m Bool)
    (failCount : m ℕ) (failRound : m RoundUpdate) (q : State) : m RoundUpdate :=
  let loop := Fin.foldlMFrom (scanVertex edge member q.context.radius)
  if q.rejected then failRound else
    match q.predecessor with
    | none => loop q.update q.cursor
    | some p =>
      if hv : q.cursor < n then do
        let c ← Predecessor.remaining edge member failCount ⟨q.cursor, hv⟩ p
        loop (q.update.addVertex q.context.radius c) (q.cursor + 1)
      else pure q.update

private theorem remaining_initial {m : Type → Type} [Monad m] (ctx : Context)
    (edge : Fin ctx.size → Fin ctx.size → m Bool) (member : MembershipScan m ctx.size)
    (failCount : m ℕ) (failRound : m RoundUpdate) :
    remaining edge (member ctx.radius ctx.expected) failCount failRound (initial ctx) =
      scanNextRound edge member ctx.radius ctx.expected := by
  simp only [remaining, initial, Bool.false_eq_true, ↓reduceIte, Fin.foldlMFrom_zero, scanNextRound]

private theorem remaining_of_done {m : Type → Type} [Monad m] {n : ℕ}
    (edge : Fin n → Fin n → m Bool) (member : Fin n → m Bool)
    (failCount : m ℕ) (failRound : m RoundUpdate) (q : State)
    (hr : q.rejected = false) (hi : n ≤ q.cursor) :
    remaining edge member failCount failRound q = pure q.update := by
  cases hp : q.predecessor <;> simp [remaining, hr, hi.not_gt, hp, Fin.foldlMFrom_of_le _ _ hi]

private theorem remaining_bind {m : Type → Type} [Monad m] [LawfulMonad m] {n : ℕ}
    (read : Request → m Bool) (failCount : m ℕ) (failRound : m RoundUpdate)
    (q : State) (hs : q.context.size = n) (hlive : halted q = false)
    (hp : PredecessorBounded q) :
    let edge (u v : Fin n) := read (.edge u v)
    let member (v : Fin n) := read (.member v)
    remaining edge member failCount failRound q =
      (read (request q) >>= fun hit =>
        remaining edge member failCount failRound (advance q (some hit))) := by
  intro edge member
  obtain ⟨hr, hv⟩ := live_spec hlive
  have hi : q.cursor < n := hs ▸ hv
  cases hpre : q.predecessor with
  | none =>
    simp only [remaining, hr, hpre, Bool.false_eq_true, ↓reduceIte, request,
      Fin.foldlMFrom_step _ _ hi, scanVertex, bind_assoc]
    congr 1; funext hit
    cases hit <;> simp [advance, hpre, Predecessor.remaining_initial, member, hi, hr]
  | some p =>
    obtain ⟨hctx, _, hplive⟩ := hp p (by simp [hpre])
    have hsize : p.context.size = n :=
      (congrArg Predecessor.Context.size hctx).trans hs
    obtain ⟨hpr, hpc⟩ := Bool.or_eq_false_iff.mp hplive
    have hj : p.cursor < n := by simpa [hsize] using hpc
    conv_lhs => simp only [remaining, hr, hpre, Bool.false_eq_true, ↓reduceIte, dite_eq_left hi]
    rw [Predecessor.remaining_bind edge member failCount ⟨q.cursor, hi⟩ p hj hpr, bind_assoc]
    have hread : (if p.memberPhase then member ⟨p.cursor, hj⟩
        else edge ⟨p.cursor, hj⟩ ⟨q.cursor, hi⟩) = read (request q) := by
      cases hphase : p.memberPhase <;> simp [request, hpre, hphase, member, edge]
    rw [hread]
    congr 1; funext hit
    let next := Predecessor.advance p (some hit)
    have hnextReject : next.rejected = false := by
      cases he : Predecessor.observe p hit <;> simp [next, Predecessor.advance, he, hpr]
    change (_ >>= _) = remaining edge member failCount failRound (advance q (some hit))
    by_cases hdone : Predecessor.halted next = true
    · have hd : n ≤ next.cursor := by
        have hns : next.context.size = n := by rw [Predecessor.advance_context, hsize]
        simpa [Predecessor.halted, hns, hnextReject] using hdone
      rw [Predecessor.remaining_of_done edge member failCount _ _ hnextReject hd, pure_bind]
      simp [advance, hpre, next, hdone, hr, remaining]
    · simp [advance, hpre, next, Bool.eq_false_iff.mpr hdone, hr, remaining, hi]

private def readRequest {τ : Type} (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (ctx : Context) (req : Request) : StateT (List Bool) Option Bool :=
  fun
    | false :: bits => N.readReply finish input (start ctx req) bits
    | _ => none

private theorem readRequest_of_success {τ : Type} (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (ctx : Context) (req : Request)
    (bits rest : List Bool) (hit : Bool)
    (hread : (readRequest N start finish input ctx req).run bits = some (hit, rest)) :
    ∃ tail, bits = false :: tail ∧
      N.readReply finish input (start ctx req) tail = some (hit, rest) := by
  rcases bits with _ | ⟨_ | _, tail⟩
  · cases hread
  · exact ⟨tail, rfl, hread⟩
  · cases hread

private theorem readRequest_length_lt {τ : Type} (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (ctx : Context) (req : Request)
    (bits rest : List Bool) (hit : Bool)
    (hread : (readRequest N start finish input ctx req).run bits = some (hit, rest)) :
    rest.length < bits.length := by
  obtain ⟨tail, rfl, htail⟩ :=
    readRequest_of_success N start finish input ctx req bits rest hit hread
  obtain ⟨callBits, rfl, _, _⟩ := (N.readReply_iff finish input tail _ hit rest).mp htail
  simp
  omega

private theorem successful_request_iff {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (q : State) (bits : List Bool) (final : MachineState τ)
    (hlive : halted q = false) (ha : (answer final).isSome = true) :
    let M := machine ctx N start finish
    M.FirstHalting input bits ⟨q, none⟩ ∧ M.replay input bits ⟨q, none⟩ = final ↔
      ∃ hit rest, (readRequest N start finish input q.context (request q)).run bits =
          some (hit, rest) ∧
        M.FirstHalting input rest ⟨advance q (some hit), none⟩ ∧
        M.replay input rest ⟨advance q (some hit), none⟩ = final := by
  let M := machine ctx N start finish
  let reject : MachineState τ := ⟨advance q none, none⟩
  have hreject : M.halted reject = true := by simp [M, reject, machine, halted, advance]
  have hne : reject ≠ final := fun he => by rw [← he] at ha; cases ha
  cases bits with
  | nil =>
    simp [NondeterministicQueryMachine.FirstHalting, machine, hlive, readRequest, StateT.run]
  | cons b bits =>
    dsimp only
    rw [M.firstHalting_cons_iff, M.replay_cons]
    change (halted q = false ∧ M.FirstHalting input bits (M.step input ⟨q, none⟩ b)) ∧
      M.replay input bits (M.step input ⟨q, none⟩ b) = final ↔ _
    simp only [hlive, true_and]
    cases b
    · have hstep : M.step input ⟨q, none⟩ false = ⟨q, some (start q.context (request q))⟩ := by
        simp [M, machine, NondeterministicQueryMachine.step, hlive]
      rw [hstep]
      refine M.successful_call_iff N input (fun s => ⟨q, some s⟩) finish
        (fun hit => ⟨advance q (some hit), none⟩) reject final hreject hne
        (fun _ => hlive) (step_active ctx N start finish input q hlive) (fun s bit hs => ?_) _ _
      cases bit <;> cases he : finish s <;>
        simp [M, machine, NondeterministicQueryMachine.step, hlive, hs, he, reject]
    · have hstep : M.step input ⟨q, none⟩ true = reject := by
        simp [M, machine, NondeterministicQueryMachine.step, hlive, reject]
      rw [hstep, M.replay_of_halted input hreject]
      simp [hne, readRequest, StateT.run]

/-- Interpret the finite round scan with the original input and a stream of selectors.
A result carries the unused suffix, so equality of return values cannot identify occurrences. -/
def replayScan {τ : Type} (ctx : Context) (N : NondeterministicQueryMachine τ)
    (start : Context → Request → τ) (finish : τ → Option Bool)
    (input bits : List Bool) : Option (RoundUpdate × List Bool) :=
  (scanNextRound
    (fun u v : Fin ctx.size => readRequest N start finish input ctx (.edge u v))
    (fun _ _ v => readRequest N start finish input ctx (.member v))
    ctx.radius ctx.expected).run bits

-- Forget the selector suffix while keeping failure possible.
private def ReturnsOnSuccess {σ α : Type} (run : StateT σ Option α) (value : α) : Prop :=
  ∀ before actual after, run.run before = some (actual, after) → actual = value

private theorem returns_pure {σ α : Type} (value : α) :
    ReturnsOnSuccess (pure value : StateT σ Option α) value :=
  fun _ _ _ h => congrArg Prod.fst (Option.some.inj h).symm

private theorem returns_bind {σ α β : Type} {run : StateT σ Option α}
    {next : α → StateT σ Option β} {a : α} {b : β}
    (hrun : ReturnsOnSuccess run a) (hnext : ReturnsOnSuccess (next a) b) :
    ReturnsOnSuccess (run >>= next) b := by
  intro before actual after h
  change (run.run before).bind (fun p => (next p.1).run p.2) = some (actual, after) at h
  obtain ⟨⟨value, middle⟩, hv, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := hrun before value middle hv
  exact hnext middle actual after hn

private theorem returns_foldlM {σ α : Type} {n : ℕ}
    (step : α → Fin n → StateT σ Option α) (spec : α → Fin n → α) (initial : α)
    (hstep : ∀ a i, ReturnsOnSuccess (step a i) (spec a i)) :
    ReturnsOnSuccess (Fin.foldlM n step initial) (Fin.foldlM (m := Id) n spec initial) := by
  induction n with
  | zero =>
    simp only [Fin.foldlM_zero]
    exact returns_pure initial
  | succ n ih =>
    simp only [Fin.foldlM_succ_last]
    exact returns_bind (ih (fun a i => step a i.castSucc) (fun a i => spec a i.castSucc)
      (fun a i => hstep a i.castSucc)) (hstep _ (Fin.last n))

private theorem replayScan_returns {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (edge : Fin ctx.size → Fin ctx.size → Bool) (member : Fin ctx.size → Bool)
    (hedge : ∀ u v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.edge u v)) bits = some (hit, rest) → hit = edge u v)
    (hmember : ∀ v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.member v)) bits = some (hit, rest) → hit = member v) :
    ReturnsOnSuccess (fun bits => replayScan ctx N start finish input bits)
      (scanNextRound (m := Id) edge (fun _ _ => member) ctx.radius ctx.expected) := by
  let read := readRequest N start finish input ctx
  let E (u v : Fin ctx.size) := read (.edge u v)
  let M (v : Fin ctx.size) := read (.member v)
  have hread (req : Request) (value : Bool)
      (hg : ∀ bits hit rest, N.readReply finish input (start ctx req) bits =
        some (hit, rest) → hit = value) : ReturnsOnSuccess (read req) value := by
    rintro (_ | ⟨_ | _, bits⟩) hit rest h <;> first | cases h | exact hg bits hit rest h
  have hE (u v : Fin ctx.size) := hread (.edge u v) (edge u v) (hedge u v)
  have hM (v : Fin ctx.size) := hread (.member v) (member v) (hmember v)
  have hpred (v : Fin ctx.size) : ReturnsOnSuccess (countPredecessors E M v)
      (countPredecessors (m := Id) edge member v) := by
    unfold countPredecessors
    refine returns_foldlM _ _ _ fun _ u => returns_bind (hE u v) ?_
    unfold predecessorStep
    cases edge u v
    · exact returns_pure _
    · refine returns_bind (hM u) ?_; cases member u <;> exact returns_pure _
  have hstep (a : RoundUpdate) (v : Fin ctx.size) :
      ReturnsOnSuccess (scanVertex E M ctx.radius a v)
        (scanVertex (m := Id) edge member ctx.radius a v) := by
    unfold scanVertex
    refine returns_bind (hM v) ?_
    cases member v
    · exact returns_bind (hpred v) (returns_pure _)
    · exact returns_pure _
  change ReturnsOnSuccess (scanNextRound E (fun _ _ => M) ctx.radius ctx.expected) _
  unfold scanNextRound
  exact returns_foldlM _ _ _ hstep

/-- At exact current totals and a unique passing transcript, every successful round replay
returns the exact next tally and reports whether the next passing transcript is unique.
Each successful supplied callback parse must return the corresponding mathematical bit. -/
theorem replayScan_correct {τ : Type} (ctx : Context) (source : Fin ctx.size)
    (r : Fin ctx.size → Fin ctx.size → Prop)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hexact : ctx.expected = expected r source ctx.radius)
    (hpass : ∃! w, Passes r source ctx.radius w)
    (hedge : ∀ u v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.edge u v)) bits = some (hit, rest) →
        (hit = true ↔ r u v))
    (hmember : ∀ v : Fin ctx.size, ∀ bits hit rest,
      N.readReply finish input (start ctx (.member v)) bits = some (hit, rest) →
        (hit = true ↔ v ∈ round r source ctx.radius))
    {bits rest : List Bool} {update : RoundUpdate}
    (h : replayScan ctx N start finish input bits = some (update, rest)) :
    update.tally = expected r source (ctx.radius + 1) ∧
      (update.bad = false ↔ ∃! w, Passes r source (ctx.radius + 1) w) := by
  classical
  let edge (u v : Fin ctx.size) := decide (r u v)
  let member (v : Fin ctx.size) := decide (v ∈ round r source ctx.radius)
  have he u v bits hit rest h :=
    Bool.eq_iff_iff.mpr (by simpa only [edge, decide_eq_true_eq] using hedge u v bits hit rest h :
      hit = true ↔ edge u v = true)
  have hm v bits hit rest h :=
    Bool.eq_iff_iff.mpr (by simpa only [member, decide_eq_true_eq] using hmember v bits hit rest h :
      hit = true ↔ member v = true)
  have hout := replayScan_returns ctx N start finish input edge member he hm bits update rest h
  obtain ⟨ideal, hideal, htally, hbad⟩ := scanNextRound_correct (m := Id)
    (edge := edge) (member := fun _ _ => member) (fun _ _ => rfl) (fun _ => rfl) hpass
  rw [hout, hexact, hideal]
  exact ⟨htally, hbad⟩

private theorem firstHalting_iff_remaining {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input : List Bool) (update : RoundUpdate) (q : State) (bits : List Bool)
    (hc : q.context = ctx) (hp : PredecessorBounded q) :
    let M := machine ctx N start finish
    (M.FirstHalting input bits ⟨q, none⟩ ∧ answer (M.replay input bits ⟨q, none⟩) = some update) ↔
    (remaining
      (fun u v : Fin ctx.size => readRequest N start finish input ctx (.edge u v))
      (fun v => readRequest N start finish input ctx (.member v))
      (fun _ => none) (fun _ => none) q).run bits = some (update, []) := by
  let M := machine ctx N start finish
  let read := readRequest N start finish input ctx
  let rem := remaining (fun u v : Fin ctx.size => read (.edge u v)) (fun v => read (.member v))
    (fun _ => none) (fun _ => none)
  change (M.FirstHalting input bits ⟨q, none⟩ ∧ answer (M.replay input bits ⟨q, none⟩) =
    some update) ↔ (rem q).run bits = some (update, [])
  induction bits using (measure (List.length : List Bool → ℕ)).wf.induction generalizing q with
  | h bits ih =>
    cases hlive : halted q with
    | false =>
      have hbind := remaining_bind read (fun _ => none) (fun _ => none) q
        (congrArg Context.size hc) hlive hp
      change rem q = _ at hbind
      rw [hbind]
      change _ ↔ ((read (request q)).run bits >>= fun p =>
        (rem (advance q (some p.1))).run p.2) = some (update, [])
      have hnext (hit : Bool) (rest : List Bool)
          (hr : (read (request q)).run bits = some (hit, rest)) :=
        ih rest (readRequest_length_lt N start finish input ctx _ bits rest hit hr)
          (q := advance q (some hit)) ((advance_context _ _).trans hc)
          (advance_predecessorBounded hlive hp _)
      constructor
      · rintro ⟨hf, ha⟩
        obtain ⟨hit, rest, hr, hf', hfinal⟩ :=
          (successful_request_iff ctx N start finish input q bits (M.replay input bits ⟨q, none⟩)
            hlive (by simp [ha])).mp ⟨hf, rfl⟩
        have hr' : (read (request q)).run bits = some (hit, rest) := by simpa [read, hc] using hr
        rw [hr']
        exact (hnext hit rest hr').mp ⟨hf', hfinal ▸ ha⟩
      · intro h
        obtain ⟨⟨hit, rest⟩, hr, hrest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hf, ha⟩ := (hnext hit rest hr).mpr hrest
        obtain ⟨hf', hfinal⟩ :=
          (successful_request_iff ctx N start finish input q bits
            (M.replay input rest ⟨advance q (some hit), none⟩) hlive
            (by simp [ha])).mpr ⟨hit, rest, by simpa [read, hc] using hr, hf, rfl⟩
        exact ⟨hf', hfinal.symm ▸ ha⟩
    | true =>
      have hh : M.halted ⟨q, none⟩ = true := hlive
      rw [M.firstHalting_iff_nil_of_halted input bits ⟨q, none⟩ hh,
        M.replay_of_halted input hh]
      cases hr : q.rejected
      · have hge : ctx.size ≤ q.cursor := by simpa [halted, hr, hc] using hlive
        simp [answer, result, hr, rem, remaining_of_done _ _ _ _ _ hr hge,
          StateT.run, pure, StateT.pure, and_comm]
      · simp [answer, result, hr, rem, remaining, StateT.run]

/-- A successful first halt is precisely an occurrence of `scanNextRound` that consumes
the entire selector list. The equality identifies its full tally and tie flag. -/
theorem firstHalting_iff_replayScan {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ) (finish : τ → Option Bool)
    (input bits : List Bool) (update : RoundUpdate) :
    (machine ctx N start finish).FirstHalting input bits (entry ctx) ∧
        answer ((machine ctx N start finish).run input bits) = some update ↔
      replayScan ctx N start finish input bits = some (update, []) := by
  have h := firstHalting_iff_remaining ctx N start finish input update (initial ctx) bits rfl
    (by simp [PredecessorBounded, initial])
  rwa [remaining_initial ctx _ (fun _ _ v => readRequest N start finish input ctx (.member v))] at h

open NondeterministicQueryMachine in
/-- At a sufficient native clock, count exactly the selector lists on which the typed scan
returns a round update and consumes the whole list. Tied updates contribute and rejected
callbacks do not. -/
theorem branchCount_eq_encard_replayScan {α τ : Type}
    {enc : α ↪ List Bool} {S : α → ℕ} {ctx : Context}
    {N : NondeterministicQueryMachine τ} {start : Context → Request → τ}
    {finish : τ → Option Bool} {contextOf : α → Context}
    (R : Routines (machine ctx N start finish) (fun a => entry (contextOf a)) enc S)
    (a : α) {fuel : ℕ} (hclock : R.machine.RunsInTime (enc a) fuel) :
    ((Native.countingMachine R.I R.P R.F R.C).branchCount
      (fun out => decide (out = [true])) fuel (R.machine.initCfg (enc a)) : ℕ∞) =
      {bits : List Bool | ∃ update,
        replayScan (contextOf a) N start finish (enc a) bits = some (update, [])}.encard := by
  rw [R.branchCount_eq_encard_firstHalting a hclock]
  congr 1
  ext bits
  simp only [Set.mem_ofPred_eq, decide_eq_true_eq, List.cons.injEq, and_true]
  change ((machine (contextOf a) N start finish).FirstHalting (enc a) bits (entry (contextOf a)) ∧
    (!((machine (contextOf a) N start finish).run (enc a) bits).controller.rejected) = true) ↔ _
  have he (s : MachineState τ) : (!s.controller.rejected) = true ↔
      ∃ u, answer s = some u := by
    cases h : s.controller.rejected <;> simp [answer, result, h]
  rw [he, ← exists_and_left]
  exact exists_congr (firstHalting_iff_replayScan (contextOf a) N start finish (enc a) bits)

private theorem request_inRange {q : State} (hlive : halted q = false)
    (hp : PredecessorBounded q) : (request q).InRange q.context.size := by
  have hi := (live_spec hlive).2
  cases hq : q.predecessor with
  | none => simpa only [request, hq, Request.InRange] using hi
  | some p =>
    obtain ⟨hctx, _, hplive⟩ := hp p (by simp [hq])
    have hj : p.cursor < q.context.size := by
      simp only [Predecessor.halted, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        Nat.not_le, hctx] at hplive
      exact hplive.2
    cases hphase : p.memberPhase
    · simpa only [request, hq, hphase, Bool.false_eq_true, ite_false, Request.InRange] using
        And.intro hj hi
    · simpa only [request, hq, hphase, ite_true, Request.InRange] using hj

private def ScalarBounds (ctx : Context) (q : State) : Prop :=
  q.context = ctx ∧ q.cursor ≤ ctx.size ∧
    q.update.tally.count ≤ ctx.expected.count + q.cursor ∧
    q.update.tally.lengthSum ≤ ctx.expected.lengthSum + q.cursor * (ctx.radius + 1) ∧
    PredecessorBounded q

private theorem run_prefixInvariant {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let st := (machine ctx N start finish).run input choices
    ScalarBounds ctx st.controller ∧
      ∀ t ∈ st.callee, ∃ req bits, req.InRange ctx.size ∧
        N.replay input bits (start ctx req) = t := by
  let M := machine ctx N start finish
  let P (st : MachineState τ) : Prop :=
    ScalarBounds ctx st.controller ∧
      ∀ t ∈ st.callee, ∃ req callBits, req.InRange ctx.size ∧
        N.replay input callBits (start ctx req) = t
  have hadv {q : State} (hlive : halted q = false) (hq : ScalarBounds ctx q)
      (reply : Option Bool) : ScalarBounds ctx (advance q reply) := by
    obtain ⟨hc, _, ht, hl, hp⟩ := hq
    rw [← hc] at ht hl ⊢
    obtain ⟨ht', hl'⟩ := advance_tally_bounds reply ht hl
    exact ⟨advance_context _ _, advance_cursor_le hlive reply, ht', hl',
      advance_predecessorBounded hlive hp reply⟩
  suffices ∀ bits (q : State), ScalarBounds ctx q → P (M.replay input bits ⟨q, none⟩) from
    this choices (initial ctx) (by simp [ScalarBounds, PredecessorBounded, initial])
  intro bits
  induction bits using (measure (List.length : List Bool → ℕ)).wf.induction with
  | h bits ih =>
    intro q hq
    cases hlive : halted q with
    | true =>
      rw [M.replay_of_halted input (s := ⟨q, none⟩) hlive]
      exact ⟨hq, by simp⟩
    | false =>
      cases bits with
      | nil => exact ⟨hq, by simp⟩
      | cons b tail =>
        rw [M.replay_cons]
        cases b
        · rw [show M.step input ⟨q, none⟩ false = ⟨q, some (start q.context (request q))⟩ by
            simp [M, machine, NondeterministicQueryMachine.step, hlive]]
          refine NondeterministicQueryMachine.replay_call M N input (fun s => ⟨q, some s⟩) P
            (step_active ctx N start finish input q hlive) _ tail ?_
            fun callBits bit rest htail hfirst => ?_
          · refine ⟨hq, fun t ht =>
              ⟨request q, tail, hq.1 ▸ request_inRange hlive hq.2.2.2.2, ?_⟩⟩
            simpa only [Option.mem_some_iff, hq.1] using ht
          · have hlt : rest.length < (false :: tail).length := by
              simp only [htail, List.length_cons, List.length_append]
              omega
            cases bit <;>
              simpa [M, machine, NondeterministicQueryMachine.step, hlive, hfirst.1] using
                ih rest hlt _ (hadv hlive hq _)
        · rw [show M.step input ⟨q, none⟩ true = ⟨advance q none, none⟩ by
            simp [M, machine, NondeterministicQueryMachine.step, hlive]]
          exact ih tail (Nat.lt_succ_self _) _ (hadv hlive hq none)

/-- Every selector prefix retains the original context and bounds the cursor and tally.
These bounds also apply when a selector or callback rejects. -/
theorem run_scalar_bounds {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    q.context = ctx ∧ q.cursor ≤ ctx.size ∧
      q.update.tally.count ≤ ctx.expected.count + q.cursor ∧
      q.update.tally.lengthSum ≤ ctx.expected.lengthSum + q.cursor * (ctx.radius + 1) := by
  obtain ⟨⟨hc, hcursor, hcount, hsum, _⟩, _⟩ :=
    run_prefixInvariant ctx N start finish input choices
  exact ⟨hc, hcursor, hcount, hsum⟩

/-- On every branch any retained predecessor state has bounded cursor and count and belongs
to the current outer vertex. -/
theorem run_predecessor_bounds {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    ∀ p : Predecessor.State, p ∈ q.predecessor →
      p.context = ⟨ctx.size, ctx.source, q.cursor, ctx.radius, ctx.expected⟩ ∧
      Predecessor.Bounded p ∧ Predecessor.halted p = false := by
  obtain ⟨⟨hc, _, _, _, hp⟩, _⟩ := run_prefixInvariant ctx N start finish input choices
  dsimp only
  intro p hmem
  simpa only [predecessorContext, hc] using hp p hmem

/-- Space for the encoded round caller, including its context, tally and suspended predecessor. -/
@[expose] def callerStateBound (ctx : Context) : ℕ :=
  let B := Nat.log2 ctx.size + 1
  let V := max (ctx.expected.count + ctx.size)
    (ctx.expected.lengthSum + ctx.size * (ctx.radius + 1))
  6 * (encContext ctx).length + 18 * B + 12 * (Nat.log2 (V * V) + 1) + 33

/-- The framed caller and a fully encoded callee of length at most `D`. -/
@[expose] def roundStateBound (ctx : Context) (D : ℕ) : ℕ :=
  2 * callerStateBound ctx + D + 2

/-- The caller workspace charges its context, the finite indices, and the binary tally
envelope. The bound includes an active predecessor loop and also holds after rejection. -/
theorem length_encState_run_le {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    let q := ((machine ctx N start finish).run input choices).controller
    (encState q).length ≤ callerStateBound ctx := by
  dsimp only [callerStateBound]
  obtain ⟨⟨hc, hcursor, hcount, hsum, hp⟩, _⟩ :=
    run_prefixInvariant ctx N start finish input choices
  set q := ((machine ctx N start finish).run input choices).controller
  set B := Nat.log2 ctx.size + 1
  set V := max (ctx.expected.count + ctx.size)
    (ctx.expected.lengthSum + ctx.size * (ctx.radius + 1))
  have hi : (encNat q.cursor).length ≤ B := length_encNat_le_log2 hcursor
  have hcount' : q.update.tally.count ≤ V :=
    hcount.trans ((Nat.add_le_add_left hcursor _).trans (le_max_left _ _))
  have hsq : V ≤ V * V := by cases V <;> simp
  have hsum' : q.update.tally.lengthSum ≤ V * V :=
    hsum.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hcursor) _).trans
      ((le_max_right _ _).trans hsq))
  have hupdate := length_encRoundUpdate_le hcount' hsum'
  have hpred : ((encSilentOption Predecessor.encState) q.predecessor).length ≤
      2 * (encContext ctx).length + 8 * B + 10 := by
    cases hq : q.predecessor with
    | none => simp [encSilentOption_none]
    | some p =>
      obtain ⟨hctx, hb, _⟩ := hp p (by simp only [hq, Option.mem_some_iff])
      have hctxLen : (Predecessor.encContext p.context).length ≤
          (encContext ctx).length + 2 * B + 1 := by
        enc_len [hctx, predecessorContext, hc, Predecessor.encContext_apply,
          Predecessor.encContextFields, encContext_apply, encContextFields]
      have h := Predecessor.length_encState_le hb
      have hsize : p.context.size = ctx.size := by simp [hctx, predecessorContext, hc]
      rw [hsize] at h
      enc_len
  enc_len [encState_apply, encStateFields, hc]

/-- A round has at most one successful first-halting selector list when every in-range request
has at most one first-halting callback trace with a reply. A tied update still counts as success. -/
theorem subsingleton_successful_firstHalting {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hrequest : ∀ req, req.InRange ctx.size →
      {bits : List Bool | N.FirstHalting input bits (start ctx req) ∧
        (finish (N.replay input bits (start ctx req))).isSome}.Subsingleton) :
    let M := machine ctx N start finish
    {bits : List Bool | M.FirstHalting input bits M.init ∧
      (answer (M.run input bits)).isSome}.Subsingleton := by
  intro M left ⟨hl1, hl2⟩ right ⟨hr1, hr2⟩
  suffices ∀ q, q.context = ctx → PredecessorBounded q →
      ∀ left right,
        M.FirstHalting input left ⟨q, none⟩ → (answer (M.replay input left ⟨q, none⟩)).isSome →
        M.FirstHalting input right ⟨q, none⟩ → (answer (M.replay input right ⟨q, none⟩)).isSome →
        left = right from
    this (initial ctx) rfl (by simp [PredecessorBounded, initial]) left right hl1 hl2 hr1 hr2
  intro q hctx hp left right hlf hla hrf hra
  induction left using (measure (List.length : List Bool → ℕ)).wf.induction
    generalizing q right with
  | h left ih =>
    cases hh : halted q with
    | true =>
      exact ((M.firstHalting_iff_nil_of_halted input _ ⟨q, none⟩ hh).mp hlf).trans
        ((M.firstHalting_iff_nil_of_halted input _ ⟨q, none⟩ hh).mp hrf).symm
    | false =>
      obtain ⟨hit, suffix, hlread, hlf', hlend⟩ :=
        (successful_request_iff ctx N start finish input q left _ hh hla).mp ⟨hlf, rfl⟩
      obtain ⟨hit', suffix', hrread, hrf', hrend⟩ :=
        (successful_request_iff ctx N start finish input q right _ hh hra).mp ⟨hrf, rfl⟩
      have hv := hctx ▸ request_inRange hh hp
      obtain ⟨l, hlentry, hlreply⟩ := readRequest_of_success N start finish input _ _ _ _ _ hlread
      obtain ⟨r, hrentry, hrreply⟩ := readRequest_of_success N start finish input _ _ _ _ _ hrread
      obtain ⟨callBits, hlsplit, hrsplit, _, _, rfl⟩ :=
        N.readReply_commonPrefix finish input (start ctx (request q))
          (hrequest (request q) hv) (hctx ▸ hlreply) (hctx ▸ hrreply)
      have hs := ih suffix (readRequest_length_lt N start finish input _ _ _ _ _ hlread)
        (advance q (some hit)) ((advance_context _ _).trans hctx)
        (advance_predecessorBounded hh hp _) suffix' hlf' (hlend ▸ hla) hrf' (hrend ▸ hra)
      rw [hlentry, hrentry, hlsplit, hrsplit, hs]

/-- Every suspended callee came from an in-range request on the original round context and input. -/
theorem run_callee_replay {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) :
    ∀ t ∈ ((machine ctx N start finish).run input choices).callee,
      ∃ req bits, req.InRange ctx.size ∧ N.replay input bits (start ctx req) = t :=
  (run_prefixInvariant ctx N start finish input choices).2

/-- The complete machine state charges the scalar round envelope and an all-prefix bound for
the supplied same-input callbacks. The bound covers rejected selectors and replies. -/
theorem length_encMachineState_run_le {τ : Type} (encT : τ ↪ List Bool) (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input choices : List Bool) (D : ℕ)
    (hcallee : ∀ req, req.InRange ctx.size → ∀ bits,
      (encT (N.replay input bits (start ctx req))).length ≤ D) :
    (encMachineState τ encT ((machine ctx N start finish).run input choices)).length ≤
      roundStateBound ctx D := by
  refine length_encMachineState_le encT _ _ D
    (length_encState_run_le ctx N start finish input choices) fun t ht => ?_
  obtain ⟨req, bits, hv, rfl⟩ := run_callee_replay ctx N start finish input choices t ht
  exact hcallee req hv bits

private def remainingReplies (q : State) : ℕ :=
  if halted q then 0 else
    let block := 2 * q.context.size + 1
    (q.context.size - q.cursor) * block +
      q.predecessor.elim block Predecessor.remainingCalls

private theorem remainingReplies_pos {q : State} (hlive : halted q = false) :
    0 < remainingReplies q := by
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt (live_spec hlive).2)
    (by omega : 0 < 2 * q.context.size + 1)
  simp only [remainingReplies, hlive, Bool.false_eq_true, ite_false]
  omega

private theorem remainingReplies_advance_lt {q : State} (hp : PredecessorBounded q)
    (hlive : halted q = false) (reply : Option Bool) :
    remainingReplies (advance q reply) < remainingReplies q := by
  by_cases hhalt : halted (advance q reply) = true
  · simpa only [remainingReplies, hhalt, ite_true] using remainingReplies_pos hlive
  have hn := Bool.eq_false_iff.mpr hhalt
  have hi := (live_spec hlive).2
  have hshift :
      (q.context.size - (q.cursor + 1)) * (2 * q.context.size + 1) +
        (2 * q.context.size + 1) = (q.context.size - q.cursor) * (2 * q.context.size + 1) := by
    rw [← Nat.add_one_mul, show q.context.size - (q.cursor + 1) + 1 =
      q.context.size - q.cursor by omega]
  simp only [remainingReplies, hlive, hn, Bool.false_eq_true, ite_false, advance_context]
  cases reply with
  | none => simp [halted, advance] at hn
  | some hit =>
    cases hq : q.predecessor with
    | none =>
      cases hit <;> simp [advance, hq, Predecessor.remainingCalls_initial, hshift]
    | some p =>
      obtain ⟨_, _, hl⟩ := hp p (by simp [hq])
      by_cases hf : Predecessor.halted (Predecessor.advance p (some hit)) = true
      · simp [advance, hq, hf, hshift, Predecessor.remainingCalls_pos hl]
      · simpa [advance, hq, hf] using
          Predecessor.advance_progress hl (some hit) (Bool.eq_false_iff.mpr hf)

private theorem advance_some_not_rejected (q : State) (hit : Bool)
    (h : q.rejected = false) : (advance q (some hit)).rejected = false := by
  cases hp : q.predecessor <;> simp only [advance, hp]
  · cases hit <;> exact h
  · split <;> exact h

/-- If every in-range callback has a successful first-halt trace, the round has one too.
A tied round update is a successful reply. -/
theorem exists_successful_firstHalting {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool)
    (hrequest : ∀ req, req.InRange ctx.size → ∃ callBits hit,
      N.FirstHalting input callBits (start ctx req) ∧
        finish (N.replay input callBits (start ctx req)) = some hit) :
    let M := machine ctx N start finish
    ∃ bits update, M.FirstHalting input bits M.init ∧
      answer (M.run input bits) = some update := by
  let M := machine ctx N start finish
  suffices ∀ q : State, q.context = ctx → PredecessorBounded q → q.rejected = false →
      ∃ bits update, M.FirstHalting input bits ⟨q, none⟩ ∧
        answer (M.replay input bits ⟨q, none⟩) = some update from
    this (initial ctx) rfl (by simp [PredecessorBounded, initial]) rfl
  intro q hctx hp hvalid
  induction q using (measure remainingReplies).wf.induction with
  | h q ih =>
    cases hlive : halted q with
    | true =>
      exact ⟨[], q.update,
        (M.firstHalting_iff_nil_of_halted input [] ⟨q, none⟩ hlive).mpr rfl,
        by simp [answer, result, hvalid]⟩
    | false =>
      obtain ⟨callBits, hit, hfirst, hreply⟩ :=
        hrequest (request q) (hctx ▸ request_inRange hlive hp)
      let next := advance q (some hit)
      obtain ⟨rest, update, hrest, hanswer⟩ := ih next (remainingReplies_advance_lt hp hlive _)
        ((advance_context _ _).trans hctx) (advance_predecessorBounded hlive hp _)
        (advance_some_not_rejected q hit hvalid)
      let bits := false :: (callBits ++ false :: rest)
      have hread : (readRequest N start finish input q.context (request q)).run bits =
          some (hit, rest) := by
        change N.readReply finish input (start q.context (request q))
          (callBits ++ false :: rest) = some (hit, rest)
        exact hctx ▸ (N.readReply_iff finish input _ _ _ _).mpr ⟨callBits, rfl, hfirst, hreply⟩
      obtain ⟨hfull, hfinal⟩ :=
        (successful_request_iff ctx N start finish input q bits (M.replay input rest ⟨next, none⟩)
          hlive (by simp [hanswer])).mpr ⟨hit, rest, hread, hrest, rfl⟩
      exact ⟨bits, update, hfull, hfinal.symm ▸ hanswer⟩

/-- A common clock for the round, charging the maximum number of requests and their routing. -/
@[expose] def roundClock (size clock : ℕ) : ℕ :=
  (size + 1) * (2 * size + 1) * (clock + 2) + (clock + 1)

/-- The common round clock charges every callback selector and both deterministic routing
steps. The bound holds for rejecting replies and noncanonical selectors as well. -/
theorem haltsWithin {τ : Type} (ctx : Context)
    (N : NondeterministicQueryMachine τ) (start : Context → Request → τ)
    (finish : τ → Option Bool) (input : List Bool) (clock : ℕ)
    (hclock : ∀ req, req.InRange ctx.size → N.HaltsFrom input (start ctx req) clock) :
    (machine ctx N start finish).HaltsWithin input (roundClock ctx.size clock) := by
  let M := machine ctx N start finish
  have fromIdle (n : ℕ) (q : State) (hctx : q.context = ctx) (hp : PredecessorBounded q)
      (hn : remainingReplies q ≤ n) : M.HaltsFrom input ⟨q, none⟩ (n * (clock + 2)) := by
    induction n generalizing q with
    | zero =>
      refine M.haltsFrom_of_halted input (Bool.eq_true_of_not_eq_false fun hh => ?_) _
      exact (remainingReplies_pos hh).not_ge hn
    | succ n ih =>
      cases hlive : halted q
      · have hreturn (r : Option Bool) :
            M.HaltsFrom input ⟨advance q r, none⟩ (n * (clock + 2)) :=
          ih _ ((advance_context _ _).trans hctx) (advance_predecessorBounded hlive hp r)
            (by have := remainingReplies_advance_lt hp hlive r; omega)
        refine NondeterministicQueryMachine.HaltsFrom.mono
          (M.haltsFrom_succ input (t := clock + 1 + n * (clock + 2)) ?_)
          (by rw [Nat.succ_mul]; omega)
        rintro (_ | _)
        · have hstep : M.step input ⟨q, none⟩ false = ⟨q, some (start ctx (request q))⟩ := by
            simp [M, machine, NondeterministicQueryMachine.step, hlive, hctx]
          rw [hstep]
          refine NondeterministicQueryMachine.haltsFrom_call M N input (fun s => ⟨q, some s⟩)
            (step_active ctx N start finish input q hlive) _
            (hclock _ (hctx ▸ request_inRange hlive hp)) fun bits bit hfirst => ?_
          cases bit <;> simpa [M, machine, NondeterministicQueryMachine.step, hlive, hfirst.1]
            using hreturn _
        · have hstep : M.step input ⟨q, none⟩ true = ⟨advance q none, none⟩ := by
            simp [M, machine, NondeterministicQueryMachine.step, hlive]
          rw [hstep]
          exact (hreturn none).mono (by omega)
      · exact M.haltsFrom_of_halted input (s := ⟨q, none⟩) hlive _
  refine NondeterministicQueryMachine.HaltsFrom.mono
    (fromIdle _ (initial ctx) rfl (by simp [PredecessorBounded, initial]) le_rfl) ?_
  refine le_add_right (Nat.mul_le_mul_right _ ?_)
  by_cases h : ctx.size = 0 <;> simp [initial, halted, h, remainingReplies, Nat.succ_mul]

end Turing.DoubleCounting.SourceRound

/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Same-input seed scheduler

The binary scheduler keeps its frame during each source scan. The callback reads the original
input. Only the false selector resumes the scheduler from a completed scan or advances a
skipped designated root.

## Main definitions

* `SeedSchedulerMachine.State`: pending skip, active scan, or finished search.
* `SeedSchedulerMachine.machine`: compose the scheduler transition with a supplied scan.
* `SeedSchedulerMachine.resume`: continue after a skipped root or a returned verdict.
* `SeedSchedulerMachine.reply`: observe exhaustion or the chosen seed rank and designated answer
  on a successful branch.

## Main results

* `SeedSchedulerMachine.enter_inSpace` and `SeedSchedulerMachine.init_budget`: enter a
  supplied scan or skip phase within the caller's workspace budget.
* `SeedSchedulerMachine.resume_inSpace`: process the scheduler's control result in space
  linear in the paired frame and verdict encoding.
* `SeedSchedulerMachine.next_inSpace`: advance the scheduler in space linear in its encoded
  state, read bit, and selector.
* `SeedSchedulerMachine.observations_inSpace`: query, halt, terminal reply, and acceptance
  use space linear in the encoded state.
* `SeedSchedulerMachine.step_liveScan`: a live scan takes the callback's step on the same input.
* `SeedSchedulerMachine.firstHalting_scan_iff`: split a successful scan and the resumed trace.
* `SeedSchedulerMachine.firstHalting_skip_iff`: split a skipped root's false selector and suffix.
* `SeedSchedulerMachine.exists_successful_firstHalting`: assemble successful scan traces.
* `SeedSchedulerMachine.haltsWithin`: one clock for all branches given the scanner clock.
* `SeedSchedulerMachine.length_run_le`: bound the state size on every selector prefix.
-/

public section

namespace Cslib.Complexity.STCON.SeedSchedulerMachine

open Cslib.DoubleCounting Cslib.Reachability.Hoza
open _root_.Turing _root_.Turing.MultiTapeTM

/-- A selected binary seed and its designated reachability answer. -/
structure Answer where
  /-- Seed rank in increasing binary order. -/
  seed : ℕ
  /-- The answer returned by the designated scan. -/
  reachable : Bool
  deriving DecidableEq

/-- Encode the binary rank and the designated answer. -/
enc_structure encAnswer : Answer where
  seed : encNat, reachable : encBool

/-- The terminal payload records rejection, exhaustion, or a selected answer. -/
abbrev State (σ : Type) :=
  (SeedSchedulerFrame ⊕ (SeedSchedulerFrame × σ)) ⊕ Option (Option Answer)

/-- Frame the active scheduler and callback state, or encode the terminal payload. -/
def encState {σ : Type} (encScan : σ ↪ List Bool) : State σ ↪ List Bool :=
  encSum (encSum encSeedSchedulerFrame (encProd encSeedSchedulerFrame encScan))
    (encSilentOption (encSilentOption encAnswer))

/-- Start the requested scan if needed, or enter the deterministic skip phase. -/
@[expose] def enter {σ : Type} (start : SeedScanRequest → σ) (frame : SeedSchedulerFrame) :
    State σ :=
  if frame.needsScan then .inl (.inr (frame, start frame.request)) else .inl (.inl frame)

/-- Apply the local scheduler transition and enter its next frame or terminal state. -/
@[expose] def resume {σ : Type} (start : SeedScanRequest → σ) (frame : SeedSchedulerFrame)
    (verdict : Option ControllerVerdict) : State σ :=
  match seedSchedulerStep frame verdict with
  | none => .inr none
  | some (.inl next) => enter start next
  | some (.inr answer) => .inr (some (answer.map fun bit => ⟨frame.request.seed, bit⟩))

/-- Read a successful terminal result. The outer option is absent for a live or rejected state.
An exhausted search has a present outer option and no answer. -/
@[expose] def reply {σ : Type} : State σ → Option (Option Answer)
  | .inl _ => none
  | .inr result => result

/-- Scan the designated source and then the indexed roots on the original read-only input.
Accept when the terminal result contains a positive designated answer. -/
def machine {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) :
    NondeterministicQueryMachine (State σ) where
  init := (seedSchedulerCandidate setup 0).elim (.inr (some none)) (enter start)
  query
    | .inl (.inr (_, s)) => scan.query s
    | _ => 0
  next
    | (.inl (.inl frame), _, choice) =>
      if choice then .inr none else resume start frame none
    | (.inl (.inr (frame, s)), read, choice) =>
      if scan.halted s then
        if choice then .inr none else resume start frame (verdict s)
      else .inl (.inr (frame, scan.next (s, read, choice)))
    | (.inr result, _, _) => .inr result
  halted
    | .inl _ => false
    | .inr _ => true
  accept s := ((reply s).join.map Answer.reachable).getD false

/-- The scheduler accepts exactly a returned positive designated answer. -/
theorem machine_accept_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (s : State σ) :
    (machine setup scan start verdict).accept s = true ↔
      ∃ answer, reply s = some (some answer) ∧ answer.reachable = true := by
  rcases s with _ | (_ | (_ | answer)) <;> simp [machine, reply]

/-- Changing the initial setup changes only the scheduler's entry. -/
theorem machine_withInit {σ : Type} (setup next : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) :
    (machine setup scan start verdict).withInit (machine next scan start verdict).init =
      machine next scan start verdict := by
  unfold machine NondeterministicQueryMachine.withInit
  rfl

/-- Changing the initial setup or scan entry leaves query, halt, and acceptance unchanged. -/
theorem observations_eq {σ : Type} (setup next : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start restart : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) :
    let M := machine setup scan start verdict
    let N := machine next scan restart verdict
    M.query = N.query ∧ M.halted = N.halted ∧ M.accept = N.accept :=
  ⟨rfl, rfl, rfl⟩

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Enter the skip or active phase using a shared budget for the frame and its scanner entry. -/
theorem enter_budget {α σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encScan : σ ↪ List Bool) (start : α → SeedScanRequest → σ)
    {current : α → SeedSchedulerFrame} (hframe : ComputableInSpaceWithOutput current enc
      encSeedSchedulerFrame S)
    (hentry : ComputableInSpaceWithOutput (fun a => start a (current a).request) enc encScan S) :
    ComputableInSpaceWithOutput (fun a => enter (start a) (current a)) enc (encState encScan) S :=
      by
  have := SeedSchedulerFrame.needsScan_budget hframe
  unfold encState
  space [enter]

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Enter a skipped root or an active scan within space linear in the encoded frame. -/
theorem enter_inSpace {σ : Type} (encScan : σ ↪ List Bool) (start : SeedScanRequest → σ)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length)) :
    ComputableInSpaceWithOutput (enter start) encSeedSchedulerFrame (encState encScan)
      (fun f => (encSeedSchedulerFrame f).length) := by
  exact enter_budget encScan (fun _ => start) (by space) (by space)

attribute [local fun_prop] SeedSchedulerFrame.needsScan_budget

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Initialize the scheduler within the budget of the setup and context producers.
The scan entry uses both the pending request and the prepared context. -/
theorem init_withContext_budget {α κ σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encContext : κ ↪ List Bool) (encScan : σ ↪ List Bool) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest × κ → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    {setup : α → SeedSearchSetup} {context : α → κ}
    (hsetup : ComputableInSpaceWithOutput setup enc encSeedSearchSetup S)
    (hcontext : ComputableInSpaceWithOutput context enc encContext S) :
    ComputableInSpaceWithOutput (fun a => (machine (setup a) scan (fun r => start (r, context a))
      verdict).init) enc (encState encScan) S := by
  have hstep : ComputableInSpaceWithOutput
      (fun p : κ × Option SeedSchedulerFrame =>
        p.2.elim (.inr (some none)) (enter fun r => start (r, p.1)))
      (encProd encContext (encSilentOption encSeedSchedulerFrame)) (encState encScan)
      (fun p => (encProd encContext (encSilentOption encSeedSchedulerFrame) p).length) := by
    space [enter, encState]
  dsimp only [machine]
  exact budget_comp_linear hstep
    (budget_prod hcontext (seedSchedulerCandidate_budget hsetup (budget_const 0)))

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Construct the scheduler's initial state under the setup producer's workspace budget. -/
theorem init_budget {α σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (encScan : σ ↪ List Bool) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length))
    {setup : α → SeedSearchSetup}
      (hsetup : ComputableInSpaceWithOutput setup enc encSeedSearchSetup S) :
    ComputableInSpaceWithOutput (fun a => (machine (setup a) scan start verdict).init)
      enc (encState encScan) S :=
  init_withContext_budget encUnit encScan scan (fun p => start p.1) verdict
    (by space) hsetup (budget_const ())

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
private theorem resume_withContext_inSpace {κ σ : Type}
    (encContext : κ ↪ List Bool) (encScan : σ ↪ List Bool)
    (start : SeedScanRequest × κ → σ)
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length)) :
    let V := encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict
    let E := encProd encContext (encProd encSeedSchedulerFrame V)
    ComputableInSpaceWithOutput (fun p => resume (fun r => start (r, p.1)) p.2.1 p.2.2)
      E (encState encScan) (fun p => (E p).length) := by
  have := seedSchedulerStep_inSpace
  space [resume, enter, Option.map, encState]

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
@[local fun_prop]
private theorem resume_withContext_budget {α κ σ : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {encContext : κ ↪ List Bool} {encScan : σ ↪ List Bool}
    {start : SeedScanRequest × κ → σ}
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    {context : α → κ} {frame : α → SeedSchedulerFrame} {verdict : α → Option ControllerVerdict}
    (hctx : ComputableInSpaceWithOutput context enc encContext S)
    (hf : ComputableInSpaceWithOutput frame enc encSeedSchedulerFrame S)
    (hv : ComputableInSpaceWithOutput verdict enc
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict) S) :
    ComputableInSpaceWithOutput
      (fun a => resume (fun r => start (r, context a)) (frame a) (verdict a))
      enc (encState encScan) S :=
  budget_comp_linear (resume_withContext_inSpace encContext encScan start hstart)
    (f := fun a => (context a, frame a, verdict a)) (by space)

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Resume the scheduler in workspace linear in the paired frame and optional verdict.
A completed answer keeps the seed rank from the retained frame. -/
theorem resume_inSpace {σ : Type} (encScan : σ ↪ List Bool) (start : SeedScanRequest → σ)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length)) :
    let E := encProd encSeedSchedulerFrame
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
    ComputableInSpaceWithOutput (fun p => resume start p.1 p.2) E (encState encScan)
      (fun p => (E p).length) :=
  (resume_withContext_budget (encContext := encUnit) (encScan := encScan)
    (start := fun p => start p.1) (by space) (budget_const ()) (by space) (by space)).of_enc_eq
    fun ⟨_, _⟩ => rfl

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput in
/-- Query, read the phase tag or terminal reply, and test acceptance in space linear in
the encoded scheduler state. Only the active scan's query uses a supplied certificate. -/
theorem observations_inSpace {σ : Type} (encScan : σ ↪ List Bool) (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict)
    (hquery : ComputableInSpaceWithOutput scan.query encScan encNat (fun s => (encScan s).length)) :
    let E := encState encScan
    let M := machine setup scan start verdict
    ComputableInSpaceWithOutput M.query E encNat (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput M.halted E encBool (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput reply E (encSilentOption (encSilentOption encAnswer))
        (fun s => (E s).length) ∧
      ComputableInSpaceWithOutput M.accept E encBool (fun s => (E s).length) := by
  intro E M
  have : ComputableInSpaceWithOutput (fun s => (reply s).join.map Answer.reachable) E
      (encSilentOption encBool) (fun s => (E s).length) := by
    dsimp only [E]
    space [reply, Option.join, Option.bind, Option.map, encState]
  dsimp only [E, M]
  exact ⟨by space [machine, encState], by space [machine, encState],
    by space [reply, encState], by space [machine]⟩

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput NondeterministicQueryMachine in
/-- A scheduler step uses linear workspace in its encoded state, callback context, and selector.
The context is available when a returning scan or skipped root starts a new scan. -/
theorem next_withContext_inSpace {κ σ : Type} (encContext : κ ↪ List Bool)
    (encScan : σ ↪ List Bool) (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest × κ → σ) (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start (encProd encSeedScanRequest encContext) encScan
      (fun p => (encProd encSeedScanRequest encContext p).length))
    (hhalt : ComputableInSpaceWithOutput scan.halted encScan encBool (fun s => (encScan s).length))
    (hverdict : ComputableInSpaceWithOutput verdict encScan
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
      (fun s => (encScan s).length))
    (hnext : ComputableInSpaceWithOutput scan.next (encProd encScan encReadChoice) encScan
      (fun p => (encProd encScan encReadChoice p).length)) :
    let E := encState encScan
    let P := encProd E (encProd encContext encReadChoice)
    ComputableInSpaceWithOutput (fun (state, context, input) =>
      (machine setup scan (fun r => start (r, context)) verdict).next (state, input))
      P E (fun p => (P p).length) := by
  intro E P
  dsimp only [E, P]
  space [machine, encState]

open _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput NondeterministicQueryMachine in
/-- Forward a live scanner transition or resume its caller, using workspace linear in the
encoded scheduler state and the read and selector bits. -/
theorem next_inSpace {σ : Type} (encScan : σ ↪ List Bool) (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict)
    (hstart : ComputableInSpaceWithOutput start encSeedScanRequest encScan
      (fun r => (encSeedScanRequest r).length))
    (hhalt : ComputableInSpaceWithOutput scan.halted encScan encBool (fun s => (encScan s).length))
    (hverdict : ComputableInSpaceWithOutput verdict encScan
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
      (fun s => (encScan s).length))
    (hnext : ComputableInSpaceWithOutput scan.next (encProd encScan encReadChoice) encScan
      (fun p => (encProd encScan encReadChoice p).length)) :
    let E := encState encScan
    let P := encProd E encReadChoice
    ComputableInSpaceWithOutput (machine setup scan start verdict).next P E
      (fun p => (P p).length) := by
  intro E P
  exact (budget_comp_linear
    (next_withContext_inSpace encUnit encScan setup scan (fun p => start p.1) verdict
      (by space) hhalt hverdict hnext)
    (by space : ComputableInSpaceWithOutput (fun p => (p.1, (), p.2)) P
      (encProd E (encProd encUnit encReadChoice)) (fun p => (P p).length))).of_enc_eq
    fun ⟨_, _⟩ => rfl

/-- The live callback sees the original query answer and selector, and its caller frame
is unchanged by the step. -/
theorem step_liveScan {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict)
    (w : List Bool) (frame : SeedSchedulerFrame) (s : σ) (choice : Bool)
    (hlive : scan.halted s = false) :
    (machine setup scan start verdict).step w (.inl (.inr (frame, s))) choice =
      .inl (.inr (frame, scan.step w s choice)) := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, machine, hlive]

private theorem step_haltedScan {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (frame : SeedSchedulerFrame) (s : σ) (selector : Bool) (hhalt : scan.halted s = true) :
    (machine setup scan start verdict).step input (.inl (.inr (frame, s))) selector =
      if selector then .inr none else resume start frame (verdict s) := by
  simp [NondeterministicQueryMachine.step, machine, hhalt]

/-- A successful first halt from an active scan consumes its parsed verdict and then
first halts from the resumed scheduler, using the parser's unmodified suffix.
The frame must request a scan, as it does when `enter` selects the active phase. -/
theorem firstHalting_scan_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (w : List Bool)
    (frame : SeedSchedulerFrame) (state : σ) (bits : List Bool) (answer : Option Answer)
    (hscan : frame.needsScan = true) :
    let M := machine setup scan start verdict
    let active : State σ := .inl (.inr (frame, state))
    M.FirstHalting w bits active ∧ M.replay w bits active = .inr (some answer) ↔
      ∃ value rest, scan.readReply verdict w state bits = some (value, rest) ∧
        M.FirstHalting w rest (resume start frame (some value)) ∧
        M.replay w rest (resume start frame (some value)) = .inr (some answer) := by
  intro M active
  refine NondeterministicQueryMachine.successful_call_iff M scan w
    (fun s => .inl (.inr (frame, s))) verdict (fun v => resume start frame (some v))
    (.inr none) (.inr (some answer)) rfl (by simp) (fun _ => rfl)
    (step_liveScan setup scan start verdict w frame) ?_ state bits
  intro s selector hhalt
  rw [step_haltedScan setup scan start verdict w frame s selector hhalt]
  cases hv : verdict s with
  | none => simp [resume, seedSchedulerStep_noReply_of_needsScan frame hscan]
  | some v => rfl

/-- The initial state enters the zero seed candidate when it exists. -/
theorem machine_init {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) :
    (machine setup scan start verdict).init =
      (seedSchedulerCandidate setup 0).elim (.inr (some none)) (enter start) := by simp [machine]

/-- The scheduler halts precisely in the terminal phase, including rejection and exhaustion. -/
theorem machine_halted {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) (state : State σ) :
    (machine setup scan start verdict).halted state = state.isRight := by
  cases state <;> rfl

/-- A successful first halt from a skipped root consumes exactly one false selector
before continuing the search. -/
theorem firstHalting_skip_iff {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (w : List Bool)
    (frame : SeedSchedulerFrame) (bits : List Bool) (answer : Option Answer) :
    let M := machine setup scan start verdict
    let skip : State σ := .inl (.inl frame)
    M.FirstHalting w bits skip ∧ M.replay w bits skip = .inr (some answer) ↔
      ∃ rest, bits = false :: rest ∧ M.FirstHalting w rest (resume start frame none) ∧
        M.replay w rest (resume start frame none) = .inr (some answer) := by
  intro M skip
  cases bits with
  | nil => simp [skip]
  | cons selector bits =>
    have hskip : M.halted skip = false := rfl
    rw [M.firstHalting_cons_iff, M.replay_cons, hskip]
    cases selector
    · have hstep : M.step w skip false = resume start frame none := rfl
      simp [hstep]
    · have hstep : M.step w skip true = .inr none := rfl
      have hhalt : M.halted (.inr none) = true := rfl
      simp [hstep, M.replay_of_halted w hhalt]

private def offset (f : SeedSchedulerFrame) : ℕ :=
  if f.answer.isSome then f.cursor + 1 else 0

private def remaining (f : SeedSchedulerFrame) : ℕ :=
  let size := f.request.setup.parameters.search
  (size.seedLimit - f.request.seed) * (size.subdivision.originalCount + 1) - offset f

private theorem offset_lt {f : SeedSchedulerFrame} (hf : f.Valid) :
    offset f < f.request.setup.parameters.search.subdivision.originalCount + 1 := by
  cases h : f.answer with
  | none => simp [offset, h]
  | some answer =>
    simp only [SeedSchedulerFrame.Valid, h] at hf
    simp [offset, h]
    omega

private theorem remaining_pos {f : SeedSchedulerFrame} (hf : f.Valid) : 0 < remaining f := by
  have hs := hf.seed_lt
  have ho := offset_lt hf
  have hmul := Nat.mul_le_mul_right
    (f.request.setup.parameters.search.subdivision.originalCount + 1)
    (show 1 ≤ f.request.setup.parameters.search.seedLimit - f.request.seed by omega)
  simp only [Nat.one_mul] at hmul
  exact Nat.sub_pos_of_lt (ho.trans_le hmul)

private theorem remaining_lt {f g : SeedSchedulerFrame} {reply : Option ControllerVerdict}
    (hf : f.Valid) (h : seedSchedulerStep f reply = some (.inl g)) :
    remaining g < remaining f := by
  obtain ⟨hg, hsetup, hprogress⟩ := seedSchedulerStep_progress hf h
  have hs := hf.seed_lt
  have hgseed := hg.seed_lt
  rw [hsetup] at hgseed
  have ho := offset_lt hf
  have hpositive := remaining_pos hg
  simp only [remaining, hsetup] at hpositive ⊢
  rcases hprogress with hseed | ⟨hseed, hcursor⟩
  · let limit := f.request.setup.parameters.search.seedLimit
    have hmul := Nat.mul_le_mul_right
      (f.request.setup.parameters.search.subdivision.originalCount + 1)
      (show limit - g.request.seed + 1 ≤ limit - f.request.seed by
        dsimp only [limit]
        omega)
    simp only [Nat.add_mul, Nat.one_mul, limit] at hmul
    omega
  · have hpos : offset f < offset g := by
      rcases hcursor with ⟨hnone, hsome⟩ | hcursor
      · cases h : g.answer with
        | none => simp [h] at hsome
        | some answer => simp [offset, hnone, h]
      · cases h : g.answer with
        | none =>
          simp only [SeedSchedulerFrame.Valid, h] at hg
          omega
        | some answer =>
          cases ha : f.answer with
          | none => simp [offset, ha, h]
          | some bit => simpa [offset, ha, h] using hcursor
    rw [hseed] at hpositive ⊢
    omega

/-- One scanner clock for each valid requested scan bounds all scheduler branches. Each
remaining seed has at most one designated frame and one frame per original root, with one
additional selector per frame for a skip or return. -/
theorem haltsWithin {σ : Type} (setup : SeedSearchSetup) (scan : NondeterministicQueryMachine σ)
    (start : SeedScanRequest → σ) (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (clock : ℕ)
    (hscan : ∀ frame : SeedSchedulerFrame,
      frame.request.setup = setup → frame.Valid → frame.needsScan = true →
      (scan.withInit (start frame.request)).HaltsWithin input clock) :
    (machine setup scan start verdict).HaltsWithin input
      (setup.parameters.search.seedLimit *
        ((1 + setup.parameters.search.subdivision.originalCount) * (clock + 1))) := by
  let M := machine setup scan start verdict
  have terminal (result : Option (Option Answer)) (t : ℕ) : M.HaltsFrom input (.inr result) t :=
    M.haltsFrom_of_halted input rfl t
  have fromFrame (n : ℕ) (f : SeedSchedulerFrame) (hsetup : f.request.setup = setup)
      (hf : f.Valid) (hn : remaining f ≤ n) :
      M.HaltsFrom input (enter start f) (n * (clock + 1)) := by
    induction n generalizing f with
    | zero => exact ((remaining_pos hf).not_ge hn).elim
    | succ n ih =>
      have afterStep (selector : Bool) (reply : Option ControllerVerdict) :
          M.HaltsFrom input (if selector then .inr none else resume start f reply)
            (n * (clock + 1)) := by
        cases selector
        · simp only [Bool.false_eq_true, ↓reduceIte, resume]
          rcases he : seedSchedulerStep f reply with _ | (next | answer)
          · exact terminal _ _
          · obtain ⟨hvalid, hsame, _⟩ := seedSchedulerStep_progress hf he
            exact ih next (hsame.trans hsetup) hvalid (by have := remaining_lt hf he; omega)
          · exact terminal _ _
        · exact terminal _ _
      rw [Nat.succ_mul, Nat.add_comm, enter]
      split_ifs with hneeds
      · refine NondeterministicQueryMachine.haltsFrom_call M scan input
          (fun s => .inl (.inr (f, s))) (step_liveScan setup scan start verdict input f) _
          (hscan f hsetup hf hneeds) fun bits selector hfirst => ?_
        rw [step_haltedScan setup scan start verdict input f _ selector hfirst.1]
        exact afterStep selector _
      · exact NondeterministicQueryMachine.HaltsFrom.mono (M.haltsFrom_succ input
          (s := .inl (.inl f)) fun selector => afterStep selector none) (by omega)
  change M.HaltsFrom input M.init _
  rw [machine_init]
  cases hentry : seedSchedulerCandidate setup 0 with
  | none => exact terminal (some none) _
  | some f =>
    obtain ⟨hf, hs, hz⟩ := seedSchedulerCandidate_valid hentry
    rw [← Nat.mul_assoc]
    refine fromFrame _ f hs hf ?_
    simp only [remaining, hs, hz, Nat.sub_zero, Nat.add_comm 1]
    exact Nat.sub_le _ _

/-- Every selector prefix of the same-input scheduler, including rejecting branches,
uses at most the uniform scanner state bound plus a linear allowance for the retained
setup and frame. The scanner bound applies to valid frames that request a scan on the
original input. -/
theorem length_run_le {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (encScan : σ ↪ List Bool)
    (w : List Bool) (scanBound : ℕ)
    (hsource : setup.sourceID < setup.parameters.search.subdivision.vertexCount)
    (hroot : ∀ j < setup.parameters.search.subdivision.originalCount,
      setup.originalSourceID j < setup.parameters.search.subdivision.vertexCount)
    (hscan : ∀ f : SeedSchedulerFrame, f.request.setup = setup → f.Valid →
      f.needsScan = true → ∀ bits,
        (encScan (scan.replay w bits (start f.request))).length ≤ scanBound)
    (bits : List Bool) :
    (encState encScan ((machine setup scan start verdict).run w bits)).length ≤
      24 * (encSeedSearchSetup setup).length + scanBound + 21 := by
  let M := machine setup scan start verdict
  let P (st : State σ) : Prop :=
    (encState encScan st).length ≤ 24 * (encSeedSearchSetup setup).length + scanBound + 21
  have frameLength {f : SeedSchedulerFrame} (hf : f.Valid) (hs : f.request.setup = setup) :
      (encSeedSchedulerFrame f).length ≤ 12 * (encSeedSearchSetup setup).length + 9 :=
    hs ▸ hf.length_le (hs.symm ▸ hsource) (hs.symm ▸ hroot)
  have hterm (result : Option (Option Answer)) (rest : List Bool)
      (hseed : ∀ a, result = some (some a) → a.seed < setup.parameters.search.seedLimit) :
      P (M.replay w rest (.inr result)) := by
    rw [M.replay_of_halted w rfl]
    rcases result with _ | (_ | answer)
    · simp [P, encState]
    · simp [P, encState]
    · have hlength := (length_encNat_mono (hseed answer rfl).le).trans
        ((encSeedSearchSize_seedLimit_length_le setup.parameters.search).trans
          ((encSeedSearchParameters_search_length_le setup.parameters).trans
            (encSeedSearchSetup_parameters_length_le setup)))
      enc_len [P, encState, encAnswer_apply]
  have fromFrame (n : ℕ) (f : SeedSchedulerFrame) (hf : f.Valid) (hs : f.request.setup = setup)
      (hn : remaining f ≤ n) (rest : List Bool) :
      P (M.replay w rest (enter start f)) := by
    induction n generalizing f rest with
    | zero => exact ((remaining_pos hf).not_ge hn).elim
    | succ n ih =>
      have afterStep (selector : Bool) (reply : Option ControllerVerdict) (suffix : List Bool) :
          P (M.replay w suffix (if selector then .inr none else resume start f reply)) := by
        cases selector
        · simp only [Bool.false_eq_true, ↓reduceIte, resume]
          rcases he : seedSchedulerStep f reply with _ | (next | answer)
          · exact hterm none suffix (by simp)
          · obtain ⟨hv, hsame, _⟩ := seedSchedulerStep_progress hf he
            have hrem := remaining_lt hf he
            exact ih next hv (hsame.trans hs) (by omega) suffix
          · cases answer <;> exact hterm _ suffix (by simp [hs ▸ hf.seed_lt])
        · exact hterm none suffix (by simp)
      rw [enter]
      split_ifs with hneeds
      · refine NondeterministicQueryMachine.replay_call M scan w
          (fun s => .inl (.inr (f, s))) P (step_liveScan setup scan start verdict w f)
          (start f.request) rest ?_ fun _ selector suffix _ hfirst => ?_
        · have hframe := frameLength hf hs
          have hcallback := hscan f hs hf hneeds rest
          enc_len [P, encState]
        · rw [step_haltedScan setup scan start verdict w f _ selector hfirst.1]
          exact afterStep selector _ suffix
      · cases rest with
        | nil =>
          rw [M.replay_nil]
          have hframe := frameLength hf hs
          enc_len [P, encState]
        | cons selector suffix => exact afterStep selector none suffix
  change P (M.replay w bits M.init)
  rw [machine_init]
  cases hc : seedSchedulerCandidate setup 0 with
  | none => exact hterm (some none) bits (by simp)
  | some f =>
    obtain ⟨hf, hs, _⟩ := seedSchedulerCandidate_valid hc
    exact fromFrame (remaining f) f hf hs le_rfl bits

/-- If each requested scan from a valid frame has a first-halting replay with a verdict,
the initialized scheduler has a first-halting replay with a result. The result can be a
selected seed with either decision, or exhaustion. -/
theorem exists_successful_firstHalting {σ : Type} (setup : SeedSearchSetup)
    (scan : NondeterministicQueryMachine σ) (start : SeedScanRequest → σ)
    (verdict : σ → Option ControllerVerdict) (input : List Bool)
    (hscan : ∀ f : SeedSchedulerFrame,
      f.request.setup = setup → f.Valid → f.needsScan = true →
      ∃ bits, scan.FirstHalting input bits (start f.request) ∧
        (verdict (scan.replay input bits (start f.request))).isSome) :
    let M := machine setup scan start verdict
    ∃ bits, M.FirstHalting input bits M.init ∧ (reply (M.run input bits)).isSome := by
  let M := machine setup scan start verdict
  have terminal (answer : Option Answer) :
      M.FirstHalting input [] (.inr (some answer)) ∧
        M.replay input [] (.inr (some answer)) = .inr (some answer) :=
    ⟨(M.firstHalting_iff_nil_of_halted input [] _ (by rfl)).mpr rfl,
      M.replay_nil input _⟩
  have fromFrame (f : SeedSchedulerFrame) (hsetup : f.request.setup = setup) (hf : f.Valid) :
      ∃ bits answer, M.FirstHalting input bits (enter start f) ∧
        M.replay input bits (enter start f) = .inr (some answer) := by
    induction hr : remaining f using Nat.strongRecOn generalizing f with
    | ind fuel ih =>
      have afterStep (returned : Option ControllerVerdict)
          (hreturned : f.needsScan = true → returned.isSome) :
          ∃ rest answer, M.FirstHalting input rest (resume start f returned) ∧
            M.replay input rest (resume start f returned) = .inr (some answer) := by
        obtain ⟨result, hstep⟩ :=
          Option.isSome_iff_exists.mp (seedSchedulerStep_isSome f returned hreturned)
        rw [resume, hstep]
        cases result with
        | inr answer => exact ⟨[], _, terminal _⟩
        | inl next =>
          obtain ⟨hvalid, hsame, _⟩ := seedSchedulerStep_progress hf hstep
          exact ih (remaining next) (hr ▸ remaining_lt hf hstep) next
            (hsame.trans hsetup) hvalid rfl
      by_cases hneeds : f.needsScan = true
      · obtain ⟨prefixBits, hfirst, hpresent⟩ := hscan f hsetup hf hneeds
        obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp hpresent
        obtain ⟨rest, answer, hsuffix⟩ := afterStep (some value) (fun _ => rfl)
        refine ⟨prefixBits ++ false :: rest, answer, ?_⟩
        rw [enter, ite_eq_left hneeds]
        exact (firstHalting_scan_iff setup scan start verdict input f (start f.request)
          _ answer hneeds).mpr ⟨value, rest, (scan.readReply_iff verdict input _ _ _ _).mpr
            ⟨prefixBits, rfl, hfirst, hvalue⟩, hsuffix⟩
      · obtain ⟨rest, answer, hsuffix⟩ := afterStep none (fun h => (hneeds h).elim)
        refine ⟨false :: rest, answer, ?_⟩
        rw [enter, ite_eq_right hneeds]
        exact (firstHalting_skip_iff setup scan start verdict input f _ answer).mpr
          ⟨rest, rfl, hsuffix⟩
  suffices ∃ bits answer, M.FirstHalting input bits M.init ∧
      M.replay input bits M.init = .inr (some answer) by
    obtain ⟨bits, answer, hfirst, hreply⟩ := this
    refine ⟨bits, hfirst, ?_⟩
    change (reply (M.replay input bits M.init)).isSome
    rw [hreply]
    rfl
  rw [machine_init]
  cases hentry : seedSchedulerCandidate setup 0 with
  | none => exact ⟨[], none, terminal none⟩
  | some frame =>
    obtain ⟨hvalid, hsetup, _⟩ := seedSchedulerCandidate_valid hentry
    exact fromFrame frame hsetup hvalid

end Cslib.Complexity.STCON.SeedSchedulerMachine

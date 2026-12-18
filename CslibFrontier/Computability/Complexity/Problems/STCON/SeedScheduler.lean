/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.STCON.SeedSearchSetup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.DoubleCounting.SourceRoundLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Binary seed scheduler for subdivided STCON

The scheduler retains the initialized setup, binary seed and source counters, and the
designated answer while calling a scanner on the original read-only input. It enumerates only
original roots, while the scanner can visit any subdivision vertex. The scanner returns a
controller verdict on a successful branch and fails on a rejected branch. A bad verdict advances
the seed counter and a passing negative verdict can terminate the search.

The clock bounds scanner calls in the rejecting state monad. The workspace lemmas bound the
encoded scheduler frame and its product with a scanner state. These are callback-boundary
certificates for subsequent native loop compilation.

## Main definitions

* `SeedScanRequest`: fixed setup, binary seed rank and subdivision source ID.
* `runSeedSchedulerFor`: scheduler using the STCON source numbering.
* `seedSchedulerStep`: advance the binary counters after a scan or a skipped root.

## Main results

* `seedScanRequest_inSpace`: native linear-space request construction.
* `seedSchedulerCandidate_budget` and `SeedSchedulerFrame.needsScan_budget`: construct the
  designated frame and check whether to call the scanner under the caller's workspace budget.
* `seedSchedulerStep_noReply_inSpace`: skip a designated root or reject a missing verdict
  in space linear in the frame's encoded length.
* `seedSchedulerStep_inSpace`: process every optional verdict in space linear in the
  paired frame and verdict encoding.
* `seedSchedulerStep_progress`: each continuing transition stays in bounds and advances
  the seed or the source phase.
* `runSeedSchedulerFor_eq`: agreement with the indexed search, including list multiplicity.
* `runSeedSchedulerForFrom_step`: the monadic interpretation of a native control step.
* `length_seedSchedulerCall_le`: additive scheduler and scanner state bound.
* `runSeedSchedulerFor_clock`: product bound for the spent callback clock.

## References

* [Hoza2026NLUL], Section 1.2.
-/

public section

namespace Cslib.Complexity.STCON

open DoubleCounting Reachability.Hoza
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.QueryMachine.Subdivision

/-- The data needed by a same-input source scanner. -/
structure SeedScanRequest where
  /-- Retained dimensions and fixed endpoints. -/
  setup : SeedSearchSetup
  /-- Binary seed rank, read least significant bit first. -/
  seed : ℕ
  /-- Subdivision ID at which to start the scan. -/
  sourceID : ℕ

/-- Encode the scanner request with binary scalar fields. -/
enc_structure encSeedScanRequest : SeedScanRequest where
  setup : encSeedSearchSetup, seed : encNat, sourceID : encNat

/-- Scheduler state retained across a scan. The cursor is zero on the designated call. -/
structure SeedSchedulerFrame where
  /-- The pending scan. -/
  request : SeedScanRequest
  /-- Position in the original-source enumeration. -/
  cursor : ℕ
  /-- The designated answer, absent until the designated scan has decided. -/
  answer : Option Bool

/-- Encode the retained scheduler state using a binary cursor and constant-size answer. -/
enc_structure encSeedSchedulerFrame : SeedSchedulerFrame where
  request : encSeedScanRequest, cursor : encNat, answer : (encSilentOption encBool)

/-- Build the retained frame for a scanner call from the binary counters. -/
@[expose] def seedSchedulerFrame (setup : SeedSearchSetup) (seed : ℕ) (phase : Option (ℕ × Bool))
    (sourceID : ℕ) : SeedSchedulerFrame :=
  ⟨⟨setup, seed, sourceID⟩, (phase.map Prod.fst).getD 0, phase.map Prod.snd⟩

/-- Compute a scanner request from the retained setup, seed, and optional original-source
position. An absent position requests the designated scan. -/
def seedScanRequest (p : SeedSearchSetup × ℕ × Option ℕ) : SeedScanRequest :=
  let (setup, seed, position) := p
  ⟨setup, seed, position.elim setup.sourceID setup.originalSourceID⟩

/-- The designated callback frame carries the request for the retained source. -/
theorem seedSchedulerFrame_designated_request (s : SeedSearchSetup) (seed : ℕ) :
    (seedSchedulerFrame s seed none s.sourceID).request = seedScanRequest (s, seed, none) := by
  unfold seedScanRequest
  rfl

/-- An indexed callback frame carries the request for that original source position. -/
theorem seedSchedulerFrame_indexed_request (s : SeedSearchSetup) (seed position : ℕ)
    (answer : Bool) :
    (seedSchedulerFrame s seed (some (position, answer))
      (s.originalSourceID position)).request = seedScanRequest (s, seed, some position) := by
  unfold seedScanRequest
  rfl

/-- Preparing a request uses linear native workspace in its encoded arguments. -/
theorem seedScanRequest_inSpace :
    ComputableInSpaceWithOutput seedScanRequest
      (encProd encSeedSearchSetup (encProd encNat (encSilentOption encNat))) encSeedScanRequest
      (fun p =>
        (encProd encSeedSearchSetup (encProd encNat (encSilentOption encNat)) p).length) := by
  have := originalSourceID_inSpace
  have : ComputableInSpaceWithOutput (fun p : SeedSearchSetup × ℕ × Option ℕ =>
      p.2.2.elim p.1.sourceID p.1.originalSourceID)
      (encProd encSeedSearchSetup (encProd encNat (encSilentOption encNat))) encNat
      (fun p =>
        (encProd encSeedSearchSetup (encProd encNat (encSilentOption encNat)) p).length) := by
    space
  space [seedScanRequest]

/-- The designated frame for a candidate strictly below the exclusive seed limit. -/
def seedSchedulerCandidate (s : SeedSearchSetup) (seed : ℕ) : Option SeedSchedulerFrame :=
  if seed < s.parameters.search.seedLimit then
    some (seedSchedulerFrame s seed none s.sourceID)
  else none

/-- A rank below the seed limit enters the designated scan. -/
theorem seedSchedulerCandidate_eq_some {s : SeedSearchSetup} {seed : ℕ}
    (h : seed < s.parameters.search.seedLimit) :
    seedSchedulerCandidate s seed = some (seedSchedulerFrame s seed none s.sourceID) := by
  simp [seedSchedulerCandidate, h]

/-- The designated call always scans. An indexed frame skips the designated source. -/
def SeedSchedulerFrame.needsScan (f : SeedSchedulerFrame) : Bool :=
  f.answer.isNone || f.request.sourceID != f.request.setup.sourceID

/-- The seed-limit check and optional designated frame use the shared budget of the setup and
candidate seed producers. -/
theorem seedSchedulerCandidate_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {setup : α → SeedSearchSetup} {seed : α → ℕ}
    (hsetup : ComputableInSpaceWithOutput setup enc encSeedSearchSetup S)
    (hseed : ComputableInSpaceWithOutput seed enc encNat S) :
    ComputableInSpaceWithOutput (fun a => seedSchedulerCandidate (setup a) (seed a))
      enc (encSilentOption encSeedSchedulerFrame) S := by
  space [seedSchedulerCandidate, seedSchedulerFrame]

/-- Testing whether a frame needs a scan uses the budget of the frame producer. -/
theorem SeedSchedulerFrame.needsScan_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {frame : α → SeedSchedulerFrame}
    (hframe : ComputableInSpaceWithOutput frame enc encSeedSchedulerFrame S) :
    ComputableInSpaceWithOutput (fun a => (frame a).needsScan) enc encBool S := by
  refine (by space : ComputableInSpaceWithOutput (fun a =>
      (frame a).answer.isNone || !decide ((frame a).request.sourceID =
        (frame a).request.setup.sourceID)) enc encBool S).of_enc_eq fun a => by
    simp [SeedSchedulerFrame.needsScan, bne, beq_eq_decide]

private def seedSchedulerRoot (f : SeedSchedulerFrame) (position : ℕ) (answer : Bool) :
    SeedSchedulerFrame ⊕ Option Bool :=
  let s := f.request.setup
  if position < s.parameters.search.subdivision.originalCount then
    .inl (seedSchedulerFrame s f.request.seed (some (position, answer))
      (s.originalSourceID position))
  else .inr (some answer)

@[local fun_prop]
private theorem seedSchedulerRoot_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {frame : α → SeedSchedulerFrame} {position : α → ℕ} {answer : α → Bool}
    (hframe : ComputableInSpaceWithOutput frame enc encSeedSchedulerFrame S)
    (hposition : ComputableInSpaceWithOutput position enc encNat S)
    (hanswer : ComputableInSpaceWithOutput answer enc encBool S) :
    ComputableInSpaceWithOutput (fun a => seedSchedulerRoot (frame a) (position a) (answer a))
      enc (encSum encSeedSchedulerFrame (encSilentOption encBool)) S := by
  have := budget_comp_linear originalSourceID_inSpace
    (by space : ComputableInSpaceWithOutput (fun a => ((frame a).request.setup, position a)) enc
      (encProd encSeedSearchSetup encNat) S)
  dsimp only [seedSchedulerRoot, seedSchedulerFrame, Option.map_some, Option.getD_some]
  space

/-- Process one indexed skip or one completed scan. The outer `none` rejects the branch.
A terminal `.inr none` means seed exhaustion. A terminal answer belongs to the current seed,
and on an indexed scan it is the answer retained from the designated call. -/
def seedSchedulerStep (f : SeedSchedulerFrame) (reply : Option ControllerVerdict) :
    Option (SeedSchedulerFrame ⊕ Option Bool) :=
  match f.answer with
  | some answer =>
    if !f.needsScan then
      some (seedSchedulerRoot f (f.cursor + 1) answer)
    else
      match reply with
      | none => none
      | some (.decided _) => some (seedSchedulerRoot f (f.cursor + 1) answer)
      | some (.bad _) => some (nextSeed f)
  | none =>
    match reply with
    | none => none
    | some (.decided answer) => some (seedSchedulerRoot f 0 answer)
    | some (.bad _) => some (nextSeed f)
where
  nextSeed (f : SeedSchedulerFrame) : SeedSchedulerFrame ⊕ Option Bool :=
    (seedSchedulerCandidate f.request.setup (f.request.seed + 1)).elim (.inr none) Sum.inl

/-- Encode a scheduler step as an optional continuation frame or optional terminal answer.
The outer option records branch failure and the sum tag distinguishes continuing from terminal. -/
abbrev encSeedSchedulerStepResult :=
  encSilentOption (encSum encSeedSchedulerFrame (encSilentOption encBool))

attribute [local fun_prop] seedSchedulerCandidate_budget SeedSchedulerFrame.needsScan_budget

/-- With no verdict, skip an indexed designated root or reject a requested scan.
This step uses space linear in the encoded input frame. -/
theorem seedSchedulerStep_noReply_inSpace :
    ComputableInSpaceWithOutput (fun frame => seedSchedulerStep frame none)
      encSeedSchedulerFrame encSeedSchedulerStepResult
      (fun f => (encSeedSchedulerFrame f).length) := by
  space [seedSchedulerStep]

private theorem seedSchedulerStep_bad_inSpace :
    let E := encProd encSeedSchedulerFrame encNat
    ComputableInSpaceWithOutput (fun p => seedSchedulerStep p.1 (some (.bad p.2)))
      E encSeedSchedulerStepResult (fun p => (E p).length) := by
  have : ComputableInSpaceWithOutput seedSchedulerStep.nextSeed encSeedSchedulerFrame
      (encSum encSeedSchedulerFrame (encSilentOption encBool))
      (fun f => (encSeedSchedulerFrame f).length) := by
    space [seedSchedulerStep.nextSeed]
  space [seedSchedulerStep]

private theorem seedSchedulerStep_decided_inSpace :
    let E := encProd encSeedSchedulerFrame encBool
    ComputableInSpaceWithOutput (fun p => seedSchedulerStep p.1 (some (.decided p.2)))
      E encSeedSchedulerStepResult (fun p => (E p).length) := by
  space [seedSchedulerStep]

/-- Process an optional source verdict in workspace linear in the paired frame and reply. -/
theorem seedSchedulerStep_inSpace :
    let E := encProd encSeedSchedulerFrame
      (encSilentOption _root_.Turing.DoubleCounting.SourceRoundLoop.encVerdict)
    ComputableInSpaceWithOutput (fun p => seedSchedulerStep p.1 p.2)
      E encSeedSchedulerStepResult (fun p => (E p).length) :=
  (_root_.Turing.DoubleCounting.SourceRoundLoop.verdictElimSnd_inSpace
    seedSchedulerStep_noReply_inSpace seedSchedulerStep_bad_inSpace
    seedSchedulerStep_decided_inSpace).of_enc_eq fun
    | (_, none) | (_, some (.bad _)) | (_, some (.decided _)) => rfl

/-- The seed is below its exclusive limit. The designated phase uses cursor zero and the
designated source. An indexed phase uses a bounded cursor and its corresponding source. -/
@[expose] def SeedSchedulerFrame.Valid (f : SeedSchedulerFrame) : Prop :=
  let s := f.request.setup
  f.request.seed < s.parameters.search.seedLimit ∧
    match f.answer with
    | none => f.cursor = 0 ∧ f.request.sourceID = s.sourceID
    | some _ => f.cursor < s.parameters.search.subdivision.originalCount ∧
      f.request.sourceID = s.originalSourceID f.cursor

/-- A valid frame holds a rank below the seed limit. -/
theorem SeedSchedulerFrame.Valid.seed_lt {f : SeedSchedulerFrame} (hf : f.Valid) :
    f.request.seed < f.request.setup.parameters.search.seedLimit :=
  hf.1

/-- Each available candidate starts in a valid designated frame. -/
theorem seedSchedulerCandidate_valid {s : SeedSearchSetup} {seed : ℕ} {f : SeedSchedulerFrame}
    (h : seedSchedulerCandidate s seed = some f) :
    f.Valid ∧ f.request.setup = s ∧ f.request.seed = seed := by
  unfold seedSchedulerCandidate at h
  split at h
  · cases h
    exact ⟨⟨‹_›, rfl, rfl⟩, rfl, rfl⟩
  · contradiction

/-- A valid frame requests an in-range source if the designated and indexed IDs are valid. -/
theorem SeedSchedulerFrame.Valid.source_lt {f : SeedSchedulerFrame} (hf : f.Valid)
    (hsource : f.request.setup.sourceID <
      f.request.setup.parameters.search.subdivision.vertexCount)
    (hroot : ∀ j < f.request.setup.parameters.search.subdivision.originalCount,
      f.request.setup.originalSourceID j <
        f.request.setup.parameters.search.subdivision.vertexCount) :
    f.request.sourceID < f.request.setup.parameters.search.subdivision.vertexCount := by
  obtain ⟨_, hphase⟩ := hf
  split at hphase
  · exact hphase.2 ▸ hsource
  · exact hphase.2 ▸ hroot _ hphase.1

/-- A frame constructed at a valid indexed root and seed is valid. -/
theorem seedSchedulerFrame_indexed_valid (s : SeedSearchSetup) {seed position : ℕ}
    (hseed : seed < s.parameters.search.seedLimit)
    (hposition : position < s.parameters.search.subdivision.originalCount) (answer : Bool) :
    (seedSchedulerFrame s seed (some (position, answer)) (s.originalSourceID position)).Valid :=
  ⟨hseed, hposition, rfl⟩

private theorem seedSchedulerRoot_progress {f g : SeedSchedulerFrame} {position : ℕ}
    {answer : Bool} (hf : f.Valid) (h : seedSchedulerRoot f position answer = .inl g) :
    g.Valid ∧ g.request.setup = f.request.setup ∧ g.request.seed = f.request.seed ∧
      g.answer = some answer ∧ g.cursor = position := by
  dsimp only [seedSchedulerRoot] at h
  split at h
  · cases h
    exact ⟨seedSchedulerFrame_indexed_valid _ hf.1 ‹_› answer, rfl, rfl, rfl, rfl⟩
  · contradiction

private theorem seedSchedulerNextSeed_progress {f g : SeedSchedulerFrame}
    (h : seedSchedulerStep.nextSeed f = .inl g) :
    g.Valid ∧ g.request.setup = f.request.setup ∧
      g.request.seed = f.request.seed + 1 := by
  unfold seedSchedulerStep.nextSeed at h
  cases hc : seedSchedulerCandidate f.request.setup (f.request.seed + 1) with
  | none => simp [hc] at h
  | some candidate =>
    simp only [hc, Option.elim, Sum.inl.injEq] at h
    subst candidate
    exact seedSchedulerCandidate_valid hc

/-- A continuing step retains the setup and preserves valid frames. It increases the seed,
enters the indexed phase, or increases the current source cursor at the same seed. -/
theorem seedSchedulerStep_progress {f g : SeedSchedulerFrame} {reply : Option ControllerVerdict}
    (hf : f.Valid) (h : seedSchedulerStep f reply = some (.inl g)) :
    g.Valid ∧ g.request.setup = f.request.setup ∧
      (f.request.seed < g.request.seed ∨
        g.request.seed = f.request.seed ∧
          ((f.answer = none ∧ g.answer.isSome) ∨ f.cursor < g.cursor)) := by
  have nextSeed (hnext : seedSchedulerStep.nextSeed f = .inl g) :
      g.Valid ∧ g.request.setup = f.request.setup ∧ f.request.seed < g.request.seed := by
    obtain ⟨hv, hs, hi⟩ := seedSchedulerNextSeed_progress hnext
    exact ⟨hv, hs, hi ▸ Nat.lt_succ_self _⟩
  have nextRoot {answer : Bool}
      (hnext : seedSchedulerRoot f (f.cursor + 1) answer = .inl g) :
      g.Valid ∧ g.request.setup = f.request.setup ∧ g.request.seed = f.request.seed ∧
        f.cursor < g.cursor := by
    obtain ⟨hv, hs, hi, _, hj⟩ := seedSchedulerRoot_progress hf hnext
    exact ⟨hv, hs, hi, hj ▸ Nat.lt_succ_self _⟩
  cases ha : f.answer with
  | none =>
    rcases reply with _ | (_ | answer)
    · simp [seedSchedulerStep, ha] at h
    · obtain ⟨hv, hs, hi⟩ := nextSeed (by simpa [seedSchedulerStep, ha] using h)
      exact ⟨hv, hs, .inl hi⟩
    · obtain ⟨hv, hs, hi, hr, _⟩ :=
        seedSchedulerRoot_progress hf (by simpa [seedSchedulerStep, ha] using h)
      exact ⟨hv, hs, .inr ⟨hi, .inl ⟨rfl, by simp [hr]⟩⟩⟩
  | some answer =>
    by_cases heq : f.request.sourceID = f.request.setup.sourceID
    · obtain ⟨hv, hs, hi, hj⟩ := nextRoot
        (by simpa [seedSchedulerStep, SeedSchedulerFrame.needsScan, ha, heq] using h)
      exact ⟨hv, hs, .inr ⟨hi, .inr hj⟩⟩
    · rcases reply with _ | (_ | _)
      · simp [seedSchedulerStep, SeedSchedulerFrame.needsScan, ha, heq] at h
      · obtain ⟨hv, hs, hi⟩ := nextSeed
          (by simpa [seedSchedulerStep, SeedSchedulerFrame.needsScan, ha, heq] using h)
        exact ⟨hv, hs, .inl hi⟩
      · obtain ⟨hv, hs, hi, hj⟩ := nextRoot
          (by simpa [seedSchedulerStep, SeedSchedulerFrame.needsScan, ha, heq] using h)
        exact ⟨hv, hs, .inr ⟨hi, .inr hj⟩⟩

/-- A frame that requests a scan rejects a missing verdict. -/
theorem seedSchedulerStep_noReply_of_needsScan (f : SeedSchedulerFrame)
    (hscan : f.needsScan = true) : seedSchedulerStep f none = none := by
  cases ha : f.answer <;> simp [seedSchedulerStep, ha, hscan]

/-- A scheduled step returns a continuation or a terminal result if every requested scan
supplies a verdict. An indexed skip does not require one. -/
theorem seedSchedulerStep_isSome (f : SeedSchedulerFrame) (verdict : Option ControllerVerdict)
    (h : f.needsScan = true → verdict.isSome) :
    (seedSchedulerStep f verdict).isSome := by
  cases verdict with
  | some value =>
    cases ha : f.answer with
    | none => cases value <;> simp [seedSchedulerStep, ha]
    | some _ =>
      cases hneeds : f.needsScan <;> cases value <;> simp [seedSchedulerStep, ha, hneeds]
  | none =>
    have hskip : f.needsScan = false :=
      Bool.eq_false_of_not_eq_true (fun hneeds => by simpa using h hneeds)
    cases ha : f.answer with
    | none => simp [SeedSchedulerFrame.needsScan, ha] at hskip
    | some _ => simp [seedSchedulerStep, ha, hskip]

/-- Run the binary scheduler on the initialized carrier. The frame exposes the retained
registers for resource accounting. A scanner can use just its request field. -/
def runSeedSchedulerFor {m : Type → Type} [AlternativeMonad m] (s : SeedSearchSetup)
    (hsource : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hroot : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (scan : SeedSchedulerFrame → m (Option ControllerVerdict)) :
    m (Option (SeedAnswer s.parameters.search.seedWidth)) :=
  runSeedScheduler
    (fun i phase u => scan (seedSchedulerFrame s i.val (phase.map fun (j, b) => (j.val, b)) u.val))
    (fun j => ⟨s.originalSourceID j.val, hroot _ j.isLt⟩) ⟨s.sourceID, hsource⟩

/-- Ignoring scheduler bookkeeping gives exactly the indexed controller semantics. -/
theorem runSeedSchedulerFor_eq {m : Type → Type} [AlternativeMonad m] (s : SeedSearchSetup)
    (hsource : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hroot : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (scan : SeedScanRequest → m (Option ControllerVerdict)) :
    runSeedSchedulerFor s hsource hroot (fun f => scan f.request) =
      runSeedSearchIndexed
        (fun bits u => scan ⟨s, (BitString.equivFin _ bits).val, u.val⟩)
        (fun j => ⟨s.originalSourceID j.val, hroot _ j.isLt⟩) ⟨s.sourceID, hsource⟩ := by
  unfold runSeedSchedulerFor
  exact runSeedScheduler_eq (length := s.parameters.search.seedWidth)
    (fun i u => scan ⟨s, i.val, u.val⟩) _ _

/-- Interpret a suspended STCON seed search using the initialized source numbering.
A missing phase starts the designated scan. An indexed phase retains its cursor and answer. -/
def runSeedSchedulerForFrom {m : Type → Type} [AlternativeMonad m] (s : SeedSearchSetup)
    (hs : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hr : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (scan : SeedScanRequest → m (Option ControllerVerdict)) (seed : ℕ)
    (phase : Option (ℕ × Bool)) : m (Option (SeedAnswer s.parameters.search.seedWidth)) :=
  runSeedSchedulerFrom (fun i _ u => scan ⟨s, i.val, u.val⟩)
    (fun j => ⟨s.originalSourceID j.val, hr _ j.isLt⟩) ⟨s.sourceID, hs⟩ seed phase

/-- The interpretation at rank zero is the initialized STCON seed search. -/
theorem runSeedSchedulerForFrom_start {m : Type → Type} [AlternativeMonad m] (s : SeedSearchSetup)
    (hs : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hr : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (scan : SeedScanRequest → m (Option ControllerVerdict)) :
    runSeedSchedulerForFrom s hs hr scan 0 none =
      runSeedSchedulerFor s hs hr (fun f => scan f.request) := by
  unfold runSeedSchedulerForFrom runSeedSchedulerFor
  rw [runSeedSchedulerFrom_start]
  rfl

/-- A decided indexed scan advances to the next root or returns the retained designated answer. -/
theorem seedSchedulerStep_indexed_decided (f : SeedSchedulerFrame) {answer : Bool}
    (hanswer : f.answer = some answer) (hit : Bool) :
    let s := f.request.setup
    let position := f.cursor + 1
    seedSchedulerStep f (some (.decided hit)) = some
      (if position < s.parameters.search.subdivision.originalCount then
        .inl (seedSchedulerFrame s f.request.seed (some (position, answer))
          (s.originalSourceID position))
      else .inr (some answer)) := by
  change seedSchedulerStep f (some (.decided hit)) =
    some (seedSchedulerRoot f (f.cursor + 1) answer)
  simp [seedSchedulerStep, hanswer]

/-- A successful native control step preserves the mathematical continuation. A returned
verdict must agree with the monadic scan when the frame requests one. A terminal step returns
the current candidate with its retained decision, or exhausts the search. -/
theorem runSeedSchedulerForFrom_step {m : Type → Type} [AlternativeMonad m] [LawfulMonad m]
    (s : SeedSearchSetup) (hs : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hr : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (scan : SeedScanRequest → m (Option ControllerVerdict))
    (hlimit : s.parameters.search.seedLimit = 2 ^ s.parameters.search.seedWidth)
    {f : SeedSchedulerFrame} (hf : f.Valid) (hsetup : f.request.setup = s)
    {reply : Option ControllerVerdict} {next : SeedSchedulerFrame ⊕ Option Bool}
    (hstep : seedSchedulerStep f reply = some next)
    (hscan : ∀ value, reply = some value → f.needsScan = true →
      scan f.request = pure (some value)) :
    let runFrame (g : SeedSchedulerFrame) :=
      runSeedSchedulerForFrom s hs hr scan g.request.seed (g.answer.map fun b => (g.cursor, b))
    let rank : Fin (2 ^ s.parameters.search.seedWidth) :=
      ⟨f.request.seed, by
        have hseed := hf.1
        rw [hsetup, hlimit] at hseed
        exact hseed⟩
    runFrame f = next.elim runFrame (fun answer => pure (answer.map fun b => ⟨rank, b⟩)) := by
  intro runFrame rank
  have hseed := rank.isLt
  change f.request.seed < 2 ^ s.parameters.search.seedWidth at hseed
  let finish (answer : Option Bool) : m (Option (SeedAnswer s.parameters.search.seedWidth)) :=
    pure (answer.map fun b => ⟨rank, b⟩)
  change runFrame f = next.elim runFrame finish
  let rootAt (j : Fin s.parameters.search.subdivision.originalCount) :
      Fin s.parameters.search.subdivision.vertexCount := ⟨s.originalSourceID j, hr _ j.isLt⟩
  let source : Fin s.parameters.search.subdivision.vertexCount := ⟨s.sourceID, hs⟩
  let call (i : Fin (2 ^ s.parameters.search.seedWidth))
      (_ : Option (Fin s.parameters.search.subdivision.originalCount × Bool))
      (u : Fin s.parameters.search.subdivision.vertexCount) := scan ⟨s, i, u⟩
  have rootOutcome (position : ℕ) (answer : Bool)
      (hnext : seedSchedulerRoot f position answer = next) :
      runSeedSchedulerForFrom s hs hr scan f.request.seed (some (position, answer)) =
        next.elim runFrame finish := by
    rw [← hnext]
    by_cases hc : position < s.parameters.search.subdivision.originalCount
    · simp [seedSchedulerRoot, hsetup, hc, runFrame, seedSchedulerFrame]
    · rw [seedSchedulerRoot, hsetup, ite_eq_right hc]
      change runSeedSchedulerFrom call rootAt source f.request.seed (some (position, answer)) =
        pure (some ⟨rank, answer⟩)
      exact runSeedSchedulerFrom_indexed_done call rootAt source hseed (Nat.le_of_not_lt hc) answer
  have seedOutcome (hnext : seedSchedulerStep.nextSeed f = next) :
      runSeedSchedulerForFrom s hs hr scan (f.request.seed + 1) none =
        next.elim runFrame finish := by
    rw [← hnext]
    by_cases hn : f.request.seed + 1 < s.parameters.search.seedLimit
    · simp [seedSchedulerStep.nextSeed, seedSchedulerCandidate, hsetup, hn, runFrame,
        seedSchedulerFrame]
    · have hdone : 2 ^ s.parameters.search.seedWidth ≤ f.request.seed + 1 :=
        hlimit ▸ Nat.le_of_not_lt hn
      simpa [seedSchedulerStep.nextSeed, seedSchedulerCandidate, hsetup, hn, finish,
        runSeedSchedulerForFrom] using
        runSeedSchedulerFrom_exhausted call rootAt source hdone none
  have scanAt {u : ℕ} (hu : f.request.sourceID = u) {value : ControllerVerdict}
      (hvalue : reply = some value) (hneeds : f.needsScan = true) :
      scan ⟨s, f.request.seed, u⟩ = pure (some value) := by
    rw [← hsetup, ← hu]
    exact hscan value hvalue hneeds
  cases hanswer : f.answer with
  | none =>
    obtain ⟨_, hu⟩ : f.cursor = 0 ∧ f.request.sourceID = s.sourceID := by
      simpa only [SeedSchedulerFrame.Valid, hanswer, hsetup] using hf.2
    have hneeds : f.needsScan = true := by simp [SeedSchedulerFrame.needsScan, hanswer]
    cases reply with
    | none => simp [seedSchedulerStep, hanswer] at hstep
    | some value =>
      have hrf : runFrame f =
          runSeedSchedulerFrom call rootAt source f.request.seed none := by
        simp [runFrame, runSeedSchedulerForFrom, hanswer, call, rootAt, source]
      have hagree := hrf.trans
        (runSeedSchedulerFrom_designated call rootAt source hseed value (scanAt hu rfl hneeds))
      cases value with
      | bad _ =>
        exact hagree.trans (seedOutcome (by simpa [seedSchedulerStep, hanswer] using hstep))
      | decided answer =>
        exact hagree.trans
          (rootOutcome 0 answer (by simpa [seedSchedulerStep, hanswer] using hstep))
  | some answer =>
    have hposition : f.cursor < s.parameters.search.subdivision.originalCount ∧
        f.request.sourceID = s.originalSourceID f.cursor := by
      simpa only [SeedSchedulerFrame.Valid, hanswer, hsetup] using hf.2
    have hroot : (rootAt ⟨f.cursor, hposition.1⟩ = source) ↔
        s.originalSourceID f.cursor = s.sourceID := Fin.ext_iff
    have hrf : runFrame f =
        runSeedSchedulerFrom call rootAt source f.request.seed (some (f.cursor, answer)) := by
      simp [runFrame, runSeedSchedulerForFrom, hanswer, call, rootAt, source]
    by_cases hskip : s.originalSourceID f.cursor = s.sourceID
    · have hneeds : f.needsScan = false := by
        simp [SeedSchedulerFrame.needsScan, hanswer, hsetup, hposition.2, hskip]
      have hagree := hrf.trans (runSeedSchedulerFrom_indexed call rootAt source hseed hposition.1
        answer none (by simp [hroot, hskip]) (by simp))
      exact hagree.trans (rootOutcome (f.cursor + 1) answer
        (by simpa [seedSchedulerStep, hanswer, hneeds] using hstep))
    · have hneeds : f.needsScan = true := by
        simp [SeedSchedulerFrame.needsScan, hanswer, hsetup, hposition.2, hskip]
      cases reply with
      | none => simp [seedSchedulerStep, hanswer, hneeds] at hstep
      | some value =>
        have hagree := hrf.trans (runSeedSchedulerFrom_indexed call rootAt source hseed hposition.1
          answer (some value) (by simp [hroot, hskip]) (fun _ hv => scanAt hposition.2 hv hneeds))
        cases value with
        | bad _ =>
          exact hagree.trans (seedOutcome
            (by simpa [seedSchedulerStep, hanswer, hneeds] using hstep))
        | decided hit =>
          exact hagree.trans (rootOutcome (f.cursor + 1) answer
            (Option.some.inj ((seedSchedulerStep_indexed_decided f hanswer hit).symm.trans hstep)))

/-- Retained scheduler bits are linear in the setup size, even when a scanner rejects.
The bound covers all pending scans, including the designated scan with cursor zero. -/
theorem length_encSeedSchedulerFrame_le (s : SeedSearchSetup) (i cursor u : ℕ)
    (answer : Option Bool) (hi : i ≤ s.parameters.search.seedLimit)
    (hc : cursor ≤ s.parameters.search.subdivision.originalCount)
    (hu : u ≤ s.parameters.search.subdivision.vertexCount) :
    (encSeedSchedulerFrame ⟨⟨s, i, u⟩, cursor, answer⟩).length ≤
      12 * (encSeedSearchSetup s).length + 9 := by
  have hsearch := (encSeedSearchParameters_search_length_le s.parameters).trans
    (encSeedSearchSetup_parameters_length_le s)
  have hsub := (encSeedSearchSize_subdivision_length_le s.parameters.search).trans hsearch
  have hseed := (length_encNat_mono hi).trans
    ((encSeedSearchSize_seedLimit_length_le s.parameters.search).trans hsearch)
  have hcursor := (length_encNat_mono hc).trans
    ((encSubdivisionSize_originalCount_length_le s.parameters.search.subdivision).trans hsub)
  have hsource := (length_encNat_mono hu).trans
    ((encSubdivisionSize_vertexCount_length_le s.parameters.search.subdivision).trans hsub)
  cases answer <;> enc_len [encSeedSchedulerFrame_apply, encSeedScanRequest_apply]

/-- Valid scheduler frames are bounded by their setup once the designated source and indexed
roots are known to lie in the subdivision. -/
theorem SeedSchedulerFrame.Valid.length_le {f : SeedSchedulerFrame} (hf : f.Valid)
    (hsource : f.request.setup.sourceID <
      f.request.setup.parameters.search.subdivision.vertexCount)
    (hroot : ∀ j < f.request.setup.parameters.search.subdivision.originalCount,
      f.request.setup.originalSourceID j <
        f.request.setup.parameters.search.subdivision.vertexCount) :
    (encSeedSchedulerFrame f).length ≤ 12 * (encSeedSearchSetup f.request.setup).length + 9 := by
  have hcursor : f.cursor ≤ f.request.setup.parameters.search.subdivision.originalCount := by
    have hphase := hf.2
    split at hphase
    · exact hphase.1 ▸ Nat.zero_le _
    · exact hphase.1.le
  exact length_encSeedSchedulerFrame_le _ _ _ _ _ hf.seed_lt.le hcursor
    (hf.source_lt hsource hroot).le

private theorem scanFrame_bounds (s : SeedSearchSetup)
    (hlimit : s.parameters.search.seedLimit = 2 ^ s.parameters.search.seedWidth)
    (i : Fin (2 ^ s.parameters.search.seedWidth))
    (phase : Option (Fin s.parameters.search.subdivision.originalCount × Bool))
    (u : Fin s.parameters.search.subdivision.vertexCount) :
    let f := seedSchedulerFrame s i.val (phase.map fun (j, b) => (j.val, b)) u.val
    f.request.seed < s.parameters.search.seedLimit ∧
      f.cursor ≤ s.parameters.search.subdivision.originalCount ∧
      f.request.sourceID < s.parameters.search.subdivision.vertexCount := by
  refine ⟨hlimit.symm ▸ i.isLt, ?_, u.isLt⟩
  cases phase with
  | none => exact Nat.zero_le _
  | some p => exact p.1.isLt.le

/-- Each callback frame and scanner-state pair uses linear space in the setup and the
scanner state's own charged encoding. This applies to every scanner prefix, independently
of how that scan halts, by taking its state at that prefix for `state`. -/
theorem length_seedSchedulerCall_le {σ : Type} (enc : σ ↪ List Bool) (s : SeedSearchSetup)
    (hlimit : s.parameters.search.seedLimit = 2 ^ s.parameters.search.seedWidth)
    (i : Fin (2 ^ s.parameters.search.seedWidth))
    (phase : Option (Fin s.parameters.search.subdivision.originalCount × Bool))
    (u : Fin s.parameters.search.subdivision.vertexCount) (state : σ) :
    let f := seedSchedulerFrame s i.val (phase.map fun (j, b) => (j.val, b)) u.val
    (encProd encSeedSchedulerFrame enc (f, state)).length ≤
      24 * (encSeedSearchSetup s).length + (enc state).length + 19 := by
  obtain ⟨hi, hc, hu⟩ := scanFrame_bounds s hlimit i phase u
  let f := seedSchedulerFrame s i.val (phase.map fun (j, b) => (j.val, b)) u.val
  have hf : (encSeedSchedulerFrame f).length ≤ 12 * (encSeedSearchSetup s).length + 9 :=
    length_encSeedSchedulerFrame_le s i.val f.cursor u.val f.answer hi.le hc hu.le
  change (encProd encSeedSchedulerFrame enc (f, state)).length ≤ _
  enc_len

/-- A scanner charged at a common cost per call yields the product clock, including on
branches that fail before exhausting the candidate seeds. -/
theorem runSeedSchedulerFor_clock {σ : Type} (clock : σ → ℕ) (cost : ℕ) (s : SeedSearchSetup)
    (hsource : s.sourceID < s.parameters.search.subdivision.vertexCount)
    (hroot : ∀ position < s.parameters.search.subdivision.originalCount,
      s.originalSourceID position < s.parameters.search.subdivision.vertexCount)
    (hlimit : s.parameters.search.seedLimit = 2 ^ s.parameters.search.seedWidth)
    (scan : SeedSchedulerFrame → OptionT (StateM σ) (Option ControllerVerdict))
    (hc : ∀ f t, f.request.setup = s → f.request.seed < s.parameters.search.seedLimit →
      f.cursor ≤ s.parameters.search.subdivision.originalCount →
      f.request.sourceID < s.parameters.search.subdivision.vertexCount →
      clock ((scan f).run t).2 ≤ clock t + cost) (t : σ) :
    clock ((runSeedSchedulerFor s hsource hroot scan).run t).2 ≤
      clock t + s.parameters.search.seedLimit *
        ((1 + s.parameters.search.subdivision.originalCount) * cost) := by
  have h := runSeedScheduler_clock clock cost
    (fun i phase u => scan (seedSchedulerFrame s i.val (phase.map fun (j, b) => (j.val, b)) u.val))
    (fun j => ⟨s.originalSourceID j.val, hroot _ j.isLt⟩) ⟨s.sourceID, hsource⟩
    (fun i phase u t => by
      obtain ⟨hi, hj, hu⟩ := scanFrame_bounds s hlimit i phase u
      exact hc _ t rfl hi hj hu) t
  simpa only [hlimit, runSeedSchedulerFor] using h

/-- The native initializer sets the exclusive limit to the number of binary seeds. -/
theorem configurationSeedScheduler_seedLimit {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ) (input : List Bool) :
    let size := (configurationSeedSearchSetup ntm c input).parameters.search
    size.seedLimit = 2 ^ size.seedWidth := by
  dsimp only
  rw [(configurationSeedSearchSetup_endpoints ntm c input).1]
  rfl

/-- A polynomial bound on each callback gives a polynomial spent clock on the original
input, using the initialized seed limit and original-source count. -/
theorem configurationSeedScheduler_clock_polyBounded {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c : ℕ) {cost : List Bool → ℕ}
    (hcost : PolyBounded List.length cost) :
    PolyBounded List.length (fun input =>
      let size := (configurationSeedSearchSetup ntm c input).parameters.search
      size.seedLimit * ((1 + size.subdivision.originalCount) * cost input)) := by
  obtain ⟨hseed, hsource, _⟩ := configurationSeedSearchParameters_polyBounded ntm c
  simp_rw [fun input => (configurationSeedSearchSetup_endpoints ntm c input).1]
  growth_poly

end Cslib.Complexity.STCON

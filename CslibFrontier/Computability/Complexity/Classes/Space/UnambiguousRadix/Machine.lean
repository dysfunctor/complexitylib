/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.STCON.JustesenSourceLoop.Scheduler
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.JustesenBit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.RadixRounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Compiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space

/-!
# Mode-parameterized unambiguous radix-doubling scheduler

This module defines the query-machine stack and outer radix-doubling scheduler underlying
`NSPACE(s) = USPACE(s)` without space-constructibility (`Cslib.Complexity.NSPACE_eq_USPACE`).
A 1-bit `TargetMode` selector switches the sink predicate of the layered configuration graph
between overflow detection (`.overflow`) and acceptance testing (`.accept`), driving Hoza's
Justesen seed scheduler [Hoza2026NLUL] on successive radix rounds `roundRadix State n j`.

## Main definitions

* `Cslib.Complexity.UnambiguousRadix.TargetMode`: 1-bit sink selector (`.overflow` vs `.accept`).
* `Cslib.Complexity.UnambiguousRadix.UnambiguousRadixState`: outer state carrying the input
  length, current radix, active sink mode, prepared Justesen field context, and inner seed-search
  scheduler state.
* `Cslib.Complexity.UnambiguousRadix.unambiguousRadixScheduler`: the non-constructible unambiguous
  radix-doubling query machine.
* `Cslib.Complexity.UnambiguousRadix.radixSeedSchedulerClock`,
  `Cslib.Complexity.UnambiguousRadix.radixClock`, and
  `Cslib.Complexity.UnambiguousRadix.radixStateCoeff`: explicit selector clocks and linear
  state-length coefficients across the scheduler stack.
* `Cslib.Complexity.UnambiguousRadix.SchedulerPartsInSpace`: named linear-space certificates for
  the four observation and transition components of `unambiguousRadixScheduler`.

## Main results

* `Cslib.Complexity.UnambiguousRadix.radixEndpointIDs_inSpace`: linear-space computation of the
  layered source and sink root IDs.
* `Cslib.Complexity.UnambiguousRadix.unambiguousRadixScheduler_parts_inSpace`: linear-space
  computability of the query, transition, halting, and acceptance maps of
  `unambiguousRadixScheduler`.

## Implementation notes

Intermediate linear-space certificates for the inner subdivision, membership-tally, round-callback,
and source-loop layers are kept `private` to this module; downstream modules consume only the
public machine definitions, named clock/context abbreviations, and `SchedulerPartsInSpace`.
Reusable abbreviations (`radixSubdivisionSize`, `radixVertexCount`, `radixSeedScheduler`,
`radixWalkClock` through `radixSourceLoopClock`) keep single-round and trace statements free of
repeated local `let` bindings.

## References

* [W. M. Hoza, *NL = UL*, Theorem 1.1][Hoza2026NLUL]
-/

public section

namespace Cslib.Complexity.UnambiguousRadix

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting _root_.Turing.QueryMachine.Subdivision
open Cslib.Code.JustesenFamily Cslib.DoubleCounting Cslib.LayeredDigraph.Subdivision
open Cslib.Reachability.Hoza

/-! ### Sink mode and mode-parameterized layered queries -/

/-- Target sink selector for a radix-parameterized layered configuration graph. -/
inductive TargetMode where
  /-- Connect overflowing configurations (leaving the current radix) to the sink. -/
  | overflow
  /-- Connect accepting halted configurations to the sink. -/
  | accept
  deriving DecidableEq

/-- Encode `TargetMode` as a single Boolean bit (`false` for `overflow`, `true` for `accept`). -/
@[expose] def encTargetMode : TargetMode ↪ List Bool :=
  ⟨fun m => encBool (match m with | .overflow => false | .accept => true), by
    intro a b h
    have hb := encBool.injective h
    cases a <;> cases b <;> simp_all⟩

/-- Every `TargetMode` encodes to a single bit. -/
@[simp] theorem length_encTargetMode (mode : TargetMode) :
    (encTargetMode mode).length = 1 := by
  cases mode <;> rfl

/-- Binary query parameters for a radix-parameterized layered configuration graph with
overflow-or-accept sink selection. -/
structure ModeLayeredQuery where
  /-- Configuration-register radix. -/
  radix : ℕ
  /-- Length of the read-only source input. -/
  inputLength : ℕ
  /-- Sink predicate selector (`overflow` or `accept`). -/
  mode : TargetMode
  /-- Source layer. -/
  fromLayer : ℕ
  /-- Original source ID, or `vertexBound radix` for the sink. -/
  fromLabel : ℕ
  /-- Target layer. -/
  toLayer : ℕ
  /-- Original target ID, or `vertexBound radix` for the sink. -/
  toLabel : ℕ
  /-- The externally read source-input symbol. -/
  symbol : Option Bool

/-- Framed binary encoding of `ModeLayeredQuery` in field order. -/
private enc_structure encModeLayeredQuery : ModeLayeredQuery where
  radix : encNat, inputLength : encNat, mode : encTargetMode,
  fromLayer : encNat, fromLabel : encNat, toLayer : encNat,
  toLabel : encNat, symbol : (encOption encBool)

section ModeStack

variable {k : ℕ} {State : Type} [Fintype State]

/-- Mode-parameterized local layered adjacency test. -/
@[expose] noncomputable def modeLayeredEdgeQuery
    (ntm : MultiTapeNTM k Bool State) (q : ModeLayeredQuery) : Bool :=
  let N := vertexBound (k := k) q.radix
  decide (q.toLayer = q.fromLayer + 1) && decide (q.fromLayer < N) &&
    decide (q.fromLabel ≤ N) && decide (q.toLabel ≤ N) &&
    (decide (q.fromLabel = q.toLabel) ||
      if q.fromLabel = N then false
      else if q.toLabel = N then
        match q.mode with
        | .overflow => overflow ntm q.radix q.inputLength q.fromLabel q.symbol
        | .accept => bad (k := k) (State := State) q.radix q.inputLength q.fromLabel
      else edgeWithSymbol ntm q.radix q.inputLength q.fromLabel q.toLabel q.symbol)

/-! ### Mode-parameterized Hoza subdivision and seed-scheduler stack -/

/-- One-step deterministic query machine evaluating `modeLayeredEdgeQuery` on input symbols. -/
@[expose] noncomputable def modeLayeredCallback
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachine (STCON.LayeredQuery ⊕ Bool) where
  init := .inr false
  query := Sum.elim (STCON.layeredQueryIndex (k := k)) (fun _ => 0)
  next p := p.1.elim
    (fun q => .inr (modeLayeredEdgeQuery ntm
      ⟨q.radix, q.inputLength, mode, q.fromLayer, q.fromLabel, q.toLayer, q.toLabel, p.2⟩))
    Sum.inr
  emit _ := []
  halted := Sum.elim (fun _ => false) (fun _ => true)
  finish _ := []

/-- Seed bit-width extracted from a Justesen subdivision context. -/
@[expose] def modeSubdivisionSeedWidth (ctx : STCON.JustesenSubdivisionContext) : ℕ :=
  ctx.parameters.search.seedLimit.size - 1

/-- Indexed Justesen codeword bit for a subdivision context and vertex index. -/
@[expose] def modeSubdivisionCodeBit (p : STCON.JustesenSubdivisionContext × ℕ)
    (index : ℕ) : Bool :=
  p.1.field.indexedBit p.2 index

/-- Weighted subdivision-edge query callback for `ntm` in sink mode `mode`. -/
@[expose] noncomputable def modeWeightedSubdivisionCallback
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachine STCON.JustesenSubdivisionState :=
  QueryMachine.Subdivision.callback (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun ctx : STCON.JustesenSubdivisionContext =>
      ctx.parameters.graph))
    (QueryMachine.Subdivision.sourceWeight
      (fun ctx : STCON.JustesenSubdivisionContext => ctx.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id)

/-- Placeholder Justesen subdivision context used to instantiate re-enterable sub-machines. -/
@[expose] def dummySubdivisionContext : STCON.JustesenSubdivisionContext :=
  ⟨STCON.seedSearchParameters ⟨0, 0, 0, 0⟩, ⟨0, 0, []⟩, 0⟩

/-- Placeholder bounded-walk state used to instantiate `MembershipTally.retainedMachine`. -/
@[expose] def dummyWalkInitial :
    BoundedWalk.Runtime.State STCON.JustesenSubdivisionContext STCON.JustesenSubdivisionState :=
  ⟨dummySubdivisionContext, 1, Nat.zero_lt_one, .done none⟩

/-- Retained membership-tally query machine for a fixed Justesen context and tally parameters. -/
@[expose] noncomputable def modeMembershipTally
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (ctx : STCON.JustesenSubdivisionContext) (params : MembershipTally.Context) :
    NondeterministicQueryMachine
      (MembershipTally.RetainedState STCON.JustesenSubdivisionContext
        STCON.JustesenSubdivisionState) :=
  MembershipTally.retainedMachine (modeWeightedSubdivisionCallback ntm mode)
    (fun c u v => STCON.justesenSubdivisionEdgeStart (c, u, v)) callbackVerdict 3
    dummyWalkInitial ctx params

/-- Re-enterable membership-tally machine instantiated at dummy initial registers. -/
@[expose] noncomputable def modeSourceMembershipMachine
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine
      (MembershipTally.RetainedState STCON.JustesenSubdivisionContext
        STCON.JustesenSubdivisionState) :=
  modeMembershipTally ntm mode dummySubdivisionContext ⟨0, 0, 0, 0, ⟨0, 0⟩⟩

/-- Dispatched edge-or-membership callback used inside each source-round step. -/
@[expose] noncomputable def modeRoundCallback
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine STCON.JustesenRoundCallbackState :=
  (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice.dispatch
    (modeSourceMembershipMachine ntm mode)

/-- Retained single source-round machine for register bundle `r`. -/
@[expose] noncomputable def modeRetainedSourceRound
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    NondeterministicQueryMachine STCON.JustesenRetainedSourceRoundState :=
  SourceRoundLoop.retainedRound STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID
    (modeRoundCallback ntm mode)
    (fun ctx => STCON.justesenRoundCallbackStart ctx.adjacency)
    STCON.justesenRoundCallbackReply r

/-- Placeholder source-loop context used to instantiate re-enterable loop machines. -/
@[expose] def dummySourceContext : STCON.JustesenSourceContext :=
  ⟨dummySubdivisionContext, 0, 0⟩

/-- Full source-round loop checking reachability and uniqueness from a fixed source context. -/
@[expose] noncomputable def modeSourceLoop
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (context : STCON.JustesenSourceContext) (limit : ℕ) :
    NondeterministicQueryMachine STCON.JustesenSourceLoopState :=
  let initial := SourceRoundLoop.start context limit
  let round := modeRetainedSourceRound ntm mode (SourceRoundLoop.start dummySourceContext 0)
  SourceRoundLoop.machine initial round
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply

/-- Re-enterable source-loop scanner invoked by the Justesen seed scheduler. -/
@[expose] noncomputable def modeSeedSchedulerScan
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicQueryMachine STCON.JustesenSourceLoopState :=
  modeSourceLoop ntm mode dummySourceContext 0

/-- Inner Justesen seed-scheduler machine for a given `setup` and prepared `field`. -/
@[expose] noncomputable def modeSeedSchedulerFor
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup) (field : FieldContext) :
    NondeterministicQueryMachine
      (STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :=
  STCON.SeedSchedulerMachine.machine setup (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field) SourceRoundLoop.reply

/-- Placeholder seed-search setup used when reading setup-independent observations/steps. -/
@[expose] def dummySetup : STCON.SeedSearchSetup :=
  ⟨STCON.seedSearchParameters ⟨0, 0, 0, 0⟩, 0, 0⟩

/-- Layered configuration-graph parameters for input length `n` and radix `B`. -/
@[expose] noncomputable def radixLayeredParameters
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) : STCON.LayeredParameters :=
  ⟨n, B, vertexBound (k := k) B + 1, startID ntm B⟩

/-- Root vertex IDs of the start and sink endpoints in the subdivided layered graph. -/
@[expose] def radixEndpointIDs (p : STCON.LayeredParameters × ℕ) : ℕ × ℕ :=
  let last := p.1.width - 1
  (rootID p.1.source p.2, rootID (last + p.1.width * last) p.2)

attribute [local fun_prop] STCON.encLayeredParameters_source_budget
  STCON.encLayeredParameters_width_budget
  STCON.encLayeredQuery_radix_budget STCON.encLayeredQuery_inputLength_budget
  STCON.encLayeredQuery_fromLayer_budget STCON.encLayeredQuery_fromLabel_budget
  STCON.encLayeredQuery_toLayer_budget STCON.encLayeredQuery_toLabel_budget
  STCON.encJustesenSubdivisionContext_parameters_budget
  STCON.encJustesenSubdivisionContext_field_budget STCON.encJustesenSubdivisionContext_rank_budget
  STCON.encSeedSearchParameters_graph_budget STCON.encSeedSearchParameters_search_budget
  STCON.encSeedSearchSetup_mk_budget encSeedSearchSize_seedLimit_budget
  encSeedSearchSize_subdivision_budget encSubdivisionSize_chainBound_budget

/-- Computing the layered start and sink root IDs takes linear space in the encoded parameters. -/
theorem radixEndpointIDs_inSpace :
    ComputableInSpaceWithOutput radixEndpointIDs (encProd STCON.encLayeredParameters encNat)
      (encProd encNat encNat)
      (fun p => (encProd STCON.encLayeredParameters encNat p).length) := by
  let E := encProd STCON.encLayeredParameters encNat
  have := budget_comp_linear rootID_inSpace (by space : ComputableInSpaceWithOutput
    (fun p : STCON.LayeredParameters × ℕ => (p.1.source, p.2)) E (encProd encNat encNat)
    fun p => (E p).length)
  have := budget_comp_linear rootID_inSpace (by space : ComputableInSpaceWithOutput
    (fun p : STCON.LayeredParameters × ℕ => ((p.1.width - 1) + p.1.width * (p.1.width - 1), p.2))
    E (encProd encNat encNat) fun p => (E p).length)
  space [radixEndpointIDs]

/-- Build a `SeedSearchSetup` from `SeedSearchParameters` by attaching `radixEndpointIDs`. -/
@[expose] def radixSetupOfParameters (p : STCON.SeedSearchParameters) : STCON.SeedSearchSetup :=
  let ids := radixEndpointIDs (p.graph, p.search.subdivision.chainBound)
  ⟨p, ids.1, ids.2⟩

/-- Full Justesen seed-search setup for input length `n` and radix `B`. -/
@[expose] noncomputable def radixSeedSearchSetup
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) : STCON.SeedSearchSetup :=
  radixSetupOfParameters (STCON.seedSearchParameters (radixLayeredParameters ntm n B))

/-- Prepared Justesen field context for a configuration graph at work-tape count `k` and radix
`B`. -/
@[expose] def radixFieldContext (k B : ℕ) : FieldContext :=
  let N := vertexBound (k := k) B
  fieldContext (N + 1) N

/-! ### Reusable abbreviations for round parameters and clocks -/

/-- Subdivision size parameters for radix `B` on an input of length `n`. -/
noncomputable abbrev radixSubdivisionSize (ntm : MultiTapeNTM k Bool State) (n B : ℕ) :
    SubdivisionSize :=
  (radixSeedSearchSetup ntm n B).parameters.search.subdivision

/-- Vertex count of the subdivided layered configuration graph at radix `B`. -/
noncomputable abbrev radixVertexCount (ntm : MultiTapeNTM k Bool State) (n B : ℕ) : ℕ :=
  (radixSubdivisionSize ntm n B).vertexCount

/-- Vertex count of the subdivided layered configuration graph at round `j` on input `w`. -/
noncomputable abbrev roundVertexCount (ntm : MultiTapeNTM k Bool State) (w : List Bool)
    (j : ℕ) : ℕ :=
  radixVertexCount ntm w.length (roundRadix State w.length j)

/-- Justesen subdivision context for radix `B` and seed `rank`. -/
noncomputable abbrev radixSubdivisionContext (ntm : MultiTapeNTM k Bool State) (n B rank : ℕ) :
    STCON.JustesenSubdivisionContext :=
  ⟨(radixSeedSearchSetup ntm n B).parameters, radixFieldContext k B, rank⟩

/-- Justesen subdivision context for round `j` on input `w` and seed `rank`. -/
noncomputable abbrev roundSubdivisionContext (ntm : MultiTapeNTM k Bool State) (w : List Bool)
    (j rank : ℕ) : STCON.JustesenSubdivisionContext :=
  radixSubdivisionContext ntm w.length (roundRadix State w.length j) rank

/-- Justesen source-loop context for radix `B`, seed `rank`, and endpoints `src`, `tgt`. -/
noncomputable abbrev radixSourceContext (ntm : MultiTapeNTM k Bool State) (n B rank src tgt : ℕ) :
    STCON.JustesenSourceContext :=
  ⟨radixSubdivisionContext ntm n B rank, src, tgt⟩

/-- Justesen source-loop context for round `j` on input `w`, seed `rank`, and endpoints `src`,
`tgt`. -/
noncomputable abbrev roundSourceContext (ntm : MultiTapeNTM k Bool State) (w : List Bool)
    (j rank src tgt : ℕ) : STCON.JustesenSourceContext :=
  radixSourceContext ntm w.length (roundRadix State w.length j) rank src tgt

/-- Inner Justesen seed-scheduler machine specialized to radix `B` and sink `mode`. -/
noncomputable abbrev radixSeedScheduler (ntm : MultiTapeNTM k Bool State) (n B : ℕ)
    (mode : TargetMode) :
    NondeterministicQueryMachine
      (STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :=
  modeSeedSchedulerFor ntm mode (radixSeedSearchSetup ntm n B) (radixFieldContext k B)

/-- Inner Justesen seed-scheduler machine specialized to round `j` on input `w` and sink `mode`. -/
noncomputable abbrev roundSeedScheduler (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ)
    (mode : TargetMode) :
    NondeterministicQueryMachine
      (STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :=
  radixSeedScheduler ntm w.length (roundRadix State w.length j) mode

/-- Bounded-walk selector clock for a subdivision graph on `n` vertices. -/
abbrev radixWalkClock (n : ℕ) : ℕ :=
  n * (n.size + 6) + (n.size + 2)

/-- Membership-tally selector clock for a subdivision graph on `n` vertices. -/
abbrev radixTallyClock (n : ℕ) : ℕ :=
  n * (radixWalkClock n + 2) + 1

/-- Round-callback selector clock for a subdivision graph on `n` vertices. -/
abbrev radixRoundCbClock (n : ℕ) : ℕ :=
  max 3 (radixTallyClock n)

/-- Retained source-round selector clock for a subdivision graph on `n` vertices. -/
abbrev radixSourceRoundClock (n : ℕ) : ℕ :=
  SourceRound.roundClock n (radixRoundCbClock n)

/-- Full source-loop selector clock for a subdivision graph on `n` vertices. -/
abbrev radixSourceLoopClock (n : ℕ) : ℕ :=
  n * (radixSourceRoundClock n + 1) + radixTallyClock n + 1

/-! ### Outer unambiguous radix-doubling scheduler -/

/-- Outer state of the non-constructible unambiguous radix scheduler:
bootstrap length-counting, live overflow/accept Justesen seed-search round on `radix`,
or halted terminal verdict. -/
structure UnambiguousRadixState where
  /-- Counted binary input length (or next read index during bootstrap). -/
  inputLength : ℕ
  /-- Current configuration-graph radix `B`. -/
  radix : ℕ
  /-- Active target sink mode (`overflow` or `accept`). -/
  mode : TargetMode
  /-- Prepared Justesen field context for the current radix. -/
  field : Cslib.Code.JustesenFamily.FieldContext
  /-- Inner Justesen seed-scheduler state for the current radix and mode. -/
  scheduler : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState
  /-- Whether the initial input-length bootstrap scan has completed. -/
  countingDone : Bool
  /-- Whether the outer scheduler has halted. -/
  done : Bool
  /-- Terminal acceptance verdict (valid when `done = true`). -/
  accepted : Bool

/-- Framed binary encoding of `UnambiguousRadixState` in field order. -/
enc_structure encUnambiguousRadixState : UnambiguousRadixState where
  inputLength : encNat, radix : encNat, mode : encTargetMode,
  field : encFieldContext,
  scheduler : (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState),
  countingDone : encBool, done : encBool, accepted : encBool

/-- Framed binary encoding of a scheduler state paired with a read-symbol/choice pair. -/
abbrev encUnambiguousRadixStep :
    (UnambiguousRadixState × Option Bool × Bool) ↪ List Bool :=
  encProd encUnambiguousRadixState NondeterministicQueryMachine.encReadChoice

/-- Terminal rejecting state of `unambiguousRadixScheduler`. -/
@[expose] def rejectRadixState : UnambiguousRadixState :=
  ⟨0, 0, .overflow, ⟨0, 0, []⟩, .inr none, true, true, false⟩

/-- Terminal accepting state of `unambiguousRadixScheduler`. -/
@[expose] def acceptRadixState : UnambiguousRadixState :=
  ⟨0, 0, .accept, ⟨0, 0, []⟩, .inr none, true, true, true⟩

/-- Initialize the outer scheduler at the start of a seed-search round for `(n, B, mode)`. -/
@[expose] noncomputable def enterRadixRound
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) (mode : TargetMode) : UnambiguousRadixState :=
  let field := radixFieldContext k B
  let setup := radixSeedSearchSetup ntm n B
  let sched := (modeSeedSchedulerFor ntm mode setup field).init
  ⟨n, B, mode, field, sched, true, false, false⟩

/-- The non-constructible unambiguous radix-doubling query machine.
During bootstrap (`countingDone = false`), only the `false` choice bit advances the input-length
counter; on end-of-input it initializes round `0` (`startRadix State n`) in `.overflow` mode.
During each round, it forwards queries and choices to Hoza's Justesen seed scheduler for the active
mode. When the inner scheduler halts, only `choice = false` on a valid answer transitions:
an overflow hit advances `radix ↦ 4 * radix` in `.overflow` mode, no overflow switches to `.accept`
mode on the same radix, and `.accept` mode halts with the reachability verdict. Every failing or
mismatched branch halts immediately in `rejectRadixState` without advancing the radix. -/
@[expose] noncomputable def unambiguousRadixScheduler
    (ntm : MultiTapeNTM k Bool State) : NondeterministicQueryMachine UnambiguousRadixState where
  init := ⟨0, 0, .overflow, ⟨0, 0, []⟩, .inr none, false, false, false⟩
  query st :=
    if st.done then 0
    else if !st.countingDone then st.inputLength
    else match st.mode with
      | .overflow => (modeSeedSchedulerFor ntm .overflow dummySetup st.field).query st.scheduler
      | .accept => (modeSeedSchedulerFor ntm .accept dummySetup st.field).query st.scheduler
  next
    | (st, sym, choice) =>
      if st.done then st
      else if !st.countingDone then
        if choice then rejectRadixState
        else if sym.isSome then
          { st with inputLength := st.inputLength + 1 }
        else
          enterRadixRound ntm st.inputLength (startRadix State st.inputLength) .overflow
      else
        let inner := modeSeedSchedulerFor ntm st.mode dummySetup st.field
        if inner.halted st.scheduler then
          if choice then rejectRadixState
          else match (STCON.SeedSchedulerMachine.reply st.scheduler).join with
            | none => rejectRadixState
            | some ans =>
              match st.mode with
              | .overflow =>
                if ans.reachable then
                  enterRadixRound ntm st.inputLength (4 * st.radix) .overflow
                else
                  enterRadixRound ntm st.inputLength st.radix .accept
              | .accept =>
                if ans.reachable then acceptRadixState else rejectRadixState
        else
          { st with scheduler := inner.next (st.scheduler, sym, choice) }
  halted st := st.done
  accept st := st.accepted

/-! ### Clock and state-length bounds -/

/-- Selector-length clock for one full inner Justesen seed-scheduler round at radix `B`. -/
@[expose] def radixSeedSchedulerClock (k B : ℕ) : ℕ :=
  let N := vertexBound (k := k) B
  let size := seedSearchSize (N + 1) N
  let subN := size.subdivision.vertexCount
  size.seedLimit * ((1 + size.subdivision.originalCount) * (radixSourceLoopClock subN + 1))

/-- Total selector-length clock for the outer scheduler through the least closed round `jStar`. -/
@[expose] noncomputable def radixClock (k : ℕ) (State : Type) [Fintype State]
    (n jStar : ℕ) : ℕ :=
  (n + 1) +
    (∑ j ∈ Finset.range (jStar + 1),
      (radixSeedSchedulerClock k (roundRadix State n j) + 1)) +
    (radixSeedSchedulerClock k (roundRadix State n jStar) + 1)

/-- Linear output-length coefficient for `STCON.seedSearchParameters`. -/
@[expose] noncomputable def coeffSeedSearchParams : ℕ :=
  Classical.choose STCON.seedSearchParameters_inSpace.length_le

/-- Linear output-length coefficient for `radixEndpointIDs`. -/
@[expose] noncomputable def coeffEndpointIDs : ℕ :=
  Classical.choose radixEndpointIDs_inSpace.length_le

/-- Linear output-length coefficient for `Cslib.Code.JustesenFamily.fieldContext`. -/
@[expose] noncomputable def coeffFieldContext : ℕ :=
  Classical.choose Cslib.Code.JustesenFamily.fieldContext_inSpace.length_le

/-- Linear output-length coefficient for `QueryMachine.Subdivision.decodeFlatQuery`. -/
@[expose] noncomputable def coeffDecodeFlatQuery : ℕ :=
  Classical.choose
    (QueryMachine.Subdivision.decodeFlatQuery_inSpace STCON.encJustesenSubdivisionContext).length_le

/-- Bit-length coefficient for `vertexBound (roundRadix State n j)`. -/
@[expose] noncomputable def cN (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  Fintype.card (Register k) * (Fintype.card (Option State) + 6) + 2

/-- Bit-length coefficient for `radixLayeredParameters`. -/
@[expose] noncomputable def cLP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  16 * cN k State + 16

/-- Bit-length coefficient for `STCON.seedSearchParameters`. -/
@[expose] noncomputable def cSP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffSeedSearchParams * (cLP k State + 1)

/-- Bit-length coefficient for `radixEndpointIDs`. -/
@[expose] noncomputable def cEP (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffEndpointIDs * (2 * cLP k State + cSP k State + 4)

/-- Bit-length coefficient for `radixSeedSearchSetup`. -/
@[expose] noncomputable def cSetup (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cSP k State + 4 * cEP k State + 6

/-- Bit-length coefficient for `radixFieldContext`. -/
@[expose] noncomputable def cField (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  coeffFieldContext * (4 * cN k State + 8)

/-- Bit-length coefficient for `STCON.JustesenSubdivisionContext`. -/
@[expose] noncomputable def cCtx (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  3 * cSetup k State + 2 * cField k State + 2

/-- Bit-length coefficient for states of `modeWeightedSubdivisionCallback`. -/
@[expose] noncomputable def cEdgeRaw (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * (coeffDecodeFlatQuery + 1) * (5 * cSetup k State + 2 * cCtx k State + 12) +
    12 * cN k State + 24

/-- Bit-length coefficient for states of `(modeWeightedSubdivisionCallback).withRejectingChoice`. -/
@[expose] noncomputable def cEdge (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  cEdgeRaw k State + 1

/-- Bit-length coefficient for bounded-walk runtime states inside `modeMembershipTally`. -/
@[expose] noncomputable def cWalk (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 22 * cSetup k State + 31

/-- Bit-length coefficient for states of `modeMembershipTally`. -/
@[expose] noncomputable def cTally (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 80 * cSetup k State + cWalk k State + 68 + cEdgeRaw k State

/-- Bit-length coefficient for states of `modeRoundCallback`. -/
@[expose] noncomputable def cRoundCb (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  max (cEdge k State) (cTally k State) + 1

/-- Bit-length coefficient for `STCON.JustesenSourceContext`. -/
@[expose] noncomputable def cSrcCtx (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cCtx k State + 3 * cSetup k State + 2

/-- Bit-length coefficient for source-loop register and round environments. -/
@[expose] noncomputable def cEnv (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  2 * cSrcCtx k State + 432 * cSetup k State + 420

/-- Bit-length coefficient for states of `modeSourceLoop`. -/
@[expose] noncomputable def cLoop (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  3 * cEnv k State + cRoundCb k State + cTally k State + cSetup k State + 4

/-- Bit-length coefficient for states of `modeSeedSchedulerFor`. -/
@[expose] noncomputable def cSched (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  24 * cSetup k State + cLoop k State + 21

/-- Overall linear state-length coefficient for `unambiguousRadixScheduler`. -/
@[expose] noncomputable def radixStateCoeff (k : ℕ) (State : Type) [Fintype State] : ℕ :=
  4 * cN k State + 2 * cField k State + 2 * cSched k State +
    2 * (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState (.inr none)).length +
    64

/-! ### Linear-space callbacks across the scheduler stack -/

/-- Linear-space computability certificates for a deterministic `QueryMachine`. -/
private structure QueryMachinePartsInSpace {σ : Type}
    (M : QueryMachine σ) (enc : σ ↪ List Bool) : Prop where
  query : ComputableInSpaceWithOutput M.query enc encNat (fun s => (enc s).length)
  next : ComputableInSpaceWithOutput M.next (QueryMachine.encStateRead enc) enc
    (fun p => (QueryMachine.encStateRead enc p).length)
  halted : ComputableInSpaceWithOutput M.halted enc encBool (fun s => (enc s).length)

/-- Linear-space computability certificates for a `NondeterministicQueryMachine` with reply map. -/
private structure NondeterministicPartsInSpace {σ ρ : Type}
    (M : NondeterministicQueryMachine σ) (enc : σ ↪ List Bool)
    (reply : σ → ρ) (encReply : ρ ↪ List Bool) : Prop where
  query : ComputableInSpaceWithOutput M.query enc encNat (fun s => (enc s).length)
  next :
    ComputableInSpaceWithOutput M.next (encProd enc NondeterministicQueryMachine.encReadChoice) enc
    (fun p => (encProd enc NondeterministicQueryMachine.encReadChoice p).length)
  halted : ComputableInSpaceWithOutput M.halted enc encBool (fun s => (enc s).length)
  reply : ComputableInSpaceWithOutput reply enc encReply (fun s => (enc s).length)

/-- Linear-space computability certificates for all four observation and transition components
of `unambiguousRadixScheduler ntm`. -/
structure SchedulerPartsInSpace (ntm : MultiTapeNTM k Bool State) : Prop where
  /-- The query-index map runs in linear space in the encoded state. -/
  query :
    ComputableInSpaceWithOutput
      (unambiguousRadixScheduler ntm).query encUnambiguousRadixState encNat
      (fun st => (encUnambiguousRadixState st).length)
  /-- The transition map runs in linear space in the encoded state and read/choice pair. -/
  next :
    ComputableInSpaceWithOutput (unambiguousRadixScheduler ntm).next encUnambiguousRadixStep
      encUnambiguousRadixState (fun p => (encUnambiguousRadixStep p).length)
  /-- The halting predicate runs in linear space in the encoded state. -/
  halted :
    ComputableInSpaceWithOutput
      (unambiguousRadixScheduler ntm).halted encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length)
  /-- The acceptance predicate runs in linear space in the encoded state. -/
  accept :
    ComputableInSpaceWithOutput
      (unambiguousRadixScheduler ntm).accept encUnambiguousRadixState encBool
      (fun st => (encUnambiguousRadixState st).length)

@[local fun_prop]
private theorem modeIsAccept_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {m : α → TargetMode} (hm : ComputableInSpaceWithOutput m enc encTargetMode S) :
    ComputableInSpaceWithOutput (fun a => m a == .accept) enc encBool S :=
  hm.of_enc_eq fun a => by cases m a <;> rfl

private theorem modeLayeredEdgeQuery_inSpace (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpaceWithOutput (modeLayeredEdgeQuery ntm) encModeLayeredQuery encBool
      (fun q => (encModeLayeredQuery q).length) := by
  let S (q : ModeLayeredQuery) := (encModeLayeredQuery q).length
  have hB : ComputableInSpaceWithOutput ModeLayeredQuery.radix encModeLayeredQuery encNat S :=
    by space
  have hn : ComputableInSpaceWithOutput ModeLayeredQuery.inputLength encModeLayeredQuery encNat S :=
    by space
  have hu : ComputableInSpaceWithOutput ModeLayeredQuery.fromLabel encModeLayeredQuery encNat S :=
    by space
  have hv : ComputableInSpaceWithOutput ModeLayeredQuery.toLabel encModeLayeredQuery encNat S :=
    by space
  have hs :
    ComputableInSpaceWithOutput ModeLayeredQuery.symbol encModeLayeredQuery (encOption encBool) S :=
    by space
  have := vertexBound_budget (k := k) hB
  have := edgeWithSymbol_budget ntm hB hn hu hv hs
  have hb := bad_budget (k := k) (State := State) hB hn hu
  have ho := overflow_budget ntm hB hn hu hs
  have : ComputableInSpaceWithOutput (fun q : ModeLayeredQuery =>
        match q.mode with
        | .overflow => overflow ntm q.radix q.inputLength q.fromLabel q.symbol
        | .accept => bad (k := k) (State := State) q.radix q.inputLength q.fromLabel)
      encModeLayeredQuery encBool S :=
    (budget_ite (modeIsAccept_budget (m := ModeLayeredQuery.mode) (by space)) hb ho).of_enc_eq
      fun q => by cases q.mode <;> rfl
  space [modeLayeredEdgeQuery]

private theorem modeLayeredCallback_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachinePartsInSpace (modeLayeredCallback ntm mode) STCON.encLayeredCallback := by
  have := STCON.layeredQueryIndex_inSpace (k := k)
  have := modeLayeredEdgeQuery_inSpace ntm
  exact ⟨by space [modeLayeredCallback], by space [modeLayeredCallback],
    by space [modeLayeredCallback]⟩

private theorem modeWeightedSubdivisionCallback_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    QueryMachinePartsInSpace (modeWeightedSubdivisionCallback ntm mode)
      STCON.encJustesenSubdivisionState := by
  let : Inhabited STCON.JustesenSubdivisionContext := ⟨dummySubdivisionContext⟩
  let enc := STCON.encJustesenSubdivisionContext
  obtain ⟨hq, hn, hh⟩ := modeLayeredCallback_parts_inSpace ntm mode
  have hsize : modeSubdivisionSeedWidth ≼ fun ctx => (enc ctx).length := .of_le fun ctx => by
    rw [modeSubdivisionSeedWidth, ← length_encNat_eq_size]
    exact (Nat.sub_le _ _).trans ((encSeedSearchSize_seedLimit_length_le _).trans
      ((STCON.encSeedSearchParameters_search_length_le _).trans
        (STCON.encJustesenSubdivisionContext_parameters_length_le ctx)))
  let encCtxIdx := encProd enc encNat
  have hctxIdx : ComputableInSpaceWithOutput
      (fun p : STCON.JustesenSubdivisionContext × ℕ => (p.1.field, p.2))
      encCtxIdx (encProd encFieldContext encNat) (fun p => (encCtxIdx p).length) := by space
  have hbit := budget_comp_linear fieldContext_indexedBit_inSpace
    (budget_prod (budget_comp_linear hctxIdx (fst encCtxIdx encNat)) (snd encCtxIdx encNat))
  obtain ⟨hq', hn', hh', -⟩ := QueryMachine.Subdivision.callback_parts_inSpace enc
    STCON.encLayeredCallback (modeLayeredCallback ntm mode)
    (STCON.subdivisionLayeredCall (fun ctx => ctx.parameters.graph))
    (sourceWeight (fun ctx => ctx.parameters.graph.width)
      STCON.JustesenSubdivisionContext.rank
      modeSubdivisionSeedWidth modeSubdivisionCodeBit)
    (Sum.elim (fun _ => false) id)
    (STCON.subdivisionLayeredCall_inSpace enc _ (by space))
    (sourceWeight_inSpace enc _ _ modeSubdivisionSeedWidth modeSubdivisionCodeBit
      (by space) (by space) (by space [modeSubdivisionSeedWidth]) hsize hbit) (by space) hq hn hh
  exact ⟨hq', hn', hh'⟩

private theorem modeWeightedSubdivisionChoice_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicPartsInSpace (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
      (encOption STCON.encJustesenSubdivisionState)
      (fun s => s.map callbackVerdict) (encOption encBool) := by
  obtain ⟨hq, hn, hh⟩ := modeWeightedSubdivisionCallback_parts_inSpace ntm mode
  obtain ⟨hq', hn', hh'⟩ := QueryMachine.withRejectingChoice_parts_inSpace _ _ hq hn hh
  have := callbackVerdict_inSpace STCON.encJustesenSubdivisionContext STCON.encLayeredCallback
  exact ⟨hq', hn', hh', by space [Option.map]⟩

private theorem modeSourceMembershipMachine_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicPartsInSpace (modeSourceMembershipMachine ntm mode)
      (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
        STCON.encJustesenSubdivisionState)
      MembershipTally.retainedReply (encOption encBool) := by
  let edge := modeWeightedSubdivisionCallback ntm mode
  let start := fun ctx u v => STCON.justesenSubdivisionEdgeStart (ctx, u, v)
  obtain ⟨hq, hn, hh⟩ := modeWeightedSubdivisionCallback_parts_inSpace ntm mode
  exact ⟨MembershipTally.retainedMachine_query_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _ hq,
    MembershipTally.retainedMachine_next_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _ STCON.justesenSubdivisionEdgeStart_inSpace
      hn hh (callbackVerdict_inSpace _ _),
    MembershipTally.retainedMachine_halted_inSpace edge start callbackVerdict 3
      dummyWalkInitial dummySubdivisionContext STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState _,
    MembershipTally.retainedReply_inSpace STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState⟩

private theorem modeRoundCallback_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicPartsInSpace (modeRoundCallback ntm mode)
      STCON.encJustesenRoundCallbackState STCON.justesenRoundCallbackReply (encOption encBool) := by
  obtain ⟨heq, hen, heh, her⟩ := modeWeightedSubdivisionChoice_parts_inSpace ntm mode
  obtain ⟨hmq, hmn, hmh, hmr⟩ := modeSourceMembershipMachine_parts_inSpace ntm mode
  have hnext := NondeterministicQueryMachine.dispatch_next_inSpace
    (modeWeightedSubdivisionCallback ntm mode).withRejectingChoice
    (modeSourceMembershipMachine ntm mode) _ _ hen hmn
  exact ⟨sumElim heq hmq, hnext, sumElim heh hmh, sumElim her hmr⟩

private theorem modeRetainedSourceRound_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (r : SourceRoundLoop.Registers STCON.JustesenSourceContext) :
    NondeterministicPartsInSpace (modeRetainedSourceRound ntm mode r)
      STCON.encJustesenRetainedSourceRoundState
      STCON.justesenRetainedSourceRoundReply (encOption encRoundUpdate) := by
  let C := STCON.encJustesenRoundCallbackState
  let N := modeRoundCallback ntm mode
  let ctx := SourceRoundLoop.roundContext STCON.JustesenSourceContext.size
    STCON.JustesenSourceContext.sourceID r
  let start := STCON.justesenRoundCallbackStart r.context.adjacency
  obtain ⟨hq, hn, hh, hf⟩ := modeRoundCallback_parts_inSpace ntm mode
  have hsnd := snd STCON.encJustesenSourceContext (SourceRound.encMachineState _ C)
  have := SourceRound.answer_inSpace C
  have hentry := budget_comp_linear STCON.justesenRoundCallbackStart_inSpace
    (budget_prod (STCON.encJustesenSourceContext_adjacency_budget (fst _ _)) (snd _ _))
  exact ⟨(budget_comp_linear
      (SourceRound.machine_query_inSpace C ctx N start STCON.justesenRoundCallbackReply hq)
      hsnd).of_enc_eq fun _ => rfl,
    SourceRoundLoop.retainedRound_next_inSpace STCON.JustesenSourceContext.size
      STCON.JustesenSourceContext.sourceID N (fun x => STCON.justesenRoundCallbackStart x.adjacency)
      STCON.justesenRoundCallbackReply r STCON.encJustesenSourceContext C hentry hf hh hn,
    (budget_comp_linear
      (SourceRound.machine_halted_inSpace C ctx N start STCON.justesenRoundCallbackReply)
      hsnd).of_enc_eq fun _ => rfl,
    by space [STCON.justesenRetainedSourceRoundReply]⟩

private theorem modeSourceLoop_parts_inSpace
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) :
    NondeterministicPartsInSpace (modeSeedSchedulerScan ntm mode)
      STCON.encJustesenSourceLoopState
      SourceRoundLoop.reply (encOption SourceRoundLoop.encVerdict) := by
  let initial := SourceRoundLoop.start dummySourceContext 0
  obtain ⟨hrq, hrn, hrh, hrr⟩ := modeRetainedSourceRound_parts_inSpace ntm mode initial
  obtain ⟨hq, hn, hh, hr⟩ := modeSourceMembershipMachine_parts_inSpace ntm mode
  obtain ⟨hqL, hnL, hhL, hrL⟩ := SourceRoundLoop.parts_inSpace STCON.encJustesenSourceContext
    STCON.encJustesenRetainedSourceRoundState
    (MembershipTally.encRetainedState STCON.encJustesenSubdivisionContext
      STCON.encJustesenSubdivisionState)
    initial (modeRetainedSourceRound ntm mode initial)
    STCON.justesenRetainedSourceRoundEntry STCON.justesenRetainedSourceRoundReply
    (modeSourceMembershipMachine ntm mode) STCON.justesenSourceMembershipStart
    MembershipTally.retainedReply STCON.justesenRetainedSourceRoundEntry_inSpace
    STCON.justesenSourceMembershipStart_inSpace hrr hr hrq hq hrh hh hrn hn
  exact ⟨hqL, hnL, hhL, hrL⟩

private theorem radixSetupOfParameters_inSpace :
    ComputableInSpaceWithOutput radixSetupOfParameters STCON.encSeedSearchParameters
      STCON.encSeedSearchSetup (fun p => (STCON.encSeedSearchParameters p).length) := by
  have := budget_comp_linear radixEndpointIDs_inSpace (by space : ComputableInSpaceWithOutput
    (fun p : STCON.SeedSearchParameters => (p.graph, p.search.subdivision.chainBound))
    STCON.encSeedSearchParameters (encProd STCON.encLayeredParameters encNat)
    fun p => (STCON.encSeedSearchParameters p).length)
  space [radixSetupOfParameters]

private theorem enterRadixRound_budget {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (ntm : MultiTapeNTM k Bool State) {n B : α → ℕ} (mode : TargetMode)
    (hn : ComputableInSpaceWithOutput n enc encNat S)
      (hB : ComputableInSpaceWithOutput B enc encNat S) :
    ComputableInSpaceWithOutput (fun a => enterRadixRound ntm (n a) (B a) mode)
      enc encUnambiguousRadixState S := by
  have hN := vertexBound_budget (k := k) hB
  have hW := budget_natSucc hN
  have hlp := STCON.encLayeredParameters_mk_budget hn hB hW (startID_budget ntm hB)
  have hsetup := budget_comp_linear radixSetupOfParameters_inSpace
    (budget_comp_linear STCON.seedSearchParameters_inSpace hlp)
  have hfield := budget_comp_linear fieldContext_inSpace (budget_prod hW hN)
  have hloopStart := STCON.justesenSourceLoopEntryOfRequest_budget
    (fst STCON.encSeedScanRequest encFieldContext)
    (snd STCON.encSeedScanRequest encFieldContext)
  have := STCON.SeedSchedulerMachine.init_withContext_budget encFieldContext
    STCON.encJustesenSourceLoopState (modeSeedSchedulerScan ntm mode)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hsetup hfield
  space [enterRadixRound, modeSeedSchedulerFor, radixFieldContext, radixSeedSearchSetup,
    radixLayeredParameters]

private theorem unambiguousRadixScheduler_query_inSpace
    (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpaceWithOutput
      (unambiguousRadixScheduler ntm).query encUnambiguousRadixState encNat
      (fun st => (encUnambiguousRadixState st).length) := by
  obtain ⟨hqOv, _, _, _⟩ := modeSourceLoop_parts_inSpace ntm .overflow
  obtain ⟨hqAc, _, _, _⟩ := modeSourceLoop_parts_inSpace ntm .accept
  obtain ⟨hschedQOv, _, _, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .overflow)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqOv
  obtain ⟨hschedQAc, _, _, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .accept)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqAc
  have hmodeQ (st : UnambiguousRadixState) :
      (match st.mode with
        | .overflow => (modeSeedSchedulerFor ntm .overflow dummySetup st.field).query st.scheduler
        | .accept => (modeSeedSchedulerFor ntm .accept dummySetup st.field).query st.scheduler) =
      if st.mode == .accept then
        (modeSeedSchedulerFor ntm .accept dummySetup ⟨0, 0, []⟩).query st.scheduler
      else (modeSeedSchedulerFor ntm .overflow dummySetup ⟨0, 0, []⟩).query st.scheduler := by
    cases st.mode <;>
      exact congrFun (STCON.SeedSchedulerMachine.observations_eq dummySetup dummySetup
        (modeSeedSchedulerScan ntm _)
        (fun r => STCON.justesenSourceLoopEntryOfRequest r st.field)
        (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩)
        SourceRoundLoop.reply).1 st.scheduler
  simp only [unambiguousRadixScheduler, hmodeQ]
  space [modeSeedSchedulerFor]

attribute [local fun_prop] STCON.SeedSchedulerMachine.encAnswer_reachable_budget in
private theorem unambiguousRadixScheduler_next_inSpace
    (ntm : MultiTapeNTM k Bool State) :
    ComputableInSpaceWithOutput (unambiguousRadixScheduler ntm).next encUnambiguousRadixStep
      encUnambiguousRadixState (fun p => (encUnambiguousRadixStep p).length) := by
  let encStep := encUnambiguousRadixStep
  -- Inner seed-scheduler observation and transition certificates for both sink modes.
  have hloopStart := STCON.justesenSourceLoopEntryOfRequest_budget
    (fst STCON.encSeedScanRequest encFieldContext)
    (snd STCON.encSeedScanRequest encFieldContext)
  obtain ⟨hqOv, hnOv, hhOv, hrOv⟩ := modeSourceLoop_parts_inSpace ntm .overflow
  obtain ⟨_, hnAc, hhAc, hrAc⟩ := modeSourceLoop_parts_inSpace ntm .accept
  obtain ⟨_, hschedHOv, hschedReply, _⟩ :=
    STCON.SeedSchedulerMachine.observations_inSpace STCON.encJustesenSourceLoopState
      dummySetup (modeSeedSchedulerScan ntm .overflow)
      (fun r => STCON.justesenSourceLoopEntryOfRequest r ⟨0, 0, []⟩) SourceRoundLoop.reply hqOv
  -- Extract the joined inner reply and reachable bit, and certify all three round-entry branches.
  have hjoin : ComputableInSpaceWithOutput
      (fun p : UnambiguousRadixState × Option Bool × Bool =>
        (STCON.SeedSchedulerMachine.reply p.1.scheduler).join)
      encStep (encOption STCON.SeedSchedulerMachine.encAnswer) (fun p => (encStep p).length) := by
    space [Option.join, Option.bind]
  have : ComputableInSpaceWithOutput
      (fun p : UnambiguousRadixState × Option Bool × Bool =>
        (STCON.SeedSchedulerMachine.reply p.1.scheduler).join.elim false (·.reachable))
      encStep encBool (fun p => (encStep p).length) := by space
  have := enterRadixRound_budget (enc := encStep) (S := fun p => (encStep p).length) ntm .overflow
    (n := fun p => p.1.inputLength) (B := fun p => startRadix State p.1.inputLength)
    (by space) (by space [startRadix])
  have := enterRadixRound_budget (enc := encStep) (S := fun p => (encStep p).length) ntm .overflow
    (n := fun p => p.1.inputLength) (B := fun p => 4 * p.1.radix) (by space) (by space)
  have := enterRadixRound_budget (enc := encStep) (S := fun p => (encStep p).length) ntm .accept
    (n := fun p => p.1.inputLength) (B := fun p => p.1.radix) (by space) (by space)
  -- Wire the live inner-step transitions for both modes into a flat `if`-chain for `space`.
  have hctx : ComputableInSpaceWithOutput
      (fun p : UnambiguousRadixState × Option Bool × Bool => (p.1.scheduler, p.1.field, p.2))
      encStep (encProd (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState)
        (encProd encFieldContext NondeterministicQueryMachine.encReadChoice))
      (fun p => (encStep p).length) := by space
  have hnextOv := budget_comp_linear (STCON.SeedSchedulerMachine.next_withContext_inSpace
    encFieldContext STCON.encJustesenSourceLoopState dummySetup
    (modeSeedSchedulerScan ntm .overflow)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hhOv hrOv hnOv) hctx
  have hnextAc := budget_comp_linear (STCON.SeedSchedulerMachine.next_withContext_inSpace
    encFieldContext STCON.encJustesenSourceLoopState dummySetup (modeSeedSchedulerScan ntm .accept)
    (fun p => STCON.justesenSourceLoopEntryOfRequest p.fst p.snd) SourceRoundLoop.reply
    hloopStart hhAc hrAc hnAc) hctx
  dsimp only at hnextOv hnextAc
  have hhEq (st : UnambiguousRadixState) :
      (modeSeedSchedulerFor ntm st.mode dummySetup st.field).halted st.scheduler =
        (modeSeedSchedulerFor ntm .overflow dummySetup ⟨0, 0, []⟩).halted st.scheduler := by
    simp only [modeSeedSchedulerFor, STCON.SeedSchedulerMachine.machine_halted]
  have hmodeNext (st : UnambiguousRadixState) (rc : Option Bool × Bool) :
      (modeSeedSchedulerFor ntm st.mode dummySetup st.field).next (st.scheduler, rc) =
        if st.mode == .accept then
          (modeSeedSchedulerFor ntm .accept dummySetup st.field).next (st.scheduler, rc)
        else (modeSeedSchedulerFor ntm .overflow dummySetup st.field).next (st.scheduler, rc) := by
    cases st.mode <;> rfl
  have hmatch (o : Option STCON.SeedSchedulerMachine.Answer) (m : TargetMode)
      (a b c d : UnambiguousRadixState) :
      (match o with
        | none => a
        | some ans => match m with
          | .overflow => if ans.reachable then b else c
          | .accept => if ans.reachable then d else a) =
      if o.isSome then
        if m == .accept then (if o.elim false (·.reachable) then d else a)
        else (if o.elim false (·.reachable) then b else c)
      else a := by
    cases o <;> cases m <;> rfl
  simp only [unambiguousRadixScheduler, hhEq, hmodeNext, hmatch]
  space [modeSeedSchedulerFor]

/-- All four observation and transition maps of `unambiguousRadixScheduler ntm` run in linear
space in the encoded state. -/
theorem unambiguousRadixScheduler_parts_inSpace (ntm : MultiTapeNTM k Bool State) :
    SchedulerPartsInSpace ntm :=
  ⟨unambiguousRadixScheduler_query_inSpace ntm,
    unambiguousRadixScheduler_next_inSpace ntm,
    by space [unambiguousRadixScheduler],
    by space [unambiguousRadixScheduler]⟩

end ModeStack

end Cslib.Complexity.UnambiguousRadix

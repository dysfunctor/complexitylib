/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Randomized

/-!
# Standalone multi-address-space and three-address-space data-structure contracts

This module defines a CPU-independent relational specification for persistent-state
address-space-based word RAM data structures (`Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec`)
indexed by disjoint persistent `state`, read-only `input`, and writable `output` address space banks
(`Cslib.WordRAM.AddressSpace.DSPort`). Deterministic single-operation realization
(`Cslib.WordRAM.AddressSpace.DataStructureImpl`), uniform realization with input admissibility
(`Cslib.WordRAM.AddressSpace.UniformDataStructureSolves`), and randomized realization
(`Cslib.WordRAM.AddressSpace.RandDataStructureImpl`) delegate directly to
`Cslib.WordRAM.AddressSpace.Program.SolvesAt`, `Cslib.WordRAM.AddressSpace.UniformSolves`, and
`Cslib.WordRAM.AddressSpace.Program.SolvesRandAt` via
`Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec.toProblemSpec`.

All multi-address-space definitions and theorems (both deterministic and randomized) are
universe-polymorphic over `ι_s ι_i ι_o : Type*`.

The primary ergonomic surface is the zero-overhead three-address-space specialization
(`Cslib.WordRAM.AddressSpace.ThreeAddressSpacePort`,
`Cslib.WordRAM.AddressSpace.ThreeAddressSpaceSig`,
`Cslib.WordRAM.AddressSpace.threeAddressSpaceStore`, and
`Cslib.WordRAM.AddressSpace.threeAddressSpaceSpec`), defined directly as `DSPort Unit Unit Unit` so
every multi-address-space lemma applies without conversion.

This module is original infrastructure and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.DSPort`, `Cslib.WordRAM.AddressSpace.dsSig`: disjoint persistent
  state, read-only input, and writable output port indices and capability signature.
* `Cslib.WordRAM.AddressSpace.packDSStore`, `Cslib.WordRAM.AddressSpace.dsState`,
  `Cslib.WordRAM.AddressSpace.dsInput`, `Cslib.WordRAM.AddressSpace.dsOutput`: store assembly and
  bank projections for `DSPort`.
* `Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec`,
  `Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec.toProblemSpec`: CPU-independent
  persistent-state data-structure specification and translation into `ProblemSpec`.
* `Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec.CallsValid`,
  `Cslib.WordRAM.AddressSpace.MultiAddressSpaceDSSpec.TracePost`,
  `Cslib.WordRAM.AddressSpace.RunSeq`: sequential operation admissibility, relational trace
  postcondition, and chained deterministic execution across a finite list of calls.
* `Cslib.WordRAM.AddressSpace.DataStructureImpl`,
  `Cslib.WordRAM.AddressSpace.UniformDataStructureSolves`: fixed-width and uniform deterministic
  data-structure realizations reusing `Program.SolvesAt` and `UniformSolves`.
* `Cslib.WordRAM.AddressSpace.RandDataStructureImpl`: randomized data-structure realization reusing
  `Program.SolvesRandAt`.
* `Cslib.WordRAM.AddressSpace.DataStructureImpl.weakenState`,
  `Cslib.WordRAM.AddressSpace.RandDataStructureImpl.weakenState`,
  `Cslib.WordRAM.AddressSpace.DataStructureImpl.toRand`: zero-copy state-capability transports and
  embedding of deterministic implementations into randomized ones.
* `Cslib.WordRAM.AddressSpace.ThreeAddressSpacePort`,
  `Cslib.WordRAM.AddressSpace.ThreeAddressSpaceSig`,
  `Cslib.WordRAM.AddressSpace.threeAddressSpaceStore`,
  `Cslib.WordRAM.AddressSpace.threeAddressSpaceSpec`: zero-conversion three-address-space wrapper
  supporting static read-only, fixed mutable, and resizable mutable state address spaces.

## Main results

* `Cslib.WordRAM.AddressSpace.RunSeq.mono`: postcondition and step-budget monotonicity for chained
  deterministic execution.
* `Cslib.WordRAM.AddressSpace.DataStructureImpl.runSeq`: multi-operation soundness showing any
  finite valid call sequence starting from a bounded state satisfying `impl.inv` preserves `inv` and
  `AddressSpaceStore.Bounded` and satisfies `TracePost`.
* `Cslib.WordRAM.AddressSpace.UniformDataStructureSolves.weakenState`: zero-copy transport of
  uniform deterministic implementations along pointwise state-address-space capability weakening
  `≤`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.AddressSpace

/-! ## Multi-address-space persistent-state specifications -/

section Poly

variable {ι_s ι_i ι_o : Type*} {σ_s σ_s₁ σ_s₂ : AddressSpaceSig ι_s} {σ_o : ι_o → ResizeMode}
variable {B : Basis} {r w : ℕ}

/-- Port index partitioning a data-structure address space store into persistent `state`, read-only
`input`, and writable `output` address space banks. -/
inductive DSPort (ι_s ι_i ι_o : Type*) where
  /-- Persistent state address space index. -/
  | state (t : ι_s)
  /-- Read-only per-operation input address space index. -/
  | input (t : ι_i)
  /-- Writable per-operation output address space index. -/
  | output (t : ι_o)
  deriving DecidableEq

/-- Address space capability signature assigning `σ_s` to state ports, `.readOnly` to input ports,
and `.readWrite (σ_o t)` to output ports. -/
@[expose] def dsSig (σ_s : AddressSpaceSig ι_s) (ι_i : Type*) (σ_o : ι_o → ResizeMode) :
    AddressSpaceSig (DSPort ι_s ι_i ι_o)
  | .state t => σ_s t
  | .input _ => .readOnly
  | .output t => .readWrite (σ_o t)

/-- Combine separate state, input, and output address space stores into a single `DSPort` address
space store. -/
@[expose] def packDSStore (st : AddressSpaceStore ι_s) (inp : AddressSpaceStore ι_i)
    (out : AddressSpaceStore ι_o) :
    AddressSpaceStore (DSPort ι_s ι_i ι_o)
  | .state t => st t
  | .input t => inp t
  | .output t => out t

/-- Project the persistent state bank from a `DSPort` address space store. -/
@[expose] def dsState (s : AddressSpaceStore (DSPort ι_s ι_i ι_o)) : AddressSpaceStore ι_s :=
  fun t => s (.state t)

/-- Project the per-operation input bank from a `DSPort` address space store. -/
@[expose] def dsInput (s : AddressSpaceStore (DSPort ι_s ι_i ι_o)) : AddressSpaceStore ι_i :=
  fun t => s (.input t)

/-- Project the per-operation output bank from a `DSPort` address space store. -/
@[expose] def dsOutput (s : AddressSpaceStore (DSPort ι_s ι_i ι_o)) : AddressSpaceStore ι_o :=
  fun t => s (.output t)

/-- Reading the state bank of a packed store recovers the original state bank. -/
@[simp] theorem dsState_packDSStore (st : AddressSpaceStore ι_s) (inp : AddressSpaceStore ι_i)
    (out : AddressSpaceStore ι_o) : dsState (packDSStore st inp out) = st := rfl

/-- Reading the input bank of a packed store recovers the original input bank. -/
@[simp] theorem dsInput_packDSStore (st : AddressSpaceStore ι_s) (inp : AddressSpaceStore ι_i)
    (out : AddressSpaceStore ι_o) : dsInput (packDSStore st inp out) = inp := rfl

/-- Reading the output bank of a packed store recovers the original output bank. -/
@[simp] theorem dsOutput_packDSStore (st : AddressSpaceStore ι_s) (inp : AddressSpaceStore ι_i)
    (out : AddressSpaceStore ι_o) : dsOutput (packDSStore st inp out) = out := rfl

/-- A packed `DSPort` store is bounded iff each of its three address space banks is bounded. -/
@[simp] theorem packDSStore_bounded_iff {st : AddressSpaceStore ι_s} {inp : AddressSpaceStore ι_i}
    {out : AddressSpaceStore ι_o} :
    (packDSStore st inp out).Bounded ↔ st.Bounded ∧ inp.Bounded ∧ out.Bounded := by
  refine ⟨fun h => ⟨fun t => h (.state t), fun t => h (.input t), fun t => h (.output t)⟩,
    fun ⟨hs, hi, ho⟩ p => ?_⟩
  cases p with
  | state t => exact hs t
  | input t => exact hi t
  | output t => exact ho t

/-- Lift a pointwise capability inclusion on persistent state address spaces to `dsSig`. -/
theorem dsSig_le_of_state (ι_i : Type*) (σ_o : ι_o → ResizeMode) (hσ : σ_s₁ ≤ σ_s₂) :
    dsSig σ_s₁ ι_i σ_o ≤ dsSig σ_s₂ ι_i σ_o
  | .state t => hσ t
  | .input _ => le_rfl
  | .output _ => le_rfl

/-- CPU-independent relational specification for a multi-address-space persistent-state data
structure with state signature `σ_s`, read-only input bank `ι_i`, and writable output resize
policies `σ_o`. -/
structure MultiAddressSpaceDSSpec {ι_s ι_o : Type*} (σ_s : AddressSpaceSig ι_s) (ι_i : Type*)
    (σ_o : ι_o → ResizeMode) where
  /-- Predicate characterizing valid initial persistent state stores. -/
  initPre : AddressSpaceStore ι_s → Prop
  /-- Precondition for executing one operation on `(state, input, output)`. -/
  opPre : AddressSpaceStore ι_s → AddressSpaceStore ι_i → AddressSpaceStore ι_o → Prop
  /-- Postcondition relating `(state, input, output)` before a call to `(state', output')` after. -/
  opPost : AddressSpaceStore ι_s → AddressSpaceStore ι_i → AddressSpaceStore ι_o →
    AddressSpaceStore ι_s → AddressSpaceStore ι_o → Prop

namespace MultiAddressSpaceDSSpec

/-- Convert `spec` augmented by a preserved state representation invariant `inv` into a single-call
`ProblemSpec` over `dsSig σ_s ι_i σ_o`. -/
@[expose] def toProblemSpec (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o)
    (inv : AddressSpaceStore ι_s → Prop) : ProblemSpec (dsSig σ_s ι_i σ_o) where
  pre s := inv (dsState s) ∧ spec.opPre (dsState s) (dsInput s) (dsOutput s)
  post s fin :=
    inv (dsState fin) ∧
      spec.opPost (dsState s) (dsInput s) (dsOutput s) (dsState fin) (dsOutput fin)

/-- Admissibility of a finite sequence of `(input, output)` buffers starting from state `st` under
invariant `inv`, branching universally over every reachable post-state and output satisfying `inv`,
`AddressSpaceStore.Bounded`, and `spec.opPost`. -/
@[expose] def CallsValid (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o)
    (inv : AddressSpaceStore ι_s → Prop) :
    AddressSpaceStore ι_s → List (AddressSpaceStore ι_i × AddressSpaceStore ι_o) → Prop
  | _, [] => True
  | st, (inp, out) :: rest =>
    inp.Bounded ∧ out.Bounded ∧ spec.opPre st inp out ∧
      ∀ st' out', inv st' → st'.Bounded → out'.Bounded → spec.opPost st inp out st' out' →
        spec.CallsValid inv st' rest

/-- Relational postcondition witnessing a chain of `spec.opPost` steps mapping `st` across `calls`
to final state `stFin` and collected output banks `outs`. -/
@[expose] def TracePost (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o) :
    AddressSpaceStore ι_s → List (AddressSpaceStore ι_i × AddressSpaceStore ι_o) →
      AddressSpaceStore ι_s → List (AddressSpaceStore ι_o) → Prop
  | st, [], stFin, outs => stFin = st ∧ outs = []
  | st, (inp, out) :: rest, stFin, out' :: outs =>
    ∃ st', spec.opPost st inp out st' out' ∧ spec.TracePost st' rest stFin outs
  | _, _ :: _, _, [] => False

end MultiAddressSpaceDSSpec

/-! ## Deterministic implementations and multi-operation execution -/

/-- Chained deterministic execution of `p` across a finite sequence of per-operation
`(input, output)` banks starting from persistent state `st`, charging
`time (packDSStore st inp out)` steps per call and threading only the persistent state bank forward.
-/
@[expose] def RunSeq [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (w : ℕ) (p : Program (dsSig σ_s ι_i σ_o) B r)
    (time : AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℕ) :
    AddressSpaceStore ι_s → List (AddressSpaceStore ι_i × AddressSpaceStore ι_o) →
      (AddressSpaceStore ι_s → List (AddressSpaceStore ι_o) → Prop) → Prop
  | st, [], post => post st []
  | st, (inp, out) :: rest, post =>
    Halts w p (.init (packDSStore st inp out))
      (fun fin => RunSeq w p time (dsState fin) rest
        fun stFin outs => post stFin (dsOutput fin :: outs))
      (time (packDSStore st inp out))

/-- Weaken the postcondition and per-call step budget of a `RunSeq` derivation. -/
theorem RunSeq.mono [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {p : Program (dsSig σ_s ι_i σ_o) B r} {time₁ time₂ : AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℕ}
    {st : AddressSpaceStore ι_s} {calls : List (AddressSpaceStore ι_i × AddressSpaceStore ι_o)}
    {post₁ post₂ : AddressSpaceStore ι_s → List (AddressSpaceStore ι_o) → Prop}
    (h : RunSeq w p time₁ st calls post₁)
    (hpost : ∀ stFin outs, post₁ stFin outs → post₂ stFin outs)
    (htime : ∀ s, time₁ s ≤ time₂ s) :
    RunSeq w p time₂ st calls post₂ := by
  induction calls generalizing st post₁ post₂ with
  | nil => exact hpost _ _ h
  | cons call rest ih =>
    obtain ⟨inp, out⟩ := call
    exact HaltsPeak.mono h
      (fun fin _ hnext => ih hnext fun _ _ hp => hpost _ _ hp) (htime _)

/-- Deterministic fixed-width implementation of `spec`, storing a preserved state representation
invariant `inv` and delegating operation correctness to `Program.SolvesAt`. -/
structure DataStructureImpl [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (σ_s : AddressSpaceSig ι_s) (σ_o : ι_o → ResizeMode) (B : Basis) (r w : ℕ)
    (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o) where
  /-- Representation invariant on the persistent state bank. -/
  inv : AddressSpaceStore ι_s → Prop
  /-- Every bounded initial state admitted by `spec.initPre` satisfies `inv`. -/
  init_inv : ∀ st, st.Bounded → spec.initPre st → inv st
  /-- Program realizing each operation call from zeroed registers. -/
  opProg : Program (dsSig σ_s ι_i σ_o) B r
  /-- Per-operation step budget. -/
  opTime : AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℕ
  /-- Single-operation soundness established through `Program.SolvesAt`. -/
  op_sound : opProg.SolvesAt w (spec.toProblemSpec inv) opTime

/-- Execute any finite valid call sequence starting from a bounded persistent state satisfying
`impl.inv`, preserving both `impl.inv` and `AddressSpaceStore.Bounded` across every step and
realizing `spec.TracePost`. Pass `impl.init_inv st hb hinit` when starting from an initial state
meeting `spec.initPre`. -/
theorem DataStructureImpl.runSeq [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o}
    (impl : DataStructureImpl σ_s σ_o B r w spec)
    {st : AddressSpaceStore ι_s} (hb : st.Bounded) (hinv : impl.inv st)
    (calls : List (AddressSpaceStore ι_i × AddressSpaceStore ι_o))
    (hcalls : spec.CallsValid impl.inv st calls) :
    RunSeq w impl.opProg impl.opTime st calls
      (fun stFin outs => impl.inv stFin ∧ stFin.Bounded ∧ spec.TracePost st calls stFin outs) := by
  induction calls generalizing st with
  | nil => exact ⟨hinv, hb, rfl, rfl⟩
  | cons call rest ih =>
    obtain ⟨inp, out⟩ := call
    obtain ⟨hbi, hbo, hpre, hrest⟩ := hcalls
    have hpack : (packDSStore st inp out).Bounded := packDSStore_bounded_iff.mpr ⟨hb, hbi, hbo⟩
    have hstep := (impl.op_sound (packDSStore st inp out) hpack ⟨hinv, hpre⟩).bounded hpack
    refine hstep.mono (fun fin _ ⟨⟨hinv', hpost⟩, hbfin⟩ => ?_) le_rfl
    have hbst' : (dsState fin).Bounded := fun t => hbfin (.state t)
    have hbout' : (dsOutput fin).Bounded := fun t => hbfin (.output t)
    exact (ih hbst' hinv' (hrest _ _ hinv' hbst' hbout' hpost)).mono
      (fun stFin outs ⟨hi, hbf, htr⟩ => ⟨hi, hbf, dsState fin, hpost, htr⟩) fun _ => le_rfl

/-- Lift a deterministic data-structure implementation along a state-address-space capability
inclusion `hσ` with zero copying and unchanged invariant and time bound. In particular, a read-only
static query runs directly against fixed or resizable mutable state address spaces. -/
@[expose] def DataStructureImpl.weakenState [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiAddressSpaceDSSpec σ_s₁ ι_i σ_o}
    (impl : DataStructureImpl σ_s₁ σ_o B r w spec) (hσ : σ_s₁ ≤ σ_s₂) :
    DataStructureImpl σ_s₂ σ_o B r w ⟨spec.initPre, spec.opPre, spec.opPost⟩ where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg.weaken (dsSig_le_of_state ι_i σ_o hσ)
  opTime := impl.opTime
  op_sound := impl.op_sound.weaken (dsSig_le_of_state ι_i σ_o hσ)

/-- Uniform deterministic realization of `spec` over basis `B` and `r` registers. Existence of an
admissible CPU width for every bounded configuration meeting the invariant and `spec.opPre` is
inherited directly from `UniformSolves`. -/
@[expose] def UniformDataStructureSolves [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (B : Basis) (r : ℕ) (allowed : ℕ → AddressSpaceStore (DSPort ι_s ι_i ι_o) → Prop)
    (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o)
    (time : ℕ → AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℕ) : Prop :=
  ∃ inv : AddressSpaceStore ι_s → Prop,
    (∀ st, st.Bounded → spec.initPre st → inv st) ∧
      UniformSolves B r allowed (spec.toProblemSpec inv) time

/-- Lift a uniform deterministic data-structure solution along a state-address-space capability
inclusion with zero copying and unchanged `allowed` predicate and time bound. -/
theorem UniformDataStructureSolves.weakenState [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {allowed : ℕ → AddressSpaceStore (DSPort ι_s ι_i ι_o) → Prop}
    {spec : MultiAddressSpaceDSSpec σ_s₁ ι_i σ_o}
    {time : ℕ → AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℕ}
    (h : UniformDataStructureSolves B r allowed spec time) (hσ : σ_s₁ ≤ σ_s₂) :
    UniformDataStructureSolves B r allowed
      (⟨spec.initPre, spec.opPre, spec.opPost⟩ : MultiAddressSpaceDSSpec σ_s₂ ι_i σ_o) time :=
  match h with
  | ⟨inv, hinit, hunif⟩ => ⟨inv, hinit, hunif.weaken (dsSig_le_of_state ι_i σ_o hσ)⟩

/-! ## Randomized implementations -/

/-- Randomized fixed-width implementation of `spec`, reusing `Program.SolvesRandAt` directly for
expected running time, almost-sure halting, and support-wide invariant and postcondition
preservation. -/
structure RandDataStructureImpl [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    (σ_s : AddressSpaceSig ι_s) (σ_o : ι_o → ResizeMode) (B : Basis) (r w : ℕ)
    (spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o) where
  /-- Representation invariant preserved on every supported halting state. -/
  inv : AddressSpaceStore ι_s → Prop
  /-- Every bounded initial state admitted by `spec.initPre` satisfies `inv`. -/
  init_inv : ∀ st, st.Bounded → spec.initPre st → inv st
  /-- Program realizing each operation call from zeroed registers. -/
  opProg : Program (dsSig σ_s ι_i σ_o) B r
  /-- Per-operation expected step bound. -/
  opTime : AddressSpaceStore (DSPort ι_s ι_i ι_o) → ℝ≥0∞
  /-- Single-operation soundness established through `Program.SolvesRandAt`. -/
  op_sound : opProg.SolvesRandAt w (spec.toProblemSpec inv) opTime

/-- Embed a deterministic `DataStructureImpl` into `RandDataStructureImpl` with the same program,
invariant, and cast numerical time bound. -/
@[expose] def DataStructureImpl.toRand [DecidableEq ι_s] [DecidableEq ι_i] [DecidableEq ι_o]
    {spec : MultiAddressSpaceDSSpec σ_s ι_i σ_o}
    (impl : DataStructureImpl σ_s σ_o B r w spec) :
    RandDataStructureImpl σ_s σ_o B r w spec where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg
  opTime s := (impl.opTime s : ℝ≥0∞)
  op_sound := impl.op_sound.toSolvesRandAt

/-- Lift a randomized data-structure implementation along a state-address-space capability inclusion
`hσ` with zero copying and unchanged invariant and expected time bound. -/
@[expose] def RandDataStructureImpl.weakenState [DecidableEq ι_s] [DecidableEq ι_i]
    [DecidableEq ι_o] {spec : MultiAddressSpaceDSSpec σ_s₁ ι_i σ_o}
    (impl : RandDataStructureImpl σ_s₁ σ_o B r w spec) (hσ : σ_s₁ ≤ σ_s₂) :
    RandDataStructureImpl σ_s₂ σ_o B r w ⟨spec.initPre, spec.opPre, spec.opPost⟩ where
  inv := impl.inv
  init_inv := impl.init_inv
  opProg := impl.opProg.weaken (dsSig_le_of_state ι_i σ_o hσ)
  opTime := impl.opTime
  op_sound := impl.op_sound.weaken (dsSig_le_of_state ι_i σ_o hσ)

end Poly

/-! ## Three-address-space wrapper -/

/-- Canonical three-address-space port index (`state`, `input`, `output`) defined directly as
`DSPort Unit Unit Unit` so all multi-address-space lemmas apply with zero conversion. -/
abbrev ThreeAddressSpacePort : Type := DSPort Unit Unit Unit

/-- Persistent state address space port of `ThreeAddressSpacePort`. -/
@[match_pattern] abbrev ThreeAddressSpacePort.state : ThreeAddressSpacePort := DSPort.state ()

/-- Read-only input address space port of `ThreeAddressSpacePort`. -/
@[match_pattern] abbrev ThreeAddressSpacePort.input : ThreeAddressSpacePort := DSPort.input ()

/-- Writable output address space port of `ThreeAddressSpacePort`. -/
@[match_pattern] abbrev ThreeAddressSpacePort.output : ThreeAddressSpacePort := DSPort.output ()

/-- Three-address-space signature with persistent state capability `stateMode`, read-only input, and
writable output resize policy `outResize` (defaulting to `.fixed`). -/
abbrev ThreeAddressSpaceSig (stateMode : AddressSpaceMode) (outResize : ResizeMode := .fixed) :
    AddressSpaceSig ThreeAddressSpacePort :=
  dsSig (fun _ => stateMode) Unit (fun _ => outResize)

/-- Assemble an `AddressSpaceStore ThreeAddressSpacePort` from individual `state`, `input`, and
`output` address spaces. -/
@[expose] def threeAddressSpaceStore (state input output : AddressSpace) :
    AddressSpaceStore ThreeAddressSpacePort :=
  packDSStore (fun _ => state) (fun _ => input) (fun _ => output)

/-- Construct a `MultiAddressSpaceDSSpec` over a single `state`, single `input`, and single `output`
`AddressSpace`. -/
@[expose] def threeAddressSpaceSpec (stateMode : AddressSpaceMode)
    (outResize : ResizeMode := .fixed)
    (initPre : AddressSpace → Prop)
    (opPre : AddressSpace → AddressSpace → AddressSpace → Prop)
    (opPost : AddressSpace → AddressSpace → AddressSpace → AddressSpace → AddressSpace → Prop) :
    MultiAddressSpaceDSSpec (fun _ : Unit => stateMode) Unit (fun _ : Unit => outResize) where
  initPre st := initPre (st ())
  opPre st inp out := opPre (st ()) (inp ()) (out ())
  opPost st inp out st' out' := opPost (st ()) (inp ()) (out ()) (st' ()) (out' ())

end Cslib.WordRAM.AddressSpace

end

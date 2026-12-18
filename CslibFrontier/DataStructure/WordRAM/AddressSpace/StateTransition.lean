/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.DataStructure
public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.DataStructure.StateTransition.Amortized
import CslibFrontier.DataStructure.StateTransition.Refinement

/-!
# Deterministic Three-Address-Space Word RAM State-Transition Implementations

This module bridges `Cslib.WordRAM.AddressSpace` (`ThreeAddressSpaceSig (.readWrite resizeMode)`)
to `Cslib.DataStructure.StateTransitionSpec` and `Cslib.DataStructure.Amortized` using a single
definition parameterized by `resizeMode : ResizeMode`, serving both fixed-capacity (`.fixed`) and
resizable (`.full`) data structures without duplicating certificates or sequence theorems.

Unlike single-memory register-ABI bridges, structural separation across the three ports
(`.state`, read-only `.input`, and fixed writable `.output`) removes caller-prefix framing and
persistent-register masks. Each initialization and operation starts from `Data.init` (all `r` CPU
registers cleared to `0`), paired with the persistent `.state` address space, a bounded read-only
`.input` address space, and a fresh zero-filled `.output` address space of width `outWidth`.
Peak-frontier tracking (`threeAddressSpacePeak`) constrains only the `.state` frontier because
`.input` is read-only and `.output` has fixed length.

This module is original infrastructure. The core `CslibFrontier.Computability.WordRAM.AddressSpace`
hierarchy remains independent of `StateTransitionSpec`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.threeAddressSpacePeak`: pointwise peak-frontier bound
  across `.state`, `.input`, and `.output`.
* `Cslib.DataStructure.WordRAM.AddressSpace.zeroAddressSpace`,
  `Cslib.DataStructure.WordRAM.AddressSpace.callStore`: zero-initialized address space constructor
  and per-call packed store builder.
* `Cslib.DataStructure.WordRAM.AddressSpace.DSCode`,
  `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.ReadsWidth`,
  `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.initProg`,
  `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.opProg`,
  `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.toStandard`: unified initialization and
  operation code pair over `ThreeAddressSpaceSig (.readWrite resizeMode)`.
* `Cslib.DataStructure.WordRAM.AddressSpace.PeakFitsOpSeq`: trajectory-relative CPU-width fit guard
  along reachable states of an operation sequence.
* `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.ofFn`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.toStandard`: deterministic
  certificate with resting `spaceBound`, intermediate `peakSpaceBound`, concrete nonnegative
  potential, and zero-overhead basis transport (including `Basis.exact` to `Basis.standard`).
* `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.withPeakFits`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.StepExec`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.toImpl`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.ExecSteps`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.ExecProgramSteps`: unannotated
  minimal-budget execution adapter into `Cslib.DataStructure.StateTransitionImpl` plus flat
  `HaltsPeak` multi-operation execution relations tracking pre-`halt` (`ExecSteps`) and total
  (`ExecProgramSteps`) step budgets.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.threeAddressSpacePeak_mono`,
  `Cslib.DataStructure.WordRAM.AddressSpace.bounded_zeroAddressSpace`,
  `Cslib.DataStructure.WordRAM.AddressSpace.bounded_callStore`: monotonicity and boundedness of
  the call-store helpers.
* `Cslib.DataStructure.WordRAM.AddressSpace.DSCode.not_readsWidth_mapSimulates`: basis simulations
  do not introduce CPU-register-width reads.
* `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.toAmortized`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.steps_amortized`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.seq_amortized`: adaptive-client
  `Cslib.DataStructure.Amortized` certificate over unannotated minimal-budget `StepExec`, and
  trajectory-relative sequence amortization proved directly from `step_exec` to preserve per-step
  `opPeakBound` witnesses in `ExecSteps`.
* `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.ExecSteps.toExecProgramSteps`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.seq_program_amortized`,
  `Cslib.DataStructure.WordRAM.AddressSpace.StateTransitionImpl.not_execProgramSteps_halt`:
  conversion to total-step `ExecProgramSteps` (charging `+ 1` step per trailing `Instr.halt`) and
  rejection of a trivial `[.halt]` operation stub.

## References

* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, Chapter 17.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace

open Cslib.WordRAM Cslib.WordRAM.AddressSpace Cslib.DataStructure

universe u v z

/-! ## Call-store and peak-frontier helpers -/

/-- Pointwise peak-frontier bound across the three data-structure ports, tracking `statePeak` on
`.state` while holding `.input` at `inLen` and `.output` at `outLen`. -/
@[expose] def threeAddressSpacePeak (statePeak inLen outLen : ℕ) : ThreeAddressSpacePort → ℕ
  | .state => statePeak
  | .input => inLen
  | .output => outLen

/-- Enlarging `statePeak` weakens `threeAddressSpacePeak` pointwise. -/
theorem threeAddressSpacePeak_mono {s₁ s₂ inLen outLen : ℕ} (h : s₁ ≤ s₂) :
    ∀ p, threeAddressSpacePeak s₁ inLen outLen p ≤ threeAddressSpacePeak s₂ inLen outLen p
  | .state => h
  | .input => le_rfl
  | .output => le_rfl

/-- Address space of cell bit-width `width` and allocated length `frontier`, with all cells
initialized to `0`. Matches `AddressSpace.empty width` when `frontier = 0`. -/
@[expose] def zeroAddressSpace (width frontier : ℕ) : WordRAM.AddressSpace :=
  ⟨width, frontier, fun _ => 0⟩

/-- Every zero-filled address space satisfies `AddressSpace.Bounded`. -/
theorem bounded_zeroAddressSpace (width frontier : ℕ) :
    (zeroAddressSpace width frontier).Bounded :=
  ⟨fun _ _ => fits_zero width, fun _ _ => rfl⟩

/-- Assemble the three-address-space store for one call from persistent `state`, read-only `input`,
and a fresh zero-filled `.output` address space of cell width `outWidth` and length `outLen`. -/
@[expose] def callStore (state input : WordRAM.AddressSpace) (outWidth outLen : ℕ) :
    AddressSpaceStore ThreeAddressSpacePort :=
  threeAddressSpaceStore state input (zeroAddressSpace outWidth outLen)

/-- Packing bounded `state` and `input` banks with a fresh zero-filled `.output` bank yields a
bounded three-address-space store. -/
theorem bounded_callStore {state input : WordRAM.AddressSpace} {outWidth outLen : ℕ}
    (hs : state.Bounded) (hi : input.Bounded) :
    (callStore state input outWidth outLen).Bounded :=
  packDSStore_bounded_iff.mpr ⟨fun _ => hs, fun _ => hi, fun _ => bounded_zeroAddressSpace _ _⟩

/-! ## Structured three-address-space code bundle -/

/-- Structured initialization and operation code pair over `ThreeAddressSpaceSig (.readWrite
resizeMode)`, basis `B`, and `r` CPU registers. Parameterizing by `resizeMode` covers `.fixed` and
`.full` state address spaces with one type. -/
structure DSCode (resizeMode : ResizeMode) (B : Basis) (r : ℕ) where
  /-- Structured code initializing the persistent `.state` address space from zeroed registers. -/
  initCode : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r
  /-- Structured operation dispatcher invoked from zeroed registers for every operation call. -/
  opCode : Code (ThreeAddressSpaceSig (.readWrite resizeMode)) B r

namespace DSCode

variable {resizeMode : ResizeMode} {B B' : Basis} {r : ℕ}

/-- Whether either `initCode` or `opCode` reads the CPU register width `w` via a basis operation
marked `Basis.ReadsWidth`. As with `Op.ReadsWidth`, `Op.addressSpaceWidth` reads an individual
bank's own `width` rather than `w`, so defaulting `outWidth := w` or setting any bank's `width`
to `w` still permits reading `w` via `Op.addressSpaceWidth` even when `¬P.ReadsWidth`. -/
@[expose] def ReadsWidth (P : DSCode resizeMode B r) : Prop :=
  P.initCode.ReadsWidth ∨ P.opCode.ReadsWidth

/-- Compiled flat initialization program ending with `Instr.halt`. -/
@[expose] def initProg (P : DSCode resizeMode B r) :
    Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r :=
  P.initCode.program

/-- Compiled flat operation program ending with `Instr.halt`. -/
@[expose] def opProg (P : DSCode resizeMode B r) :
    Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r :=
  P.opCode.program

/-- Translate both structured programs along a defined-evaluation basis simulation. -/
@[expose] def mapSimulates (φ : B.Simulates B') (P : DSCode resizeMode B r) :
    DSCode resizeMode B' r where
  initCode := P.initCode.mapSimulates φ
  opCode := P.opCode.mapSimulates φ

/-- Translate an exact-basis `DSCode` pair to `Basis.standard`. -/
abbrev toStandard (P : DSCode resizeMode .exact r) : DSCode resizeMode .standard r :=
  P.mapSimulates .exactStandard

/-- Translating a `DSCode` along a basis simulation does not introduce CPU-width reads. -/
theorem not_readsWidth_mapSimulates (φ : B.Simulates B') {P : DSCode resizeMode B r}
    (h : ¬P.ReadsWidth) : ¬(P.mapSimulates φ).ReadsWidth := by
  rintro (hi | ho)
  exacts [h (Or.inl (Code.readsWidth_of_mapSimulates φ hi)),
    h (Or.inr (Code.readsWidth_of_mapSimulates φ ho))]

end DSCode

/-! ## Trajectory-relative peak-frontier fit predicates -/

/-- Trajectory-relative CPU-width fit predicate along a relational operation sequence `ops` from
`s`, requiring `Fits w (peakSpaceBound s_t o_t)` only at states reachable under `D.step`. -/
@[expose] def PeakFitsOpSeq {D : StateTransitionSpec.{u, v, z}}
    (w : ℕ) (peakSpaceBound : D.State → D.Op → ℕ) (s : D.State) : List D.Op → Prop
  | [] => True
  | o :: ops =>
    Fits w (peakSpaceBound s o) ∧ ∀ s' a, D.step s o s' a → PeakFitsOpSeq w peakSpaceBound s' ops

/-! ## Deterministic `StateTransitionImpl` -/

/-- Deterministic potential-amortized certificate for `P : DSCode
resizeMode B r` realizing `D : StateTransitionSpec` at CPU register width `w`, persistent `.state`
cell width `stateWidth`, and initial abstract state `s₀`. -/
structure StateTransitionImpl {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (P : DSCode resizeMode B r) (D : StateTransitionSpec.{u, v, z})
    (w stateWidth : ℕ) (s₀ : D.State) : Type (max u v z) where
  /-- Resting post-operation `.state` frontier bound `st.frontier ≤ spaceBound s`. -/
  spaceBound : D.State → ℕ
  /-- Peak intermediate `.state` frontier bound visited while executing `o` from `s`. -/
  peakSpaceBound : D.State → D.Op → ℕ
  /-- Initial zero-filled `.state` frontier passed to `P.initCode` (`0` is `AddressSpace.empty`).
  -/
  initFrontier : ℕ := 0
  /-- Peak intermediate `.state` frontier bound visited while executing `P.initCode`. -/
  initPeak : ℕ := spaceBound s₀
  /-- Instruction-count bound for `P.initProg` (excluding the trailing `Instr.halt`). -/
  initTime : ℕ
  /-- Upper bound on initial concrete potential after initialization (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Amortized instruction charge per operation (excluding trailing `Instr.halt`). -/
  charge : D.State → D.Op → ℕ
  /-- Representation invariant linking abstract state `D.State` and persistent `.state`. -/
  rep : D.State → WordRAM.AddressSpace → Prop
  /-- Nonnegative concrete potential on the persistent `.state` (`0` when unamortized). -/
  potential : WordRAM.AddressSpace → ℕ := fun _ => 0
  /-- Cell bit-width of the fresh zero-filled `.output` address space (defaults to `w`; set a
  `w`-independent width when using `¬P.ReadsWidth` if code may emit `Op.addressSpaceWidth`). -/
  outWidth : ℕ := w
  /-- Read-only `.input` address space supplied to `P.initCode`. -/
  initInput : WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space supplied to `P.initCode`. -/
  initOutLen : ℕ := 0
  /-- Read-only `.input` address space encoding operation `o`. -/
  encodeOp : D.Op → WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space allocated for operation `o`. -/
  outLen : D.Op → ℕ
  /-- Decoder extracting the typed result of operation `o` from the halting `.output` bank. -/
  decodeOp : (o : D.Op) → WordRAM.AddressSpace → Option (D.Result o)
  /-- The initialization `.input` address space is bounded. -/
  initInput_bounded : initInput.Bounded
  /-- Every admissible operation's encoded `.input` address space is bounded. -/
  encodeOp_bounded : ∀ {s} (o : D.Op), D.valid s o → (encodeOp o).Bounded
  /-- Represented `.state` banks are bounded and retain cell bit-width `stateWidth`. -/
  bounded : ∀ {s st}, rep s st → st.Bounded ∧ st.width = stateWidth
  /-- Represented `.state` banks satisfy the resting frontier bound `spaceBound s`. -/
  frontier_le : ∀ {s st}, rep s st → st.frontier ≤ spaceBound s
  /-- Fault-free flat execution of `P.initProg` from zeroed registers in at most `initTime + 1`
  steps (including the trailing `Instr.halt`) when `Fits w initPeak`. -/
  init_exec : Fits w initPeak →
    ∃ fin : AddressSpaceStore ThreeAddressSpacePort,
      HaltsPeak w P.initProg
        ⟨0, .init (callStore (zeroAddressSpace stateWidth initFrontier)
          initInput outWidth initOutLen)⟩
        (fun store peak => store = fin ∧
          ∀ p, peak p ≤ threeAddressSpacePeak initPeak initInput.frontier initOutLen p)
        (initTime + 1) ∧
      rep s₀ (fin .state) ∧
      potential (fin .state) ≤ initPotential
  /-- Fault-free flat execution of `P.opProg` from zeroed registers on admissible `o` when
  `Fits w (peakSpaceBound s o)`, charging `n + 1` steps (including the trailing `Instr.halt`) and
  meeting the amortized potential inequality ([CLRS2009]). -/
  step_exec : ∀ {s : D.State} {st : WordRAM.AddressSpace} (o : D.Op),
    rep s st → D.valid s o → Fits w (peakSpaceBound s o) →
    ∃ (fin : AddressSpaceStore ThreeAddressSpacePort) (s' : D.State) (a : D.Result o) (n : ℕ),
      HaltsPeak w P.opProg
        ⟨0, .init (callStore st (encodeOp o) outWidth (outLen o))⟩
        (fun store peak => store = fin ∧
          ∀ p, peak p ≤
            threeAddressSpacePeak (peakSpaceBound s o) (encodeOp o).frontier (outLen o) p)
        (n + 1) ∧
      D.step s o s' a ∧
      decodeOp o (fin .output) = some a ∧
      rep s' (fin .state) ∧
      n + potential (fin .state) ≤ charge s o + potential st

namespace StateTransitionImpl

variable {resizeMode : ResizeMode} {B B' : Basis} {r w stateWidth : ℕ}
  {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

/-- Initial three-address-space store passed to `P.initCode`. -/
@[expose] def initStore (C : StateTransitionImpl P D w stateWidth s₀) :
    AddressSpaceStore ThreeAddressSpacePort :=
  callStore (zeroAddressSpace stateWidth C.initFrontier) C.initInput C.outWidth C.initOutLen

/-- Per-port peak-frontier bound enforced during `P.initCode`. -/
@[expose] def initPeakBound (C : StateTransitionImpl P D w stateWidth s₀) :
    ThreeAddressSpacePort → ℕ :=
  threeAddressSpacePeak C.initPeak C.initInput.frontier C.initOutLen

/-- Three-address-space store passed to `P.opCode` for operation `o` from persistent state `st`. -/
@[expose] def opStore (C : StateTransitionImpl P D w stateWidth s₀) (o : D.Op)
    (st : WordRAM.AddressSpace) : AddressSpaceStore ThreeAddressSpacePort :=
  callStore st (C.encodeOp o) C.outWidth (C.outLen o)

/-- Per-port peak-frontier bound enforced during `P.opCode` for operation `o` from state `s`. -/
@[expose] def opPeakBound (C : StateTransitionImpl P D w stateWidth s₀) (s : D.State)
    (o : D.Op) : ThreeAddressSpacePort → ℕ :=
  threeAddressSpacePeak (C.peakSpaceBound s o) (C.encodeOp o).frontier (C.outLen o)

/-- Construct a deterministic `StateTransitionImpl` for a functional specification
(`[D.HasStepFn f]`). Defined as `abbrev` so `D.Result` reduces transparently. -/
abbrev ofFn {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (spaceBound : D.State → ℕ)
    (peakSpaceBound : D.State → D.Op → ℕ)
    (initFrontier : ℕ := 0)
    (initPeak : ℕ := spaceBound s₀)
    (initTime : ℕ)
    (initPotential : ℕ := 0)
    (charge : D.State → D.Op → ℕ)
    (rep : D.State → WordRAM.AddressSpace → Prop)
    (potential : WordRAM.AddressSpace → ℕ := fun _ => 0)
    (outWidth : ℕ := w)
    (initInput : WordRAM.AddressSpace)
    (initOutLen : ℕ := 0)
    (encodeOp : D.Op → WordRAM.AddressSpace)
    (outLen : D.Op → ℕ)
    (decodeOp : (o : D.Op) → WordRAM.AddressSpace → Option (D.Result o))
    (initInput_bounded : initInput.Bounded)
    (encodeOp_bounded : ∀ {s} (o : D.Op), D.valid s o → (encodeOp o).Bounded)
    (bounded : ∀ {s st}, rep s st → st.Bounded ∧ st.width = stateWidth)
    (frontier_le : ∀ {s st}, rep s st → st.frontier ≤ spaceBound s)
    (init_exec : Fits w initPeak →
      ∃ fin : AddressSpaceStore ThreeAddressSpacePort,
        HaltsPeak w P.initProg
          ⟨0, .init (callStore (zeroAddressSpace stateWidth initFrontier)
            initInput outWidth initOutLen)⟩
          (fun store peak => store = fin ∧
            ∀ p, peak p ≤ threeAddressSpacePeak initPeak initInput.frontier initOutLen p)
          (initTime + 1) ∧
        rep s₀ (fin .state) ∧
        potential (fin .state) ≤ initPotential)
    (step_exec : ∀ {s : D.State} {st : WordRAM.AddressSpace} (o : D.Op),
      rep s st → D.valid s o → Fits w (peakSpaceBound s o) →
      ∃ (fin : AddressSpaceStore ThreeAddressSpacePort) (n : ℕ),
        HaltsPeak w P.opProg
          ⟨0, .init (callStore st (encodeOp o) outWidth (outLen o))⟩
          (fun store peak => store = fin ∧
            ∀ p, peak p ≤
              threeAddressSpacePeak (peakSpaceBound s o) (encodeOp o).frontier (outLen o) p)
          (n + 1) ∧
        decodeOp o (fin .output) = some (D.stepFn s o).2 ∧
        rep (D.stepFn s o).1 (fin .state) ∧
        n + potential (fin .state) ≤ charge s o + potential st) :
    StateTransitionImpl P D w stateWidth s₀ where
  spaceBound := spaceBound
  peakSpaceBound := peakSpaceBound
  initFrontier := initFrontier
  initPeak := initPeak
  initTime := initTime
  initPotential := initPotential
  charge := charge
  rep := rep
  potential := potential
  outWidth := outWidth
  initInput := initInput
  initOutLen := initOutLen
  encodeOp := encodeOp
  outLen := outLen
  decodeOp := decodeOp
  initInput_bounded := initInput_bounded
  encodeOp_bounded := encodeOp_bounded
  bounded := bounded
  frontier_le := frontier_le
  init_exec := init_exec
  step_exec {s _} o hr hv hfit :=
    let ⟨fin, n, he, hdec, hrep, hpot⟩ := step_exec o hr hv hfit
    ⟨fin, (D.stepFn s o).1, (D.stepFn s o).2, n, he, D.step_stepFn s o, hdec, hrep, hpot⟩

/-- Transport a deterministic `StateTransitionImpl` along a basis simulation `φ`. -/
@[expose] def mapSimulates (φ : B.Simulates B')
    (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl (P.mapSimulates φ) D w stateWidth s₀ where
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initFrontier := C.initFrontier
  initPeak := C.initPeak
  initTime := C.initTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  encodeOp_bounded := C.encodeOp_bounded
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec hfit := by
    obtain ⟨fin, he, hrep, hpot⟩ := C.init_exec hfit
    refine ⟨fin, ?_, hrep, hpot⟩
    simpa only [DSCode.initProg, DSCode.mapSimulates, Code.program_mapSimulates] using
      he.mapSimulates φ
  step_exec o hr hv hfit := by
    obtain ⟨fin, s', a, n, he, hstep, hdec, hrep, hpot⟩ := C.step_exec o hr hv hfit
    refine ⟨fin, s', a, n, ?_, hstep, hdec, hrep, hpot⟩
    simpa only [DSCode.opProg, DSCode.mapSimulates, Code.program_mapSimulates] using
      he.mapSimulates φ

/-- Transport an exact-basis `StateTransitionImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : DSCode resizeMode .exact r}
    (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionImpl P.toStandard D w stateWidth s₀ :=
  C.mapSimulates .exactStandard

/-! ## Bridge to `Cslib.DataStructure.Amortized` and sequence execution -/

/-- Restrict `D.valid` with the per-step CPU-width peak-frontier requirement
`Fits w (C.peakSpaceBound s o)`. -/
@[expose] def withPeakFits (C : StateTransitionImpl P D w stateWidth s₀) :
    StateTransitionSpec.{u, v, z} where
  State := D.State
  Op := D.Op
  Result := D.Result
  valid s o := D.valid s o ∧ Fits w (C.peakSpaceBound s o)
  step := D.step

private theorem halts_store_eq
    {p : Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r}
    {s : State ThreeAddressSpacePort r}
    {fin₁ fin₂ : AddressSpaceStore ThreeAddressSpacePort} {n₁ n₂ : ℕ}
    (h₁ : Halts w p s (· = fin₁) n₁) (h₂ : Halts w p s (· = fin₂) n₂) :
    fin₁ = fin₂ := by
  induction n₁ generalizing s n₂ with
  | zero => cases h₁
  | succ n₁ ih =>
    cases n₂ with
    | zero => cases h₂
    | succ n₂ =>
      rcases h₁.step_cases with ⟨hs₁, hp₁⟩ | ⟨s₁, hs₁, hr₁⟩ <;>
        rcases h₂.step_cases with ⟨hs₂, hp₂⟩ | ⟨s₂, hs₂, hr₂⟩
      · exact hp₁.symm.trans hp₂
      · exact nomatch hs₁.symm.trans hs₂
      · exact nomatch hs₁.symm.trans hs₂
      · exact ih hr₁ (Outcome.next.inj (hs₁.symm.trans hs₂) ▸ hr₂)

/-- Unannotated single-operation flat execution relation for `P.opProg` on the persistent `.state`
bank `st : WordRAM.AddressSpace`: execution halts from `⟨0, Data.init (C.opStore o st)⟩` in at most
`n + 1` steps at a store `fin` whose `.state` bank is `st'` and whose `.output` bank decodes to `a`,
and `n` is the least step budget (excluding the trailing `Instr.halt`) witnessing halting. No
abstract state, step relation, representation invariant, or cost bound appears in this judgment. -/
@[expose] def StepExec (C : StateTransitionImpl P D w stateWidth s₀) :
    Execution D WordRAM.AddressSpace ℕ :=
  fun st o a st' n =>
    (∃ fin : AddressSpaceStore ThreeAddressSpacePort,
      Halts w P.opProg ⟨0, .init (C.opStore o st)⟩ (· = fin) (n + 1) ∧
      fin .state = st' ∧
      C.decodeOp o (fin .output) = some a) ∧
    ∀ m (fin' : AddressSpaceStore ThreeAddressSpacePort),
      Halts w P.opProg ⟨0, .init (C.opStore o st)⟩ (· = fin') (m + 1) → n ≤ m

private theorem toImpl_total (C : StateTransitionImpl P D w stateWidth s₀)
    {s : D.State} {st : WordRAM.AddressSpace} (o : D.Op)
    (hr : C.rep s st) (hv : C.withPeakFits.valid s o) :
    ∃ a st' n, C.StepExec st o a st' n := by
  classical
  obtain ⟨fin, _, a, m, he, _, hdec, _, _⟩ := C.step_exec o hr hv.1 hv.2
  have hex : ∃ k, ∃ fin' : AddressSpaceStore ThreeAddressSpacePort,
      Halts w P.opProg ⟨0, .init (C.opStore o st)⟩ (· = fin') (k + 1) :=
    ⟨m, fin, he.mono (fun _ _ h => h.1) le_rfl⟩
  obtain ⟨fin_min, he_min⟩ := Nat.find_spec hex
  have hstore := halts_store_eq he_min (he.mono (fun _ _ h => h.1) le_rfl)
  exact ⟨a, fin .state, Nat.find hex,
    ⟨fin_min, he_min, congrFun hstore .state, congrFun hstore .output ▸ hdec⟩,
    fun k fin' hk => Nat.find_min' hex ⟨fin', hk⟩⟩

private theorem toImpl_correct (C : StateTransitionImpl P D w stateWidth s₀)
    {s : D.State} {st : WordRAM.AddressSpace} {o : D.Op} {a : D.Result o}
    {st' : WordRAM.AddressSpace} {n : ℕ}
    (hr : C.rep s st) (hv : C.withPeakFits.valid s o) (he : C.StepExec st o a st' n) :
    ∃ s', D.step s o s' a ∧ C.rep s' st' := by
  obtain ⟨⟨fin₁, he₁, rfl, hdec₁⟩, _⟩ := he
  obtain ⟨fin₂, s', a₂, _, he₂, hstep, hdec₂, hrep', _⟩ := C.step_exec o hr hv.1 hv.2
  have hstore := halts_store_eq he₁ (he₂.mono (fun _ _ h => h.1) le_rfl)
  obtain rfl : a = a₂ := Option.some.inj (hdec₁.symm.trans (congrFun hstore .output ▸ hdec₂))
  exact ⟨s', hstep, congrFun hstore .state ▸ hrep'⟩

/-- View `C` as a semantic `Cslib.DataStructure.StateTransitionImpl` over `C.withPeakFits` with
respect to the unannotated minimal-budget execution `C.StepExec`. -/
@[expose] def toImpl (C : StateTransitionImpl P D w stateWidth s₀) :
    DataStructure.StateTransitionImpl C.withPeakFits C.StepExec where
  rep := C.rep
  total o hr hv := by exact C.toImpl_total o hr hv
  correct hr hv he := by exact C.toImpl_correct hr hv he

/-- Attach `C`'s potential inequality as a `Cslib.DataStructure.Amortized` certificate over the
unannotated minimal-budget execution `C.StepExec`, supporting arbitrary demonically admissible
adaptive clients on `C.withPeakFits`. -/
theorem toAmortized (C : StateTransitionImpl P D w stateWidth s₀) :
    DataStructure.Amortized C.toImpl id (fun _ st => C.potential st) C.charge where
  step {s st o a st' n} hr hv he := by
    obtain ⟨⟨fin₁, he₁, rfl, hdec₁⟩, hmin⟩ := he
    obtain ⟨fin₂, s', a₂, m, he₂, hstep, hdec₂, hrep', hpot⟩ := C.step_exec o hr hv.1 hv.2
    have he₂' := he₂.mono (fun _ _ h => h.1) le_rfl
    have hstore := halts_store_eq he₁ he₂'
    have hle : n ≤ m := hmin m fin₂ he₂'
    obtain rfl : a = a₂ := Option.some.inj (hdec₁.symm.trans (congrFun hstore .output ▸ hdec₂))
    refine ⟨s', hstep, congrFun hstore .state ▸ hrep', ?_⟩
    rw [id_eq, congrFun hstore .state]
    omega

/-- Multi-operation execution relation for `P.opProg` over `HaltsPeak` counting pre-`halt` step
budgets (`n` per call, with `n + 1` flat steps including the trailing `Instr.halt`). Each call
starts with zeroed registers, the persistent `.state` bank, encoded `.input`, and fresh zeroed
`.output`. -/
inductive ExecSteps (C : StateTransitionImpl P D w stateWidth s₀) :
    D.State → WordRAM.AddressSpace → List D.Op → D.Transcript → D.State →
      WordRAM.AddressSpace → ℕ → Prop where
  | nil (s : D.State) (st : WordRAM.AddressSpace) :
      C.ExecSteps s st [] [] s st 0
  | cons {s s₁ s_fin : D.State} {st st_fin : WordRAM.AddressSpace}
      {fin : AddressSpaceStore ThreeAddressSpacePort} {o : D.Op} {ops : List D.Op}
      {a : D.Result o} {tr : D.Transcript} {n rest : ℕ} :
      HaltsPeak w P.opProg ⟨0, .init (C.opStore o st)⟩
        (fun store peak => store = fin ∧ ∀ p, peak p ≤ C.opPeakBound s o p) (n + 1) →
      D.step s o s₁ a →
      C.decodeOp o (fin .output) = some a →
      C.rep s₁ (fin .state) →
      C.ExecSteps s₁ (fin .state) ops tr s_fin st_fin rest →
      C.ExecSteps s st (o :: ops) (⟨o, a, s₁⟩ :: tr) s_fin st_fin (n + rest)

/-- Trajectory-relative multi-operation amortized theorem preserving explicit per-step
`C.opPeakBound` witnesses inside `ExecSteps`. For adaptive-client step-count amortization over the
unannotated execution `C.StepExec`, invoke `C.toAmortized.exists_demonic`. -/
theorem steps_amortized (C : StateTransitionImpl P D w stateWidth s₀) :
    ∀ (ops : List D.Op) {s : D.State} {st : WordRAM.AddressSpace},
      C.rep s st → D.ValidOpSeq s ops → PeakFitsOpSeq w C.peakSpaceBound s ops →
      ∃ tr s_fin st_fin t_ops,
        C.ExecSteps s st ops tr s_fin st_fin t_ops ∧
        tr.ops = ops ∧
        D.ValidTranscript s tr s_fin ∧
        C.rep s_fin st_fin ∧
        t_ops + C.potential st_fin ≤ D.totalCostTranscript C.charge s tr + C.potential st
  | [], s, st, hr, _, _ => ⟨[], s, st, 0, .nil s st, rfl, .nil s, hr, Nat.le_refl _⟩
  | o :: ops, s, st, hr, ⟨hvo, hvr⟩, ⟨hfo, hfr⟩ => by
    obtain ⟨y, s₁, a, n, he, hstep, hdec, hr₁, hpot₁⟩ := C.step_exec o hr hvo hfo
    obtain ⟨tr, s_fin, st_fin, rest, hsteps, hops, htr, hr_fin, hpot₂⟩ :=
      C.steps_amortized ops hr₁ (hvr s₁ a hstep) (hfr s₁ a hstep)
    refine ⟨⟨o, a, s₁⟩ :: tr, s_fin, st_fin, n + rest, .cons he hstep hdec hr₁ hsteps,
      congrArg (o :: ·) hops, .cons _ hvo hstep htr, hr_fin, ?_⟩
    simp only [StateTransitionSpec.totalCostTranscript_cons]
    omega

/-- End-to-end deterministic amortized sequence theorem combining `P.initProg` and `steps_amortized`
from `⟨0, Data.init C.initStore⟩`, counting pre-`halt` step budgets. -/
theorem seq_amortized (C : StateTransitionImpl P D w stateWidth s₀)
    (ops : List D.Op) (hfit₀ : Fits w C.initPeak)
    (hv : D.ValidOpSeq s₀ ops) (hfit_ops : PeakFitsOpSeq w C.peakSpaceBound s₀ ops) :
    ∃ (fin₀ : AddressSpaceStore ThreeAddressSpacePort) (tr : D.Transcript) (s_fin : D.State)
      (st_fin : WordRAM.AddressSpace) (t_ops : ℕ),
      HaltsPeak w P.initProg ⟨0, .init C.initStore⟩
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C.initPeakBound p) (C.initTime + 1) ∧
      C.rep s₀ (fin₀ .state) ∧
      C.ExecSteps s₀ (fin₀ .state) ops tr s_fin st_fin t_ops ∧
      tr.ops = ops ∧
      D.ValidTranscript s₀ tr s_fin ∧
      C.rep s_fin st_fin ∧
      C.initTime + t_ops + C.potential st_fin ≤
        C.initTime + C.initPotential + D.totalCostTranscript C.charge s₀ tr := by
  obtain ⟨fin₀, he_init, hr₀, hpot₀⟩ := C.init_exec hfit₀
  obtain ⟨tr, s_fin, st_fin, t_ops, hsteps, hops, htr, hr_fin, hbound⟩ :=
    C.steps_amortized ops hr₀ hv hfit_ops
  exact ⟨fin₀, tr, s_fin, st_fin, t_ops, he_init, hr₀, hsteps, hops, htr, hr_fin, by omega⟩

/-! ## Total-step `ExecProgramSteps` and `.halt` rejection -/

/-- Flat-program multi-operation execution relation over `HaltsPeak` for an arbitrary operation
program `p_op`, summing total step budgets (including each trailing `Instr.halt`). -/
inductive ExecProgramSteps (C : StateTransitionImpl P D w stateWidth s₀)
    (p_op : Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r) :
    D.State → WordRAM.AddressSpace → List D.Op → D.Transcript → D.State →
      WordRAM.AddressSpace → ℕ → Prop where
  | nil (s : D.State) (st : WordRAM.AddressSpace) :
      C.ExecProgramSteps p_op s st [] [] s st 0
  | cons {s s₁ s_fin : D.State} {st st_fin : WordRAM.AddressSpace}
      {fin : AddressSpaceStore ThreeAddressSpacePort} {o : D.Op} {ops : List D.Op}
      {a : D.Result o} {tr : D.Transcript} {n_op rest : ℕ} :
      HaltsPeak w p_op (.init (C.opStore o st))
        (fun store peak => store = fin ∧ ∀ p, peak p ≤ C.opPeakBound s o p) n_op →
      D.step s o s₁ a →
      C.decodeOp o (fin .output) = some a →
      C.rep s₁ (fin .state) →
      C.ExecProgramSteps p_op s₁ (fin .state) ops tr s_fin st_fin rest →
      C.ExecProgramSteps p_op s st (o :: ops) (⟨o, a, s₁⟩ :: tr) s_fin st_fin (n_op + rest)

/-- Convert a pre-`halt` `C.ExecSteps` derivation to `C.ExecProgramSteps P.opProg`, adding `+ 1`
step per operation for the trailing `Instr.halt`. -/
theorem ExecSteps.toExecProgramSteps {C : StateTransitionImpl P D w stateWidth s₀}
    {s s_fin : D.State} {st st_fin : WordRAM.AddressSpace}
    {ops : List D.Op} {tr : D.Transcript} {t_ops : ℕ}
    (h : C.ExecSteps s st ops tr s_fin st_fin t_ops) :
    C.ExecProgramSteps P.opProg s st ops tr s_fin st_fin (t_ops + ops.length) := by
  induction h with
  | nil s st => exact .nil s st
  | @cons _ _ _ _ _ _ o ops _ _ n rest he hstep hdec hrep _ ih =>
    have hlen : (n + 1) + (rest + ops.length) = (n + rest) + (o :: ops).length := by
      simp only [List.length_cons]
      omega
    exact hlen ▸ .cons he hstep hdec hrep ih

/-- End-to-end total-step flat-program amortized sequence theorem for `P.initProg` and `P.opProg`,
including `+ 1` step per call for the trailing `Instr.halt`. -/
theorem seq_program_amortized (C : StateTransitionImpl P D w stateWidth s₀)
    (ops : List D.Op) (hfit₀ : Fits w C.initPeak)
    (hv : D.ValidOpSeq s₀ ops) (hfit_ops : PeakFitsOpSeq w C.peakSpaceBound s₀ ops) :
    ∃ (fin₀ : AddressSpaceStore ThreeAddressSpacePort) (tr : D.Transcript) (s_fin : D.State)
      (st_fin : WordRAM.AddressSpace) (t_prog : ℕ),
      HaltsPeak w P.initProg (.init C.initStore)
        (fun store peak => store = fin₀ ∧ ∀ p, peak p ≤ C.initPeakBound p) (C.initTime + 1) ∧
      C.rep s₀ (fin₀ .state) ∧
      C.ExecProgramSteps P.opProg s₀ (fin₀ .state) ops tr s_fin st_fin t_prog ∧
      tr.ops = ops ∧
      D.ValidTranscript s₀ tr s_fin ∧
      C.rep s_fin st_fin ∧
      (C.initTime + 1) + t_prog + C.potential st_fin ≤
        (C.initTime + 1) + C.initPotential +
          D.totalCostTranscript (fun st o => C.charge st o + 1) s₀ tr := by
  obtain ⟨fin₀, tr, s_fin, st_fin, t_ops, he_init, hr₀, hsteps, hops, htr, hr_fin, hbound⟩ :=
    C.seq_amortized ops hfit₀ hv hfit_ops
  have htr_len : tr.length = ops.length := by
    simpa only [StateTransitionSpec.Transcript.ops, List.length_map] using congrArg List.length hops
  refine ⟨fin₀, tr, s_fin, st_fin, t_ops + ops.length, he_init, hr₀,
    hsteps.toExecProgramSteps, hops, htr, hr_fin, ?_⟩
  rw [← htr_len, D.totalCostTranscript_add, D.totalCostTranscript_one]
  omega

/-- A trivial `[.halt]` operation program cannot satisfy `C.ExecProgramSteps` on `o :: ops` when
no permitted post-state `(s₁, a)` agrees with the zero-initialized `.output` bank and unchanged
`.state` bank `st`. -/
theorem not_execProgramSteps_halt (C : StateTransitionImpl P D w stateWidth s₀)
    {s s_fin : D.State} {st st_fin : WordRAM.AddressSpace}
    {o : D.Op} {ops : List D.Op} {tr : D.Transcript} {t_prog : ℕ}
    (hbad : ∀ s₁ a, D.step s o s₁ a →
      ¬(C.decodeOp o (zeroAddressSpace C.outWidth (C.outLen o)) = some a ∧ C.rep s₁ st)) :
    ¬C.ExecProgramSteps [.halt] s st (o :: ops) tr s_fin st_fin t_prog := by
  intro h
  cases h with
  | cons hprog hstep hdec hrep _ =>
    cases hprog with
    | halt _ hpost =>
      obtain ⟨rfl, _⟩ := hpost
      exact hbad _ _ hstep ⟨hdec, hrep⟩
    | op hp _ _ | jump hp _ | branch hp _ =>
      cases hp

end StateTransitionImpl

end Cslib.DataStructure.WordRAM.AddressSpace

end

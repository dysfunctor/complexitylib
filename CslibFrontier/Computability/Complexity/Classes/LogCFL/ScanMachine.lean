/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.BalancedEncoding
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Reinhardt–Allender double-counting `CountingStackMachine` and native space certificates

Defines the structured state space (`ScanConfig`, `OuterState`, `ScanAcc`, `DfsState`,
`ScanPhase`, `ScanState`), initial-state producer (`scanStart`), and `CountingStackMachine`
transition system (`scanMachine`) executing Reinhardt–Allender's layer-by-layer double-counting
min-isolation algorithm over the `balancedCircuitFin` contraction circuit of a logarithmic-space,
polynomial-time `AuxPDA`, together with native `ComputableInSpaceWithOutput` certificates for every
local
machine callback.

Semantic correctness, the `O(log n)` reachable-state bound, the uniform polynomial clock, and the
final compilation to `Turing.CountingAuxPDA` are developed in downstream uniform-scan modules.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open Cslib.Reachability.Hoza
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Machine phase, structured state, and binary encodings -/

/-- Control phase of the Reinhardt–Allender double-counting stack machine. -/
inductive ScanPhase where
  | initSeed
  | outerLoop
  | scanGate
  | scanBranch
  | dfsStep
  | dfsPushDelim
  | dfsPushBit
  | dfsPopBit
  | dfsPopDone
  | dfsGuessOr
  | dfsOrQ1
  | dfsOrQ2
  | orCheck1
  | orCheck2
  | scanReturn
  | haltReject
  | haltDone
  deriving DecidableEq

/-- Canonical natural-number code for `ScanPhase`. -/
@[expose] def phaseCode : ScanPhase → ℕ
  | .initSeed => 0
  | .outerLoop => 1
  | .scanGate => 2
  | .scanBranch => 3
  | .dfsStep => 4
  | .dfsPushDelim => 5
  | .dfsPushBit => 6
  | .dfsPopBit => 7
  | .dfsPopDone => 8
  | .dfsGuessOr => 9
  | .dfsOrQ1 => 10
  | .dfsOrQ2 => 11
  | .orCheck1 => 12
  | .orCheck2 => 13
  | .scanReturn => 14
  | .haltReject => 15
  | .haltDone => 16

/-- Ordered list of all control phases, matching `phaseCode`. -/
@[expose] def phaseList : List ScanPhase :=
  [.initSeed, .outerLoop, .scanGate, .scanBranch, .dfsStep, .dfsPushDelim, .dfsPushBit,
   .dfsPopBit, .dfsPopDone, .dfsGuessOr, .dfsOrQ1, .dfsOrQ2, .orCheck1, .orCheck2,
   .scanReturn, .haltReject, .haltDone]

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [phaseCode] at h)

theorem phaseList_getD_phaseCode (ph : ScanPhase) :
    phaseList.getD (phaseCode ph) .haltReject = ph := by
  cases ph <;> rfl

instance instFiniteScanPhase : Finite ScanPhase := by
  refine Finite.of_injective
    (fun ph : ScanPhase => (⟨phaseCode ph, by cases ph <;> decide⟩ : Fin 17))
    fun a b h => phaseCode_injective (congrArg Fin.val h)

/-- Binary encoding of `ScanPhase` via its canonical natural code. -/
abbrev encScanPhase : ScanPhase ↪ List Bool :=
  (⟨phaseCode, phaseCode_injective⟩ : ScanPhase ↪ ℕ).trans encNat

/-- Static input-dependent parameters of the balanced contraction circuit and Justesen generator. -/
structure ScanConfig where
  /-- Length `n` of the encoded input word. -/
  inputLen : ℕ
  /-- Surface-configuration universe size `S`. -/
  surfCount : ℕ
  /-- Balanced-contraction round count `R`. -/
  rounds : ℕ
  /-- Total gate count `N = balancedGateCount S R`. -/
  gateCount : ℕ
  /-- Binary width `Nat.size N` used when guessing OR-gate children. -/
  gateBits : ℕ
  /-- Packed initial surface configuration `startSurfID`. -/
  startSurf : ℕ
  /-- Justesen seed length `ℓ = codeLength N 0`. -/
  seedLen : ℕ
  /-- Padding power `2 ^ (ℓ + R + 2)` certifying linear-space weight evaluation. -/
  budgetPow : ℕ
  /-- Retained Justesen finite-field context `fieldContext N 0`. -/
  field : FieldContext

/-- Binary encoding of `ScanConfig`. -/
enc_structure encScanConfig : ScanConfig where
  inputLen : encNat, surfCount : encNat, rounds : encNat, gateCount : encNat,
  gateBits : encNat, startSurf : encNat, seedLen : encNat, budgetPow : encNat,
  field : encFieldContext

/-- Seed-loop and layer-loop registers (`O(log n)` bits, holding only the current AND-layer). -/
structure OuterState where
  /-- Current Justesen seed rank `seed < 2 ^ ℓ`. -/
  seed : ℕ
  /-- Current AND-layer index `m ∈ [0, R + 1]` (layer `2 * m + 1`). -/
  layerM : ℕ
  /-- Number of satisfied AND gates at layer `2 * m + 1`. -/
  curCount : ℕ
  /-- Sum of minimum proof-tree weights across layer `2 * m + 1`. -/
  curSum : ℕ
  /-- `0` = tie-check sweep on layer `2 * m + 2`; `1` = build-next sweep on layer `2 * m + 3`. -/
  outerMode : ℕ
  /-- Current gate index in the active outer sweep. -/
  outerGate : ℕ
  /-- Running count of satisfied AND gates at layer `2 * m + 3`. -/
  nextCount : ℕ
  /-- Running sum of minimum proof-tree weights at layer `2 * m + 3`. -/
  nextSum : ℕ
  /-- Saved minimum weight of the left OR child of a binary AND gate. -/
  andLeftW : ℕ

/-- Binary encoding of `OuterState`. -/
enc_structure encOuterState : OuterState where
  seed : encNat, layerM : encNat, curCount : encNat, curSum : encNat,
  outerMode : encNat, outerGate : encNat, nextCount : encNat, nextSum : encNat,
  andLeftW : encNat

/-- Inner double-counting scan registers for evaluating one OR gate `targetOr`. -/
structure ScanAcc where
  /-- OR gate currently being evaluated. -/
  targetOr : ℕ
  /-- Caller slot: `0` = tieCheck, `1` = unary AND, `2` = binary left, `3` = binary right. -/
  scanSlot : ℕ
  /-- Current candidate AND gate `candU ∈ [0, N]` at layer `2 * m + 1`. -/
  candU : ℕ
  /-- Number of layer-`(2 * m + 1)` gates verified so far in this scan. -/
  seenCount : ℕ
  /-- Sum of verified proof-tree weights accumulated so far in this scan. -/
  seenSum : ℕ
  /-- Whether a satisfied child of `targetOr` has been observed. -/
  gFound : Bool
  /-- Minimum observed child weight of `targetOr`. -/
  gMinW : ℕ
  /-- Whether two distinct satisfied children attained `gMinW`. -/
  gTie : Bool

/-- Binary encoding of `ScanAcc`. -/
enc_structure encScanAcc : ScanAcc where
  targetOr : encNat, scanSlot : encNat, candU : encNat, seenCount : encNat,
  seenSum : encNat, gFound : encBool, gMinW : encNat, gTie : encBool

/-- Stack-DFS and input-query registers for verifying one candidate proof tree. -/
structure DfsState where
  /-- Current gate being expanded in the pre-order DFS. -/
  dfsCur : ℕ
  /-- Accumulated AND-gate weight along the current DFS proof tree. -/
  dfsW : ℕ
  /-- Remaining value being shifted onto the binary pushdown stack. -/
  pushVal : ℕ
  /-- Current bit being pushed in `dfsPushBit`. -/
  pushBit : Bool
  /-- MSB-first accumulator while popping a gate index from the stack. -/
  popAcc : ℕ
  /-- Remaining bits to guess for an OR-gate child. -/
  guessRem : ℕ
  /-- Guessed child gate index built during `dfsGuessOr`. -/
  guessVal : ℕ
  /-- First input bit saved between `dfsOrQ1`/`dfsOrQ2` or `orCheck1`/`orCheck2`. -/
  qBit1 : Bool

/-- Binary encoding of `DfsState`. -/
enc_structure encDfsState : DfsState where
  dfsCur : encNat, dfsW : encNat, pushVal : encNat, pushBit : encBool,
  popAcc : encNat, guessRem : encNat, guessVal : encNat, qBit1 : encBool

/-- Full abstract state of the Reinhardt–Allender double-counting stack machine. -/
structure ScanState where
  /-- Immutable circuit and generator parameters. -/
  cfg : ScanConfig
  /-- Current control phase. -/
  phase : ScanPhase
  /-- Accepting verdict latched on reaching `haltDone`. -/
  resultAccept : Bool
  /-- Seed-loop and layer-loop registers. -/
  outer : OuterState
  /-- Active OR-gate double-counting scan registers. -/
  scan : ScanAcc
  /-- Active stack-DFS registers. -/
  dfs : DfsState

/-- Binary encoding of `ScanState`. -/
enc_structure encScanState : ScanState where
  cfg : encScanConfig, phase : encScanPhase, resultAccept : encBool,
  outer : encOuterState, scan : encScanAcc, dfs : encDfsState

/-! ### Clamped linear-space gate-weight evaluation and initial state -/

/-- Evaluate the Justesen AND-level-scaled gate weight using `cfg.field`, clamping `width` and
`andLevel` by `Nat.size cfg.budgetPow` so workspace stays strictly linear in `(encScanConfig cfg)`
on every input (including unreachable states). -/
@[expose] def evalGateWeight (cfg : ScanConfig) (seed g : ℕ) : ℕ :=
  let lay := gateLayer cfg.surfCount cfg.rounds g
  let isAnd := decide (lay % 2 = 1)
  let lim := Nat.size cfg.budgetPow
  WeightGenerator.gateWeightRank WeightGenerator.justesenCodeBit
    ⟨⟨(cfg.field, g), seed, min cfg.seedLen lim⟩, min (lay / 2) lim, isAnd⟩

/-- Construct the canonical static configuration for an `AuxPDA` on inputs of length `n`. -/
@[expose] noncomputable def scanStartConfig {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) (cSpace At Dt n : ℕ) : ScanConfig :=
  let M' := M.withEmptyStackHalt
  let s := cSpace * (Nat.log2 n + 1)
  let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s
  let R := roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)
  let N := balancedGateCount S R
  let ℓ := codeLength N 0
  { inputLen := n
    surfCount := S
    rounds := R
    gateCount := N
    gateBits := Nat.size N
    startSurf := startSurfID M' n s
    seedLen := ℓ
    budgetPow := 2 ^ (ℓ + R + 2)
    field := fieldContext N 0 }

/-- Initial state of the Reinhardt–Allender stack machine on encoded input `a`. -/
@[expose] noncomputable def scanStart {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (a : α) : ScanState :=
  { cfg := scanStartConfig M cSpace At Dt (enc a).length
    phase := .initSeed
    resultAccept := false
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }

/-! ### Transition callbacks and `CountingStackMachine` assembly -/

section MachineDef

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

/-- Input-tape query index issued in state `st`. -/
@[expose] noncomputable def scanQuery (cSpace : ℕ) (st : ScanState) : ℕ :=
  let cfg := st.cfg
  let s := cSpace * (Nat.log2 cfg.inputLen + 1)
  if st.phase = .dfsOrQ1 then
    orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.dfs.dfsCur
  else if st.phase = .dfsOrQ2 then
    orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.dfs.dfsCur
  else if st.phase = .orCheck1 then
    orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.scan.targetOr
  else if st.phase = .orCheck2 then
    orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
      cfg.surfCount cfg.rounds cfg.inputLen s st.scan.targetOr
  else 0

/-- Halt flag of `scanMachine`. -/
@[expose] def scanHalted (st : ScanState) : Bool :=
  decide (st.phase = .haltReject) || decide (st.phase = .haltDone)

/-- Acceptance flag of `scanMachine`. -/
@[expose] def scanAccept (st : ScanState) : Bool :=
  decide (st.phase = .haltDone) && st.resultAccept

/-- Binary nondeterministic branching predicate of `scanMachine`. -/
@[expose] def scanBranches (st : ScanState) : Bool :=
  decide (st.phase = .scanBranch) ||
    (decide (st.phase = .dfsGuessOr) && decide (0 < st.dfs.guessRem))

/-- Stack operation executed upon entering state `st`. -/
@[expose] def scanStackOp (st : ScanState) : AuxPDA.StackOp BitStackSym :=
  if st.phase = .dfsPushDelim then .push none
  else if st.phase = .dfsPushBit then .push (some st.dfs.pushBit)
  else if st.phase = .dfsPopBit ∨ st.phase = .dfsPopDone then .pop
  else .stay

/-- Per-phase state transition function for `scanMachine`. -/
@[expose] noncomputable def scanNextPhase (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) (ph : ScanPhase) :
    ScanState × StepEnv → ScanState
  | (st, env) =>
    let cfg := st.cfg
    let o := st.outer
    let sc := st.scan
    let d := st.dfs
    let inpBit := env.readBit.getD false
    let top := env.topStack
    let br := env.choice
    let M' := M.withEmptyStackHalt
    let s := cSpace * (Nat.log2 cfg.inputLen + 1)
    match ph with
  | .initSeed =>
      { st with
        phase := .outerLoop
        outer := { o with
          layerM := 0
          curCount := 1
          curSum := evalGateWeight cfg o.seed 1
          outerMode := 0
          outerGate := 0
          nextCount := 0
          nextSum := 0
          andLeftW := 0 } }
  | .outerLoop =>
      if o.outerMode = 0 then
        if o.outerGate < cfg.gateCount then
          if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 2 then
            { st with phase := .scanGate, scan := ⟨o.outerGate, 0, 0, 0, 0, false, 0, false⟩ }
          else
            { st with outer := { o with outerGate := o.outerGate + 1 } }
        else if o.layerM < cfg.rounds + 1 then
          { st with outer := { o with
              outerMode := 1, outerGate := 0, nextCount := 0, nextSum := 0, andLeftW := 0 } }
        else
          { st with phase := .haltReject }
      else
        if o.outerGate < cfg.gateCount then
          if gateLayer cfg.surfCount cfg.rounds o.outerGate = 2 * o.layerM + 3 then
            let tag := gateKindTag cfg.surfCount cfg.rounds o.outerGate
            let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf o.outerGate
            if tag = 1 then
              { st with phase := .scanGate, scan := ⟨c1, 1, 0, 0, 0, false, 0, false⟩ }
            else if tag = 2 then
              { st with phase := .scanGate, scan := ⟨c1, 2, 0, 0, 0, false, 0, false⟩ }
            else
              { st with phase := .haltReject }
          else
            { st with outer := { o with outerGate := o.outerGate + 1 } }
        else
          { st with outer := { o with
              layerM := o.layerM + 1
              curCount := o.nextCount
              curSum := o.nextSum
              outerMode := 0
              outerGate := 0
              nextCount := 0
              nextSum := 0
              andLeftW := 0 } }
  | .scanGate =>
      if sc.candU < cfg.gateCount then
        if gateLayer cfg.surfCount cfg.rounds sc.candU = 2 * o.layerM + 1 then
          { st with phase := .scanBranch }
        else
          { st with scan := { sc with candU := sc.candU + 1 } }
      else if sc.seenCount = o.curCount ∧ sc.seenSum = o.curSum then
        { st with phase := .scanReturn }
      else
        { st with phase := .haltReject }
  | .scanBranch =>
      if br then
        { st with phase := .dfsStep, dfs := { d with dfsCur := sc.candU, dfsW := 0 } }
      else
        { st with phase := .scanGate, scan := { sc with candU := sc.candU + 1 } }
  | .dfsStep =>
      let tag := gateKindTag cfg.surfCount cfg.rounds d.dfsCur
      if tag = 0 then
        match top with
        | none =>
            { st with
              phase := .orCheck1
              scan := { sc with seenCount := sc.seenCount + 1, seenSum := sc.seenSum + d.dfsW } }
        | some none =>
            { st with phase := .dfsPopDone, dfs := { d with dfsCur := 0 } }
        | some (some bit) =>
            { st with phase := .dfsPopBit, dfs := { d with popAcc := bit.toNat } }
      else if tag = 1 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with dfs := { d with dfsCur := c1, dfsW := d.dfsW + w } }
      else if tag = 2 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let c2 := gateChild2 cfg.surfCount cfg.rounds d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with
          phase := .dfsPushDelim
          dfs := { d with dfsCur := c1, dfsW := d.dfsW + w, pushVal := c2 } }
      else if tag = 3 then
        { st with phase := .dfsGuessOr, dfs := { d with guessRem := cfg.gateBits, guessVal := 0 } }
      else
        { st with phase := .haltReject }
  | .dfsPushDelim | .dfsPushBit =>
      if d.pushVal = 0 then
        { st with phase := .dfsStep }
      else
        { st with
          phase := .dfsPushBit
          dfs := { d with
            pushBit := decide (d.pushVal % 2 = 1)
            pushVal := d.pushVal / 2 } }
  | .dfsPopBit =>
      match top with
      | some (some bit) =>
          { st with phase := .dfsPopBit, dfs := { d with popAcc := 2 * d.popAcc + bit.toNat } }
      | some none =>
          { st with phase := .dfsPopDone, dfs := { d with dfsCur := d.popAcc } }
      | none =>
          { st with phase := .haltReject }
  | .dfsPopDone =>
      { st with phase := .dfsStep }
  | .dfsGuessOr =>
      if 0 < d.guessRem then
        { st with dfs := { d with
            guessVal := 2 * d.guessVal + br.toNat
            guessRem := d.guessRem - 1 } }
      else if d.guessVal < cfg.gateCount then
        { st with phase := .dfsOrQ1 }
      else
        { st with phase := .haltReject }
  | .dfsOrQ1 =>
      { st with phase := .dfsOrQ2, dfs := { d with qBit1 := inpBit } }
  | .dfsOrQ2 =>
      if orChildBool M' cfg.surfCount cfg.rounds cfg.inputLen s d.dfsCur d.guessVal
          d.qBit1 inpBit then
        { st with phase := .dfsStep, dfs := { d with dfsCur := d.guessVal } }
      else
        { st with phase := .haltReject }
  | .orCheck1 =>
      { st with phase := .orCheck2, dfs := { d with qBit1 := inpBit } }
  | .orCheck2 =>
      let ok := orChildBool M' cfg.surfCount cfg.rounds cfg.inputLen s sc.targetOr sc.candU
        d.qBit1 inpBit
      let cur : ScanOrResult := ⟨sc.gFound, sc.gMinW, sc.gTie⟩
      let res := if ok then cur.update d.dfsW else cur
      { st with
        phase := .scanGate
        scan := { sc with
          candU := sc.candU + 1
          gFound := res.found
          gMinW := res.minW
          gTie := res.tie } }
  | .scanReturn =>
      if sc.scanSlot = 0 then
        if sc.gTie then
          if Nat.size (o.seed + 1) ≤ cfg.seedLen then
            { st with phase := .initSeed, outer := { o with seed := o.seed + 1 } }
          else
            { st with phase := .haltReject }
        else if o.layerM = cfg.rounds + 1 ∧ o.outerGate = bOffOutput cfg.surfCount cfg.rounds then
          { st with phase := .haltDone, resultAccept := (sc.gFound == targetAccept) }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 1 then
        if sc.gFound then
          let w := evalGateWeight cfg o.seed o.outerGate
          { st with
            phase := .outerLoop
            outer := { o with
              nextCount := o.nextCount + 1
              nextSum := o.nextSum + (w + sc.gMinW)
              outerGate := o.outerGate + 1 } }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 2 then
        if sc.gFound then
          let c2 := gateChild2 cfg.surfCount cfg.rounds o.outerGate
          { st with
            phase := .scanGate
            outer := { o with andLeftW := sc.gMinW }
            scan := ⟨c2, 3, 0, 0, 0, false, 0, false⟩ }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else if sc.scanSlot = 3 then
        if sc.gFound then
          let w := evalGateWeight cfg o.seed o.outerGate
          { st with
            phase := .outerLoop
            outer := { o with
              nextCount := o.nextCount + 1
              nextSum := o.nextSum + (w + o.andLeftW + sc.gMinW)
              outerGate := o.outerGate + 1 } }
        else
          { st with phase := .outerLoop, outer := { o with outerGate := o.outerGate + 1 } }
      else
        { st with phase := .haltReject }
  | .haltReject | .haltDone => st

/-- The Reinhardt–Allender double-counting `CountingStackMachine` for `M` with target verdict
`targetAccept`. -/
@[expose] noncomputable def scanMachine (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) : CountingStackMachine ScanState where
  init :=
    { cfg := ⟨0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 0, []⟩⟩
      phase := .haltReject
      resultAccept := false
      outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
      dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }
  query := scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace
  halted := scanHalted
  accept := scanAccept
  branches := scanBranches
  stackOp := scanStackOp
  next p := scanNextPhase M cSpace targetAccept p.1.phase p

end MachineDef

/-! ### Native `ComputableInSpaceWithOutput` certificates -/

section InSpace

open scoped Cslib.Complexity.LogCFL.UniformScan

attribute [local fun_prop] bOffOutput_inSpace gateLayer_inSpace gateKindTag_inSpace
  gateChild1_inSpace gateChild2_inSpace orChildQuery1_inSpace orChildQuery2_inSpace
  orChildBool_inSpace

@[local fun_prop]
private theorem evalGateWeight_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {cfg : α → ScanConfig} {seed g : α → ℕ}
    (hcfg : ComputableInSpaceWithOutput cfg encIn encScanConfig Bs)
    (hseed : ComputableInSpaceWithOutput seed encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => evalGateWeight (cfg x) (seed x) (g x)) encIn encNat Bs :=
      by
  have _ := natSize
  have hseedReq := SeedRank.encRequest_mk_budget (encProd encFieldContext encNat)
    (by space : ComputableInSpaceWithOutput (fun x => ((cfg x).field, g x)) encIn
      (encProd encFieldContext encNat) Bs)
    hseed
    (by space :
      ComputableInSpaceWithOutput (fun x => min (cfg x).seedLen (Nat.size (cfg x).budgetPow))
      encIn encNat Bs)
  have hreq := WeightGenerator.encGateRequest_mk_budget (encProd encFieldContext encNat)
    hseedReq
    (by space : ComputableInSpaceWithOutput (fun x =>
      min (gateLayer (cfg x).surfCount (cfg x).rounds (g x) / 2) (Nat.size (cfg x).budgetPow))
      encIn encNat Bs)
    (by space : ComputableInSpaceWithOutput (fun x =>
      decide (gateLayer (cfg x).surfCount (cfg x).rounds (g x) % 2 = 1)) encIn encBool Bs)
  have hlimLe : (fun x => Nat.size (cfg x).budgetPow) ≼ Bs :=
    (BigOLe.of_le fun x =>
      (length_encNat_eq_size _ ▸ encScanConfig_budgetPow_length_le (cfg x))).trans hcfg.length_le
  have hwLe : (fun x => min (cfg x).seedLen (Nat.size (cfg x).budgetPow)) ≼ Bs :=
    (BigOLe.of_le fun _ => Nat.min_le_right _ _).trans hlimLe
  have haLe : (fun x => min (gateLayer (cfg x).surfCount (cfg x).rounds (g x) / 2)
      (Nat.size (cfg x).budgetPow)) ≼ Bs :=
    (BigOLe.of_le fun _ => Nat.min_le_right _ _).trans hlimLe
  exact (budget_comp WeightGenerator.gateWeightRank_justesen_inSpace hreq
    ((hreq.length_le.add hwLe).add haLe)).of_enc_eq fun _ => rfl

private theorem scanStart_expBound {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (cSpace At Dt : ℕ) :
    let mState' := Fintype.card (Option State)
    let mStack := Fintype.card StackSym
    (fun a =>
      codeLength (balancedGateCount
        (surfBound k mState' mStack (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
        (roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3))) 0 +
      roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3) + 2) ≼
      fun a => Nat.log2 (enc a).length + 1 := by
  intro mState' mStack
  obtain ⟨KR, hKR⟩ := rounds_le_mul_log At Dt
  have hpolyS := polynomiallyBounded_surfBound k mState' mStack cSpace
  have hpolyR : PolynomiallyBounded fun n => roundsForSize (4 * (At * (n + 1) ^ Dt) + 3) := by
    refine ((PolynomiallyBounded.const KR).mul
      (PolynomiallyBounded.id.add (.const 1))).mono_of_le fun n => ?_
    exact (hKR n).trans (Nat.mul_le_mul_left KR (Nat.add_le_add_right (Nat.log_le_self 2 n) 1))
  have hpolyN : PolynomiallyBounded fun n =>
      balancedGateCount (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3)) :=
    (((PolynomiallyBounded.const 6).mul (hpolyR.add (.const 1))).mul
      ((hpolyS.add (.const 1)).pow 6)).mono_of_le fun n => balancedGateCount_le _ _
  obtain ⟨KN, hKN⟩ := size_poly_le_mul_log hpolyN
  refine BigOLe.of_le_linear (268435456 * (KN + 1) + KR + 2) 0 fun a => ?_
  set n := (enc a).length
  have h1 := hKR n
  have h2 := hKN n
  have h3 : codeLength (balancedGateCount
      (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
      (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) 0 ≤
      268435456 * (Nat.log 2 (balancedGateCount
        (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) + 1) := by
    simpa using (codeLength_bounds _ 0).2
  have h4 : Nat.log 2 (balancedGateCount
      (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
      (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) ≤
      Nat.size (balancedGateCount
        (surfBound k mState' mStack n (cSpace * (Nat.log2 n + 1)))
        (roundsForSize (4 * (At * (n + 1) ^ Dt) + 3))) := by
    rw [← Nat.log2_eq_log_two]
    exact Nat.log2_le_size _
  have h5 : Nat.log 2 n = Nat.log2 n := (Nat.log2_eq_log_two).symm
  have hL : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
  rw [h5] at h1 h2
  nlinarith

private theorem scanStart_len_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => (enc a).length) enc encNat
      (fun a => Nat.log2 (enc a).length + 1) := by
  have h0 := (computableInLogSpace_bitsLength.inSpace_of_length_log length_bitsLength_log).mono_le
    (fun w => Nat.le_succ _)
  exact h0.of_encIn_eq enc fun _ => rfl

private theorem scanStart_rounds_inSpace {α : Type} (enc : α ↪ List Bool) (At Dt : ℕ) :
    ComputableInSpaceWithOutput (fun a => roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3))
      enc encNat (fun a => Nat.log2 (enc a).length + 1) := by
  have _ := scanStart_len_inSpace enc
  have _ := log2_add_one_inSpace (by space : ComputableInSpaceWithOutput
    (fun a => 4 * (At * ((enc a).length + 1) ^ Dt) + 3) enc encNat
    (fun a => Nat.log2 (enc a).length + 1))
  space [roundsForSize]

private theorem scanStart_gateCount_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (cSpace At Dt : ℕ) :
    ComputableInSpaceWithOutput (fun a =>
      balancedGateCount
        (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym)
          (enc a).length (cSpace * (Nat.log2 (enc a).length + 1)))
        (roundsForSize (4 * (At * ((enc a).length + 1) ^ Dt) + 3)))
      enc encNat (fun a => Nat.log2 (enc a).length + 1) :=
  balancedGateCount_inSpace
    (surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace
      (scanStart_len_inSpace enc))
    (scanStart_rounds_inSpace enc At Dt)

private theorem scanStartConfig_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) :
    ComputableInSpaceWithOutput
      (fun a => scanStartConfig M cSpace At Dt (enc a).length) enc encScanConfig
      (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := scanStart_len_inSpace enc
  have _ := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) cSpace hn
  have hR := scanStart_rounds_inSpace enc At Dt
  have hN := scanStart_gateCount_inSpace (k := k) (StackSym := StackSym) (State := State)
    enc cSpace At Dt
  have _ := natSize
  have _ := startSurfID_inSpace M.withEmptyStackHalt cSpace hn
  have _ := codeLength_inSpace
  have _ := fieldContext_inSpace
  have _ := budget_twoPow (by space)
    (scanStart_expBound (k := k) (StackSym := StackSym) (State := State) enc cSpace At Dt)
  space [scanStartConfig]

/-- `scanStart` runs in logarithmic workspace `O(log n)`. -/
theorem scanStart_inSpace {α : Type} {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (enc : α ↪ List Bool) (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) :
    ComputableInSpaceWithOutput (scanStart enc M cSpace At Dt) enc encScanState
      (fun a => Nat.log2 (enc a).length + 1) := by
  have _ := scanStartConfig_inSpace enc M cSpace At Dt
  space [scanStart]

section Callbacks

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

theorem scanQuery_inSpace (cSpace : ℕ) :
    ComputableInSpaceWithOutput (scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace)
      encScanState encNat fun st => (encScanState st).length := by
  space [scanQuery]

theorem scanHalted_inSpace :
    ComputableInSpaceWithOutput scanHalted encScanState encBool fun st =>
      (encScanState st).length := by
  space [scanHalted]

theorem scanAccept_inSpace :
    ComputableInSpaceWithOutput scanAccept encScanState encBool fun st =>
      (encScanState st).length := by
  space [scanAccept]

theorem scanBranches_inSpace :
    ComputableInSpaceWithOutput scanBranches encScanState encBool fun st =>
      (encScanState st).length := by
  space [scanBranches]

theorem scanStackOp_inSpace :
    ComputableInSpaceWithOutput scanStackOp encScanState encStackOp fun st =>
      (encScanState st).length := by
  have hp : ComputableInSpaceWithOutput (fun st : ScanState => (st.phase, st.dfs.pushBit))
      encScanState (encProd encScanPhase encBool) fun st => (encScanState st).length := by space
  exact (budget_finite (encC := encStackOp) (fun p : ScanPhase × Bool =>
    if p.1 = .dfsPushDelim then .push none
    else if p.1 = .dfsPushBit then .push (some p.2)
    else if p.1 = .dfsPopBit ∨ p.1 = .dfsPopDone then .pop
    else .stay) hp).of_enc_eq fun _ => rfl

/-! ### Per-phase linear-space certificates for `scanNextPhase` -/

private abbrev encNextIn := encProd encScanState encStepEnv
private abbrev nextBs (p : ScanState × StepEnv) : ℕ := (encNextIn p).length

@[local fun_prop]
private theorem budget_boolBEq {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f g : α → Bool} (hf : ComputableInSpaceWithOutput f encIn encBool Bs)
    (hg : ComputableInSpaceWithOutput g encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => f x == g x) encIn encBool Bs :=
  (budget_decideEq hf hg).of_enc_eq fun _ => by simp only [Bool.beq_eq_decide_eq]

private theorem next_topIsBit :
    ComputableInSpaceWithOutput (fun p : ScanState × StepEnv =>
      match p.2.topStack with | some (some _) => true | _ => false) encNextIn encBool nextBs :=
  budget_finite (encC := encBool) (fun e : StepEnv =>
    match e.topStack with | some (some _) => true | _ => false) (by space)

private theorem next_topBitNat :
    ComputableInSpaceWithOutput (fun p : ScanState × StepEnv =>
      match p.2.topStack with | some (some b) => b.toNat | _ => 0) encNextIn encNat nextBs :=
  budget_finite (encC := encNat) (fun e : StepEnv =>
    match e.topStack with | some (some b) => b.toNat | _ => 0) (by space)

private theorem nextPhase_dfsStep_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpaceWithOutput (scanNextPhase M cSpace targetAccept .dfsStep)
      encNextIn encScanState nextBs := by
  have _ := next_topBitNat
  refine (show ComputableInSpaceWithOutput (fun p : ScanState × StepEnv =>
      let st := p.1
      let cfg := st.cfg
      let o := st.outer
      let sc := st.scan
      let d := st.dfs
      let tag := gateKindTag cfg.surfCount cfg.rounds d.dfsCur
      if tag = 0 then
        if p.2.topStack.isNone then
          { st with
            phase := .orCheck1
            scan := { sc with seenCount := sc.seenCount + 1, seenSum := sc.seenSum + d.dfsW } }
        else if decide (p.2.topStack = some none) then
          { st with phase := .dfsPopDone, dfs := { d with dfsCur := 0 } }
        else
          { st with
            phase := .dfsPopBit
            dfs := { d with
              popAcc := match p.2.topStack with | some (some b) => b.toNat | _ => 0 } }
      else if tag = 1 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with dfs := { d with dfsCur := c1, dfsW := d.dfsW + w } }
      else if tag = 2 then
        let c1 := gateChild1 cfg.surfCount cfg.rounds cfg.startSurf d.dfsCur
        let c2 := gateChild2 cfg.surfCount cfg.rounds d.dfsCur
        let w := evalGateWeight cfg o.seed d.dfsCur
        { st with
          phase := .dfsPushDelim
          dfs := { d with dfsCur := c1, dfsW := d.dfsW + w, pushVal := c2 } }
      else if tag = 3 then
        { st with phase := .dfsGuessOr, dfs := { d with guessRem := cfg.gateBits, guessVal := 0 } }
      else { st with phase := .haltReject }) encNextIn encScanState nextBs by space).of_enc_eq
    fun ⟨_, env⟩ => by
      congr 1
      dsimp only [scanNextPhase]
      rcases env.topStack with _ | _ | b <;> simp

private theorem nextPhase_dfsPopBit_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpaceWithOutput (scanNextPhase M cSpace targetAccept .dfsPopBit)
      encNextIn encScanState nextBs := by
  have _ := next_topIsBit
  have _ := next_topBitNat
  refine (show ComputableInSpaceWithOutput (fun p : ScanState × StepEnv =>
      let st := p.1
      let d := st.dfs
      if (match p.2.topStack with | some (some _) => true | _ => false) then
        { st with
          phase := .dfsPopBit
          dfs := { d with popAcc := 2 * d.popAcc +
            match p.2.topStack with | some (some b) => b.toNat | _ => 0 } }
      else if decide (p.2.topStack = some none) then
        { st with phase := .dfsPopDone, dfs := { d with dfsCur := d.popAcc } }
      else { st with phase := .haltReject }) encNextIn encScanState nextBs by space).of_enc_eq
    fun ⟨_, env⟩ => by
      congr 1
      dsimp only [scanNextPhase]
      rcases env.topStack with _ | _ | b <;> simp

private theorem nextPhase_orCheck2_inSpace (M : AuxPDA k Bool StackSym State)
    (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpaceWithOutput (scanNextPhase M cSpace targetAccept .orCheck2)
      encNextIn encScanState nextBs := by
  change ComputableInSpaceWithOutput
    (fun p => scanNextPhase M cSpace targetAccept .orCheck2 p) _ _ _
  simp only [scanNextPhase, ScanOrResult.update, Bool.beq_eq_decide_eq,
    apply_ite ScanOrResult.found, apply_ite ScanOrResult.minW, apply_ite ScanOrResult.tie]
  space

theorem scanNext_inSpace (M : AuxPDA k Bool StackSym State) (cSpace : ℕ) (targetAccept : Bool) :
    ComputableInSpaceWithOutput (scanMachine M cSpace targetAccept).next
      (encProd encScanState encStepEnv) encScanState
      fun p => (encProd encScanState encStepEnv p).length := by
  have hphCode : ComputableInSpaceWithOutput (fun p : ScanState × StepEnv => phaseCode p.1.phase)
      encNextIn encNat nextBs :=
    (encScanState_phase_budget (fst encScanState encStepEnv)).of_enc_eq fun _ => rfl
  have _ := natSize
  have _ := budget_finite (encC := encNat) Bool.toNat
    (by space : ComputableInSpaceWithOutput (fun p : ScanState × StepEnv => p.2.choice)
      encNextIn encBool nextBs)
  have hdisp := ComputableInSpaceWithOutput.dispatch phaseList .haltReject
    (fun ph p => scanNextPhase M cSpace targetAccept ph p) (fun ph _ => by
      cases ph with
      | dfsStep => exact nextPhase_dfsStep_inSpace M cSpace targetAccept
      | dfsPopBit => exact nextPhase_dfsPopBit_inSpace M cSpace targetAccept
      | orCheck2 => exact nextPhase_orCheck2_inSpace M cSpace targetAccept
      | _ => space [scanNextPhase]) hphCode
  exact hdisp.of_enc_eq fun p => congrArg encScanState (by
    rw [phaseList_getD_phaseCode]; rfl)

end Callbacks

end InSpace

end Cslib.Complexity.LogCFL.UniformScan

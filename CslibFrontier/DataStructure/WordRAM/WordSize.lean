/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.DataStructure.WordRAM.StateTransition

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega

/-!
# Bidirectional Word-Size Adjustment for Fixed-Memory Word-RAM Data Structures

This file lifts the deterministic bidirectional word-size compiler in
`CslibFrontier.Computability.WordRAM.WordSize.Compile` (`wordBasis isExact` → `Basis.exact`,
valid across both growing `w₁ ≤ w₂` and shrinking `w₂ < w₁ ≤ C * w₂` for `2 ≤ w₂` and
`Fits w₂ w₁`, i.e., `w₁ < 2 ^ w₂`) to fixed-memory
Word-RAM data-structure interfaces while packing `S` logical `w₁`-bit words tightly into
`packedWords S w₁ w₂ = (S * w₁ + w₂ - 1) / w₂` contiguous `w₂`-bit words:

1. **Shared single-word lane bridge (`lane`, `packSelectedRegs`, `unpackSelectedRegs`,
   `packedEndReg`, `packedEndWithWidthRule`, `setFrontierFromLimb`,
   `uniformSpanPrefix`, `uniformAllocSpan`):** Reuses the upper `r` registers
   `Fin.natAdd (multiRegs r d) i` of `multiRegs r d + r` as caller-facing single-word I/O and
   initialization-parameter lanes, leaving the multi-limb logical registers, base register, and
   logical-width register (`subWidthReg`) in the persistent prefix `[0, r * d + 2)`. Inputs and
   outputs transported across those lanes fit in `min w₁ w₂` bits; `unpackSelectedRegs` writes
   `min (src.regs i) (2 ^ w₂ - 1)` (matching `src.regs i` whenever `Fits w₂ (src.regs i)`). Shared
   initialization helpers also back the randomized fixed-memory and register-reduced wrappers.
2. **Standalone `DynamicProgram` and `DynamicCertificate` (`adjustDynamicProgram`,
   `dynamicProgramToStandard`, `initBidirData`, `adjustDynamicCertificate`,
   `adjustDynamicCertificate_amortized`, `adjustDynamicCertificate_bound`):** Keeps register count
   `bidirRegs r C`, packs source memory prefix `[0, S)` into `[base, base + packedWords S w₁ w₂)`
   given a caller-supplied `ExecBoundedExact w₁ S` access-bound premise `haccess` and
   shrinking-regime (`w₂ < w₁ →`) `Fits w₂` bounds on lane inputs and outputs (`Fits w₂ w₁` is
   explicit in `initBidirData_multiRel` and `initBidirData_rep`, and implicit via `MultiRel` in
   `bidirDynamicRep`), and lifts native amortized and worst-case instruction bounds with step factor
   `detStepFactor C w₁ w₂ (maxConstBits P.code)` (constant for fixed `C` and `maxConstBits P.code`)
   plus per-call dispatch and lane-conversion overhead `detBodyOverhead r C w₁ w₂ +
   ioOverhead (3 * C) inRegs.length outRegs.length`.
3. **Uniform deterministic `SubroutineCode` and `StateTransitionImpl` (`wrapBidirBodyWith`,
   `uniformInitSetupWith`, `adjustSubroutineCodeWith`, `adjustSubroutineCode`,
   `adjustStateTransition`):** Compiles a single uniform
   `SubroutineCode .exact (bidirRegs r_ds C) (k_init + 1)` completely independent of
   `(w₁, w₂, base, space)` that reads `w₁` from its trailing initialization parameter register
   `subWidthReg`, lifts `P.allocSpan` and `P.initSetup` directly at runtime from `srcBase = 0`, and
   computes `base + packedWords cert.space w₁ w₂` overflow-free in constant code size (zero
   trailing slack words beyond ceiling division), given caller-supplied `ExecBoundedExact` access
   bounds (`SpanAccessHyp`, `hsetup_acc`, `hstep_acc`). As in `adjustDynamicCertificate`,
   `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is implicit for non-vacuity of the resulting certificate because
   `subWidthReg` carries `w₁` in a `w₂`-bounded state and `fixedRep` embeds `MultiRel`. Composing
   with `StateTransitionImpl.bindLastInitParam` eliminates the extra `w₁` initialization parameter
   back to `k_init` via any write-free 2-register width rule `initW` (such as `doubleWidthInit`).
   Width-fit premises are guarded by their nontrivial regime (`hparams_w₁` by `w₁ < w₂ →`;
   `hin_fit_w₂` and `hout_fit_w₂` by `w₂ < w₁ →`).
4. **Combined word-size and register-count reduction:** Lives in the companion module
   `CslibFrontier.DataStructure.WordRAM.WordSizeRegisterReduce` so deterministic callers of this
   module do not import `RegisterReduce`.

## Main definitions

* `Cslib.DataStructure.WordRAM.WordSize.lane`, `packSelectedRegs`, `unpackSelectedRegs`,
  `fixedDecode`, `fixedRep`, `initBidirData`, `laneInput`, `laneEncode`, `laneArgMatch`,
  `laneDecode`: shared bidirectional multi-limb/lane representation and register-only I/O bridge.
* `Cslib.DataStructure.WordRAM.WordSize.subWidthReg`, `uniformInitParams`, `SpanAccessHyp`,
  `packedEndReg`, `packedEndWithWidthRule`, `setFrontierFromLimb`,
  `uniformSpanPrefix`, `uniformAllocSpan`, `uniformInitSetupWith`: shared uniform runtime
  initialization and width-rule gadgets.
* `Cslib.DataStructure.WordRAM.WordSize.wrapBidirBodyWith`: shared deterministic/randomized body
  builder parameterized by limb count `d` and body compiler `compile`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustSubroutineCodeWith`: shared deterministic/randomized
  uniform subroutine builder parameterized by capacity cap `cap` and body compiler `compile`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicProgram`, `dynamicProgramToStandard`,
  `bidirDynamicRep`, `adjustDynamicCertificate`: fixed-memory `DynamicProgram` and
  `DynamicCertificate` wrappers.
* `Cslib.WordRAM.SubroutineCode.bindLastInitParam`,
  `Cslib.WordRAM.SubroutineBase.bindLastInitParam`,
  `Cslib.DataStructure.WordRAM.StateTransitionImpl.bindLastInitParam`: basis-parametric
  compositional trailing-parameter binding combinators.
* `Cslib.DataStructure.WordRAM.WordSize.adjustSubroutineCode`, `adjustStateTransition`: uniform
  deterministic `SubroutineCode` and `StateTransitionImpl` wrappers.

## Main results

* `Cslib.DataStructure.WordRAM.WordSize.packSelectedRegs_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.unpackSelectedRegs_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.packedEndReg_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.packedEndWithWidthRule_isRegOnlyCode`,
  `Cslib.DataStructure.WordRAM.WordSize.packedEndWithWidthRule_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.uniformSpanPrefix_execBounded`,
  `Cslib.DataStructure.WordRAM.WordSize.uniformAllocSpan_exec`,
  `Cslib.DataStructure.WordRAM.WordSize.wrapBidirBody_execBounded`: bounded execution rules for
  lane I/O, overflow-free packed-end computation, uniform initialization, and compiled bodies.
* `Cslib.DataStructure.WordRAM.WordSize.initBidirData_rep`: initializes `bidirDynamicRep` from
  any bounded source state `x₀`.
* `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicCertificate_amortized`,
  `Cslib.DataStructure.WordRAM.WordSize.adjustDynamicCertificate_bound`: native amortized and
  worst-case instruction-bound transport.
-/

public section

namespace Cslib.WordRAM

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of a `SubroutineCode` by
prepending a 2-register initializer rule `initRule` (writing the bound parameter into
`P.initParams (Fin.last k_init)` using `P.curReg` as scratch) to `allocSpan` and `initSetup`,
leaving `code` untouched. -/
@[expose] def SubroutineCode.bindLastInitParam {B : Basis} {r k_init : ℕ}
    (P : SubroutineCode B r (k_init + 1)) (initRule : Code B 2) : SubroutineCode B r k_init where
  allocSpan := .seq
    (initRule.rename (fun | 0 => P.initParams (Fin.last k_init) | 1 => P.curReg : Fin 2 → Fin r))
    P.allocSpan
  initSetup := .seq
    (initRule.rename (fun | 0 => P.initParams (Fin.last k_init) | 1 => P.curReg : Fin 2 → Fin r))
    P.initSetup
  code := P.code
  frontierReg := P.frontierReg
  baseReg := P.baseReg
  initParams j := P.initParams (Fin.castSucc j)
  curReg := P.curReg
  zeroReg := P.zeroReg
  oneReg := P.oneReg
  incCur := P.incCur
  input := P.input
  output := P.output

/-- Shared `span_exec` transport across `SubroutineCode.bindLastInitParam`, reused by deterministic
and randomized certificate combinators. -/
theorem SubroutineCode.bindLastInitParam_span_exec {B : Basis} {r k_init w base space spanTime v
    T_init : ℕ} {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ}
    (hcl : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup)
    (hpc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg])
    {initRule : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j))
    (hspan : ∀ {x : Data r}, x.Bounded w → x.regs P.frontierReg = base →
      (∀ j, x.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j) →
      ∃ x₁, ExecWithin w P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
        ∀ j, x₁.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j)
    {x : Data r} (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs ((P.bindLastInitParam initRule).initParams j) = params j) :
    ∃ x₁, ExecWithin w (P.bindLastInitParam initRule).allocSpan x x₁ (T_init + spanTime) ∧
      x₁.mem = x.mem ∧ x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
      ∀ j, x₁.regs ((P.bindLastInitParam initRule).initParams j) = params j := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl hpc
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ :=
    WordSize.runWidthRule_execWithin (hpc (Fin.last k_init)).1 hinit hx
  obtain ⟨x₁, hx₁, hm₁, hb₁, hfr₁, hpar₁⟩ := hspan hx'b
    ((hout P.frontierReg hlast_fr.symm (Ne.symm hcl.1.2.2.2)).trans hfr)
    (Fin.lastCases (by simpa using hv') fun j => by
      simpa using (hout _ (hlast_par j).symm (hpc (Fin.castSucc j)).1).trans (hpar j))
  exact ⟨x₁, hx'.seq hx₁, hm₁.trans hm', hb₁, hfr₁,
    fun j => by simpa [SubroutineCode.bindLastInitParam] using hpar₁ (Fin.castSucc j)⟩

/-- Shared `initSetup` prefix transport across `SubroutineCode.bindLastInitParam`, yielding an
intermediate state `x'` ready for `P.initSetup`. -/
theorem SubroutineCode.bindLastInitParam_setup_args {B : Basis} {r k_init w base space v
    T_init : ℕ} {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ}
    (hcl : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup)
    (hpc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg])
    {initRule : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j))
    {x₁ : Data r} (hx₁ : x₁.Bounded w) (hb₁ : x₁.regs P.baseReg = base)
    (hfr₁ : x₁.regs P.frontierReg = base + space)
    (hpar₁ : ∀ j, x₁.regs ((P.bindLastInitParam initRule).initParams j) = params j)
    (hz₁ : ∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) :
    ∃ x', ExecWithin w
        (initRule.rename
          (fun | 0 => P.initParams (Fin.last k_init) | 1 => P.curReg : Fin 2 → Fin r))
        x₁ x' T_init ∧
      x'.Bounded w ∧ x'.mem = x₁.mem ∧ x'.regs P.baseReg = base ∧
      x'.regs P.frontierReg = base + space ∧
      (∀ j, x'.regs (P.initParams j) = Fin.snoc (α := fun _ => ℕ) params v j) ∧
      ∀ a ∈ (Block.mk base space).footprint, x'.mem a = 0 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl hpc
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ :=
    WordSize.runWidthRule_execWithin (hpc (Fin.last k_init)).1 hinit hx₁
  refine ⟨x', hx', hx'b, hm',
    (hout P.baseReg hlast_base.symm (Ne.symm hcl.1.2.2.1)).trans hb₁,
    (hout P.frontierReg hlast_fr.symm (Ne.symm hcl.1.2.2.2)).trans hfr₁,
    Fin.lastCases (by simpa using hv') fun j => by
      simpa using (hout _ (hlast_par j).symm (hpc (Fin.castSucc j)).1).trans (hpar₁ j),
    fun a ha => (congrFun hm' a).trans (hz₁ a ha)⟩

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any `SubroutineBase` via a
write-free 2-register initializer rule `initRule`, preserving `space`, `charge`, `rep`, and `code`.
-/
@[expose] def SubroutineBase.bindLastInitParam {B : Basis} {r k_init w base v T_init : ℕ}
    {State : Type*} {O : Type*} {Result : O → Type*} {valid : State → O → Prop}
    {P : SubroutineCode B r (k_init + 1)} {params : Fin k_init → ℕ} {s₀ : State}
    (C : SubroutineBase P Result valid w base (Fin.snoc params v) s₀)
    (initRule : Code B 2)
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    SubroutineBase (P.bindLastInitParam initRule) Result valid w base params s₀ where
  space := C.space
  spanTime := T_init + C.spanTime
  setupTime := T_init + C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  rep := C.rep
  potential := C.potential
  encode := C.encode
  argMatch := C.argMatch
  decode := C.decode
  bounded := C.bounded
  arguments_fit := C.arguments_fit
  encode_matches := C.encode_matches
  rep_supported := C.rep_supported
  potential_supported := C.potential_supported
  clear_nodup := C.clear_nodup
  params_not_clear j := C.params_not_clear (Fin.castSucc j)
  incCur_eval := C.incCur_eval
  span_exec hx hfr hpar := P.bindLastInitParam_span_exec C.clear_nodup C.params_not_clear hinit
    hlast_fr hlast_par C.span_exec hx hfr hpar
  setup_exec hx₁ hb₁ hfr₁ hpar₁ hz₁ := by
    obtain ⟨x', hx', hx'b, hm', hb', hfr', hpar', hz'⟩ :=
      P.bindLastInitParam_setup_args C.clear_nodup C.params_not_clear hinit hlast_base hlast_fr
        hlast_par hx₁ hb₁ hfr₁ hpar₁ hz₁
    obtain ⟨y, hy, hfry, hrep, hpot, hmod⟩ := C.setup_exec hx'b hb' hfr' hpar' hz'
    exact ⟨y, hx'.seq hy, hfry, hrep, hpot, hm' ▸ hmod⟩

end Cslib.WordRAM

universe u v z

/-- Eliminate the trailing initialization parameter `Fin.last k_init` of any `StateTransitionImpl`
via a write-free 2-register initializer rule `initRule`, preserving `space`, `charge`, `rep`, and
`code` across arbitrary bases `B`. -/
@[expose] def Cslib.DataStructure.WordRAM.StateTransitionImpl.bindLastInitParam
    {B : Cslib.WordRAM.Basis} {r_ds k_init w base v T_init : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds (k_init + 1)}
    {D : Cslib.DataStructure.StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Cslib.DataStructure.WordRAM.StateTransitionImpl P D w base (Fin.snoc params v) s₀)
    (initRule : Cslib.WordRAM.Code B 2)
    (hinit : ∀ x : Cslib.WordRAM.Data 2, x.Bounded w →
      ∃ y, Cslib.WordRAM.ExecWithin w initRule x y T_init ∧ y.mem = x.mem ∧ y.regs 0 = v)
    (hlast_base : P.initParams (Fin.last k_init) ≠ P.baseReg)
    (hlast_fr : P.initParams (Fin.last k_init) ≠ P.frontierReg)
    (hlast_par : ∀ j : Fin k_init,
      P.initParams (Fin.last k_init) ≠ P.initParams (Fin.castSucc j)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl (P.bindLastInitParam initRule) D w base params
      s₀ where
  toSubroutineBase :=
    C.toSubroutineBase.bindLastInitParam initRule hinit hlast_base hlast_fr hlast_par
  step_exec := C.step_exec

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize
open Cslib.WordRAM.Multiword (radix value Bounded value_congr value_eq_zero_of_forall one_lt_radix
  radix_fits)
open Cslib.WordRAM.Multiword.Exact (clearCode isRegOnly_clearCode exec_clearCode)
open Cslib.WordRAM.Multiword.Schoolbook (registers)
open Cslib.DataStructure Cslib.DataStructure.WordRAM

attribute [local wram_arith] multiScratchCount multiRegs bidirRegs multiStepFactor
  Cslib.WordRAM.Multiword.Exact.divModSteps

/-! ## §1. Shared bidirectional lane layout and register-only I/O bridge -/

/-- Caller-facing single-word lane for logical register `i : Fin r` inside `multiRegs r d + r`. -/
abbrev lane (r d : ℕ) (i : Fin r) : Fin (multiRegs r d + r) :=
  Fin.natAdd (multiRegs r d) i

/-- Instruction budget for packing `k` single-word lanes into `d`-limb registers. -/
abbrev packSteps (d k : ℕ) : ℕ := k * (3 * d + 8)

/-- Instruction budget for unpacking `k` `d`-limb registers into single-word lanes. -/
abbrev unpackSteps (d k : ℕ) : ℕ := k * (10 * d + 17)

/-- Combined per-call instruction budget for lane packing and unpacking. -/
abbrev ioOverhead (d k_in k_out : ℕ) : ℕ := packSteps d k_in + unpackSteps d k_out

/-- Per-source-step instruction dilation of deterministic `compileCode`. -/
abbrev detStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then singleStepFactor else multiStepFactor C maxBits

/-- Per-call runtime-dispatch and bidirectional conversion overhead of deterministic `compileCode`.
-/
abbrev detBodyOverhead (r C w₁ w₂ : ℕ) : ℕ :=
  if w₁ ≤ w₂ then r * (13 * (3 * C) + 25) + 3 else 2

private theorem one_le_detStepFactor (C w₁ w₂ maxBits : ℕ) : 1 ≤ detStepFactor C w₁ w₂ maxBits := by
  simp only [detStepFactor, singleStepFactor, multiStepFactor]
  split_ifs
  · omega
  · omega

/-- Logical registers with indices in `regs` overwritten from the caller-facing lanes of `phys`. -/
@[expose] def updateFromLanes (r d : ℕ) (regs : List (Fin r))
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) : Data r where
  regs j := if j ∈ regs then phys (lane r d j) else src.regs j
  mem := src.mem

/-- Updating lanes preserves every source register outside `regs`. -/
theorem updateFromLanes_of_not_mem {r d : ℕ} {regs : List (Fin r)}
    {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r} {j : Fin r} (hj : j ∉ regs) :
    (updateFromLanes r d regs phys src).regs j = src.regs j := by
  simp [updateFromLanes, hj]

/-- Updating all registers flagged by `input` reproduces `src.prepare input`. -/
theorem updateFromLanes_eq_prepare {r d : ℕ} {regs : List (Fin r)} {input : Fin r → Bool}
    (hcov : ∀ i, input i = true → i ∈ regs) (honly : ∀ i ∈ regs, input i = true)
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) :
    updateFromLanes r d regs phys src = src.prepare input (fun i => phys (lane r d i)) := by
  ext j
  · cases hj : input j with
    | false =>
      have hnm : j ∉ regs := fun hm => by simpa [hj] using honly j hm
      simp [updateFromLanes, hj, hnm]
    | true => simp [updateFromLanes, hj, hcov j hj]
  · rfl

/-- Decode the multi-limb prefix of `z : Data (multiRegs r d + r)` into a logical `Data r`, filling
addresses `≥ S` with `0`. -/
@[expose] def fixedDecode (r d base S w₁ w₂ : ℕ) (z : Data (multiRegs r d + r)) : Data r where
  regs i := value (radix w₂) (z.comap (Fin.castAdd r)) (multiLimbList r d i)
  mem a := if a < S then readWord base w₁ w₂ z.mem a else 0

/-- `fixedDecode` recovers `src` under `MultiRel` whenever `src.mem` vanishes at addresses `≥ S`. -/
theorem fixedDecode_eq {r d base S w₁ w₂ : ℕ} {src : Data r} {z : Data (multiRegs r d + r)}
    (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (htail : ∀ a, S ≤ a → src.mem a = 0) :
    fixedDecode r d base S w₁ w₂ z = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [fixedDecode]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

/-- Combine upper access bound `base + packedWords S w₁ w₂` and lower-prefix preservation `< base`
into `Modifies` on the tight packed block footprint. -/
theorem modifies_packed {base S w₁ w₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : ∀ a < base, m₂ a = m₁ a) (hhi : ∀ a, base + packedWords S w₁ w₂ ≤ a → m₂ a = m₁ a) :
    Modifies (Block.mk base (packedWords S w₁ w₂)).footprint m₁ m₂ := by
  intro a ha
  simp only [Block.mem_footprint, Block.Owns] at ha
  rcases lt_or_ge a base with h | h
  · exact hlo a h
  · exact hhi a (by omega)

private def splitScratchToLimb (r d : ℕ) (dst : Fin r) : Code .exact (multiRegs r d) :=
  .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega)))
    (copyFromScratch r d 5 (by omega) dst)

private theorem splitScratchToLimb_isRegOnlyCode (r d : ℕ) (dst : Fin r) :
    IsRegOnlyCode (splitScratchToLimb r d dst) :=
  ⟨isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
    copyFromScratch_isRegOnlyCode r d 5 (by omega) dst⟩

private theorem splitScratchToLimb_exec {r d base S w₁ w₂ v : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r)
    (hx4 : x.regs (multiScratch r d ⟨4, by wram_omega⟩) = v) (hv₁ : Fits w₁ v) :
    ∃ y, ExecWithin w₂ (splitScratchToLimb r d dst) x y (3 * d + 7) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  let fS := scratchEmbed r d (d + 5) (by omega)
  have hfS := scratchEmbed_injective r d (d + 5) (by omega)
  obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (x.comap fS)
    (by simpa [fS, scratchEmbed, splitWordIn] using hrel.tgt_bounded.1 _)
  have h1 := hz.rename hfS
  let u := z.extend fS x
  have hrel_u : MultiRel r d base S w₁ w₂ src u := multiRel_frame_ge hrel
    (h1.bounded hrel.tgt_bounded) (fun j hj => Function.extend_apply' _ _ _ fun ⟨_, hm⟩ => by
      fin_index [fS, multiScratch]) hzm
  have hmap : (List.ofFn (scratchSlice r d 5 d (by omega))).map u.regs =
      (splitWordOut d).map z.regs := List.ext_getElem (by simp [splitWordOut, registers])
    fun m hm _ => by
      have hm' : m < d := by simpa using hm
      simp only [List.getElem_map, List.getElem_ofFn, u, Data.extend, splitWordOut, registers]
      exact (congrArg (Function.extend fS z.regs x.regs)
        (Fin.ext (by dsimp [fS, scratchEmbed, scratchSlice, multiScratch]; omega))).trans
        (hfS.extend_apply z.regs x.regs ⟨5 + m, by omega⟩)
  have hv_eq : value (radix w₂) u (List.ofFn (scratchSlice r d 5 d (by omega))) = v := by
    simp only [value] at hzval ⊢
    rw [hmap, hzval]
    simpa [fS, scratchEmbed, splitWordIn, hx4] using Nat.mod_eq_of_lt (lt_of_lt_of_le hv₁ hcap)
  obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (w₁ := w₁) (L := 0) (by omega : 5 + d ≤ _)
    hrel_u dst hv₁ (bounded_of_map_eq hmap hzb) hv_eq
  exact ⟨y, (h1.seq hy.toExecWithin).mono (by omega), hry, hym.trans hzm⟩

private def packOneLane (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)) (lane r d i)))
    ((splitScratchToLimb r d i).rename (Fin.castAdd r))

/-- Pack the listed caller-facing single-word lanes `lane r d i` into their `d`-limb registers. -/
def packSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (packSelectedRegs r d rest) (packOneLane r d i)

/-- `packSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem packSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (packSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i rest ih =>
    exact ⟨ih, trivial, isRegOnlyCode_rename _ _ (splitScratchToLimb_isRegOnlyCode r d i)⟩

/-- Packing `regs` updates `MultiRel` via `updateFromLanes` in `packSteps d regs.length` steps,
preserving memory and every caller-facing lane. -/
theorem packSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (regs : List (Fin r)) {src : Data r}
    {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r)))
    (hfit : ∀ i ∈ regs, Fits w₁ (x.regs (lane r d i))) :
    ∃ y, ExecWithin w₂ (packSelectedRegs r d regs) x y (packSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ (∀ j, y.regs (lane r d j) = x.regs (lane r d j)) ∧
      MultiRel r d base S w₁ w₂ (updateFromLanes r d regs x.regs src)
        (y.comap (Fin.castAdd r)) := by
  induction regs with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, fun _ => rfl, hrel⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hul, hru⟩ := ih fun j hj => hfit j (List.mem_cons_of_mem _ hj)
    let slot4 := Fin.castAdd r (multiScratch r d ⟨4, by wram_omega⟩)
    let u₁ := u.set slot4 (x.regs (lane r d i))
    have hc : ExecWithin (B := .exact) w₂ (.op (.copy slot4 (lane r d i))) u u₁ 1 := by
      simpa [u₁, hul i] using ExecWithin.copy (B := .exact) (w := w₂) (x := u)
        (d := slot4) (s := lane r d i)
    have hru₁ : MultiRel r d base S w₁ w₂ (updateFromLanes r d rest x.regs src)
        (u₁.comap (Fin.castAdd r)) := multiRel_frame_ge hru ((hc.bounded hub).comap _)
      (fun j hj => Function.update_of_ne (by fin_index [slot4, multiScratch]) _ _) rfl
    obtain ⟨v, hv, hrv, hvm⟩ := splitScratchToLimb_exec hw₂ hcap hru₁ i (by simp [u₁, slot4])
      (hfit i List.mem_cons_self)
    have hinj := Fin.castAdd_injective (multiRegs r d) r
    have hall : ExecWithin w₂ (packSelectedRegs r d (i :: rest)) x (v.extend (Fin.castAdd r) u₁)
        (packSteps d (i :: rest).length) := (hu.seq (hc.seq (hv.rename hinj))).mono
      (by simp only [packSteps, List.length_cons, Nat.succ_mul]; omega)
    have hsrc_eq : (updateFromLanes r d rest x.regs src).set i (x.regs (lane r d i)) =
        updateFromLanes r d (i :: rest) x.regs src := by
      ext j
      · by_cases hji : j = i <;> simp [hji, updateFromLanes]
      · rfl
    refine ⟨v.extend (Fin.castAdd r) u₁, hall, hall.bounded hxb, hvm.trans hum, fun j => ?_, ?_⟩
    · rw [Data.extend_regs_of_forall_ne _ _ _ fun _ => by fin_index [lane]]
      exact (Function.update_of_ne (by fin_index [slot4, lane, multiRegs, multiScratch,
        multiScratchCount]) _ _).trans (hul j)
    · simpa only [Data.comap_extend hinj, hsrc_eq] using hrv

private def unpackOneToReg (r d : ℕ) (i : Fin r) (dst : Fin (multiRegs r d + r)) :
    Code .exact (multiRegs r d + r) :=
  .seq ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) <|
  .seq ((assembleLimbsCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega))) <|
  .op (.copy dst (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)))

private theorem unpackOneToReg_isRegOnlyCode (r d : ℕ) (i : Fin r)
    (dst : Fin (multiRegs r d + r)) : IsRegOnlyCode (unpackOneToReg r d i dst) :=
  ⟨isRegOnlyCode_rename _ _ (copyToScratch_isRegOnlyCode r d i 9 (by omega)),
    isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d), trivial⟩

/-- Unpack the listed `d`-limb logical registers into their caller-facing single-word lanes
`lane r d i`, saturating values `≥ 2 ^ w₂` to `2 ^ w₂ - 1`. -/
def unpackSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (unpackSelectedRegs r d rest) (unpackOneToReg r d i (lane r d i))

/-- `unpackSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem unpackSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (unpackSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i rest ih => exact ⟨ih, unpackOneToReg_isRegOnlyCode r d i (lane r d i)⟩

private theorem unpackOneToReg_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (i : Fin r)
    (dst : Fin (multiRegs r d + r))
    (hdst_low : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 → Fin.castAdd r j ≠ dst)
    {src : Data r} {u : Data (multiRegs r d + r)} (hub : u.Bounded w₂)
    (hru : MultiRel r d base S w₁ w₂ src (u.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackOneToReg r d i dst) u y (10 * d + 17) ∧
      y.Bounded w₂ ∧ y.mem = u.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      y.regs dst = min (src.regs i) (2 ^ w₂ - 1) ∧
      ∀ j, lane r d j ≠ dst → y.regs (lane r d j) = u.regs (lane r d j) := by
  have hinj := Fin.castAdd_injective (multiRegs r d) r
  obtain ⟨v, hv, hvm, hvmap, hvfr⟩ := copyToScratch_exec (w₂ := w₂) (L := 0) (off := 9) (by omega) i
    (u.comap (Fin.castAdd r))
  let u₁ := v.extend (Fin.castAdd r) u
  let fA := Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega)
  have hfA := hinj.comp (scratchEmbed_injective r d (d + 9) (by omega))
  have hma : (assembleIn d).map (u₁.comap fA).regs =
      (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs := by
    rw [← hvmap]
    exact List.ext_getElem (by simp [assembleIn, registers]) fun m hm _ => by
      have hm' : m < d := by simpa [assembleIn, registers] using hm
      simp only [assembleIn, registers, List.getElem_map, List.getElem_ofFn, Data.comap_regs, fA,
        Function.comp_apply, u₁, Data.extend]
      exact (hinj.extend_apply v.regs u.regs _).trans
        (congrArg v.regs (by fin_index))
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ :=
    assembleLimbsCode_exec hw₂ (u₁.comap fA) (bounded_of_map_eq hma (hru.limbs_bounded i))
  let u₂ := z.extend fA u₁
  have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)) =
      min (src.regs i) (2 ^ w₂ - 1) := by
    have h := hfA.extend_apply z.regs u₁.regs (assembleOut d)
    exact (h.trans hzout).trans (congrArg (min · (2 ^ w₂ - 1))
      ((congrArg (Nat.ofDigits (radix w₂)) hma).trans (hru.reg_eq i)))
  let y := u₂.set dst (min (src.regs i) (2 ^ w₂ - 1))
  have hcp : ExecWithin (B := .exact) w₂
      (.op (.copy dst (Fin.castAdd r (multiScratch r d ⟨5, by wram_omega⟩)))) u₂ y 1 := by
    dsimp only [y]
    rw [← hu₂_5]
    exact ExecWithin.copy
  have hall : ExecWithin w₂ (unpackOneToReg r d i dst) u y (10 * d + 17) :=
    ((hv.toExecWithin.rename hinj).seq ((hz.rename hfA).seq hcp)).mono (by omega)
  have hlow : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 →
      y.regs (Fin.castAdd r j) = u.regs (Fin.castAdd r j) := fun j hj => by
    simp only [y, Data.set_regs, Function.update_of_ne (hdst_low j hj)]
    rw [Data.extend_regs_of_forall_ne _ _ _ fun _ =>
        by fin_index [fA, Function.comp, scratchEmbed, multiScratch],
      Data.extend_regs_of_eq hinj _ _ j _ rfl, hvfr j (.inl (by omega))]
    rfl
  refine ⟨y, hall, hall.bounded hub, hzm.trans hvm,
    multiRel_frame_ge hru ((hall.bounded hub).comap _) hlow (hzm.trans hvm), by simp [y],
    fun j hne => ?_⟩
  simp only [y, Data.set_regs, Function.update_of_ne hne]
  rw [Data.extend_regs_of_forall_ne _ _ _ fun _ =>
      by fin_index [fA, Function.comp, lane, multiRegs, multiScratchCount],
    Data.extend_regs_of_forall_ne _ _ _ fun _ => by fin_index [lane]]

/-- Unpacking `regs` preserves `MultiRel`, memory, and lanes outside `regs`, and sets `lane r d i`
to `min (src.regs i) (2 ^ w₂ - 1)` for every `i ∈ regs`. -/
theorem unpackSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (regs : List (Fin r))
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackSelectedRegs r d regs) x y (unpackSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ regs, y.regs (lane r d i) = min (src.regs i) (2 ^ w₂ - 1)) ∧
      (∀ j ∉ regs, y.regs (lane r d j) = x.regs (lane r d j)) := by
  induction regs with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, hrel, (fun _ h => nomatch h),
      fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hru, huin, huout⟩ := ih
    obtain ⟨y, hy, hyb, hym, hry, hyi, hyl⟩ :=
      unpackOneToReg_exec hw₂ i (lane r d i) (fun j _ => by fin_index [lane]) hub hru
    have hstep : ExecWithin w₂ (unpackSelectedRegs r d (i :: rest)) x y
        (unpackSteps d (i :: rest).length) :=
      (hu.seq hy).mono (by
        simp only [unpackSteps, List.length_cons, Nat.succ_mul]
        omega)
    refine ⟨y, hstep, hyb, hym.trans hum, hry, fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | hrest
      · exact hyi
      · by_cases hji : j = i
        · exact hji ▸ hyi
        · exact (hyl j (by fin_index [lane])).trans (huin j hrest)
    · simp only [List.mem_cons, not_or] at hj
      exact (hyl j (by fin_index [lane])).trans (huout j hj.2)

/-! ### Shared lane calling-convention adapters -/

/-- Lift a source register input mask to the caller-facing upper lanes of `multiRegs r d + r`. -/
@[expose] def laneInput (r d : ℕ) (input : Fin r → Bool) (q : Fin (multiRegs r d + r)) : Bool :=
  if h : multiRegs r d ≤ q.val then input ⟨q.val - multiRegs r d, by omega⟩ else false

/-- Lift a source argument encoder to the caller-facing upper lanes (`0` elsewhere). -/
@[expose] def laneEncode {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ)
    (o : O) (q : Fin (multiRegs r d + r)) : ℕ :=
  if h : multiRegs r d ≤ q.val then encode o ⟨q.val - multiRegs r d, by omega⟩ else 0

/-- Lift an inline argument-matching predicate to the caller-facing upper lanes. -/
@[expose] def laneArgMatch {O : Type*} (r d w₁ : ℕ) (input : Fin r → Bool)
    (encode : O → Fin r → ℕ) (argMatch : O → (Fin r → ℕ) → Prop)
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Prop :=
  (∀ rv : Fin r → ℕ, (∀ i, input i = true → rv i = regs (lane r d i)) → argMatch o rv) ∧
  (∀ i, input i = true → Fits w₁ (regs (lane r d i)) ∨ regs (lane r d i) = encode o i)

/-- Decode operation observations from the unpacked single-word lanes listed in `outRegs`. -/
@[expose] def laneDecode {O : Type*} {Result : O → Type*} (r d : ℕ) (outRegs : List (Fin r))
    (decode : (o : O) → (Fin r → ℕ) → Option (Result o))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Option (Result o) :=
  decode o fun i => if i ∈ outRegs then regs (lane r d i) else 0

@[simp]
theorem laneInput_castAdd (r d : ℕ) (input : Fin r → Bool) (j : Fin (multiRegs r d)) :
    laneInput r d input (Fin.castAdd r j) = false := by
  simp [laneInput, show ¬multiRegs r d ≤ j.val by omega]

@[simp]
theorem laneInput_lane (r d : ℕ) (input : Fin r → Bool) (i : Fin r) :
    laneInput r d input (lane r d i) = input i := by
  simp [laneInput, lane]

@[simp]
theorem laneEncode_lane {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ) (o : O) (i : Fin r) :
    laneEncode r d encode o (lane r d i) = encode o i := by
  simp [laneEncode, lane]

theorem laneEncode_fit {O : Type*} {r d w₂ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
    {o : O} (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) {q : Fin (multiRegs r d + r)}
    (hq : laneInput r d input q = true) : Fits w₂ (laneEncode r d encode o q) := by
  unfold laneInput at hq
  split_ifs at hq with h
  · simpa [laneEncode, h] using hfit ⟨q.val - multiRegs r d, by omega⟩ hq

theorem laneEncode_matches {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {argMatch : O → (Fin r → ℕ) → Prop}
    (henc : ∀ (o : O) (regs : Fin r → ℕ),
      argMatch o (fun i => if input i then encode o i else regs i))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) :
    laneArgMatch r d w₁ input encode argMatch o
      (fun q => if laneInput r d input q = true then laneEncode r d encode o q else regs q) := by
  refine ⟨fun rv hrv => ?_, fun i hi => Or.inr (by simp [hi])⟩
  have heq : rv = fun i => if input i then encode o i else rv i := funext fun i => by
    cases hi : input i <;> simp [hi, hrv]
  exact heq ▸ henc o rv

theorem laneArgMatch_fits {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
    {argMatch : O → (Fin r → ℕ) → Prop} {o : O} {regs : Fin (multiRegs r d + r) → ℕ}
    (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    (hfit : ∀ i, input i = true → Fits w₁ (encode o i)) {inRegs : List (Fin r)}
    (honly : ∀ i ∈ inRegs, input i = true) :
    ∀ i ∈ inRegs, Fits w₁ (regs (lane r d i)) := fun i hi =>
  (harg.2 i (honly i hi)).elim id fun heq => heq ▸ hfit i (honly i hi)

theorem laneArgMatch_update {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {argMatch : O → (Fin r → ℕ) → Prop} {o : O}
    {regs : Fin (multiRegs r d + r) → ℕ} (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    {inRegs : List (Fin r)} (hcov : ∀ i, input i = true → i ∈ inRegs) (src : Data r) :
    argMatch o (updateFromLanes r d inRegs regs src).regs :=
  harg.1 _ fun i hi => by simp [updateFromLanes, hcov i hi]

theorem laneDecode_eq {O : Type*} {Result : O → Type*} {r d w₂ : ℕ} {outRegs : List (Fin r)}
    {decode : (o : O) → (Fin r → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) → decode o r₁ = decode o r₂)
    {o : O} {phys : Fin (multiRegs r d + r) → ℕ} {virt : Fin r → ℕ}
    (hmatch : ∀ i ∈ outRegs, phys (lane r d i) = min (virt i) (2 ^ w₂ - 1))
    (hfit : ∀ i ∈ outRegs, Fits w₂ (virt i)) :
    laneDecode r d outRegs decode o phys = decode o virt :=
  hout_cov o _ _ fun i hi => by
    simp [hi, hmatch i hi, Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit i hi))]

/-- Preparing caller-facing lanes preserves `Bounded w₂` and `MultiRel`, and packing `inRegs`
afterwards matches `src.prepare input (encode o)`. -/
theorem prepare_lane_spec {O : Type*} {r d base S w₁ w₂ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {inRegs : List (Fin r)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) {src : Data r} {z : Data (multiRegs r d + r)}
    (o : O) (hzb : z.Bounded w₂) (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) :
    let z' := z.prepare (laneInput r d input) (laneEncode r d encode o)
    z'.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ src (z'.comap (Fin.castAdd r)) ∧
      updateFromLanes r d inRegs z'.regs src = src.prepare input (encode o) := by
  have hpb : (z.prepare (laneInput r d input) (laneEncode r d encode o)).Bounded w₂ :=
    ⟨fun q => by
      dsimp only [Data.prepare]
      split_ifs with hq
      · exact laneEncode_fit hfit hq
      · exact hzb.1 q, hzb.2⟩
  refine ⟨hpb, multiRel_frame_ge hrel (hpb.comap _) (fun j _ => by
    simp [Data.prepare, laneInput_castAdd]) rfl, ?_⟩
  rw [updateFromLanes_eq_prepare hin_cov hin_only]
  ext j
  · cases hj : input j <;> simp [Data.prepare, laneInput_lane, laneEncode_lane, hj]
  · rfl

/-- Updating only `inRegs ⊆ {i | input i = true}` with `w₁`-fitting lane values leaves non-input
registers untouched and preserves `Data.Bounded w₁`. -/
theorem updateFromLanes_frame_bounded {r d w₁ : ℕ} {input : Fin r → Bool} {inRegs : List (Fin r)}
    (hin_only : ∀ i ∈ inRegs, input i = true) {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r}
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (phys (lane r d i))) (hsrc : src.Bounded w₁) :
    (∀ i, input i = false → (updateFromLanes r d inRegs phys src).regs i = src.regs i) ∧
      (updateFromLanes r d inRegs phys src).Bounded w₁ :=
  ⟨fun _ hi => updateFromLanes_of_not_mem fun hm => by simpa [hi] using hin_only _ hm,
    ⟨fun i => by dsimp only [updateFromLanes]; split_ifs with hi; exacts [hfit_in i hi, hsrc.1 i],
      hsrc.2⟩⟩

/-! ### Shared fixed-memory representation and subroutine initialization gadgets -/

/-- Fixed-memory representation invariant induced on `Data (multiRegs r d + r)` by `MultiRel` and
`fixedDecode`. -/
@[expose] def fixedRep {State : Type u} (r d base S w₁ w₂ : ℕ) (rep : State → Data r → Prop)
    (s : State) (z : Data (multiRegs r d + r)) : Prop :=
  z.Bounded w₂ ∧
  MultiRel r d base S w₁ w₂ (fixedDecode r d base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
  rep s (fixedDecode r d base S w₁ w₂ z)

theorem fixedDecode_congr {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a) :
    fixedDecode r d base S w₁ w₂ z' = fixedDecode r d base S w₁ w₂ z := by
  ext i
  · exact value_congr fun j _ => hreg (Fin.castAdd r j) (laneInput_castAdd r d input j)
  · dsimp only [fixedDecode]
    split_ifs with hi
    · exact readWord_congr hw₂ (fun a hlo hhi =>
        hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)) hi
    · rfl

theorem fixedRep_supported {State : Type u} {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {rep : State → Data r → Prop} {s : State}
    {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a)
    (hb' : z'.Bounded w₂) (hr : fixedRep r d base S w₁ w₂ rep s z) :
    fixedRep r d base S w₁ w₂ rep s z' := by
  have hd := fixedDecode_congr (S := S) (w₁ := w₁) (w₂ := w₂) hw₂ hreg hmem
  have hm := hr.2.1
  have hrq : ∀ j : Fin (multiRegs r d), z'.regs (Fin.castAdd r j) = z.regs (Fin.castAdd r j) :=
    fun j => hreg _ (laneInput_castAdd r d input j)
  refine ⟨hb', ⟨hb'.comap _, hd ▸ hm.src_regs_lt, (hrq _).trans hm.base_eq,
    (hrq _).trans hm.width_eq, fun i j hj => by
      simpa only [Data.comap_regs, hrq j] using hm.limbs_bounded i j hj,
    fun i => (value_congr fun j _ => hrq j).trans (hd ▸ hm.reg_eq i),
    hd ▸ hm.packed.congr hw₂ fun a hlo hhi =>
      (hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)).symm⟩, hd ▸ hr.2.2⟩

/-- Persistent base-address register for fixed-memory adjusted subroutines. -/
abbrev subBaseReg (r d : ℕ) : Fin (multiRegs r d + r) := Fin.castAdd r (multiBaseReg r d)

/-- Persistent logical-width register for fixed-memory adjusted subroutines. -/
abbrev subWidthReg (r d : ℕ) : Fin (multiRegs r d + r) := Fin.castAdd r (multiWidthReg r d)

/-- Initialization frontier register for fixed-memory adjusted subroutines. -/
abbrev subFrontierReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨0, by wram_omega⟩)

/-- Loop cursor register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subCurReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨1, by wram_omega⟩)

/-- Zero scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subZeroReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨2, by wram_omega⟩)

/-- One scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subOneReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨3, by wram_omega⟩)

/-- Initialization parameter register map appending `subWidthReg` (carrying `w₁`) after the
`k_init` lifted caller-facing parameter lanes. -/
@[expose] def uniformInitParams {r k_init : ℕ} (d : ℕ) (initParams : Fin k_init → Fin r) :
    Fin (k_init + 1) → Fin (multiRegs r d + r) :=
  Fin.snoc (fun j => lane r d (initParams j)) (subWidthReg r d)

/-- Every slot in `uniformInitParams d initParams` is distinct from `subBaseReg r d`. -/
theorem uniformInitParams_ne_subBaseReg {r d k_init : ℕ} (initParams : Fin k_init → Fin r)
    (j : Fin (k_init + 1)) : uniformInitParams d initParams j ≠ subBaseReg r d := by
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · dsimp only [uniformInitParams]
    rw [Fin.snoc_last]
    fin_index [subWidthReg, multiWidthReg, subBaseReg, multiBaseReg]
  · dsimp only [uniformInitParams]
    rw [Fin.snoc_castSucc]
    fin_index [lane, subBaseReg, multiBaseReg, multiRegs, multiScratchCount]

theorem subClear_nodup (r d : ℕ) :
    [subCurReg r d, subZeroReg r d, subOneReg r d, subBaseReg r d, subFrontierReg r d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    fin_index [subCurReg, subZeroReg, subOneReg, subBaseReg, subFrontierReg, multiBaseReg,
      multiScratch]

theorem subParams_not_clear {r d k_init : ℕ} (initParams : Fin k_init → Fin r)
    (j : Fin (k_init + 1)) :
    uniformInitParams d initParams j ∉ [subCurReg r d, subZeroReg r d, subOneReg r d] := by
  refine Fin.lastCases ?_ (fun i => ?_) j <;>
    simp only [uniformInitParams, Fin.snoc_last, Fin.snoc_castSucc, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
  · refine ⟨?_, ?_, ?_⟩ <;>
      fin_index [subWidthReg, multiWidthReg, subCurReg, subZeroReg, subOneReg, multiScratch]
  · refine ⟨?_, ?_, ?_⟩ <;>
      fin_index [lane, subCurReg, subZeroReg, subOneReg, multiScratch, multiRegs, multiScratchCount]

private theorem eval_exactAdd {n w₂ : ℕ} {d i j : Fin n} {x : Data n}
    (hfit : Fits w₂ (x.regs i + x.regs j)) :
    (Op.exactBin .add d i j).eval w₂ x = some (x.set d (x.regs i + x.regs j)) := by
  simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some]
  exact Data.put_of_fits hfit

theorem subIncCur_eval {r d w₂ : ℕ} {x : Data (multiRegs r d + r)}
    (h1 : x.regs (subOneReg r d) = 1) (hfit : Fits w₂ (x.regs (subCurReg r d) + 1)) :
    (Op.exactBin .add (subCurReg r d) (subCurReg r d) (subOneReg r d)).eval w₂ x =
      some (x.set (subCurReg r d) (x.regs (subCurReg r d) + 1)) := by
  simpa only [h1] using eval_exactAdd (d := subCurReg r d) (i := subCurReg r d) (j := subOneReg r d)
    (x := x) (by rwa [h1])

/-- Instruction bound for `setFrontierFromLimb`. -/
abbrev setFrontierLimbSteps (d : ℕ) : ℕ := 10 * d + 37

/-- Instruction bound for clearing `r * d` logical limbs and packing `k_init` parameters. -/
abbrev uniformInitPrefixSteps (r d k_init : ℕ) : ℕ := r * d + packSteps d k_init

/-- Additive overhead of `uniformAllocSpan` outside `detStepFactor * cert.spanTime`. -/
abbrev uniformSpanOverhead (r cap k_init w₁ w₂ : ℕ) : ℕ :=
  1 + uniformInitPrefixSteps r (3 * cap) k_init + detBodyOverhead r cap w₁ w₂ +
    unpackSteps (3 * cap) k_init + setFrontierLimbSteps (3 * cap)

/-- Additive deterministic setup overhead outside the scaled `detStepFactor * spanTime` and
`detStepFactor * setupTime` terms. -/
abbrev detSetupOverhead (r C k_init w₁ w₂ : ℕ) : ℕ :=
  uniformInitPrefixSteps r (3 * C) k_init + detBodyOverhead r C w₁ w₂ +
    detBodyOverhead r C w₁ w₂ + setFrontierLimbSteps (3 * C)

private def packedEndBody {n : ℕ} (pBase pFrontier pCur p0 p1 : Fin n) : Code .exact n :=
  .seq (.op (.exactWidth p1)) <|
  .seq (.op (.exactBin .div pCur p0 p1)) <|
  .seq (.op (.exactBin .mul pCur pFrontier pCur)) <|
  .seq (.op (.exactBin .add pCur pBase pCur)) <|
  .seq (.op (.exactBin .mod p0 p0 p1)) <|
  .seq (.op (.exactBin .div p1 pFrontier p1)) <|
  .seq (.op (.exactBin .mul p1 p1 p0)) <|
  .seq (.op (.exactBin .add pCur pCur p1)) <|
  .seq (.op (.exactWidth p1)) <|
  .seq (.op (.exactBin .mod pFrontier pFrontier p1)) <|
  .seq (.op (.exactBin .mul pFrontier pFrontier p0)) <|
  .seq (.op (.exactBin .div p0 pFrontier p1)) <|
  .seq (.op (.exactBin .add pCur pCur p0)) <|
  .seq (.op (.exactBin .mod pFrontier pFrontier p1)) <|
  .seq (.op (.const p0 0)) <|
  .seq (.branch (.lt p0 pFrontier)
    (.seq (.op (.const p0 1)) (.op (.exactBin .add pCur pCur p0)))
    .skip) <|
  .op (.copy pFrontier pCur)

private def packedEndFiveReg {n : ℕ} (pBase pFrontier pCur p0 p1 : Fin n)
    (loadW : Code .exact n) : Code .exact n :=
  .seq loadW (packedEndBody pBase pFrontier pCur p0 p1)

private theorem packedEndFiveReg_isRegOnlyCode {n : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    {loadW : Code .exact n} (h0 : IsRegOnlyCode loadW) :
    IsRegOnlyCode (packedEndFiveReg pBase pFrontier pCur p0 p1 loadW) := by
  refine ⟨h0, ?_⟩
  simp [packedEndBody, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]

private theorem packedWords_decomp {N w₁ w₂ : ℕ} (hw₂ : 0 < w₂) :
    packedWords N w₁ w₂ =
      N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂) + ((N % w₂) * (w₁ % w₂)) / w₂ +
        if (N * w₁) % w₂ = 0 then 0 else 1 := by
  rw [packedWords_eq_div_add_ite hw₂, mul_div_decomp hw₂]
  omega

private theorem packedEndBody_exec {n w₂ base N w₁ : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) (h0 : x.regs p0 = w₁) :
    ∃ y, ExecWithin w₂ (packedEndBody pBase pFrontier pCur p0 p1) x y 19 ∧ y.mem = x.mem ∧
      y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hc0, hc1, hcb, hcf⟩, ⟨h01, h0b, h0f⟩, ⟨h1b, h1f⟩, hbf, -⟩ := hnd
  have htot := packedWords_decomp (N := N) (w₁ := w₁) hw₂
  have hfit' : Fits w₂ (base + (N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂) +
      ((N % w₂) * (w₁ % w₂)) / w₂ + if (N * w₁) % w₂ = 0 then 0 else 1)) := htot ▸ hfit
  have hrem_eq : ((N % w₂) * (w₁ % w₂)) % w₂ = (N * w₁) % w₂ := by rw [← Nat.mul_mod]
  have hw₂f : Fits w₂ w₂ := fits_self w₂
  have h1f' : Fits w₂ 1 := Nat.one_lt_two_pow (by omega)
  have hq : Fits w₂ (w₁ / w₂) := (h0 ▸ hx.1 p0).of_le (Nat.div_le_self _ _)
  have hmul1 : Fits w₂ (N * (w₁ / w₂)) := by fits
  have hadd1 : Fits w₂ (base + N * (w₁ / w₂)) := by fits
  have hw1m : Fits w₂ (w₁ % w₂) := hw₂f.of_le (Nat.mod_lt w₁ hw₂).le
  have hNd : Fits w₂ (N / w₂) := (hfr ▸ hx.1 pFrontier).of_le (Nat.div_le_self _ _)
  have hNm : Fits w₂ (N % w₂) := hw₂f.of_le (Nat.mod_lt N hw₂).le
  have hrmod : Fits w₂ ((N % w₂) * (w₁ % w₂)) :=
    Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.mod_mul_lt_two_pow hw₂
      (Nat.le_of_lt (Nat.mod_lt w₁ hw₂)) N
  have hrmd : Fits w₂ (((N % w₂) * (w₁ % w₂)) / w₂) := hrmod.of_le (Nat.div_le_self _ _)
  have hrmm : Fits w₂ (((N % w₂) * (w₁ % w₂)) % w₂) := hw₂f.of_le (Nat.mod_lt _ hw₂).le
  have hmid1 : Fits w₂ ((N / w₂) * (w₁ % w₂)) := by fits
  have hmid2 : Fits w₂ (base + N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂)) := by fits
  have hmid3 : Fits w₂ (base + N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂) +
      ((N % w₂) * (w₁ % w₂)) / w₂) := by fits
  refine WP.exists_execWithin ?_
  wram_exec [packedEndBody, hbase, hfr, h0, hw₂f, h1f', hq, hmul1, hadd1, hw1m, hNd, hNm, hrmod,
    hrmd, hrmm, hmid1, hmid2, hmid3]
  all_goals
    wram_simp [hrem_eq]
    refine ⟨by wram_simp [hbase], ?_, fun q hq' => ?_⟩
    · rw [htot]
      split_ifs <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      wram_simp [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2]

private theorem packedEndFiveReg_exec {n w₂ base N w₁ T_w : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    {loadW : Code .exact n} (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N)
    (hload : ∃ v, ExecWithin w₂ loadW x v T_w ∧ v.mem = x.mem ∧ v.regs p0 = w₁ ∧
      ∀ q, q ∉ [p0, p1] → v.regs q = x.regs q) :
    ∃ y, ExecWithin w₂ (packedEndFiveReg pBase pFrontier pCur p0 p1 loadW) x y (T_w + 19) ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  obtain ⟨_, ⟨_, h0b, h0f⟩, ⟨h1b, h1f⟩, _, -⟩ := hnd'
  obtain ⟨v, hv, hvm, hv0, hv_out⟩ := hload
  obtain ⟨y, hy, hym, hyb, hyf, hy_out⟩ := packedEndBody_exec hnd hw₂ hfit (hv.bounded hx)
    ((hv_out pBase (by simp [Ne.symm h0b, Ne.symm h1b])).trans hbase)
    ((hv_out pFrontier (by simp [Ne.symm h0f, Ne.symm h1f])).trans hfr) hv0
  exact ⟨y, hv.seq hy, hym.trans hvm, hyb, hyf, fun q hq =>
    (hy_out q hq).trans (hv_out q (by simp_all))⟩

/-- Overflow-free packed-end gadget reading `w₁` from register `pWidth` (`20` instructions). -/
def packedEndReg {n : ℕ} (pBase pFrontier pCur p0 p1 pWidth : Fin n) : Code .exact n :=
  packedEndFiveReg pBase pFrontier pCur p0 p1 (.op (.copy p0 pWidth))

/-- `packedEndReg` performs only register instructions. -/
theorem packedEndReg_isRegOnlyCode {n : ℕ} (pBase pFrontier pCur p0 p1 pWidth : Fin n) :
    IsRegOnlyCode (packedEndReg pBase pFrontier pCur p0 p1 pWidth) :=
  packedEndFiveReg_isRegOnlyCode trivial

/-- Execute `packedEndReg` in `20` instructions without touching memory or any register outside
`[pCur, p0, p1, pFrontier]`. -/
theorem packedEndReg_exec {n w₂ base N w₁ : ℕ} {pBase pFrontier pCur p0 p1 pWidth : Fin n}
    (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) (hw : x.regs pWidth = w₁) :
    ∃ y, ExecWithin w₂ (packedEndReg pBase pFrontier pCur p0 p1 pWidth) x y 20 ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q :=
  packedEndFiveReg_exec (T_w := 1) hnd hw₂ hfit hx hbase hfr
    ⟨x.set p0 w₁, by
      simpa [hw] using (ExecWithin.copy (B := .exact) (w := w₂) (x := x) (d := p0) (s := pWidth)),
      rfl, by simp, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        exact Function.update_of_ne hq.1 _ _⟩

/-- Five-register overflow-free packed-end gadget computing `w₁` once from a register-only width
rule `initW : Code .exact 2` (`T_w + 19` steps, using only `[pCur, p0, p1, pBase, pFrontier]`). -/
def packedEndWithWidthRule {n : ℕ} (pBase pFrontier pCur p0 p1 : Fin n) (initW : Code .exact 2) :
    Code .exact n :=
  packedEndFiveReg pBase pFrontier pCur p0 p1
    (initW.rename (fun | 0 => p0 | 1 => p1 : Fin 2 → Fin n))

/-- `packedEndWithWidthRule` performs only register instructions whenever `initW` does. -/
theorem packedEndWithWidthRule_isRegOnlyCode {n : ℕ} (pBase pFrontier pCur p0 p1 : Fin n)
    {initW : Code .exact 2} (hreg : IsRegOnlyCode initW) :
    IsRegOnlyCode (packedEndWithWidthRule pBase pFrontier pCur p0 p1 initW) :=
  packedEndFiveReg_isRegOnlyCode (isRegOnlyCode_rename _ _ hreg)

/-- Execute `packedEndWithWidthRule` in `T_w + 19` instructions using only the five registers
`[pCur, p0, p1, pBase, pFrontier]`. -/
theorem packedEndWithWidthRule_exec {n w₂ base N w₁ T_w : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    {initW : Code .exact 2} (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup)
    (hreg : IsRegOnlyCode initW) (hw₂ : 0 < w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) :
    ∃ y, ExecWithin w₂ (packedEndWithWidthRule pBase pFrontier pCur p0 p1 initW) x y (T_w + 19) ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q := by
  have h01 : p0 ≠ p1 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact hnd.2.1.1
  obtain ⟨v, hv, _, hm, hv0, hout⟩ := runWidthRule_execBounded (L := 0) h01 hreg hinit hx
  exact packedEndFiveReg_exec hnd hw₂ hfit hx hbase hfr
    ⟨v, hv.toExecWithin, hm, hv0, fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      exact hout q hq.1 hq.2⟩

/-- Unpack logical register `frontierReg` into `subFrontierReg` and compute
`subFrontierReg ← subBaseReg + packedWords (src.regs frontierReg) w₁ w₂` uniformly at runtime
(`10 * d + 37` register-only instructions), preserving `MultiRel`, memory, and all caller lanes. -/
def setFrontierFromLimb (r d : ℕ) (frontierReg : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (unpackOneToReg r d frontierReg (subFrontierReg r d))
    (packedEndReg (subBaseReg r d) (subFrontierReg r d) (subCurReg r d) (subZeroReg r d)
      (subOneReg r d) (subWidthReg r d))

/-- `setFrontierFromLimb` executes only register instructions. -/
theorem setFrontierFromLimb_isRegOnlyCode (r d : ℕ) (frontierReg : Fin r) :
    IsRegOnlyCode (setFrontierFromLimb r d frontierReg) :=
  ⟨unpackOneToReg_isRegOnlyCode r d frontierReg (subFrontierReg r d), packedEndReg_isRegOnlyCode ..⟩

/-- Execute `setFrontierFromLimb`, setting `subFrontierReg = base + packedWords N w₁ w₂` where
`N = src.regs frontierReg` while preserving `MultiRel`, `Bounded w₂`, memory, and every caller
lane. -/
theorem setFrontierFromLimb_exec {r d base S N w₁ w₂ : ℕ} (frontierReg : Fin r) (hw₂ : 2 ≤ w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂))
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r)))
    (hsrc_fr : src.regs frontierReg = N) :
    ∃ y, ExecWithin w₂ (setFrontierFromLimb r d frontierReg) x y (setFrontierLimbSteps d) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ y.regs (subFrontierReg r d) = base + packedWords N w₁ w₂ ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      ∀ j, y.regs (lane r d j) = x.regs (lane r d j) := by
  have hN_fit : Fits w₂ N :=
    (le_or_gt w₁ w₂).elim (fun h => (hsrc_fr ▸ hrel.src_regs_lt frontierReg).mono h) fun h =>
      hfit.of_le ((le_packedWords_of_le (by omega) h.le).trans (Nat.le_add_left _ _))
  obtain ⟨u, hu, hub, hum, hru, hufr, hul⟩ := unpackOneToReg_exec hw₂ frontierReg
    (subFrontierReg r d) (fun j hj => by fin_index [subFrontierReg, multiScratch]) hxb hrel
  have hufr' : u.regs (subFrontierReg r d) = N :=
    hufr.trans (by rw [hsrc_fr, Nat.min_eq_left (Nat.le_sub_one_of_lt hN_fit)])
  obtain ⟨y, hy, hym, _, hyfr, hy_out⟩ := packedEndReg_exec (subClear_nodup r d) (by omega) hfit
    hub hru.base_eq hufr' hru.width_eq
  refine ⟨y, (hu.seq hy).mono (by simp [setFrontierLimbSteps]), hy.bounded hub,
    hym.trans hum, hyfr, multiRel_frame_ge hru ((hy.bounded hub).comap _) (fun j hj => hy_out _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        fin_index [subCurReg, subZeroReg, subOneReg, subFrontierReg, multiScratch])) hym,
    fun j => (hy_out _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        fin_index [lane, subCurReg, subZeroReg, subOneReg, subFrontierReg, multiScratch,
          multiRegs, multiScratchCount])).trans
      (hul j (by fin_index [lane, subFrontierReg, multiScratch, multiRegs, multiScratchCount]))⟩

/-- Uniform register-only initialization prefix clearing all `r * d` logical limbs and packing
`initParams` from caller-facing lanes (`r * d + packSteps d k_init` steps), leaving `subBaseReg`
and `subWidthReg` untouched. -/
private def uniformInitPrefix (r d k_init : ℕ) (initParams : Fin k_init → Fin r) :
    Code .exact (multiRegs r d + r) :=
  .seq (clearCode (List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by wram_omega))))
    (packSelectedRegs r d (List.ofFn initParams))

/-- `uniformInitPrefix` executes only register instructions. -/
private theorem uniformInitPrefix_isRegOnlyCode (r d k_init : ℕ)
    (initParams : Fin k_init → Fin r) :
    IsRegOnlyCode (uniformInitPrefix r d k_init initParams) :=
  ⟨isRegOnly_clearCode _, packSelectedRegs_isRegOnlyCode r d _⟩

/-- Execute `uniformInitPrefix` in `uniformInitPrefixSteps r d k_init` register-only steps,
producing a `MultiRel` state with empty logical memory, `initParams` loaded from caller lanes, and
every remaining logical register set to `0`. Guards `hparams_w₁` by `w₁ < w₂ →` (when `w₂ ≤ w₁`,
`Fits w₁ (params j)` follows from `hx` and `hpar`). -/
private theorem uniformInitPrefix_exec {r d k_init base w₁ w₂ : ℕ}
    (initParams : Fin k_init → Fin r) {params : Fin k_init → ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    {x : Data (multiRegs r d + r)} (hx : x.Bounded w₂) (hb : x.regs (subBaseReg r d) = base)
    (hw : x.regs (subWidthReg r d) = w₁)
    (hpar : ∀ j, x.regs (lane r d (initParams j)) = params j) :
    ∃ u xVirt,
      ExecWithin w₂ (uniformInitPrefix r d k_init initParams) x u
        (uniformInitPrefixSteps r d k_init) ∧
      u.Bounded w₂ ∧ u.mem = x.mem ∧
      MultiRel r d base 0 w₁ w₂ xVirt (u.comap (Fin.castAdd r)) ∧
      xVirt.Bounded w₁ ∧ (∀ i, i ∉ List.ofFn initParams → xVirt.regs i = 0) ∧
      (∀ j, xVirt.regs (initParams j) = params j) ∧
      xVirt.mem = fun _ => 0 := by
  let clearDs := List.ofFn (Fin.castLE (show r * d ≤ multiRegs r d + r by wram_omega))
  obtain ⟨u₁, h1, hz₁, hm₁, hp₁⟩ := exec_clearCode (w := w₂) clearDs x
  have hp₁_ge (i : Fin (multiRegs r d + r)) (hi : r * d ≤ i.val) : u₁.regs i = x.regs i :=
    hp₁ i fun hm => let ⟨k, hk⟩ := List.mem_ofFn.mp hm
      absurd (congrArg Fin.val hk ▸ hi) (Nat.not_le_of_lt k.isLt)
  have hlimb_z (i : Fin r) (j : _) (hj : j ∈ multiLimbList r d i) :
      u₁.regs (Fin.castAdd r j) = 0 :=
    let ⟨k, hk⟩ := List.mem_ofFn.mp hj
    hk ▸ hz₁ _ (List.mem_ofFn.mpr ⟨⟨_, multiLimb_lt r d i k⟩, Fin.ext rfl⟩)
  have h0_rel : MultiRel r d base 0 w₁ w₂ ⟨fun _ => 0, fun _ => 0⟩ (u₁.comap (Fin.castAdd r)) :=
    ⟨(h1.bounded hx).comap _, fun _ => fits_zero w₁,
      (hp₁_ge _ (by simp [multiBaseReg])).trans hb, (hp₁_ge _ (by simp [multiWidthReg])).trans hw,
      fun i j hj => by simpa [hlimb_z i j hj] using Nat.zero_lt_of_lt (one_lt_radix hw₂),
      fun i => value_eq_zero_of_forall fun j hj => hlimb_z i j hj,
      packedMem_zero (by omega) fun _ hlo hhi =>
        absurd (by simpa [packedWords_zero] using hhi) (Nat.not_lt_of_ge hlo)⟩
  have hl₁_par (j : Fin k_init) : u₁.regs (lane r d (initParams j)) = params j :=
    (hp₁_ge _ (by fin_index [lane, multiRegs])).trans (hpar j)
  have hmem_fit : ∀ i ∈ List.ofFn initParams, Fits w₁ (u₁.regs (lane r d i)) := fun _ hi =>
    let ⟨j, hj⟩ := List.mem_ofFn.mp hi
    hj ▸ hl₁_par j ▸ (lt_or_ge w₁ w₂).elim (fun h => hparams_w₁ h j) fun h =>
      (hpar j ▸ hx.1 _).mono h
  obtain ⟨u, h2, hbu, hmu, _, hru⟩ := packSelectedRegs_exec hw₂ hcap (List.ofFn initParams)
    (h1.bounded hx) h0_rel hmem_fit
  refine ⟨u, _, (h1.seq h2).mono (by simp [clearDs, uniformInitPrefixSteps]), hbu, hmu.trans hm₁,
    hru, ⟨fun i => dite (i ∈ List.ofFn initParams)
      (fun hi => by simpa only [updateFromLanes, hi, ↓reduceIte] using hmem_fit i hi)
      (fun hi => by simpa only [updateFromLanes, hi, ↓reduceIte] using fits_zero w₁),
      fun _ => fits_zero w₁⟩,
    fun _ hi => ite_eq_right hi, fun j => by simp [updateFromLanes, hl₁_par j], rfl⟩

/-- Zero-memory-access bound on `P.allocSpan` from `srcBase = 0` (`frontierReg = 0`), required to
lift `P.allocSpan` uniformly at runtime without touching memory outside `[base, base + packed)`. -/
abbrev SpanAccessHyp {B : Basis} {r k_init : ℕ} (P : SubroutineCode B r k_init)
    (w₁ : ℕ) (params : Fin k_init → ℕ) : Prop :=
  ∀ {x y : Data r} {n : ℕ}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
    (∀ j, x.regs (P.initParams j) = params j) →
    Exec w₁ P.allocSpan x y n → ExecBoundedExact w₁ 0 P.allocSpan x y n

/-- Shared uniform span prelude clearing logical limbs, packing `initParams`, and running
`compileCode isExact cap allocSpan` directly at runtime. -/
def uniformSpanPrefix (isExact : Bool) (cap r k_init : ℕ) (initParams : Fin k_init → Fin r)
    (allocSpan : Code (wordBasis isExact) r) : Code .exact (bidirRegs r cap) :=
  .seq (uniformInitPrefix r (3 * cap) k_init initParams) (compileCode isExact cap allocSpan)

/-- Execute `uniformSpanPrefix` on memory zeroed across `[base, base + packedWords S w₁ w₂)`
(vacuous at `S = 0`), lifting `P.allocSpan` from `srcBase = 0` with zero memory modifications. -/
theorem uniformSpanPrefix_execBounded {isExact : Bool}
    {cap r k_init base S space spanTime w₁ w₂ : ℕ}
    (P : SubroutineCode (wordBasis isExact) r k_init) {params : Fin k_init → ℕ}
    (hw₂ : 2 ≤ w₂) (hcap_le : w₁ ≤ cap * w₂)
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_exec : ∀ {x : Data r}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w₁ P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
        ∀ j, x₁.regs (P.initParams j) = params j)
    (hspan_acc : SpanAccessHyp P w₁ params)
    {x : Data (bidirRegs r cap)} (hx : x.Bounded w₂)
    (hb : x.regs (subBaseReg r (3 * cap)) = base)
    (hpar : ∀ j, x.regs (uniformInitParams (3 * cap) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, x.mem a = 0) :
    ∃ v x₁,
      ExecBounded w₂ (base + packedWords S w₁ w₂)
        (uniformSpanPrefix isExact cap r k_init P.initParams P.allocSpan) x v
        (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
          (uniformInitPrefixSteps r (3 * cap) k_init + detBodyOverhead r cap w₁ w₂)) ∧
      v.Bounded w₂ ∧ v.mem = x.mem ∧
      MultiRel r (3 * cap) base S w₁ w₂ x₁ (v.comap (Fin.castAdd r)) ∧
      x₁.Bounded w₁ ∧ x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
      (∀ j, x₁.regs (P.initParams j) = params j) ∧ x₁.mem = fun _ => 0 := by
  have hpar_j j : x.regs (lane r (3 * cap) (P.initParams j)) = params j := by
    simpa [uniformInitParams] using hpar (Fin.castSucc j)
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxV0, hxVp, hxVm⟩ :=
    uniformInitPrefix_exec P.initParams hw₂
      (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hcap_le)) hparams_w₁ hx hb
      (by simpa [uniformInitParams] using hpar (Fin.last k_init)) hpar_j
  have hxVf : xV.regs P.frontierReg = 0 := dite (P.frontierReg ∈ List.ofFn P.initParams)
    (fun hi => let ⟨j, hj⟩ := List.mem_ofFn.mp hi
      hj ▸ (hxVp j).trans (hpar_frontier j hj))
    (hxV0 _)
  obtain ⟨x₁, ⟨n, hn, hse⟩, hx₁m, hx₁b, hx₁f, hx₁p⟩ := hspan_exec hxVb hxVf hxVp
  obtain ⟨v, ⟨m, hm, hex⟩, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hcap_le
    (by simpa [packedWords_zero] using (hb ▸ hx.1 (subBaseReg r (3 * cap))).le) hub hru
    (hspan_acc hxVb hxVf hxVp hse)
  have hvm_eq : v.mem = x.mem := funext fun a => (lt_or_ge a base).elim
    (fun hlt => (hmv a hlt).trans (congrFun hum a))
    fun hge => (hex.mem_eq_of_ge (by simpa [packedWords_zero] using hge)).trans (congrFun hum a)
  have h2 : ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCode isExact cap P.allocSpan) u v
      (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
        detBodyOverhead r cap w₁ w₂) :=
    ⟨m, by simp only [detStepFactor, detBodyOverhead]; split_ifs at hm ⊢ <;> nlinarith,
      hex.mono_bound (by rw [packedWords_zero, Nat.add_zero]; exact Nat.le_add_right _ _)⟩
  exact ⟨v, x₁, ((ExecBounded.of_execWithin_regOnly (L := base + packedWords S w₁ w₂)
      (uniformInitPrefix_isRegOnlyCode ..) hpre).seq h2).mono (by omega), hvb, hvm_eq,
    ⟨hrv.tgt_bounded, hrv.src_regs_lt, hrv.base_eq, hrv.width_eq, hrv.limbs_bounded, hrv.reg_eq,
      by rw [hx₁m, hxVm]; exact packedMem_zero (by omega) fun a hlo hhi =>
        (congrFun hvm_eq a).trans (hz a (by simp only [Block.mem_footprint, Block.Owns]; omega))⟩,
    hse.bounded hxVb, hx₁b, hx₁f, hx₁p, hx₁m.trans hxVm⟩

/-- Uniform write-free `allocSpan` lifting `P.allocSpan` directly at runtime from `srcBase = 0`
and computing `subFrontierReg ← base + packedWords space w₁ w₂` via `setFrontierFromLimb`
(constant AST size independent of `w₁, w₂, base, space`). -/
def uniformAllocSpan (isExact : Bool) (cap r k_init : ℕ) (frontierReg : Fin r)
    (initParams : Fin k_init → Fin r) (allocSpan : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r cap) :=
  .seq (.op (.copy (subBaseReg r (3 * cap)) (subFrontierReg r (3 * cap)))) <|
  .seq (uniformSpanPrefix isExact cap r k_init initParams allocSpan) <|
  .seq (unpackSelectedRegs r (3 * cap) (List.ofFn initParams))
    (setFrontierFromLimb r (3 * cap) frontierReg)

/-- Execute `uniformAllocSpan` under tight address bound `base` (so `0` memory accesses at
`base = 0`) without modifying memory, setting `subBaseReg = base`,
`subFrontierReg = base + packedWords space w₁ w₂`, and preserving `subWidthReg = w₁` and all
caller-facing parameter lanes. -/
theorem uniformAllocSpan_exec {isExact : Bool} {cap r k_init base space spanTime w₁ w₂ : ℕ}
    (P : SubroutineCode (wordBasis isExact) r k_init) {params : Fin k_init → ℕ}
    (hw₂ : 2 ≤ w₂) (hcap_le : w₁ ≤ cap * w₂)
    (hfit_end : Fits w₂ (base + packedWords space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_exec : ∀ {x : Data r}, x.Bounded w₁ → x.regs P.frontierReg = 0 →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ x₁, ExecWithin w₁ P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
        x₁.regs P.baseReg = 0 ∧ x₁.regs P.frontierReg = space ∧
        ∀ j, x₁.regs (P.initParams j) = params j)
    (hspan_acc : SpanAccessHyp P w₁ params)
    {x : Data (bidirRegs r cap)} (hx : x.Bounded w₂)
    (hfr : x.regs (subFrontierReg r (3 * cap)) = base)
    (hpar : ∀ j, x.regs (uniformInitParams (3 * cap) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j) :
    ∃ x₁, ExecBounded w₂ base
        (uniformAllocSpan isExact cap r k_init P.frontierReg P.initParams P.allocSpan)
        x x₁ (detStepFactor cap w₁ w₂ (maxConstBits P.allocSpan) * spanTime +
          uniformSpanOverhead r cap k_init w₁ w₂) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r (3 * cap)) = base ∧
      x₁.regs (subFrontierReg r (3 * cap)) = base + packedWords space w₁ w₂ ∧
      ∀ j, x₁.regs (uniformInitParams (3 * cap) P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) params w₁ j := by
  let x₀ := x.set (subBaseReg r (3 * cap)) base
  have he0 : ExecWithin (B := .exact) w₂
      (.op (.copy (subBaseReg r (3 * cap)) (subFrontierReg r (3 * cap)))) x x₀ 1 := by
    simpa only [x₀, hfr] using (ExecWithin.copy (B := .exact) (w := w₂) (x := x)
      (d := subBaseReg r (3 * cap)) (s := subFrontierReg r (3 * cap)))
  have hpar₀ (j : Fin (k_init + 1)) : x₀.regs (uniformInitParams (3 * cap) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j := by
    simpa only [x₀, Data.set_regs] using
      (Function.update_of_ne (uniformInitParams_ne_subBaseReg P.initParams j) base x.regs).trans
        (hpar j)
  obtain ⟨v, xV, hv, hvb, hvm, hrv, _, _, hxVf, hxVp, _⟩ :=
    uniformSpanPrefix_execBounded (base := base) (S := 0) P hw₂ hcap_le hparams_w₁ hpar_frontier
      hspan_exec hspan_acc (he0.bounded hx) (by simp [x₀]) hpar₀
      (fun _ ha => by
        simp [packedWords_zero, Block.mem_footprint, Block.Owns] at ha
        omega)
  obtain ⟨u, hu, hub, hum, hru, hu_in, _⟩ :=
    unpackSelectedRegs_exec hw₂ (List.ofFn P.initParams) hvb hrv
  obtain ⟨y, hy, _, hym, hyfr, hry, hyl⟩ :=
    setFrontierFromLimb_exec P.frontierReg hw₂ hfit_end hub hru hxVf
  have hb0 : ExecBounded (B := .exact) w₂ base
      (.op (.copy (subBaseReg r (3 * cap)) (subFrontierReg r (3 * cap)))) x x₀ 1 :=
    ExecBounded.of_execWithin_regOnly trivial he0
  rw [packedWords_zero, Nat.add_zero] at hv
  have hbu := ExecBounded.of_execWithin_regOnly (L := base) (unpackSelectedRegs_isRegOnlyCode ..) hu
  have hby := ExecBounded.of_execWithin_regOnly (L := base)
    (setFrontierFromLimb_isRegOnlyCode ..) hy
  refine ⟨y, (hb0.seq (hv.seq (hbu.seq hby))).mono (by
      simp only [uniformSpanOverhead, List.length_ofFn]
      omega),
    hym.trans (hum.trans hvm), hry.base_eq, hyfr, Fin.lastCases ?_ fun j => ?_⟩
  · simpa [uniformInitParams] using hry.width_eq
  · simp only [uniformInitParams, Fin.snoc_castSucc]
    have hpar_j : x.regs (lane r (3 * cap) (P.initParams j)) = params j := by
      simpa [uniformInitParams] using hpar (Fin.castSucc j)
    rw [hyl (P.initParams j), hu_in _ (List.mem_ofFn.mpr ⟨j, rfl⟩), hxVp j,
      Nat.min_eq_left (Nat.le_sub_one_of_lt (hpar_j ▸ hx.1 _))]

/-- Recover `laneArgMatch` once every lane listed in `inRegs` carries `laneEncode`. -/
theorem laneArgMatch_of_inRegs {O : Type*} {r_ds d w₁ : ℕ} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ o (regs : Fin r_ds → ℕ), argMatch o (fun i => if input i then encode o i else regs i))
    {inRegs : List (Fin r_ds)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (o : O) (rv : Fin (multiRegs r_ds d + r_ds) → ℕ)
    (hrv : ∀ i ∈ inRegs, rv (lane r_ds d i) = laneEncode r_ds d encode o (lane r_ds d i)) :
    laneArgMatch r_ds d w₁ input encode argMatch o rv := by
  have hi_eq : ∀ i, input i = true → rv (lane r_ds d i) = encode o i := fun i hi =>
    (hrv i (hin_cov i hi)).trans (laneEncode_lane r_ds d encode o i)
  refine ⟨fun r' hr' => ?_, fun i hi => Or.inr (hi_eq i hi)⟩
  exact (show r' = fun i => if input i then encode o i else r' i from
    funext fun i => by cases hi : input i <;> simp [hi, hr', hi_eq]) ▸ henc o r'

/-! ### Shared parameterized body and subroutine builders -/

/-- Pack `inRegs` from caller-facing lanes, run `compile c` on `multiRegs r d + r` registers, and
unpack `outRegs` back into caller-facing lanes (uniform in `(w₁, w₂, base, space)`). -/
@[expose] def wrapBidirBodyWith {B : Basis} {r : ℕ} (d : ℕ)
    (compile : Code B r → Code .exact (multiRegs r d + r))
    (inRegs outRegs : List (Fin r)) (c : Code B r) : Code .exact (multiRegs r d + r) :=
  .seq (packSelectedRegs r d inRegs) (.seq (compile c) (unpackSelectedRegs r d outRegs))

/-- Build a uniform runtime `initSetup` body modulo `(cap, compile)`: lifts `P.allocSpan` and
`P.initSetup` from `srcBase = 0` and computes `subFrontierReg` from `P.frontierReg` via
`setFrontierFromLimb` (constant AST size independent of `w₁, w₂, base, space`). -/
@[expose] def uniformInitSetupWith (isExact : Bool) (cap : ℕ) {r_ds k_init : ℕ}
    (compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap))
    (frontierReg : Fin r_ds) (initParams : Fin k_init → Fin r_ds)
    (allocSpan initSetup : Code (wordBasis isExact) r_ds) : Code .exact (bidirRegs r_ds cap) :=
  .seq (uniformSpanPrefix isExact cap r_ds k_init initParams allocSpan)
    (.seq (compile initSetup) (setFrontierFromLimb r_ds (3 * cap) frontierReg))

/-- Build a uniform word-size-adjusted `SubroutineCode` modulo `(cap, compile)` reading `w₁` from
its trailing initialization parameter register `subWidthReg` (`k_init + 1` parameters, constant AST
size across all `(w₁, w₂, base, space)`). -/
@[expose] def adjustSubroutineCodeWith (isExact : Bool) (cap : ℕ) {r_ds k_init : ℕ}
    (compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap))
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds cap) (k_init + 1) where
  allocSpan := uniformAllocSpan isExact cap r_ds k_init P.frontierReg P.initParams P.allocSpan
  initSetup := uniformInitSetupWith isExact cap compile P.frontierReg P.initParams P.allocSpan
    P.initSetup
  code := wrapBidirBodyWith (3 * cap) compile inRegs outRegs P.code
  frontierReg := subFrontierReg r_ds (3 * cap)
  baseReg := subBaseReg r_ds (3 * cap)
  initParams := uniformInitParams (3 * cap) P.initParams
  curReg := subCurReg r_ds (3 * cap)
  zeroReg := subZeroReg r_ds (3 * cap)
  oneReg := subOneReg r_ds (3 * cap)
  incCur := .exactBin .add (subCurReg r_ds (3 * cap)) (subCurReg r_ds (3 * cap))
    (subOneReg r_ds (3 * cap))
  input := laneInput r_ds (3 * cap) P.input
  output := lane r_ds (3 * cap) P.output

/-- `subWidthReg r d` is disjoint from `subBaseReg r d`, `subFrontierReg r d`, and every caller lane
`lane r d i`. -/
theorem subWidthReg_disjoint (r d : ℕ) :
    subWidthReg r d ≠ subBaseReg r d ∧ subWidthReg r d ≠ subFrontierReg r d ∧
      ∀ i : Fin r, subWidthReg r d ≠ lane r d i :=
  ⟨by fin_index [subWidthReg, multiWidthReg, subBaseReg, multiBaseReg],
   by fin_index [subWidthReg, multiWidthReg, subFrontierReg, multiScratch],
   fun _ => by fin_index [subWidthReg, multiWidthReg, lane, multiRegs, multiScratchCount]⟩

/-- Frontier-bounded `initSetup` prefix transport across `SubroutineCode.bindLastInitParam` for
`adjustSubroutineCodeWith` and any register-only 2-register width rule `initW : Code .exact 2`,
shared by deterministic and randomized width-rule register-reduction wrappers. -/
theorem adjustSubroutineCodeWith_bindLastInitParam_setup_args_bounded {isExact : Bool}
    {cap r_ds k_init base space w₁ w₂ T_w : ℕ}
    {compile : Code (wordBasis isExact) r_ds → Code .exact (bidirRegs r_ds cap)}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {inRegs outRegs : List (Fin r_ds)}
    {params : Fin k_init → ℕ} {initW : Code .exact 2}
    (hreg : IsRegOnlyCode initW)
    (hinitW : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    {x₂ : Data (bidirRegs r_ds cap)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * cap)) = base)
    (hfr₂ : x₂.regs (subFrontierReg r_ds (3 * cap)) = base + space)
    (hpar₂ : ∀ j, x₂.regs (((adjustSubroutineCodeWith isExact cap compile P inRegs
      outRegs).bindLastInitParam initW).initParams j) = params j)
    (hz₂ : ∀ a ∈ (Block.mk base space).footprint, x₂.mem a = 0) :
    let P' := adjustSubroutineCodeWith isExact cap compile P inRegs outRegs
    ∃ x', ExecBounded w₂ (base + space)
        (initW.rename
          (fun | 0 => P'.initParams (Fin.last k_init) | 1 => P'.curReg : Fin 2 → Fin _))
        x₂ x' T_w ∧
      x'.Bounded w₂ ∧ x'.mem = x₂.mem ∧ x'.regs (subBaseReg r_ds (3 * cap)) = base ∧
      x'.regs (subFrontierReg r_ds (3 * cap)) = base + space ∧
      (∀ j, x'.regs (uniformInitParams (3 * cap) P.initParams j) =
        Fin.snoc (α := fun _ => ℕ) params w₁ j) ∧
      ∀ a ∈ (Block.mk base space).footprint, x'.mem a = 0 := by
  let P' := adjustSubroutineCodeWith isExact cap compile P inRegs outRegs
  have hcl := subClear_nodup r_ds (3 * cap)
  have hpc := subParams_not_clear (d := 3 * cap) P.initParams
  have hdisj := subWidthReg_disjoint r_ds (3 * cap)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcl hpc
  have hlast : P'.initParams (Fin.last k_init) = subWidthReg r_ds (3 * cap) := by
    simp [P', adjustSubroutineCodeWith, uniformInitParams]
  obtain ⟨x', hx', hx'b, hm', hv', hout⟩ := runWidthRule_execBounded (L := base + space)
    (d := P'.initParams (Fin.last k_init)) (s := P'.curReg) (hpc (Fin.last k_init)).1 hreg
    hinitW hx₂
  refine ⟨x', hx', hx'b, hm',
    (hout _ (hlast ▸ hdisj.1).symm (Ne.symm hcl.1.2.2.1)).trans hb₂,
    (hout _ (hlast ▸ hdisj.2.1).symm (Ne.symm hcl.1.2.2.2)).trans hfr₂,
    Fin.lastCases (by simpa [P', adjustSubroutineCodeWith] using hv') fun j => by
      have hne : lane r_ds (3 * cap) (P.initParams j) ≠ P'.initParams (Fin.last k_init) :=
        hlast ▸ (hdisj.2.2 (P.initParams j)).symm
      have hparj : x₂.regs (lane r_ds (3 * cap) (P.initParams j)) = params j := by
        simpa [SubroutineCode.bindLastInitParam, adjustSubroutineCodeWith, uniformInitParams] using
          hpar₂ j
      simpa only [uniformInitParams, Fin.snoc_castSucc] using (hout _ hne (by
        simpa only [P', adjustSubroutineCodeWith, uniformInitParams, Fin.snoc_castSucc] using
          (hpc (Fin.castSucc j)).1)).trans hparj,
    fun a ha => (congrFun hm' a).trans (hz₂ a ha)⟩

/-! ## §2. Deterministic body wrapper, `DynamicProgram`, and `DynamicCertificate` -/

/-- Pack `inRegs` from caller-facing lanes, run `compileCode isExact C c`, and unpack `outRegs`
back into caller-facing lanes (uniform in `(w₁, w₂, base, space)`). -/
@[expose] def wrapBidirBody (isExact : Bool) (C : ℕ) {r : ℕ} (inRegs outRegs : List (Fin r))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  wrapBidirBodyWith (3 * C) (compileCode isExact C) inRegs outRegs c

/-- Frontier-bounded deterministic simulation of `wrapBidirBody` across both `w₁ ≤ w₂` and
`w₂ < w₁ ≤ C * w₂` under tight frontier `base + packedWords S w₁ w₂`. -/
theorem wrapBidirBody_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    (inRegs outRegs : List (Fin r)) {c : Code (wordBasis isExact) r} {src src' : Data r}
    {tgt : Data (bidirRegs r C)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (tgt.regs (lane r (3 * C) i)))
    (h : ExecBoundedExact w₁ S c (updateFromLanes r (3 * C) inRegs tgt.regs src) src' n) :
    let L := base + packedWords S w₁ w₂
    let T := detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
      ioOverhead (3 * C) inRegs.length outRegs.length
    ∃ y, ExecBounded w₂ L (wrapBidirBody isExact C inRegs outRegs c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ outRegs, y.regs (lane r (3 * C) i) = min (src'.regs i) (2 ^ w₂ - 1)) ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint tgt.mem y.mem := by
  let L := base + packedWords S w₁ w₂
  have hcap := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  obtain ⟨u, hu, hub, hum, _, hru⟩ := packSelectedRegs_exec hw₂ hcap inRegs htb hrel hfit_in
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit hub hru h
  obtain ⟨y, hy, hyb, hym, hry, hyout, _⟩ := unpackSelectedRegs_exec hw₂ outRegs hvb hrv
  have h1 := ExecBounded.of_execWithin_regOnly (L := L) (packSelectedRegs_isRegOnlyCode _ _ _) hu
  have h3 := ExecBounded.of_execWithin_regOnly (L := L) (unpackSelectedRegs_isRegOnlyCode _ _ _) hy
  have hall : ExecBounded w₂ L (wrapBidirBody isExact C inRegs outRegs c) tgt y
      (detStepFactor C w₁ w₂ (maxConstBits c) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length) :=
    (h1.seq (hv.seq h3)).mono (by
      simp only [detStepFactor, detBodyOverhead, ioOverhead]
      split_ifs <;> omega)
  obtain ⟨m, hm, hex⟩ := hall
  exact ⟨y, ⟨m, hm, hex⟩, hyb, hry, hyout, modifies_packed
    (fun a ha => (congrFun hym a).trans ((hmv a ha).trans (congrFun hum a)))
    (fun a ha => hex.mem_eq_of_ge ha)⟩

/-- Lift an exact-basis `DynamicProgram` to `Basis.standard`. -/
@[expose] def dynamicProgramToStandard {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r .exact) : DynamicProgram S r .standard where
  code := P.code.mapSimulates .exactStandard
  output := P.output
  input := P.input
  encode := P.encode
  resultBank := P.resultBank
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Compile a standalone `DynamicProgram S r (wordBasis isExact)` onto `bidirRegs r C` registers
over `Basis.exact`, routing `inRegs` and `outRegs` through the upper single-word lanes. -/
@[expose] def adjustDynamicProgram (isExact : Bool) (C : ℕ) {S : PFunctor.{v, 0}} {r : ℕ}
    (P : DynamicProgram S r (wordBasis isExact)) (inRegs outRegs : List (Fin r)) :
    DynamicProgram S (bidirRegs r C) .exact where
  code := wrapBidirBody isExact C inRegs outRegs P.code
  output := lane r (3 * C) P.output
  input := laneInput r (3 * C) P.input
  encode := laneEncode r (3 * C) P.encode
  resultBank t := lane r (3 * C) (P.resultBank t)
  resultType := P.resultType
  resultType_eq := P.resultType_eq

/-- Build a canonical initial `Data (multiRegs r d + r)` representing `x₀ : Data r` on active
prefix `[0, S)` at target base `base` and logical width `w₁`, preserving `bgMem` outside
`[base, base + packedWords S w₁ w₂)`. -/
def initBidirData (r d base S w₁ w₂ : ℕ) (x₀ : Data r) (bgMem : ℕ → ℕ := fun _ => 0) :
    Data (multiRegs r d + r) where
  regs q := multiEncodeRegs r d base w₁ w₂ x₀.regs q.val
  mem := packMemPrefix base S w₁ w₂ x₀.mem bgMem S

/-- `initBidirData` satisfies `Data.Bounded w₂` and `MultiRel` once `base`, `w₁`, and `bgMem` fit
in `w₂` bits and `2 ^ w₁ ≤ radix w₂ ^ d`. -/
theorem initBidirData_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁)
    {x₀ : Data r} (hx₀ : x₀.Bounded w₁) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    let z₀ := initBidirData r d base S w₁ w₂ x₀ bgMem
    z₀.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ x₀ (z₀.comap (Fin.castAdd r)) ∧
      ∀ a, a < base ∨ base + packedWords S w₁ w₂ ≤ a → z₀.mem a = bgMem a := by
  obtain ⟨hp, hmb, hout⟩ :=
    packMemPrefix_spec (base := base) (S := S) (w₁ := w₁) (w₂ := w₂) (srcMem := x₀.mem)
      (bgMem := bgMem) (by omega) S le_rfl
  have hp := hp fun i _ => hx₀.2 i
  have hmb' := hmb fun a _ => hbg a
  have hrb (q : Fin (multiRegs r d + r)) :
      Fits w₂ ((initBidirData r d base S w₁ w₂ x₀ bgMem).regs q) :=
    multiEncodeRegs_fits hbase hw₁_fit x₀.regs q.val
  refine ⟨⟨hrb, hmb'⟩, multiEncodeRegs_multiRel hcap ⟨fun _ => hrb _, hmb'⟩ hx₀.1
    (fun _ _ => rfl) ⟨fun i hi => by
      simpa only [initBidirData, Data.comap_mem, hi, ↓reduceIte] using hp.read_eq i hi,
      hp.mem_lt, hp.trailing⟩, hout⟩

/-- Representation invariant induced on `Data (bidirRegs r C)` for `adjustDynamicCertificate`. -/
@[expose] def bidirDynamicRep {D : StateTransitionSpec.{u, 0, 0}} {r : ℕ}
    (C base S w₁ w₂ : ℕ) (rep : D.State → Data r → Prop) (s : D.State)
    (z : Data (bidirRegs r C)) : Prop :=
  z.Bounded w₂ ∧ ∃ x, rep s x ∧ MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))

/-- `initBidirData` satisfies `bidirDynamicRep` whenever `x₀` satisfies `rep s₀`. -/
theorem initBidirData_rep {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ}
    {rep : D.State → Data r → Prop} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hbase : Fits w₂ base) (hw₁_fit : Fits w₂ w₁) {s₀ : D.State} {x₀ : Data r}
    (hx₀ : x₀.Bounded w₁) (hr : rep s₀ x₀) {bgMem : ℕ → ℕ} (hbg : ∀ a, Fits w₂ (bgMem a)) :
    bidirDynamicRep C base S w₁ w₂ rep s₀ (initBidirData r (3 * C) base S w₁ w₂ x₀ bgMem) :=
  let h := initBidirData_multiRel hw₂ (two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC))
    hbase hw₁_fit hx₀ hbg
  ⟨h.1, x₀, hr, h.2.1⟩

section DynamicCert

variable {D : StateTransitionSpec.{u, 0, 0}} {r C base S w₁ w₂ : ℕ} {P : DynamicProgram D r}
  (cert : DynamicCertificate P w₁) (inRegs outRegs : List (Fin r))
  (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
  (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
  (hin_only : ∀ i ∈ inRegs, P.input i = true)
  (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true → Fits w₂ (P.encode o i))
  (hout_cov : ∀ o t, t < (P.resultType o).words → P.resultBank t ∈ outRegs)
  (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
  (haccess : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
    Exec w₁ P.code (P.prepare o x) y n → ExecBoundedExact w₁ S P.code (P.prepare o x) y n)

include cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂ hout_cov hout_fit_w₂ haccess

/-- Tight frontier-bounded single-step execution theorem backing `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_step_execBounded
    {s : D.State} {z : Data (bidirRegs r C)} {x y : Data r} {n : ℕ} (o : D.Op)
    (hzb : z.Bounded w₂) (hx : cert.rep s x)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ x (z.comap (Fin.castAdd r))) (hv : D.valid s o)
    (hex : Exec w₁ P.code (P.prepare o x) y n) {a : D.Result o}
    (hdec : P.decode o y.regs = some a) :
    let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
    ∃ z' n', n' ≤ detStepFactor C w₁ w₂ (maxConstBits P.code) * n + detBodyOverhead r C w₁ w₂ +
        ioOverhead (3 * C) inRegs.length outRegs.length ∧
      ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code (P'.prepare o z) z' n' ∧
      P'.decode o z'.regs = some a ∧ z'.Bounded w₂ ∧
      MultiRel r (3 * C) base S w₁ w₂ y (z'.comap (Fin.castAdd r)) := by
  let P' := dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)
  have hin_fit : ∀ i, P.input i = true → Fits w₂ (P.encode o i) := fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi
  obtain ⟨hpb, hprel, hprep_eq⟩ := prepare_lane_spec hin_cov hin_only o hzb hrel hin_fit
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, _⟩ :=
    wrapBidirBody_execBounded (isExact := false)
    hw₂ hC hfit inRegs outRegs hpb hprel
    (fun i hi => by
      have hp := hin_only i hi
      simpa [DynamicProgram.prepare, Data.prepare, P', dynamicProgramToStandard,
        adjustDynamicProgram, hp] using cert.arguments_fit o hv i hp)
    (by rw [hprep_eq]; exact haccess o hx hv hex)
  have hfit_y : ∀ i ∈ outRegs, Fits w₂ (y.regs i) := fun i hi =>
    (le_or_gt w₁ w₂).elim
      (fun h => ((hex.bounded (P.prepare_bounded (cert.bounded hx) (cert.arguments_fit o hv))).1
        i).mono h)
      fun h => hout_fit_w₂ h o hx hv hex i hi
  refine ⟨z', n', hn', hrun.mapSimulates .exactStandard, ?_, hz'b, hz'rel⟩
  have hcongr : (P.resultType o).decode (z'.regs ∘ P'.resultBank) 0 =
      (P.resultType o).decode (y.regs ∘ P.resultBank) 0 := ResultType.decode_congr fun t _ ht => by
    have hm := hout_cov o t (by omega)
    simpa [P', dynamicProgramToStandard, adjustDynamicProgram, hz'out _ hm] using
      Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit_y _ hm))
  exact (congrArg (Option.map _) hcongr).trans hdec

/-- Lift a standalone `DynamicCertificate P w₁` bidirectionally to width `w₂` (`2 ≤ w₂`,
`w₁ ≤ C * w₂`; `Fits w₂ w₁` is required to construct an initial `bidirDynamicRep` via
`initBidirData_rep`) over `bidirRegs r C` registers, packing `[0, S)` into
`[base, base + packedWords S w₁ w₂)` given the caller-supplied `ExecBoundedExact w₁ S` access
bound `haccess` and shrinking-regime (`w₂ < w₁ →`) `Fits w₂` bounds on single-word lane inputs
and outputs. -/
@[expose] def adjustDynamicCertificate :
    DynamicCertificate
      (dynamicProgramToStandard (adjustDynamicProgram false C P inRegs outRegs)) w₂ where
  rep := bidirDynamicRep C base S w₁ w₂ cert.rep
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi) hq
  execute o hr hv := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, s', a, n, hex, hstep, hdec, hrep'⟩ := cert.execute o hx hv
    obtain ⟨z', n', _, hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    exact ⟨z', s', a, n', hrun.toExec, hstep, hdec', hz'b, y, hrep', hz'rel⟩

section Bounds

variable {cert} {inRegs outRegs} {hw₂} {hC} {hfit} {hin_cov} {hin_only} {hin_fit_w₂} {hout_cov}
  {hout_fit_w₂} {haccess}

/-- Transport a native `DataStructure.Amortized` bound through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_amortized
    {potential : D.State → Data r → ℕ} {charge : D.State → D.Op → ℕ}
    (hpot_sup : ∀ s x₁ x₂, x₁.regs = x₂.regs → (∀ a < S, x₁.mem a = x₂.mem a) →
      potential s x₁ = potential s x₂)
    (A : DataStructure.Amortized cert.impl DynamicProgram.OperationTrace.instructions
      potential charge) :
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    DataStructure.Amortized
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s z => F * potential s (fixedDecode r (3 * C) base S w₁ w₂ z))
      (fun s o => F * charge s o + ov) where
  step {s z o a z' trace} hr hv he := by
    obtain ⟨hzb, x, hx, hrel⟩ := hr
    obtain ⟨y, _, a₀, n, hex, _, hdec, _⟩ := cert.execute o hx hv
    obtain ⟨ts, hts⟩ := hex.exists_trace
    obtain ⟨s', hstep, hrep', hpot⟩ := A.step hx hv (trace := ⟨n + 1, ts⟩)
      ⟨P.prepare_bounded (cert.bounded hx) (cert.arguments_fit o hv), n, hts, hdec, rfl⟩
    obtain ⟨z₀, n', hn', hrun, hdec', hz'b, hz'rel⟩ :=
      adjustDynamicCertificate_step_execBounded cert inRegs outRegs hw₂ hC hfit hin_cov hin_only
        hin_fit_w₂ hout_cov hout_fit_w₂ haccess o hzb hx hrel hv hex hdec
    obtain ⟨rfl, hinst⟩ := he.eq_of_exec hrun.toExec
    obtain ⟨_, _, _, ha_tr, _⟩ := he
    obtain rfl : a = a₀ := Option.some.inj (ha_tr.symm.trans hdec')
    have hpx := hpot_sup s (fixedDecode r (3 * C) base S w₁ w₂ z) x
      (funext hrel.reg_eq) (fun k hk => by
        simpa only [fixedDecode, Data.comap_mem, hk, ↓reduceIte] using hrel.packed.read_eq k hk)
    have hpy := hpot_sup s' (fixedDecode r (3 * C) base S w₁ w₂ z') y
      (funext hz'rel.reg_eq) (fun k hk => by
        simpa only [fixedDecode, Data.comap_mem, hk, ↓reduceIte] using hz'rel.packed.read_eq k hk)
    have hF : 1 ≤ detStepFactor C w₁ w₂ (maxConstBits P.code) := one_le_detStepFactor ..
    refine ⟨s', hstep, ⟨hz'b, y, hrep', hz'rel⟩, ?_⟩
    rw [hinst, hpx, hpy]
    nlinarith

/-- Transport a worst-case native `DataStructure.Bound` through `adjustDynamicCertificate`. -/
theorem adjustDynamicCertificate_bound
    {charge : D.State → D.Op → ℕ}
    (Bnd : DataStructure.Bound cert.impl DynamicProgram.OperationTrace.instructions charge) :
    DataStructure.Bound
      (adjustDynamicCertificate cert inRegs outRegs hw₂ hC hfit hin_cov hin_only hin_fit_w₂
        hout_cov hout_fit_w₂ haccess).impl
      DynamicProgram.OperationTrace.instructions
      (fun s o => detStepFactor C w₁ w₂ (maxConstBits P.code) * charge s o +
        (detBodyOverhead r C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)) := by
  have hA := adjustDynamicCertificate_amortized (hw₂ := hw₂) (hC := hC) (hfit := hfit)
    (hin_cov := hin_cov) (hin_only := hin_only) (hin_fit_w₂ := hin_fit_w₂) (hout_cov := hout_cov)
    (hout_fit_w₂ := hout_fit_w₂) (haccess := haccess) (potential := fun _ _ => 0)
    (fun _ _ _ _ _ => rfl) ⟨fun hr hv he => by
      obtain ⟨s', hstep, hr'⟩ := cert.impl.correct hr hv he
      exact ⟨s', hstep, hr', by simpa using Bnd hr hv he⟩⟩
  intro s z o a z' trace hr hv he
  obtain ⟨_, _, _, hle⟩ := hA.step hr hv he
  simpa using hle

end Bounds

end DynamicCert

/-! ## §3. Uniform deterministic `SubroutineCode` and `StateTransitionImpl` -/

/-- Uniform deterministic wrapper compiling `P : SubroutineCode (wordBasis isExact) r_ds k_init`
onto `bidirRegs r_ds C` registers over `Basis.exact` with `k_init + 1` initialization parameters
(appending `w₁` in `subWidthReg`). `allocSpan`, `initSetup`, and `code` are all independent of
`(w₁, w₂, base, space)` and pack `[0, space)` tightly into `packedWords space w₁ w₂` words. -/
@[expose] def adjustSubroutineCode (isExact : Bool) (C : ℕ) {r_ds k_init : ℕ}
    (P : SubroutineCode (wordBasis isExact) r_ds k_init) (inRegs outRegs : List (Fin r_ds)) :
    SubroutineCode .exact (bidirRegs r_ds C) (k_init + 1) :=
  adjustSubroutineCodeWith isExact C (compileCode isExact C) P inRegs outRegs

/-- Tight frontier-bounded setup execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_setup_execBounded {isExact : Bool}
    {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    {x₂ : Data (bidirRegs r_ds C)} (hx₂ : x₂.Bounded w₂)
    (hb₂ : x₂.regs (subBaseReg r_ds (3 * C)) = base)
    (hpar₂ : ∀ j, x₂.regs (uniformInitParams (3 * C) P.initParams j) =
      Fin.snoc (α := fun _ => ℕ) params w₁ j)
    (hz₂ : ∀ a ∈ (Block.mk base (packedWords cert.space w₁ w₂)).footprint, x₂.mem a = 0) :
    let S := cert.space
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let P' := adjustSubroutineCode isExact C P inRegs outRegs
    ∃ zOut, ExecBounded w₂ (base + packedWords S w₁ w₂) P'.initSetup x₂ zOut
        (detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
          detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
          detSetupOverhead r_ds C k_init w₁ w₂) ∧
      zOut.regs (subFrontierReg r_ds (3 * C)) = base + packedWords S w₁ w₂ ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s₀ zOut ∧
      F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ zOut) ≤ F * cert.initPotential ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint x₂.mem zOut.mem := by
  let S := cert.space
  let L := base + packedWords S w₁ w₂
  obtain ⟨u, xV, hpre, hub, hum, hru, hxVb, hxVb_r, hxVf_r, hxVp_r, hxVm⟩ :=
    uniformSpanPrefix_execBounded (S := S) P hw₂ hC hparams_w₁ hpar_frontier
      (fun hx hfr hp => by simpa using cert.span_exec hx hfr hp) hspan_acc hx₂ hb₂ hpar₂ hz₂
  have hxVz : ∀ a ∈ (Block.mk 0 S).footprint, xV.mem a = 0 := fun _ _ => congrFun hxVm _
  obtain ⟨y, ⟨ns, hns, hse⟩, hy_fr, hy_rep, hy_pot, hmod_s⟩ :=
    cert.setup_exec hxVb hxVb_r (by simpa using hxVf_r) hxVp_r hxVz
  obtain ⟨v, hv, hvb, hrv, hmv⟩ := compileCode_execBounded hw₂ hC hfit_end.le hub hru
    (hsetup_acc hxVb hxVb_r hxVf_r hxVp_r hxVz hse)
  obtain ⟨zOut, hsuf, hzb, hzm, hzfr, hrz, _⟩ := setFrontierFromLimb_exec P.frontierReg hw₂
    hfit_end hvb hrv (by simpa using hy_fr)
  have h3 := ExecBounded.of_execWithin_regOnly (L := L)
    (setFrontierFromLimb_isRegOnlyCode _ _ _) hsuf
  have hall : ExecBounded w₂ L (adjustSubroutineCode isExact C P inRegs outRegs).initSetup x₂ zOut
      (detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
        detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
        detSetupOverhead r_ds C k_init w₁ w₂) :=
    (hpre.seq (hv.seq h3)).mono (by
      simp only [detStepFactor, detBodyOverhead, detSetupOverhead]
      split_ifs <;> nlinarith)
  have hdec_y : fixedDecode r_ds (3 * C) base S w₁ w₂ zOut = y := fixedDecode_eq hrz fun a ha =>
    (hmod_s a (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans (congrFun hxVm a)
  obtain ⟨m, hm, hex⟩ := hall
  exact ⟨zOut, ⟨m, hm, hex⟩, hzfr, ⟨hzb, hdec_y ▸ hrz, hdec_y ▸ hy_rep⟩,
    hdec_y ▸ Nat.mul_le_mul_left _ hy_pot, modifies_packed
      (fun a ha => (congrFun hzm a).trans ((hmv a ha).trans (congrFun hum a)))
      (fun a ha => hex.mem_eq_of_ge ha)⟩

/-- Tight frontier-bounded single-step execution theorem backing `adjustStateTransition`. -/
theorem adjustStateTransition_step_execBounded {isExact : Bool}
    {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : base + packedWords cert.space w₁ w₂ ≤ 2 ^ w₂)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n)
    {s : D.State} {z : Data (bidirRegs r_ds C)} (o : D.Op)
    (hr : fixedRep r_ds (3 * C) base cert.space w₁ w₂ cert.rep s z)
    (hv : D.valid s o)
    (harg : laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch o z.regs) :
    let S := cert.space
    let F := detStepFactor C w₁ w₂ (maxConstBits P.code)
    let ov := detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length
    let P' := adjustSubroutineCode isExact C P inRegs outRegs
    ∃ z' s' a n', ExecBoundedExact w₂ (base + packedWords S w₁ w₂) P'.code z z' n' ∧
      D.step s o s' a ∧ laneDecode r_ds (3 * C) outRegs cert.decode o z'.regs = some a ∧
      fixedRep r_ds (3 * C) base S w₁ w₂ cert.rep s' z' ∧
      Modifies (Block.mk base (packedWords S w₁ w₂)).footprint z.mem z'.mem ∧
      n' + F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z') ≤
        F * cert.charge s o + ov +
          F * cert.potential (fixedDecode r_ds (3 * C) base S w₁ w₂ z) := by
  let S := cert.space
  let src := fixedDecode r_ds (3 * C) base S w₁ w₂ z
  let xIn := updateFromLanes r_ds (3 * C) inRegs z.regs src
  have hfit_in := laneArgMatch_fits harg (cert.arguments_fit o hv) hin_only
  obtain ⟨hxIn_reg, hxIn_bdd⟩ :=
    updateFromLanes_frame_bounded hin_only hfit_in (cert.bounded hr.2.2)
  have hxIn_rep := cert.rep_supported hxIn_reg (fun _ _ => rfl) hxIn_bdd hr.2.2
  have hxIn_pot := cert.potential_supported hxIn_reg (fun _ _ => rfl) hr.2.2
  have hxIn_arg := laneArgMatch_update harg hin_cov src
  obtain ⟨y, s', a, n, hex, hstep, hdec, hrep', hmod, hpot⟩ := cert.step_exec o hxIn_rep hv hxIn_arg
  obtain ⟨z', ⟨n', hn', hrun⟩, hz'b, hz'rel, hz'out, hmod'⟩ := wrapBidirBody_execBounded hw₂ hC
    hfit_end inRegs outRegs hr.1 hr.2.1 hfit_in (hstep_acc o hxIn_rep hv hxIn_arg hex)
  have hdec_y : fixedDecode r_ds (3 * C) base S w₁ w₂ z' = y := fixedDecode_eq hz'rel fun k hk =>
    (hmod k (by simp only [Block.mem_footprint, Block.Owns]; omega)).trans
      (by simp [updateFromLanes, fixedDecode, show ¬k < cert.space by omega])
  have hout_fit : ∀ i ∈ outRegs, Fits w₂ (y.regs i) := fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => ((cert.bounded hrep').1 i).mono h)
      fun h => hout_fit_w₂ h o hxIn_rep hv hxIn_arg hex i hi
  refine ⟨z', s', a, n', hrun, hstep, (laneDecode_eq hout_cov hz'out hout_fit).trans hdec,
    ⟨hz'b, hdec_y ▸ hz'rel, hdec_y ▸ hrep'⟩, hmod', ?_⟩
  rw [hdec_y, ← hxIn_pot]
  nlinarith [one_le_detStepFactor C w₁ w₂ (maxConstBits P.code)]

/-- Uniform deterministic wrapper lifting a `StateTransitionImpl` (at `srcBase = 0`)
bidirectionally from `w₁` to `w₂` (`2 ≤ w₂`, `w₁ ≤ C * w₂`) over `Basis.exact`, with tight packed
capacity `packedWords cert.space w₁ w₂` (zero trailing slack words), given caller-supplied
`ExecBoundedExact` access bounds `hspan_acc` (`SpanAccessHyp`, zero memory accesses for
`P.allocSpan` from `srcBase = 0`), `hsetup_acc`, and `hstep_acc`. The compiled `SubroutineCode`
(`adjustSubroutineCode isExact C P inRegs outRegs`) is completely independent of
`(w₁, w₂, base, cert.space)` and reads `w₁` from its trailing initialization parameter register
`subWidthReg` (`Fin.snoc params w₁`). `Fits w₂ w₁` (`w₁ < 2 ^ w₂`) is implicit for non-vacuity of
the produced certificate (since `subWidthReg` holds `w₁` in a `w₂`-bounded state and `fixedRep`
embeds `MultiRel`). Width-fit premises are guarded by their nontrivial regime (`hparams_w₁` by
`w₁ < w₂ →`; `hin_fit_w₂` and `hout_fit_w₂` by `w₂ < w₁ →`). Compose with
`StateTransitionImpl.bindLastInitParam` to eliminate the extra `w₁` parameter via a write-free
2-register width rule, and use `.toStandard` to lift to `Basis.standard`. -/
@[expose] def adjustStateTransition {isExact : Bool} {C r_ds k_init base w₁ w₂ : ℕ}
    {P : SubroutineCode (wordBasis isExact) r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (cert : StateTransitionImpl P D w₁ 0 params s₀)
    (inRegs outRegs : List (Fin r_ds)) (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit_end : Fits w₂ (base + packedWords cert.space w₁ w₂))
    (hparams_w₁ : w₁ < w₂ → ∀ j, Fits w₁ (params j))
    (hpar_frontier : ∀ j, P.initParams j = P.frontierReg → params j = 0)
    (hin_cov : ∀ i, P.input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, P.input i = true)
    (hin_fit_w₂ : w₂ < w₁ → ∀ {s} (o), D.valid s o → ∀ i, P.input i = true →
      Fits w₂ (cert.encode o i))
    (hout_cov : ∀ o (r₁ r₂ : Fin r_ds → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) →
      cert.decode o r₁ = cert.decode o r₂)
    (hout_fit_w₂ : w₂ < w₁ → ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o →
      cert.argMatch o x.regs → Exec w₁ P.code x y n → ∀ i ∈ outRegs, Fits w₂ (y.regs i))
    (hspan_acc : SpanAccessHyp P w₁ params)
    (hsetup_acc : ∀ {x₁ y n}, x₁.Bounded w₁ → x₁.regs P.baseReg = 0 →
      x₁.regs P.frontierReg = cert.space → (∀ j, x₁.regs (P.initParams j) = params j) →
      (∀ a ∈ (Block.mk 0 cert.space).footprint, x₁.mem a = 0) →
      Exec w₁ P.initSetup x₁ y n → ExecBoundedExact w₁ cert.space P.initSetup x₁ y n)
    (hstep_acc : ∀ {s x} (o) {y n}, cert.rep s x → D.valid s o → cert.argMatch o x.regs →
      Exec w₁ P.code x y n → ExecBoundedExact w₁ cert.space P.code x y n) :
    StateTransitionImpl (adjustSubroutineCode isExact C P inRegs outRegs)
      D w₂ base (Fin.snoc params w₁) s₀ where
  space := packedWords cert.space w₁ w₂
  spanTime := detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    uniformSpanOverhead r_ds C k_init w₁ w₂
  setupTime := detStepFactor C w₁ w₂ (maxConstBits P.allocSpan) * cert.spanTime +
    detStepFactor C w₁ w₂ (maxConstBits P.initSetup) * cert.setupTime +
    detSetupOverhead r_ds C k_init w₁ w₂
  initPotential := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.initPotential
  charge s o := detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.charge s o +
    (detBodyOverhead r_ds C w₁ w₂ + ioOverhead (3 * C) inRegs.length outRegs.length)
  rep := fixedRep r_ds (3 * C) base cert.space w₁ w₂ cert.rep
  potential z := detStepFactor C w₁ w₂ (maxConstBits P.code) *
    cert.potential (fixedDecode r_ds (3 * C) base cert.space w₁ w₂ z)
  encode := laneEncode r_ds (3 * C) cert.encode
  argMatch := laneArgMatch r_ds (3 * C) w₁ P.input cert.encode cert.argMatch
  decode := laneDecode r_ds (3 * C) outRegs cert.decode
  bounded hr := hr.1
  arguments_fit o hv _ hq := laneEncode_fit (fun i hi =>
    (le_or_gt w₁ w₂).elim (fun h => (cert.arguments_fit o hv i hi).mono h)
      fun h => hin_fit_w₂ h o hv i hi) hq
  encode_matches := laneEncode_matches cert.encode_matches
  rep_supported := fixedRep_supported (by omega)
  potential_supported hreg hmem _ :=
    congrArg (fun d => detStepFactor C w₁ w₂ (maxConstBits P.code) * cert.potential d)
      (fixedDecode_congr (by omega) hreg hmem)
  clear_nodup := subClear_nodup r_ds (3 * C)
  params_not_clear := subParams_not_clear P.initParams
  incCur_eval := subIncCur_eval
  span_exec hx hfr hpar :=
    let ⟨x₁, he, hrest⟩ := uniformAllocSpan_exec P hw₂ hC hfit_end hparams_w₁ hpar_frontier
      (fun hx' hfr' hp' => by simpa using cert.span_exec hx' hfr' hp') hspan_acc hx hfr hpar
    ⟨x₁, he.toExecWithin, hrest⟩
  setup_exec hx₂ hb₂ _ hpar₂ hz₂ := by
    obtain ⟨zOut, he, hfr, hrep, hpot, hmod⟩ := adjustStateTransition_setup_execBounded cert inRegs
      outRegs hw₂ hC hfit_end hparams_w₁ hpar_frontier hspan_acc hsetup_acc hx₂ hb₂ hpar₂ hz₂
    exact ⟨zOut, he.toExecWithin, hfr, hrep, hpot, hmod⟩
  step_exec o hr hv harg := by
    obtain ⟨z', s', a, n', he, hstep, hdec, hrep, hmod, hpot⟩ :=
      adjustStateTransition_step_execBounded cert inRegs outRegs hw₂ hC hfit_end.le hin_cov hin_only
        hout_cov hout_fit_w₂ hstep_acc o hr hv harg
    exact ⟨z', s', a, n', he.toExec, hstep, hdec, hrep, hmod, hpot⟩

end Cslib.DataStructure.WordRAM.WordSize

end
